import PhysicsLogic.Papers.LindeLindeMezhlumian1993
import PhysicsLogic.Papers.LindeLindeMezhlumian1993.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Linde-Linde-Mezhlumian 1993

Every source-map atom is interpreted in paper-local stochastic-inflation
semantics. Implication-valued calculations remain independent source
contracts, and every nonempty result step reconstructs its physical inputs
from ClaimsHold rather than extracting conclusions from route certificates.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LindeLindeMezhlumian1993

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : LLMTypes) where
  framework : StochasticInflationFramework T

namespace SemanticContext

variable {T : LLMTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .ordinaryDiffusionSetup =>
      context.framework.OrdinaryDiffusionSetup
  | .brownianStepSpreadCalculation =>
      context.framework.BrownianStepSpreadCalculation
  | .linearFieldVariance =>
      context.framework.fieldVarianceGrowsLinearly
        context.framework.coarseGrainedFieldSystem
          context.framework.hubbleStepModel context.framework.selectedTime
            context.framework.flatPotentialRegime ∧
        context.framework.SelectedPrintedHubbleFluctuationSourceAt
  | .rootTimeFieldSpread =>
      context.framework.rmsFieldSpreadGrowsAsSquareRootTime
        context.framework.coarseGrainedFieldSystem
          context.framework.hubbleStepModel context.framework.selectedTime
            context.framework.flatPotentialRegime ∧
        context.framework.SelectedPrintedHubbleFluctuationSourceAt
  | .comovingDiffusionCalculation =>
      context.framework.ComovingDiffusionCalculation
  | .comovingFormula =>
      context.framework.ComovingEquationsFormulaAt
  | .ordinaryComovingDiffusion =>
      context.framework.comovingFieldDistributionObeysDiffusionEquation
        context.framework.stochasticInflationDescription
          context.framework.coarseGrainedFieldSystem
            context.framework.flatPotentialRegime
  | .selfReproductionSetup =>
      context.framework.SelfReproductionSetup
  | .microstationarityCalculation =>
      context.framework.MicrostationarityCalculation
  | .independentDaughterDomains =>
      context.framework.daughterDomainsBecomeCausallyIndependent
        context.framework.initialDomain ∧
        context.framework.SelectedPrintedSelfReproducingHubbleDomainsAt
  | .localStationarity =>
      context.framework.locallyStatisticallyStationary
        context.framework.selectedModel ∧
        context.framework.SelectedPrintedSelfReproducingHubbleDomainsAt
  | .expectedVolumeMeaning =>
      context.framework.expectedVolumeRepresentsHRegionVolume
        context.framework.initialField context.framework.selectedTime
          context.framework.selectedInterval
  | .firstOrderExpansionSplit =>
      context.framework.firstOrderExpansionSplit
        context.framework.selectedModel context.framework.initialDomain
          context.framework.initialField context.framework.selectedTime
  | .generatorIdentification =>
      context.framework.langevinEquationDeterminesGenerator
        context.framework.selectedModel context.framework.diffusionGenerator
  | .expectedVolumeCalculation =>
      context.framework.ExpectedVolumeEquationCalculation
  | .expectedVolumeEquation =>
      context.framework.ExpectedVolumeEvolutionEquation
  | .densityDerivative =>
      context.framework.densityIsEndpointDerivative
        context.framework.initialField context.framework.selectedTime
          context.framework.planckField
  | .adjointOperators =>
      context.framework.operatorsAreAdjoint
        context.framework.diffusionGenerator
          context.framework.adjointDiffusionGenerator
  | .kolmogorovCalculation =>
      context.framework.KolmogorovEquationCalculation
  | .branchingFormula =>
      context.framework.BranchingEquationsFormulaAt
  | .backwardBranchingEquation =>
      context.framework.BackwardBranchingEquation
  | .forwardBranchingEquation =>
      context.framework.ForwardBranchingEquation
  | .boundaryControlledSetup =>
      context.framework.BoundaryControlledSetup
        context.framework.selectedModel
  | .solvedStationaryModelClass =>
      context.framework.SolvedStationaryModelClass
        context.framework.selectedModel
  | .stationaryVolumeCalculation =>
      context.framework.StationaryVolumeCalculation
        context.framework.selectedModel
  | .clockSelectedDistributions =>
      context.framework.distributionSelectedByClock
          context.framework.selectedModel context.framework.properTimeClock
            (context.framework.properTimeVolumeDistribution
              context.framework.selectedModel) ∧
        context.framework.distributionSelectedByClock
          context.framework.selectedModel
            context.framework.scaleFactorClock
              (context.framework.scaleFactorVolumeDistribution
                context.framework.selectedModel)
  | .physicalVolumeStationarity =>
      context.framework.stationaryUnder
          context.framework.physicalVolumeMeasure
            context.framework.properTimeClock
              (context.framework.properTimeVolumeDistribution
                context.framework.selectedModel) ∧
        context.framework.stationaryUnder
          context.framework.physicalVolumeMeasure
            context.framework.scaleFactorClock
              (context.framework.scaleFactorVolumeDistribution
                context.framework.selectedModel) ∧
          context.framework.SelectedPrintedNormalizedSpectralStationarityAt
            context.framework.selectedModel
  | .comovingNonstationarity =>
      context.framework.ComovingNonstationarityAssessment
        context.framework.selectedModel
  | .distinctMeasureStatus =>
      ¬context.framework.stationaryUnder
          context.framework.comovingMeasure context.framework.properTimeClock
            (context.framework.comovingDistribution
              context.framework.selectedModel) ∧
        context.framework.stationaryUnder
          context.framework.physicalVolumeMeasure
            context.framework.properTimeClock
              (context.framework.properTimeVolumeDistribution
                context.framework.selectedModel)
  | .clockDependenceCalculation =>
      context.framework.ClockDependenceCalculation
        context.framework.selectedModel
  | .clockRobustSensitiveStationarity =>
      ((∃ distribution,
          context.framework.stationaryUnder
            context.framework.physicalVolumeMeasure
              context.framework.properTimeClock distribution) ∧
        (∃ distribution,
          context.framework.stationaryUnder
            context.framework.physicalVolumeMeasure
              context.framework.scaleFactorClock distribution)) ∧
        context.framework.detailedDistributionsDiffer
          context.framework.selectedModel
            (context.framework.properTimeVolumeDistribution
              context.framework.selectedModel)
            (context.framework.scaleFactorVolumeDistribution
              context.framework.selectedModel)
  | .highFieldDistributionFeedsPostInflation =>
      context.framework.stationaryHighFieldDistributionFeeds
        context.framework.selectedModel
          (context.framework.properTimeVolumeDistribution
            context.framework.selectedModel)
          (context.framework.postInflationaryDistribution
            context.framework.selectedModel)
  | .inheritanceCalculation =>
      context.framework.PostInflationaryInheritanceCalculation
        context.framework.selectedModel
  | .postInflationaryStationarity =>
      context.framework.stationaryUnder
        context.framework.physicalVolumeMeasure
          context.framework.properTimeClock
            (context.framework.postInflationaryDistribution
              context.framework.selectedModel)
  | .runawaySetup =>
      context.framework.asymptoticallyFlatRunawayPotential
          context.framework.runawayModel ∧
        context.framework.unboundedFieldDirectionAvoidsBoundary
          context.framework.runawayModel
            context.framework.planckBoundaryPolicy
  | .runawayCalculation =>
      context.framework.RunawayCalculation
  | .noUniversalGlobalStationarity =>
      ¬∃ distribution,
        context.framework.distributionDescribesModel
            context.framework.runawayModel distribution ∧
          context.framework.stationaryUnder
            context.framework.physicalVolumeMeasure
              context.framework.properTimeClock distribution
  | .paperScopeAssessment =>
      context.framework.PaperScopeAssessment
  | .unresolvedInvariantScope =>
      ¬context.framework.invariantClockIndependentFormulationEstablished
          context.framework.selectedModel ∧
        ¬context.framework.exactQuantumInterpretationEstablished
          context.framework.selectedModel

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
    (context : SemanticContext T) (id : ClaimId) (atom : Atom)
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

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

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
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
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

theorem ordinary_diffusion_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.OrdinaryDiffusionSetup)
    (spreadCalculation :
      context.framework.BrownianStepSpreadCalculation)
    (diffusionCalculation :
      context.framework.ComovingDiffusionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ordinaryDiffusion := by
  apply certifyIndependentRoute context .ordinaryDiffusion
    ordinaryDiffusionRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [ordinaryDiffusionRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateOrdinaryDiffusionSetup .ordinaryDiffusionSetup
        .ordinaryDiffusionSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyBrownianStepSpreadCalculation
        .brownianStepSpreadCalculation .brownianStepSpreadCalculation
          (by decide) (by rfl) spreadCalculation
    · apply certifyPremiseAwareStep context .deriveLinearFieldVariance
        [.ordinaryDiffusionSetup, .brownianStepSpreadCalculation]
        .linearFieldVariance (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.ordinaryDiffusionSetup, .brownianStepSpreadCalculation]
          premises .ordinaryDiffusionSetup .ordinaryDiffusionSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.ordinaryDiffusionSetup, .brownianStepSpreadCalculation]
          premises .brownianStepSpreadCalculation
          .brownianStepSpreadCalculation (by simp) (by rfl)
      exact atomClaim context .linearFieldVariance .linearFieldVariance
        (by rfl) ⟨(selectedCalculation selectedSetup).1,
          (selectedCalculation selectedSetup).2.2⟩
    · apply certifyPremiseAwareStep context .deriveRootTimeFieldSpread
        [.ordinaryDiffusionSetup, .brownianStepSpreadCalculation]
        .rootTimeFieldSpread (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.ordinaryDiffusionSetup, .brownianStepSpreadCalculation]
          premises .ordinaryDiffusionSetup .ordinaryDiffusionSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.ordinaryDiffusionSetup, .brownianStepSpreadCalculation]
          premises .brownianStepSpreadCalculation
          .brownianStepSpreadCalculation (by simp) (by rfl)
      exact atomClaim context .rootTimeFieldSpread .rootTimeFieldSpread
        (by rfl) ⟨(selectedCalculation selectedSetup).2.1,
          (selectedCalculation selectedSetup).2.2⟩
    · exact certifyPremiseFreeAtomStep context
        .supplyComovingDiffusionCalculation .comovingDiffusionCalculation
        .comovingDiffusionCalculation (by decide) (by rfl)
        diffusionCalculation
    · apply certifyPremiseAwareStep context .retainComovingFormula
        [.ordinaryDiffusionSetup, .comovingDiffusionCalculation]
        .comovingFormula (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.ordinaryDiffusionSetup, .comovingDiffusionCalculation]
          premises .ordinaryDiffusionSetup .ordinaryDiffusionSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.ordinaryDiffusionSetup, .comovingDiffusionCalculation]
          premises .comovingDiffusionCalculation
          .comovingDiffusionCalculation (by simp) (by rfl)
      exact atomClaim context .comovingFormula .comovingFormula (by rfl)
        (context.framework
          |>.comoving_diffusion_calculation_retains_langevin_and_fokker_planck_formulas
            selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context
        .deriveOrdinaryComovingDiffusion
        [.ordinaryDiffusionSetup, .comovingDiffusionCalculation]
        .ordinaryComovingDiffusion (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.ordinaryDiffusionSetup, .comovingDiffusionCalculation]
          premises .ordinaryDiffusionSetup .ordinaryDiffusionSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.ordinaryDiffusionSetup, .comovingDiffusionCalculation]
          premises .comovingDiffusionCalculation
          .comovingDiffusionCalculation (by simp) (by rfl)
      exact atomClaim context .ordinaryComovingDiffusion
        .ordinaryComovingDiffusion (by rfl)
        (selectedCalculation selectedSetup).1
  · rfl
  · rfl
  · rfl

theorem microstationarity_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SelfReproductionSetup)
    (calculation : context.framework.MicrostationarityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .microstationarity := by
  apply certifyIndependentRoute context .microstationarity
    microstationarityRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [microstationarityRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateSelfReproductionSetup .selfReproductionSetup
        .selfReproductionSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyMicrostationarityCalculation
        .microstationarityCalculation .microstationarityCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveIndependentDaughters
        [.selfReproductionSetup, .microstationarityCalculation]
        .independentDaughterDomains (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.selfReproductionSetup, .microstationarityCalculation]
          premises .selfReproductionSetup .selfReproductionSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.selfReproductionSetup, .microstationarityCalculation]
          premises .microstationarityCalculation
          .microstationarityCalculation (by simp) (by rfl)
      exact atomClaim context .independentDaughterDomains
        .independentDaughterDomains (by rfl)
        ⟨(selectedCalculation selectedSetup).1,
          (selectedCalculation selectedSetup).2.2⟩
    · apply certifyPremiseAwareStep context .deriveLocalStationarity
        [.selfReproductionSetup, .microstationarityCalculation]
        .localStationarity (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.selfReproductionSetup, .microstationarityCalculation]
          premises .selfReproductionSetup .selfReproductionSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.selfReproductionSetup, .microstationarityCalculation]
          premises .microstationarityCalculation
          .microstationarityCalculation (by simp) (by rfl)
      exact atomClaim context .localStationarity .localStationarity
        (by rfl) ⟨(selectedCalculation selectedSetup).2.1,
          (selectedCalculation selectedSetup).2.2⟩
  · rfl
  · rfl
  · rfl

theorem branching_diffusion_route_is_semantically_realized
    (context : SemanticContext T)
    (volumeMeaning :
      context.framework.expectedVolumeRepresentsHRegionVolume
        context.framework.initialField context.framework.selectedTime
          context.framework.selectedInterval)
    (split :
      context.framework.firstOrderExpansionSplit
        context.framework.selectedModel context.framework.initialDomain
          context.framework.initialField context.framework.selectedTime)
    (generator :
      context.framework.langevinEquationDeterminesGenerator
        context.framework.selectedModel
          context.framework.diffusionGenerator)
    (density :
      context.framework.densityIsEndpointDerivative
        context.framework.initialField context.framework.selectedTime
          context.framework.planckField)
    (adjoint :
      context.framework.operatorsAreAdjoint
        context.framework.diffusionGenerator
          context.framework.adjointDiffusionGenerator)
    (volumeCalculation :
      context.framework.ExpectedVolumeEquationCalculation)
    (kolmogorovCalculation :
      context.framework.KolmogorovEquationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .branchingDiffusion := by
  apply certifyIndependentRoute context .branchingDiffusion
    branchingDiffusionRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [branchingDiffusionRoute] at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .defineExpectedVolumeMeaning .expectedVolumeMeaning
        .expectedVolumeMeaning (by decide) (by rfl) volumeMeaning
    · exact certifyPremiseFreeAtomStep context .stateFirstOrderSplit
        .firstOrderExpansionSplit .firstOrderExpansionSplit
          (by decide) (by rfl) split
    · exact certifyPremiseFreeAtomStep context
        .identifyDiffusionGenerator .generatorIdentification
        .generatorIdentification (by decide) (by rfl) generator
    · exact certifyPremiseFreeAtomStep context
        .supplyExpectedVolumeCalculation .expectedVolumeCalculation
        .expectedVolumeCalculation (by decide) (by rfl)
        volumeCalculation
    · apply certifyPremiseAwareStep context .deriveExpectedVolumeEquation
        [.expectedVolumeMeaning, .firstOrderExpansionSplit,
          .generatorIdentification, .expectedVolumeCalculation]
        .expectedVolumeEquation (by decide)
      intro premises
      have selectedMeaning :=
        atomOfPremise context
          [.expectedVolumeMeaning, .firstOrderExpansionSplit,
            .generatorIdentification, .expectedVolumeCalculation]
          premises .expectedVolumeMeaning .expectedVolumeMeaning
          (by simp) (by rfl)
      have selectedSplit :=
        atomOfPremise context
          [.expectedVolumeMeaning, .firstOrderExpansionSplit,
            .generatorIdentification, .expectedVolumeCalculation]
          premises .firstOrderExpansionSplit .firstOrderExpansionSplit
          (by simp) (by rfl)
      have selectedGenerator :=
        atomOfPremise context
          [.expectedVolumeMeaning, .firstOrderExpansionSplit,
            .generatorIdentification, .expectedVolumeCalculation]
          premises .generatorIdentification .generatorIdentification
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.expectedVolumeMeaning, .firstOrderExpansionSplit,
            .generatorIdentification, .expectedVolumeCalculation]
          premises .expectedVolumeCalculation .expectedVolumeCalculation
          (by simp) (by rfl)
      exact atomClaim context .expectedVolumeEquation
        .expectedVolumeEquation (by rfl)
        (selectedCalculation selectedMeaning selectedSplit selectedGenerator)
    · exact certifyPremiseFreeAtomStep context .identifyDensityDerivative
        .densityDerivative .densityDerivative (by decide) (by rfl) density
    · exact certifyPremiseFreeAtomStep context .identifyAdjointOperators
        .adjointOperators .adjointOperators (by decide) (by rfl) adjoint
    · exact certifyPremiseFreeAtomStep context
        .supplyKolmogorovCalculation .kolmogorovCalculation
        .kolmogorovCalculation (by decide) (by rfl) kolmogorovCalculation
    · apply certifyPremiseAwareStep context .retainBranchingFormula
        [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
          .kolmogorovCalculation]
        .branchingFormula (by decide)
      intro premises
      have expected :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .expectedVolumeEquation .expectedVolumeEquation
          (by simp) (by rfl)
      have selectedDensity :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .densityDerivative .densityDerivative
          (by simp) (by rfl)
      have selectedAdjoint :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .adjointOperators .adjointOperators
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .kolmogorovCalculation .kolmogorovCalculation
          (by simp) (by rfl)
      exact atomClaim context .branchingFormula .branchingFormula (by rfl)
        (context.framework
          |>.kolmogorov_calculation_retains_expected_backward_and_forward_formulas
            expected selectedDensity selectedAdjoint selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveBackwardEquation
        [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
          .kolmogorovCalculation]
        .backwardBranchingEquation (by decide)
      intro premises
      have expected :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .expectedVolumeEquation .expectedVolumeEquation
          (by simp) (by rfl)
      have selectedDensity :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .densityDerivative .densityDerivative
          (by simp) (by rfl)
      have selectedAdjoint :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .adjointOperators .adjointOperators
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .kolmogorovCalculation .kolmogorovCalculation
          (by simp) (by rfl)
      exact atomClaim context .backwardBranchingEquation
        .backwardBranchingEquation (by rfl)
        (selectedCalculation expected selectedDensity selectedAdjoint).1
    · apply certifyPremiseAwareStep context .deriveForwardEquation
        [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
          .kolmogorovCalculation]
        .forwardBranchingEquation (by decide)
      intro premises
      have expected :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .expectedVolumeEquation .expectedVolumeEquation
          (by simp) (by rfl)
      have selectedDensity :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .densityDerivative .densityDerivative
          (by simp) (by rfl)
      have selectedAdjoint :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .adjointOperators .adjointOperators
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.expectedVolumeEquation, .densityDerivative, .adjointOperators,
            .kolmogorovCalculation]
          premises .kolmogorovCalculation .kolmogorovCalculation
          (by simp) (by rfl)
      exact atomClaim context .forwardBranchingEquation
        .forwardBranchingEquation (by rfl)
        (selectedCalculation expected selectedDensity selectedAdjoint).2.1
  · rfl
  · rfl
  · rfl

theorem boundary_stationarity_route_is_semantically_realized
    (context : SemanticContext T)
    (branchingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .branchingDiffusion)
    (boundary :
      context.framework.BoundaryControlledSetup
        context.framework.selectedModel)
    (solved :
      context.framework.SolvedStationaryModelClass
        context.framework.selectedModel)
    (calculation :
      context.framework.StationaryVolumeCalculation
        context.framework.selectedModel) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryStationarity := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds boundaryStationarityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.branchingDiffusion]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ branchingCertificate
  apply certifyDependentRoute context .boundaryStationarity
    boundaryStationarityRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [boundaryStationarityRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateBoundaryControlledSetup .boundaryControlledSetup
        .boundaryControlledSetup (by decide) (by rfl) boundary
    · exact certifyPremiseFreeAtomStep context .selectSolvedModelClass
        .solvedStationaryModelClass .solvedStationaryModelClass
          (by decide) (by rfl) solved
    · exact certifyPremiseFreeAtomStep context
        .supplyStationaryVolumeCalculation .stationaryVolumeCalculation
        .stationaryVolumeCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveClockSelections
        [.forwardBranchingEquation, .boundaryControlledSetup,
          .solvedStationaryModelClass, .stationaryVolumeCalculation]
        .clockSelectedDistributions (by decide)
      intro premises
      have selectedForward :=
        atomOfPremise context
          [.forwardBranchingEquation, .boundaryControlledSetup,
            .solvedStationaryModelClass, .stationaryVolumeCalculation]
          premises .forwardBranchingEquation .forwardBranchingEquation
          (by simp) (by rfl)
      have selectedBoundary :=
        atomOfPremise context
          [.forwardBranchingEquation, .boundaryControlledSetup,
            .solvedStationaryModelClass, .stationaryVolumeCalculation]
          premises .boundaryControlledSetup .boundaryControlledSetup
          (by simp) (by rfl)
      have selectedSolved :=
        atomOfPremise context
          [.forwardBranchingEquation, .boundaryControlledSetup,
            .solvedStationaryModelClass, .stationaryVolumeCalculation]
          premises .solvedStationaryModelClass .solvedStationaryModelClass
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.forwardBranchingEquation, .boundaryControlledSetup,
            .solvedStationaryModelClass, .stationaryVolumeCalculation]
          premises .stationaryVolumeCalculation .stationaryVolumeCalculation
          (by simp) (by rfl)
      have result :=
        selectedCalculation selectedForward selectedBoundary selectedSolved
      exact atomClaim context .clockSelectedDistributions
        .clockSelectedDistributions (by rfl) ⟨result.1, result.2.1⟩
    · apply certifyPremiseAwareStep context
        .derivePhysicalVolumeStationarity
        [.forwardBranchingEquation, .boundaryControlledSetup,
          .solvedStationaryModelClass, .stationaryVolumeCalculation]
        .physicalVolumeStationarity (by decide)
      intro premises
      have selectedForward :=
        atomOfPremise context
          [.forwardBranchingEquation, .boundaryControlledSetup,
            .solvedStationaryModelClass, .stationaryVolumeCalculation]
          premises .forwardBranchingEquation .forwardBranchingEquation
          (by simp) (by rfl)
      have selectedBoundary :=
        atomOfPremise context
          [.forwardBranchingEquation, .boundaryControlledSetup,
            .solvedStationaryModelClass, .stationaryVolumeCalculation]
          premises .boundaryControlledSetup .boundaryControlledSetup
          (by simp) (by rfl)
      have selectedSolved :=
        atomOfPremise context
          [.forwardBranchingEquation, .boundaryControlledSetup,
            .solvedStationaryModelClass, .stationaryVolumeCalculation]
          premises .solvedStationaryModelClass .solvedStationaryModelClass
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.forwardBranchingEquation, .boundaryControlledSetup,
            .solvedStationaryModelClass, .stationaryVolumeCalculation]
          premises .stationaryVolumeCalculation .stationaryVolumeCalculation
          (by simp) (by rfl)
      have result :=
        selectedCalculation selectedForward selectedBoundary selectedSolved
      exact atomClaim context .physicalVolumeStationarity
        .physicalVolumeStationarity (by rfl)
        ⟨result.2.2.1, result.2.2.2.1, result.2.2.2.2⟩
  · rfl
  · rfl
  · rfl

theorem measure_distinction_route_is_semantically_realized
    (context : SemanticContext T)
    (branchingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .branchingDiffusion)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryStationarity)
    (comoving :
      context.framework.ComovingNonstationarityAssessment
        context.framework.selectedModel) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .measureDistinction := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds measureDistinctionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.boundaryStationarity, .branchingDiffusion]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact boundaryCertificate
    · exact branchingCertificate
  apply certifyDependentRoute context .measureDistinction
    measureDistinctionRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [measureDistinctionRoute] at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .establishComovingNonstationarity .comovingNonstationarity
        .comovingNonstationarity (by decide) (by rfl) comoving
    · apply certifyPremiseAwareStep context .distinguishMeasureStatus
        [.physicalVolumeStationarity, .comovingNonstationarity]
        .distinctMeasureStatus (by decide)
      intro premises
      have stationary :=
        atomOfPremise context
          [.physicalVolumeStationarity, .comovingNonstationarity]
          premises .physicalVolumeStationarity .physicalVolumeStationarity
          (by simp) (by rfl)
      have selectedComoving :=
        atomOfPremise context
          [.physicalVolumeStationarity, .comovingNonstationarity]
          premises .comovingNonstationarity .comovingNonstationarity
          (by simp) (by rfl)
      have result :=
        context.framework
          |>.comoving_and_physical_volume_weighting_have_distinct_stationarity_status
            context.framework.selectedModel selectedComoving stationary.1
      exact atomClaim context .distinctMeasureStatus
        .distinctMeasureStatus (by rfl) result
  · rfl
  · rfl
  · rfl

theorem clock_dependence_route_is_semantically_realized
    (context : SemanticContext T)
    (branchingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .branchingDiffusion)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryStationarity)
    (calculation :
      context.framework.ClockDependenceCalculation
        context.framework.selectedModel) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .clockDependence := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds clockDependenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.boundaryStationarity, .branchingDiffusion]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact boundaryCertificate
    · exact branchingCertificate
  apply certifyDependentRoute context .clockDependence
    clockDependenceRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [clockDependenceRoute] at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyClockDependenceCalculation .clockDependenceCalculation
        .clockDependenceCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context
        .deriveClockRobustSensitiveStationarity
        [.physicalVolumeStationarity, .clockSelectedDistributions,
          .clockDependenceCalculation]
        .clockRobustSensitiveStationarity (by decide)
      intro premises
      have stationary :=
        atomOfPremise context
          [.physicalVolumeStationarity, .clockSelectedDistributions,
            .clockDependenceCalculation]
          premises .physicalVolumeStationarity .physicalVolumeStationarity
          (by simp) (by rfl)
      have selections :=
        atomOfPremise context
          [.physicalVolumeStationarity, .clockSelectedDistributions,
            .clockDependenceCalculation]
          premises .clockSelectedDistributions .clockSelectedDistributions
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.physicalVolumeStationarity, .clockSelectedDistributions,
            .clockDependenceCalculation]
          premises .clockDependenceCalculation .clockDependenceCalculation
          (by simp) (by rfl)
      have result :=
        context.framework
          |>.selected_clock_stationarity_is_qualitatively_robust_but_distribution_sensitive
            context.framework.selectedModel
              ⟨stationary.1, stationary.2.1⟩ selections.1
              selections.2 selectedCalculation
      exact atomClaim context .clockRobustSensitiveStationarity
        .clockRobustSensitiveStationarity (by rfl) result
  · rfl
  · rfl
  · rfl

theorem post_inflationary_inheritance_route_is_semantically_realized
    (context : SemanticContext T)
    (branchingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .branchingDiffusion)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryStationarity)
    (feeds :
      context.framework.stationaryHighFieldDistributionFeeds
        context.framework.selectedModel
          (context.framework.properTimeVolumeDistribution
            context.framework.selectedModel)
          (context.framework.postInflationaryDistribution
            context.framework.selectedModel))
    (calculation :
      context.framework.PostInflationaryInheritanceCalculation
        context.framework.selectedModel) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .postInflationaryInheritance := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds postInflationaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.boundaryStationarity, .branchingDiffusion]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact boundaryCertificate
    · exact branchingCertificate
  apply certifyDependentRoute context .postInflationaryInheritance
    postInflationaryRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [postInflationaryRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateHighFieldFeed
        .highFieldDistributionFeedsPostInflation
        .highFieldDistributionFeedsPostInflation
          (by decide) (by rfl) feeds
    · exact certifyPremiseFreeAtomStep context
        .supplyInheritanceCalculation .inheritanceCalculation
        .inheritanceCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context
        .derivePostInflationaryStationarity
        [.physicalVolumeStationarity,
          .highFieldDistributionFeedsPostInflation, .inheritanceCalculation]
        .postInflationaryStationarity (by decide)
      intro premises
      have stationary :=
        atomOfPremise context
          [.physicalVolumeStationarity,
            .highFieldDistributionFeedsPostInflation, .inheritanceCalculation]
          premises .physicalVolumeStationarity .physicalVolumeStationarity
          (by simp) (by rfl)
      have selectedFeeds :=
        atomOfPremise context
          [.physicalVolumeStationarity,
            .highFieldDistributionFeedsPostInflation, .inheritanceCalculation]
          premises .highFieldDistributionFeedsPostInflation
          .highFieldDistributionFeedsPostInflation (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.physicalVolumeStationarity,
            .highFieldDistributionFeedsPostInflation, .inheritanceCalculation]
          premises .inheritanceCalculation .inheritanceCalculation
          (by simp) (by rfl)
      have result :=
        context.framework
          |>.stationary_post_inflationary_fractions_are_inherited_from_the_high_field_source
            context.framework.selectedModel stationary.1 selectedFeeds
              selectedCalculation
      exact atomClaim context .postInflationaryStationarity
        .postInflationaryStationarity (by rfl) result
  · rfl
  · rfl
  · rfl

theorem runaway_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (runaway :
      context.framework.asymptoticallyFlatRunawayPotential
        context.framework.runawayModel)
    (avoidsBoundary :
      context.framework.unboundedFieldDirectionAvoidsBoundary
        context.framework.runawayModel
          context.framework.planckBoundaryPolicy)
    (runawayCalculation : context.framework.RunawayCalculation)
    (scope : context.framework.PaperScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .runawayAndScope := by
  apply certifyIndependentRoute context .runawayAndScope
    runawayAndScopeRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [runawayAndScopeRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRunawaySetup
        .runawaySetup .runawaySetup (by decide) (by rfl)
        ⟨runaway, avoidsBoundary⟩
    · exact certifyPremiseFreeAtomStep context .supplyRunawayCalculation
        .runawayCalculation .runawayCalculation
          (by decide) (by rfl) runawayCalculation
    · apply certifyPremiseAwareStep context
        .deriveNoUniversalGlobalStationarity
        [.runawaySetup, .runawayCalculation]
        .noUniversalGlobalStationarity (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context [.runawaySetup, .runawayCalculation]
          premises .runawaySetup .runawaySetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context [.runawaySetup, .runawayCalculation]
          premises .runawayCalculation .runawayCalculation
          (by simp) (by rfl)
      exact atomClaim context .noUniversalGlobalStationarity
        .noUniversalGlobalStationarity (by rfl)
        (selectedCalculation selectedSetup.1 selectedSetup.2)
    · exact certifyPremiseFreeAtomStep context .statePaperScope
        .paperScopeAssessment .paperScopeAssessment
          (by decide) (by rfl) scope
    · apply certifyPremiseAwareStep context
        .retainUnresolvedInvariantScope [.paperScopeAssessment]
        .unresolvedInvariantScope (by decide)
      intro premises
      have selectedScope :=
        atomOfPremise context [.paperScopeAssessment] premises
          .paperScopeAssessment .paperScopeAssessment (by simp) (by rfl)
      exact atomClaim context .unresolvedInvariantScope
        .unresolvedInvariantScope (by rfl) selectedScope
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (ordinary :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ordinaryDiffusion)
    (micro :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .microstationarity)
    (branching :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .branchingDiffusion)
    (boundary :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryStationarity)
    (measure :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .measureDistinction)
    (clock :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .clockDependence)
    (post :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .postInflationaryInheritance)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .runawayAndScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.LindeLindeMezhlumian1993
