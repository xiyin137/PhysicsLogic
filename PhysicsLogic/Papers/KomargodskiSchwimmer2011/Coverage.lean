import PhysicsLogic.Papers.KomargodskiSchwimmer2011
import PhysicsLogic.Papers.KomargodskiSchwimmer2011.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Komargodski-Schwimmer 2011

Every source atom is interpreted in the paper-local RG-flow semantics.
Route certificates establish dependency availability only; every dependent
calculation, result, and synthesis step reconstructs its semantics from the
exact declared premise map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KomargodskiSchwimmer2011

open PhysicsLogic.Logic

universe u v

structure SemanticContext (Scale : Type u) (Mass : Type v) where
  /-- The spontaneously broken flow used in sections 2 and 3. -/
  flow : RGFlowFramework Scale Mass
  /-- The explicitly deformed flow treated by the compensator construction. -/
  generalFlow : RGFlowFramework Scale Mass
  /-- The independent free massive scalar check in Appendix B. -/
  freeScalarFlow : RGFlowFramework Scale Mass
  freeScalarData : FreeScalarOneLoopData

namespace SemanticContext

variable {Scale : Type u} {Mass : Type v}

def interpretAtom
    (context : SemanticContext Scale Mass) : Atom → Prop
  | .dilatonRepresentsBrokenConformalSymmetry =>
      context.flow.BrokenConformalSymmetryDilatonSetup
  | .invariantFourDerivativeTermsAreOnShellTrivial =>
      context.flow.InvariantTermsAreOnShellTrivial
  | .eulerAnomalyFixesFourDilatonCoefficient =>
      context.flow.EulerAnomalyMatchingFixesContribution
  | .weylAnomalyDropsOutInFlatSpace =>
      context.flow.WeylAnomalyDropsOut
  | .schemeContactTermDropsOut =>
      context.flow.SchemeContactTermDropsOut
  | .forwardCoefficientDecomposes =>
      context.flow.ForwardCoefficientDecomposition
  | .forwardAmplitudeNormalizationIsFixed =>
      context.flow.ForwardAmplitudeData
  | .lowEnergyCoefficientEqualsAnomalyDifference =>
      context.flow.ScopedDilatonLowEnergyTheorem
  | .moduliSpaceFlowHasMatchedTotalAnomaly =>
      context.flow.ModuliSpaceFlowSetup
  | .dilatonDecayConstantIsPositive =>
      context.flow.PositiveDecayConstant
  | .moduliFlowIsUnitary =>
      context.flow.IsUnitary
  | .moduliFlowIsNontrivial =>
      context.flow.IsNontrivial
  | .moduliFlowHasDispersiveAssumptions =>
      context.flow.HasDispersiveAssumptions
  | .moduliCrossSectionDerivationInputs =>
      context.flow.CrossSectionDerivationInputs
  | .moduliDispersiveCalculationInputs =>
      context.flow.DispersiveCalculationInputs
  | .moduliPositiveIntegralCalculation =>
      context.flow.PositiveCrossSectionIntegralCalculation
  | .moduliRunningTailCalculationInputs =>
      context.flow.RunningTailCalculationInputs
  | .opticalTheoremRelatesDiscontinuityToCrossSection =>
      context.flow.OpticalTheorem
  | .crossSectionIsNonnegativeAndNontrivial =>
      context.flow.NontrivialPositiveCrossSection
  | .forwardDispersionRelationGivesSumRule =>
      context.flow.DispersionSumRule
  | .unitarityMakesDispersiveIntegralPositive =>
      context.flow.PositiveDispersiveIntegral
  | .runningFunctionUsesCrossSectionTail =>
      context.flow.RunningAFromCrossSectionTail
  | .crossSectionTailHasFixedPointEndpoints =>
      context.flow.CrossSectionTailEndpoints
  | .crossSectionTailsAreNested =>
      context.flow.CrossSectionTailNesting
  | .moduliSpaceFlowObeysATheorem =>
      context.flow.ModuliSpaceATheoremConclusion
  | .dispersiveFunctionInterpolatesMonotonically =>
      context.flow.ModuliSpaceMonotoneAFunction
  | .generalFlowStartsFromRelevantDeformation =>
      context.generalFlow.origin = .relevantDeformation
  | .relevantMassesArePromotedByCompensator =>
      context.generalFlow.MassesUseCompensatorReplacement
  | .compensatorHasUnitVacuumExpectationValue =>
      context.generalFlow.CompensatorHasUnitVEV
  | .compensatedMassesRecoverOriginalValues =>
      context.generalFlow.CompensatedMassesRecoverOriginalAtVEV
  | .operatorialWeylAnomalyIsRemoved =>
      context.generalFlow.operatorialAnomalyAbsent .compensatedMatterTheory
  | .spectatorDilatonIsArbitrarilyWeaklyCoupled =>
      context.generalFlow.IsWeakSpectatorLimit
  | .originalMatterFlowIsRecovered =>
      context.generalFlow.matterDynamicsRecoveredBetween
        .compensatedMatterTheory .originalMatterFlow
  | .ultravioletAndInfraredEndpointsGainDecoupledDilaton =>
      context.generalFlow.effectiveDescriptionAt
          .ultraviolet .ultravioletCFTWithDilaton ∧
        context.generalFlow.effectiveDescriptionAt
          .infrared .infraredCFTWithDilaton
  | .generalPhysicalCosmologicalConstantIsTunedAway =>
      context.generalFlow.PhysicalCosmologicalConstantIsTunedAway
  | .compensatedFlowMatchesTotalAnomaly =>
      context.generalFlow.totalAnomalyMatched .eulerA
  | .generalCompensatorAnomalyMatchingPrinciple =>
      context.generalFlow.CompensatorAnomalyMatchingPrinciple
  | .generalLowEnergyCoefficientEqualsAnomalyDifference =>
      context.generalFlow.DilatonLowEnergyTheorem
  | .generalFlowHasDispersiveAssumptions =>
      context.generalFlow.HasDispersiveAssumptions
  | .generalDilatonDecayConstantIsPositive =>
      context.generalFlow.PositiveDecayConstant
  | .generalFlowIsUnitary =>
      context.generalFlow.IsUnitary
  | .generalFlowIsNontrivial =>
      context.generalFlow.IsNontrivial
  | .generalCrossSectionDerivationInputs =>
      context.generalFlow.CrossSectionDerivationInputs
  | .generalDispersiveCalculationInputs =>
      context.generalFlow.DispersiveCalculationInputs
  | .generalPositiveIntegralCalculation =>
      context.generalFlow.PositiveCrossSectionIntegralCalculation
  | .generalRunningTailCalculationInputs =>
      context.generalFlow.RunningTailCalculationInputs
  | .generalOpticalTheoremRelatesDiscontinuityToCrossSection =>
      context.generalFlow.OpticalTheorem
  | .generalCrossSectionIsNonnegativeAndNontrivial =>
      context.generalFlow.NontrivialPositiveCrossSection
  | .generalForwardDispersionRelationGivesSumRule =>
      context.generalFlow.DispersionSumRule
  | .generalDispersiveIntegralIsPositive =>
      context.generalFlow.PositiveDispersiveIntegral
  | .generalRunningFunctionUsesCrossSectionTail =>
      context.generalFlow.RunningAFromCrossSectionTail
  | .generalCrossSectionTailHasFixedPointEndpoints =>
      context.generalFlow.CrossSectionTailEndpoints
  | .generalCrossSectionTailsAreNested =>
      context.generalFlow.CrossSectionTailNesting
  | .generalFlowObeysStrictATheorem =>
      context.generalFlow.ATheoremConclusion
  | .generalDispersiveFunctionInterpolatesMonotonically =>
      context.generalFlow.MonotoneAFunction
  | .generalUnitaryFlowObeysATheorem =>
      context.generalFlow.GeneralFlowConclusion
  | .freeScalarUsesCompensatedCoupling =>
      context.freeScalarFlow.FreeScalarCompensatedSetup context.freeScalarData
  | .freeScalarOneLoopHasPaperCoefficients =>
      context.freeScalarFlow.FreeScalarOneLoopCalculation context.freeScalarData
  | .freeScalarHasPaperEndpointAnomalies =>
      context.freeScalarFlow.FreeScalarEndpointAnomalies
  | .freeMassiveScalarMatchesAnomalyDifference =>
      context.freeScalarFlow.FreeScalarAnomalyCheck context.freeScalarData
  | .freeScalarDispersionStartsAtPairThreshold =>
      context.freeScalarFlow.FreeScalarDispersionThreshold context.freeScalarData
  | .freeMassiveScalarObeysATheorem =>
      context.freeScalarFlow.FreeScalarATheoremConclusion
        context.freeScalarData
  | .gradientFlowQuestionIsOpen =>
      context.generalFlow.GradientFlowQuestionRemainsOpen
  | .cardyIntermediateScaleQuestionIsOpen =>
      context.generalFlow.CardyIntermediateScaleRelationRemainsOpen
  | .correlatorOnlyProofIsOpen =>
      context.generalFlow.CorrelatorOnlyProofRemainsOpen
  | .oddDimensionalAnalogueIsOpen =>
      context.generalFlow.OddDimensionalAnalogueRemainsOpen

def interpretFormula
    (context : SemanticContext Scale Mass)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext Scale Mass) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext Scale Mass) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext Scale Mass)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext Scale Mass)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext Scale Mass)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext Scale Mass)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext Scale Mass)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext Scale Mass)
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

private theorem certifyRoute
    (context : SemanticContext Scale Mass)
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

theorem dilaton_low_energy_route_is_semantically_realized
    (context : SemanticContext Scale Mass)
    (brokenSetup :
      context.flow.BrokenConformalSymmetryDilatonSetup)
    (data : context.flow.DilatonLowEnergyData) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dilatonLowEnergyTheorem := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        dilatonLowEnergyTheoremRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.introduceBrokenConformalSetup, .eliminateInvariantTerms,
        .identifyEulerContribution, .eliminateWeylContribution,
        .eliminateSchemeTerm, .decomposeForwardCoefficient,
        .normalizeForwardAmplitude, .deriveLowEnergyTheorem]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .introduceBrokenConformalSetup .brokenConformalSetup
          .dilatonRepresentsBrokenConformalSymmetry
            (by decide) (by rfl) brokenSetup
    · exact certifyPremiseFreeAtomStep context .eliminateInvariantTerms
        .invariantTermsTrivial
          .invariantFourDerivativeTermsAreOnShellTrivial
            (by decide) (by rfl) data.1
    · exact certifyPremiseFreeAtomStep context .identifyEulerContribution
        .eulerContribution .eulerAnomalyFixesFourDilatonCoefficient
          (by decide) (by rfl) data.2.1
    · exact certifyPremiseFreeAtomStep context .eliminateWeylContribution
        .weylContributionAbsent .weylAnomalyDropsOutInFlatSpace
          (by decide) (by rfl) data.2.2.1
    · exact certifyPremiseFreeAtomStep context .eliminateSchemeTerm
        .schemeTermAbsent .schemeContactTermDropsOut
          (by decide) (by rfl) data.2.2.2.1
    · exact certifyPremiseFreeAtomStep context
        .decomposeForwardCoefficient .coefficientDecomposition
          .forwardCoefficientDecomposes
            (by decide) (by rfl) data.2.2.2.2.1
    · exact certifyPremiseFreeAtomStep context .normalizeForwardAmplitude
        .amplitudeNormalization .forwardAmplitudeNormalizationIsFixed
          (by decide) (by rfl) data.2.2.2.2.2
    · exact certifyPremiseAwareStep context .deriveLowEnergyTheorem
        [.brokenConformalSetup, .invariantTermsTrivial,
          .eulerContribution,
          .weylContributionAbsent, .schemeTermAbsent,
          .coefficientDecomposition, .amplitudeNormalization]
        .lowEnergyTheorem .lowEnergyCoefficientEqualsAnomalyDifference
          (by decide) (by rfl) fun premises =>
            context.flow
              |>.broken_setup_and_components_yield_scoped_low_energy_theorem
              (atomOfPremise context premises .brokenConformalSetup
                .dilatonRepresentsBrokenConformalSymmetry
                  (by simp) (by rfl))
              (atomOfPremise context premises .invariantTermsTrivial
                .invariantFourDerivativeTermsAreOnShellTrivial
                  (by simp) (by rfl))
              (atomOfPremise context premises .eulerContribution
                .eulerAnomalyFixesFourDilatonCoefficient
                  (by simp) (by rfl))
              (atomOfPremise context premises .weylContributionAbsent
                .weylAnomalyDropsOutInFlatSpace
                  (by simp) (by rfl))
              (atomOfPremise context premises .schemeTermAbsent
                .schemeContactTermDropsOut
                  (by simp) (by rfl))
              (atomOfPremise context premises .coefficientDecomposition
                .forwardCoefficientDecomposes
                  (by simp) (by rfl))
              (atomOfPremise context premises .amplitudeNormalization
                .forwardAmplitudeNormalizationIsFixed
                  (by simp) (by rfl))
  exact
    certifyIndependentRoute context .dilatonLowEnergyTheorem
      dilatonLowEnergyTheoremRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem moduli_space_route_is_semantically_realized
    (context : SemanticContext Scale Mass)
    (lowEnergyRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dilatonLowEnergyTheorem)
    (setup : context.flow.ModuliSpaceFlowSetup)
    (positiveDecayConstant : context.flow.PositiveDecayConstant)
    (unitary : context.flow.IsUnitary)
    (nontrivial : context.flow.IsNontrivial)
    (crossSectionInputs : context.flow.CrossSectionDerivationInputs)
    (dispersiveAssumptions : context.flow.HasDispersiveAssumptions)
    (dispersiveInputs : context.flow.DispersiveCalculationInputs)
    (integralPositivity :
      context.flow.PositiveCrossSectionIntegralCalculation)
    (runningFormula : context.flow.RunningAFromCrossSectionTail)
    (tailCalculations : context.flow.RunningTailCalculationInputs) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .moduliSpaceProof := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        moduliSpaceProofRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.matchModuliAnomaly, .identifyPositiveDecayConstant,
        .stateModuliUnitarity, .stateModuliNontriviality,
        .stateModuliDispersiveAssumptions,
        .stateModuliCrossSectionInputs,
        .stateModuliDispersiveInputs,
        .stateModuliIntegralCalculation,
        .stateModuliTailCalculations,
        .applyOpticalTheorem, .establishNontrivialCrossSection,
        .deriveModuliSumRule, .applyModuliPositivity,
        .defineRunningFunctionByTailIntegral,
        .establishTailIntegralEndpoints,
        .establishTailIntegralNesting, .proveModuliATheorem,
        .constructModuliMonotoneFunction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .matchModuliAnomaly
        .moduliAnomalyMatching .moduliSpaceFlowHasMatchedTotalAnomaly
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .identifyPositiveDecayConstant .positiveDecayConstant
          .dilatonDecayConstantIsPositive
            (by decide) (by rfl) positiveDecayConstant
    · exact certifyPremiseFreeAtomStep context .stateModuliUnitarity
        .moduliUnitarity .moduliFlowIsUnitary
          (by decide) (by rfl) unitary
    · exact certifyPremiseFreeAtomStep context .stateModuliNontriviality
        .moduliNontriviality .moduliFlowIsNontrivial
          (by decide) (by rfl) nontrivial
    · exact certifyPremiseFreeAtomStep context
        .stateModuliDispersiveAssumptions
          .moduliDispersiveAssumptions
            .moduliFlowHasDispersiveAssumptions
              (by decide) (by rfl) dispersiveAssumptions
    · exact certifyPremiseFreeAtomStep context
        .stateModuliCrossSectionInputs .moduliCrossSectionInputs
          .moduliCrossSectionDerivationInputs
            (by decide) (by rfl) crossSectionInputs
    · exact certifyPremiseFreeAtomStep context
        .stateModuliDispersiveInputs .moduliDispersiveInputs
          .moduliDispersiveCalculationInputs
            (by decide) (by rfl) dispersiveInputs
    · exact certifyPremiseFreeAtomStep context
        .stateModuliIntegralCalculation .moduliIntegralCalculation
          .moduliPositiveIntegralCalculation
            (by decide) (by rfl) integralPositivity
    · exact certifyPremiseFreeAtomStep context
        .stateModuliTailCalculations .moduliTailCalculations
          .moduliRunningTailCalculationInputs
            (by decide) (by rfl) tailCalculations
    · exact certifyPremiseAwareStep context .applyOpticalTheorem
        [.moduliUnitarity, .moduliCrossSectionInputs]
        .opticalTheorem
          .opticalTheoremRelatesDiscontinuityToCrossSection
            (by decide) (by rfl) fun premises =>
              (atomOfPremise context premises .moduliCrossSectionInputs
                .moduliCrossSectionDerivationInputs
                  (by simp) (by rfl)).1
                (atomOfPremise context premises .moduliUnitarity
                  .moduliFlowIsUnitary (by simp) (by rfl))
                |>.1
    · exact certifyPremiseAwareStep context
        .establishNontrivialCrossSection
        [.moduliUnitarity, .moduliNontriviality,
          .moduliCrossSectionInputs]
        .crossSectionPositivity
          .crossSectionIsNonnegativeAndNontrivial
            (by decide) (by rfl) fun premises =>
              context.flow.cross_section_data_from_derivation_inputs
                (atomOfPremise context premises .moduliUnitarity
                  .moduliFlowIsUnitary (by simp) (by rfl))
                (atomOfPremise context premises .moduliNontriviality
                  .moduliFlowIsNontrivial (by simp) (by rfl))
                (atomOfPremise context premises .moduliCrossSectionInputs
                  .moduliCrossSectionDerivationInputs
                    (by simp) (by rfl))
                |>.2
    · exact certifyPremiseAwareStep context .deriveModuliSumRule
        [.lowEnergyTheorem, .moduliDispersiveAssumptions,
          .opticalTheorem, .moduliDispersiveInputs]
        .moduliDispersionSumRule
          .forwardDispersionRelationGivesSumRule
            (by decide) (by rfl) fun premises =>
              let inputs := atomOfPremise context premises
                .moduliDispersiveInputs .moduliDispersiveCalculationInputs
                  (by simp) (by rfl)
              context.flow.cross_section_sum_rule_from_contour_and_optical_theorem
                (atomOfPremise context premises .lowEnergyTheorem
                  .lowEnergyCoefficientEqualsAnomalyDifference
                    (by simp) (by rfl)).2
                (atomOfPremise context premises .moduliDispersiveAssumptions
                  .moduliFlowHasDispersiveAssumptions
                    (by simp) (by rfl))
                (atomOfPremise context premises .opticalTheorem
                  .opticalTheoremRelatesDiscontinuityToCrossSection
                    (by simp) (by rfl))
                inputs.1 inputs.2
    · exact certifyPremiseAwareStep context .applyModuliPositivity
        [.crossSectionPositivity, .moduliIntegralCalculation]
        .moduliPositivity .unitarityMakesDispersiveIntegralPositive
          (by decide) (by rfl) fun premises =>
            context.flow.positive_dispersive_integral_from_cross_section
              (atomOfPremise context premises .crossSectionPositivity
                .crossSectionIsNonnegativeAndNontrivial
                  (by simp) (by rfl))
              (atomOfPremise context premises .moduliIntegralCalculation
                .moduliPositiveIntegralCalculation
                  (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .defineRunningFunctionByTailIntegral .runningTailFormula
          .runningFunctionUsesCrossSectionTail
            (by decide) (by rfl) runningFormula
    · exact certifyPremiseAwareStep context
        .establishTailIntegralEndpoints
        [.moduliDispersionSumRule, .runningTailFormula,
          .moduliTailCalculations]
        .runningTailEndpoints .crossSectionTailHasFixedPointEndpoints
          (by decide) (by rfl) fun premises =>
            (atomOfPremise context premises .moduliTailCalculations
              .moduliRunningTailCalculationInputs
                (by simp) (by rfl)).1
              (atomOfPremise context premises .moduliDispersionSumRule
                .forwardDispersionRelationGivesSumRule
                  (by simp) (by rfl))
              (atomOfPremise context premises .runningTailFormula
                .runningFunctionUsesCrossSectionTail
                  (by simp) (by rfl))
    · exact certifyPremiseAwareStep context
        .establishTailIntegralNesting
        [.crossSectionPositivity, .runningTailFormula,
          .moduliTailCalculations]
        .runningTailNesting .crossSectionTailsAreNested
          (by decide) (by rfl) fun premises =>
            (atomOfPremise context premises .moduliTailCalculations
              .moduliRunningTailCalculationInputs
                (by simp) (by rfl)).2
              (atomOfPremise context premises .crossSectionPositivity
                .crossSectionIsNonnegativeAndNontrivial
                  (by simp) (by rfl))
              (atomOfPremise context premises .runningTailFormula
                .runningFunctionUsesCrossSectionTail
                  (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .proveModuliATheorem
        [.moduliAnomalyMatching, .positiveDecayConstant,
          .moduliDispersionSumRule,
          .moduliPositivity]
        .moduliATheorem .moduliSpaceFlowObeysATheorem
          (by decide) (by rfl) fun premises =>
            context.flow.moduli_setup_and_positive_sum_rule_yield_scoped_a_theorem
              (atomOfPremise context premises .moduliAnomalyMatching
                .moduliSpaceFlowHasMatchedTotalAnomaly
                  (by simp) (by rfl))
              (atomOfPremise context premises .moduliDispersionSumRule
                .forwardDispersionRelationGivesSumRule
                  (by simp) (by rfl))
              (atomOfPremise context premises .positiveDecayConstant
                .dilatonDecayConstantIsPositive
                  (by simp) (by rfl))
              (atomOfPremise context premises .moduliPositivity
                .unitarityMakesDispersiveIntegralPositive
                  (by simp) (by rfl))
    · exact certifyPremiseAwareStep context
        .constructModuliMonotoneFunction
        [.moduliAnomalyMatching, .positiveDecayConstant,
          .moduliDispersionSumRule,
          .runningTailFormula, .runningTailEndpoints,
          .runningTailNesting]
        .moduliMonotoneFunction
          .dispersiveFunctionInterpolatesMonotonically
            (by decide) (by rfl) fun premises =>
              context.flow
                |>.moduli_setup_and_running_data_yield_scoped_monotone_function
                (atomOfPremise context premises .moduliAnomalyMatching
                  .moduliSpaceFlowHasMatchedTotalAnomaly
                    (by simp) (by rfl))
                (atomOfPremise context premises .moduliDispersionSumRule
                  .forwardDispersionRelationGivesSumRule
                    (by simp) (by rfl))
                (atomOfPremise context premises .positiveDecayConstant
                  .dilatonDecayConstantIsPositive
                    (by simp) (by rfl))
                ⟨atomOfPremise context premises .runningTailFormula
                    .runningFunctionUsesCrossSectionTail
                      (by simp) (by rfl),
                  atomOfPremise context premises .runningTailEndpoints
                    .crossSectionTailHasFixedPointEndpoints
                      (by simp) (by rfl),
                  atomOfPremise context premises .runningTailNesting
                    .crossSectionTailsAreNested
                      (by simp) (by rfl)⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds moduliSpaceProofRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.dilatonLowEnergyTheorem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact lowEnergyRoute
  exact
    certifyRoute context .moduliSpaceProof moduliSpaceProofRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem general_flow_route_is_semantically_realized
    (context : SemanticContext Scale Mass)
    (origin : context.generalFlow.origin = .relevantDeformation)
    (replacement : context.generalFlow.MassesUseCompensatorReplacement)
    (unitVEV : context.generalFlow.CompensatorHasUnitVEV)
    (recoveredFlow :
      context.generalFlow.matterDynamicsRecoveredBetween
        .compensatedMatterTheory .originalMatterFlow)
    (anomalyAbsent :
      context.generalFlow.operatorialAnomalyAbsent
        .compensatedMatterTheory)
    (weakLimit : context.generalFlow.IsWeakSpectatorLimit)
    (ultraviolet :
      context.generalFlow.effectiveDescriptionAt
        .ultraviolet .ultravioletCFTWithDilaton)
    (infrared :
      context.generalFlow.effectiveDescriptionAt
        .infrared .infraredCFTWithDilaton)
    (vacuumEnergy :
      context.generalFlow.PhysicalCosmologicalConstantIsTunedAway)
    (totalMatching : context.generalFlow.totalAnomalyMatched .eulerA)
    (matchingPrinciple :
      context.generalFlow.CompensatorAnomalyMatchingPrinciple)
    (dispersiveAssumptions :
      context.generalFlow.HasDispersiveAssumptions)
    (positiveDecayConstant : context.generalFlow.PositiveDecayConstant)
    (unitary : context.generalFlow.IsUnitary)
    (nontrivial : context.generalFlow.IsNontrivial)
    (crossSectionInputs :
      context.generalFlow.CrossSectionDerivationInputs)
    (dispersiveInputs :
      context.generalFlow.DispersiveCalculationInputs)
    (integralPositivity :
      context.generalFlow.PositiveCrossSectionIntegralCalculation)
    (runningFormula :
      context.generalFlow.RunningAFromCrossSectionTail)
    (tailCalculations :
      context.generalFlow.RunningTailCalculationInputs) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalFlowProof := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        generalFlowProofRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.identifyGeneralRelevantDeformation,
        .promoteMasses, .fixUnitCompensatorVEV,
        .recoverOriginalMassValues, .removeOperatorialAnomaly,
        .takeWeakSpectatorLimit, .recoverOriginalFlow,
        .identifyEndpointDescriptions, .tuneGeneralVacuumEnergy,
        .matchGeneralFlowAnomaly, .stateGeneralMatchingPrinciple,
        .deriveGeneralLowEnergyTheorem,
        .stateGeneralDispersiveAssumptions,
        .identifyGeneralPositiveDecayConstant,
        .stateGeneralUnitarity, .stateGeneralNontriviality,
        .stateGeneralCrossSectionInputs,
        .stateGeneralDispersiveInputs,
        .stateGeneralIntegralCalculation,
        .stateGeneralTailCalculations,
        .deriveGeneralOpticalTheorem,
        .deriveGeneralCrossSectionPositivity,
        .deriveGeneralSumRule, .deriveGeneralPositiveIntegral,
        .defineGeneralRunningFunctionByTailIntegral,
        .establishGeneralTailIntegralEndpoints,
        .establishGeneralTailIntegralNesting,
        .proveGeneralStrictATheorem,
        .constructGeneralMonotoneFunction,
        .proveGeneralATheorem]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .identifyGeneralRelevantDeformation .generalRelevantDeformation
          .generalFlowStartsFromRelevantDeformation
            (by decide) (by rfl) origin
    · exact certifyPremiseFreeAtomStep context .promoteMasses
        .compensatorReplacement
          .relevantMassesArePromotedByCompensator
            (by decide) (by rfl) replacement
    · exact certifyPremiseFreeAtomStep context .fixUnitCompensatorVEV
        .unitCompensatorVEV
          .compensatorHasUnitVacuumExpectationValue
            (by decide) (by rfl) unitVEV
    · exact certifyPremiseAwareStep context .recoverOriginalMassValues
        [.compensatorReplacement, .unitCompensatorVEV]
        .massValueRecovery .compensatedMassesRecoverOriginalValues
          (by decide) (by rfl) fun premises =>
            context.generalFlow
              |>.compensated_mass_values_recover_original_at_unit_vev
                (atomOfPremise context premises .compensatorReplacement
                  .relevantMassesArePromotedByCompensator
                    (by simp) (by rfl))
                (atomOfPremise context premises .unitCompensatorVEV
                  .compensatorHasUnitVacuumExpectationValue
                    (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .removeOperatorialAnomaly
        .operatorialAnomalyRemoval .operatorialWeylAnomalyIsRemoved
          (by decide) (by rfl) anomalyAbsent
    · exact certifyPremiseFreeAtomStep context .takeWeakSpectatorLimit
        .weakSpectatorLimit .spectatorDilatonIsArbitrarilyWeaklyCoupled
          (by decide) (by rfl) weakLimit
    · exact certifyPremiseFreeAtomStep context .recoverOriginalFlow
        .originalFlowRecovery .originalMatterFlowIsRecovered
          (by decide) (by rfl) recoveredFlow
    · exact certifyPremiseFreeAtomStep context
        .identifyEndpointDescriptions .endpointDescriptions
          .ultravioletAndInfraredEndpointsGainDecoupledDilaton
            (by decide) (by rfl) ⟨ultraviolet, infrared⟩
    · exact certifyPremiseFreeAtomStep context .tuneGeneralVacuumEnergy
        .generalVacuumEnergyTuning
          .generalPhysicalCosmologicalConstantIsTunedAway
            (by decide) (by rfl) vacuumEnergy
    · exact certifyPremiseFreeAtomStep context .matchGeneralFlowAnomaly
        .generalAnomalyMatching .compensatedFlowMatchesTotalAnomaly
          (by decide) (by rfl) totalMatching
    · exact certifyPremiseFreeAtomStep context
        .stateGeneralMatchingPrinciple .generalMatchingPrinciple
          .generalCompensatorAnomalyMatchingPrinciple
            (by decide) (by rfl) matchingPrinciple
    · exact certifyPremiseAwareStep context
        .deriveGeneralLowEnergyTheorem
        [.generalRelevantDeformation, .compensatorReplacement,
          .unitCompensatorVEV, .operatorialAnomalyRemoval,
          .weakSpectatorLimit, .originalFlowRecovery,
          .endpointDescriptions, .generalVacuumEnergyTuning,
          .generalAnomalyMatching, .generalMatchingPrinciple]
        .generalLowEnergyTheorem
          .generalLowEnergyCoefficientEqualsAnomalyDifference
            (by decide) (by rfl) fun premises =>
              let endpoints := atomOfPremise context premises
                .endpointDescriptions
                  .ultravioletAndInfraredEndpointsGainDecoupledDilaton
                    (by simp) (by rfl)
              let construction :
                  context.generalFlow.GeneralCompensatorConstruction :=
                ⟨atomOfPremise context premises
                    .generalRelevantDeformation
                      .generalFlowStartsFromRelevantDeformation
                        (by simp) (by rfl),
                  atomOfPremise context premises .compensatorReplacement
                    .relevantMassesArePromotedByCompensator
                      (by simp) (by rfl),
                  atomOfPremise context premises .unitCompensatorVEV
                    .compensatorHasUnitVacuumExpectationValue
                      (by simp) (by rfl),
                  atomOfPremise context premises .originalFlowRecovery
                    .originalMatterFlowIsRecovered
                      (by simp) (by rfl),
                  atomOfPremise context premises .operatorialAnomalyRemoval
                    .operatorialWeylAnomalyIsRemoved
                      (by simp) (by rfl),
                  atomOfPremise context premises .weakSpectatorLimit
                    .spectatorDilatonIsArbitrarilyWeaklyCoupled
                      (by simp) (by rfl),
                  endpoints.1, endpoints.2,
                  atomOfPremise context premises .generalVacuumEnergyTuning
                    .generalPhysicalCosmologicalConstantIsTunedAway
                      (by simp) (by rfl)⟩
              context.generalFlow.low_energy_theorem_from_anomaly_data
                ((atomOfPremise context premises .generalMatchingPrinciple
                    .generalCompensatorAnomalyMatchingPrinciple
                      (by simp) (by rfl))
                  construction
                  (atomOfPremise context premises .generalAnomalyMatching
                    .compensatedFlowMatchesTotalAnomaly
                      (by simp) (by rfl)))
    · exact certifyPremiseFreeAtomStep context
        .stateGeneralDispersiveAssumptions
          .generalDispersiveAssumptions
            .generalFlowHasDispersiveAssumptions
              (by decide) (by rfl) dispersiveAssumptions
    · exact certifyPremiseFreeAtomStep context
        .identifyGeneralPositiveDecayConstant
          .generalPositiveDecayConstant
            .generalDilatonDecayConstantIsPositive
              (by decide) (by rfl) positiveDecayConstant
    · exact certifyPremiseFreeAtomStep context .stateGeneralUnitarity
        .generalUnitarity .generalFlowIsUnitary
          (by decide) (by rfl) unitary
    · exact certifyPremiseFreeAtomStep context
        .stateGeneralNontriviality .generalNontriviality
          .generalFlowIsNontrivial
            (by decide) (by rfl) nontrivial
    · exact certifyPremiseFreeAtomStep context
        .stateGeneralCrossSectionInputs .generalCrossSectionInputs
          .generalCrossSectionDerivationInputs
            (by decide) (by rfl) crossSectionInputs
    · exact certifyPremiseFreeAtomStep context
        .stateGeneralDispersiveInputs .generalDispersiveInputs
          .generalDispersiveCalculationInputs
            (by decide) (by rfl) dispersiveInputs
    · exact certifyPremiseFreeAtomStep context
        .stateGeneralIntegralCalculation .generalIntegralCalculation
          .generalPositiveIntegralCalculation
            (by decide) (by rfl) integralPositivity
    · exact certifyPremiseFreeAtomStep context
        .stateGeneralTailCalculations .generalTailCalculations
          .generalRunningTailCalculationInputs
            (by decide) (by rfl) tailCalculations
    · exact certifyPremiseAwareStep context .deriveGeneralOpticalTheorem
        [.generalUnitarity, .generalCrossSectionInputs]
        .generalOpticalTheorem
          .generalOpticalTheoremRelatesDiscontinuityToCrossSection
            (by decide) (by rfl) fun premises =>
              (atomOfPremise context premises .generalCrossSectionInputs
                .generalCrossSectionDerivationInputs
                  (by simp) (by rfl)).1
                (atomOfPremise context premises .generalUnitarity
                  .generalFlowIsUnitary (by simp) (by rfl))
                |>.1
    · exact certifyPremiseAwareStep context
        .deriveGeneralCrossSectionPositivity
        [.generalUnitarity, .generalNontriviality,
          .generalCrossSectionInputs]
        .generalCrossSectionPositivity
          .generalCrossSectionIsNonnegativeAndNontrivial
            (by decide) (by rfl) fun premises =>
              context.generalFlow.cross_section_data_from_derivation_inputs
                (atomOfPremise context premises .generalUnitarity
                  .generalFlowIsUnitary (by simp) (by rfl))
                (atomOfPremise context premises .generalNontriviality
                  .generalFlowIsNontrivial (by simp) (by rfl))
                (atomOfPremise context premises .generalCrossSectionInputs
                  .generalCrossSectionDerivationInputs
                    (by simp) (by rfl))
                |>.2
    · exact certifyPremiseAwareStep context .deriveGeneralSumRule
        [.generalLowEnergyTheorem, .generalDispersiveAssumptions,
          .generalOpticalTheorem, .generalDispersiveInputs]
        .generalDispersionSumRule
          .generalForwardDispersionRelationGivesSumRule
            (by decide) (by rfl) fun premises =>
              let inputs := atomOfPremise context premises
                .generalDispersiveInputs
                  .generalDispersiveCalculationInputs
                    (by simp) (by rfl)
              context.generalFlow
                |>.cross_section_sum_rule_from_contour_and_optical_theorem
                  (atomOfPremise context premises .generalLowEnergyTheorem
                    .generalLowEnergyCoefficientEqualsAnomalyDifference
                      (by simp) (by rfl))
                  (atomOfPremise context premises
                    .generalDispersiveAssumptions
                      .generalFlowHasDispersiveAssumptions
                        (by simp) (by rfl))
                  (atomOfPremise context premises .generalOpticalTheorem
                    .generalOpticalTheoremRelatesDiscontinuityToCrossSection
                      (by simp) (by rfl))
                  inputs.1 inputs.2
    · exact certifyPremiseAwareStep context
        .deriveGeneralPositiveIntegral
        [.generalCrossSectionPositivity, .generalIntegralCalculation]
        .generalPositivity .generalDispersiveIntegralIsPositive
          (by decide) (by rfl) fun premises =>
            context.generalFlow
              |>.positive_dispersive_integral_from_cross_section
                (atomOfPremise context premises
                  .generalCrossSectionPositivity
                    .generalCrossSectionIsNonnegativeAndNontrivial
                      (by simp) (by rfl))
                (atomOfPremise context premises
                  .generalIntegralCalculation
                    .generalPositiveIntegralCalculation
                      (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .defineGeneralRunningFunctionByTailIntegral
          .generalRunningTailFormula
            .generalRunningFunctionUsesCrossSectionTail
              (by decide) (by rfl) runningFormula
    · exact certifyPremiseAwareStep context
        .establishGeneralTailIntegralEndpoints
        [.generalDispersionSumRule, .generalRunningTailFormula,
          .generalTailCalculations]
        .generalRunningTailEndpoints
          .generalCrossSectionTailHasFixedPointEndpoints
            (by decide) (by rfl) fun premises =>
              (atomOfPremise context premises .generalTailCalculations
                .generalRunningTailCalculationInputs
                  (by simp) (by rfl)).1
                (atomOfPremise context premises .generalDispersionSumRule
                  .generalForwardDispersionRelationGivesSumRule
                    (by simp) (by rfl))
                (atomOfPremise context premises .generalRunningTailFormula
                  .generalRunningFunctionUsesCrossSectionTail
                    (by simp) (by rfl))
    · exact certifyPremiseAwareStep context
        .establishGeneralTailIntegralNesting
        [.generalCrossSectionPositivity, .generalRunningTailFormula,
          .generalTailCalculations]
        .generalRunningTailNesting .generalCrossSectionTailsAreNested
          (by decide) (by rfl) fun premises =>
            (atomOfPremise context premises .generalTailCalculations
              .generalRunningTailCalculationInputs
                (by simp) (by rfl)).2
              (atomOfPremise context premises .generalCrossSectionPositivity
                .generalCrossSectionIsNonnegativeAndNontrivial
                  (by simp) (by rfl))
              (atomOfPremise context premises .generalRunningTailFormula
                .generalRunningFunctionUsesCrossSectionTail
                  (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .proveGeneralStrictATheorem
        [.generalPositiveDecayConstant, .generalDispersionSumRule,
          .generalPositivity]
        .generalStrictATheorem .generalFlowObeysStrictATheorem
          (by decide) (by rfl) fun premises =>
            context.generalFlow.a_theorem_from_positive_sum_rule
              (atomOfPremise context premises .generalDispersionSumRule
                .generalForwardDispersionRelationGivesSumRule
                  (by simp) (by rfl))
              (atomOfPremise context premises
                .generalPositiveDecayConstant
                  .generalDilatonDecayConstantIsPositive
                    (by simp) (by rfl))
              (atomOfPremise context premises .generalPositivity
                .generalDispersiveIntegralIsPositive
                  (by simp) (by rfl))
    · exact certifyPremiseAwareStep context
        .constructGeneralMonotoneFunction
        [.generalPositiveDecayConstant, .generalDispersionSumRule,
          .generalRunningTailFormula, .generalRunningTailEndpoints,
          .generalRunningTailNesting]
        .generalMonotoneFunction
          .generalDispersiveFunctionInterpolatesMonotonically
            (by decide) (by rfl) fun premises =>
              context.generalFlow
                |>.monotone_interpolating_function_from_dispersion
                  (atomOfPremise context premises
                    .generalDispersionSumRule
                      .generalForwardDispersionRelationGivesSumRule
                        (by simp) (by rfl))
                  (atomOfPremise context premises
                    .generalPositiveDecayConstant
                      .generalDilatonDecayConstantIsPositive
                        (by simp) (by rfl))
                  ⟨atomOfPremise context premises
                      .generalRunningTailFormula
                        .generalRunningFunctionUsesCrossSectionTail
                          (by simp) (by rfl),
                    atomOfPremise context premises
                      .generalRunningTailEndpoints
                        .generalCrossSectionTailHasFixedPointEndpoints
                          (by simp) (by rfl),
                    atomOfPremise context premises
                      .generalRunningTailNesting
                        .generalCrossSectionTailsAreNested
                          (by simp) (by rfl)⟩
    · exact certifyPremiseAwareStep context .proveGeneralATheorem
        [.generalStrictATheorem, .generalMonotoneFunction]
        .generalATheorem .generalUnitaryFlowObeysATheorem
          (by decide) (by rfl) fun premises =>
            ⟨atomOfPremise context premises .generalStrictATheorem
                .generalFlowObeysStrictATheorem
                  (by simp) (by rfl),
              atomOfPremise context premises .generalMonotoneFunction
                .generalDispersiveFunctionInterpolatesMonotonically
                  (by simp) (by rfl)⟩
  exact
    certifyIndependentRoute context .generalFlowProof generalFlowProofRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem free_scalar_route_is_semantically_realized
    (context : SemanticContext Scale Mass)
    (setup :
      context.freeScalarFlow.FreeScalarCompensatedSetup
        context.freeScalarData)
    (loopCoefficients :
      context.freeScalarFlow.FreeScalarOneLoopCalculation
        context.freeScalarData)
    (endpoints : context.freeScalarFlow.FreeScalarEndpointAnomalies)
    (threshold :
      context.freeScalarFlow.FreeScalarDispersionThreshold
        context.freeScalarData) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .freeScalarCheck := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        freeScalarCheckRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.setUpFreeScalar, .calculateFreeScalar,
        .identifyFreeScalarEndpoints, .readOffFreeScalarAnomaly,
        .identifyFreeScalarThreshold, .checkFreeScalarATheorem]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .setUpFreeScalar
        .freeScalarSetup .freeScalarUsesCompensatedCoupling
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .calculateFreeScalar
        .freeScalarLoopCoefficients
          .freeScalarOneLoopHasPaperCoefficients
            (by decide) (by rfl) loopCoefficients
    · exact certifyPremiseFreeAtomStep context
        .identifyFreeScalarEndpoints .freeScalarEndpoints
          .freeScalarHasPaperEndpointAnomalies
            (by decide) (by rfl) endpoints
    · exact certifyPremiseAwareStep context .readOffFreeScalarAnomaly
        [.freeScalarLoopCoefficients, .freeScalarEndpoints]
        .freeScalarCalculation
          .freeMassiveScalarMatchesAnomalyDifference
            (by decide) (by rfl) fun premises =>
              context.freeScalarFlow.free_scalar_anomaly_check_from_one_loop
                context.freeScalarData
                (atomOfPremise context premises
                  .freeScalarLoopCoefficients
                    .freeScalarOneLoopHasPaperCoefficients
                      (by simp) (by rfl))
                (atomOfPremise context premises .freeScalarEndpoints
                  .freeScalarHasPaperEndpointAnomalies
                    (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .identifyFreeScalarThreshold .freeScalarThreshold
          .freeScalarDispersionStartsAtPairThreshold
            (by decide) (by rfl) threshold
    · exact certifyPremiseAwareStep context .checkFreeScalarATheorem
        [.freeScalarSetup, .freeScalarLoopCoefficients,
          .freeScalarCalculation]
        .freeScalarATheorem .freeMassiveScalarObeysATheorem
          (by decide) (by rfl) fun premises =>
            context.freeScalarFlow
              |>.free_scalar_setup_and_anomaly_check_yield_scoped_a_theorem
              context.freeScalarData
              (atomOfPremise context premises .freeScalarSetup
                .freeScalarUsesCompensatedCoupling
                  (by simp) (by rfl))
              (atomOfPremise context premises .freeScalarLoopCoefficients
                .freeScalarOneLoopHasPaperCoefficients
                  (by simp) (by rfl))
              (atomOfPremise context premises .freeScalarCalculation
                .freeMassiveScalarMatchesAnomalyDifference
                  (by simp) (by rfl))
  exact
    certifyIndependentRoute context .freeScalarCheck freeScalarCheckRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem open_questions_route_is_semantically_realized
    (context : SemanticContext Scale Mass)
    (gradient : context.generalFlow.GradientFlowQuestionRemainsOpen)
    (cardy :
      context.generalFlow.CardyIntermediateScaleRelationRemainsOpen)
    (correlator : context.generalFlow.CorrelatorOnlyProofRemainsOpen)
    (oddDimensions : context.generalFlow.OddDimensionalAnalogueRemainsOpen) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .openQuestions := by
  have stepsSound :
      argument.StepsSound context.interpretAtom openQuestionsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.leaveGradientFlowOpen, .leaveCardyRelationOpen,
        .leaveCorrelatorProofOpen, .leaveOddDimensionsOpen]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .leaveGradientFlowOpen
        .gradientFlowOpen .gradientFlowQuestionIsOpen
          (by decide) (by rfl) gradient
    · exact certifyPremiseFreeAtomStep context .leaveCardyRelationOpen
        .cardyRelationOpen .cardyIntermediateScaleQuestionIsOpen
          (by decide) (by rfl) cardy
    · exact certifyPremiseFreeAtomStep context .leaveCorrelatorProofOpen
        .correlatorProofOpen .correlatorOnlyProofIsOpen
          (by decide) (by rfl) correlator
    · exact certifyPremiseFreeAtomStep context .leaveOddDimensionsOpen
        .oddDimensionalOpen .oddDimensionalAnalogueIsOpen
          (by decide) (by rfl) oddDimensions
  exact
    certifyIndependentRoute context .openQuestions openQuestionsRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext Scale Mass)
    (brokenSetup :
      context.flow.BrokenConformalSymmetryDilatonSetup)
    (lowEnergyData : context.flow.DilatonLowEnergyData)
    (moduliSetup : context.flow.ModuliSpaceFlowSetup)
    (moduliPositiveDecay : context.flow.PositiveDecayConstant)
    (moduliUnitary : context.flow.IsUnitary)
    (moduliNontrivial : context.flow.IsNontrivial)
    (moduliCrossSectionInputs : context.flow.CrossSectionDerivationInputs)
    (moduliDispersiveAssumptions : context.flow.HasDispersiveAssumptions)
    (moduliDispersiveInputs : context.flow.DispersiveCalculationInputs)
    (moduliIntegral :
      context.flow.PositiveCrossSectionIntegralCalculation)
    (moduliRunningFormula : context.flow.RunningAFromCrossSectionTail)
    (moduliTailInputs : context.flow.RunningTailCalculationInputs)
    (generalOrigin :
      context.generalFlow.origin = .relevantDeformation)
    (generalReplacement :
      context.generalFlow.MassesUseCompensatorReplacement)
    (generalUnitVEV : context.generalFlow.CompensatorHasUnitVEV)
    (generalRecovered :
      context.generalFlow.matterDynamicsRecoveredBetween
        .compensatedMatterTheory .originalMatterFlow)
    (generalAnomalyAbsent :
      context.generalFlow.operatorialAnomalyAbsent
        .compensatedMatterTheory)
    (generalWeak : context.generalFlow.IsWeakSpectatorLimit)
    (generalUltraviolet :
      context.generalFlow.effectiveDescriptionAt
        .ultraviolet .ultravioletCFTWithDilaton)
    (generalInfrared :
      context.generalFlow.effectiveDescriptionAt
        .infrared .infraredCFTWithDilaton)
    (generalVacuum :
      context.generalFlow.PhysicalCosmologicalConstantIsTunedAway)
    (generalMatching : context.generalFlow.totalAnomalyMatched .eulerA)
    (generalMatchingPrinciple :
      context.generalFlow.CompensatorAnomalyMatchingPrinciple)
    (generalDispersiveAssumptions :
      context.generalFlow.HasDispersiveAssumptions)
    (generalPositiveDecay : context.generalFlow.PositiveDecayConstant)
    (generalUnitary : context.generalFlow.IsUnitary)
    (generalNontrivial : context.generalFlow.IsNontrivial)
    (generalCrossSectionInputs :
      context.generalFlow.CrossSectionDerivationInputs)
    (generalDispersiveInputs :
      context.generalFlow.DispersiveCalculationInputs)
    (generalIntegral :
      context.generalFlow.PositiveCrossSectionIntegralCalculation)
    (generalRunningFormula :
      context.generalFlow.RunningAFromCrossSectionTail)
    (generalTailInputs :
      context.generalFlow.RunningTailCalculationInputs)
    (freeSetup :
      context.freeScalarFlow.FreeScalarCompensatedSetup
        context.freeScalarData)
    (freeLoop :
      context.freeScalarFlow.FreeScalarOneLoopCalculation
        context.freeScalarData)
    (freeEndpoints : context.freeScalarFlow.FreeScalarEndpointAnomalies)
    (freeThreshold :
      context.freeScalarFlow.FreeScalarDispersionThreshold
        context.freeScalarData)
    (gradient : context.generalFlow.GradientFlowQuestionRemainsOpen)
    (cardy :
      context.generalFlow.CardyIntermediateScaleRelationRemainsOpen)
    (correlator : context.generalFlow.CorrelatorOnlyProofRemainsOpen)
    (oddDimensions : context.generalFlow.OddDimensionalAnalogueRemainsOpen) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have lowEnergy :=
    dilaton_low_energy_route_is_semantically_realized
      context brokenSetup lowEnergyData
  have moduli :=
    moduli_space_route_is_semantically_realized
      context lowEnergy moduliSetup moduliPositiveDecay
        moduliUnitary moduliNontrivial moduliCrossSectionInputs
        moduliDispersiveAssumptions moduliDispersiveInputs
        moduliIntegral moduliRunningFormula moduliTailInputs
  have general :=
    general_flow_route_is_semantically_realized
      context generalOrigin generalReplacement generalUnitVEV
        generalRecovered generalAnomalyAbsent generalWeak
        generalUltraviolet generalInfrared generalVacuum
        generalMatching generalMatchingPrinciple
        generalDispersiveAssumptions
        generalPositiveDecay generalUnitary generalNontrivial
        generalCrossSectionInputs generalDispersiveInputs
        generalIntegral generalRunningFormula generalTailInputs
  have freeScalar :=
    free_scalar_route_is_semantically_realized
      context freeSetup freeLoop freeEndpoints freeThreshold
  have openQuestions :=
    open_questions_route_is_semantically_realized
      context gradient cardy correlator oddDimensions
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.dilatonLowEnergyTheorem, .moduliSpaceProof, .generalFlowProof,
      .freeScalarCheck, .openQuestions]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl
  · exact lowEnergy
  · exact moduli
  · exact general
  · exact freeScalar
  · exact openQuestions

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.KomargodskiSchwimmer2011
