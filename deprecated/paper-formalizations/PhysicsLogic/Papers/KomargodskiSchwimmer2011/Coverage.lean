import PhysicsLogic.Papers.KomargodskiSchwimmer2011
import PhysicsLogic.Papers.KomargodskiSchwimmer2011.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Komargodski-Schwimmer 2011

Every source atom is interpreted in the paper-local RG-flow semantics, and
every named route has a checked output certificate.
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
      context.flow.DilatonLowEnergyTheorem
  | .moduliSpaceFlowHasMatchedTotalAnomaly =>
      context.flow.ModuliSpaceFlowSetup
  | .dilatonDecayConstantIsPositive =>
      context.flow.PositiveDecayConstant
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
      context.flow.ATheoremConclusion
  | .dispersiveFunctionInterpolatesMonotonically =>
      context.flow.MonotoneAFunction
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
      context.freeScalarFlow.ATheoremConclusion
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

theorem dilaton_low_energy_route_is_semantically_realized
    (context : SemanticContext Scale Mass)
    (brokenSetup :
      context.flow.BrokenConformalSymmetryDilatonSetup)
    (data : context.flow.DilatonLowEnergyData) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dilatonLowEnergyTheorem := by
  have lowEnergy :=
    context.flow.low_energy_theorem_from_anomaly_data data
  have setupClaim :
      argument.ClaimHolds
        context.interpretAtom .brokenConformalSetup :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .brokenConformalSetup
        (.atom .dilatonRepresentsBrokenConformalSymmetry)
        (by rfl) brokenSetup
  have invariantClaim :
      argument.ClaimHolds
        context.interpretAtom .invariantTermsTrivial :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .invariantTermsTrivial
        (.atom .invariantFourDerivativeTermsAreOnShellTrivial)
        (by rfl) data.1
  have eulerClaim :
      argument.ClaimHolds context.interpretAtom .eulerContribution :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .eulerContribution
        (.atom .eulerAnomalyFixesFourDilatonCoefficient)
        (by rfl) data.2.1
  have weylClaim :
      argument.ClaimHolds
        context.interpretAtom .weylContributionAbsent :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .weylContributionAbsent
        (.atom .weylAnomalyDropsOutInFlatSpace)
        (by rfl) data.2.2.1
  have schemeClaim :
      argument.ClaimHolds context.interpretAtom .schemeTermAbsent :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .schemeTermAbsent
        (.atom .schemeContactTermDropsOut)
        (by rfl) data.2.2.2.1
  have decompositionClaim :
      argument.ClaimHolds
        context.interpretAtom .coefficientDecomposition :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .coefficientDecomposition
        (.atom .forwardCoefficientDecomposes)
        (by rfl) data.2.2.2.2.1
  have normalizationClaim :
      argument.ClaimHolds
        context.interpretAtom .amplitudeNormalization :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .amplitudeNormalization
        (.atom .forwardAmplitudeNormalizationIsFixed)
        (by rfl) data.2.2.2.2.2
  have lowEnergyClaim :
      argument.ClaimHolds context.interpretAtom .lowEnergyTheorem :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .lowEnergyTheorem
        (.atom .lowEnergyCoefficientEqualsAnomalyDifference)
        (by rfl) lowEnergy
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
      [.introduceBrokenConformalSetup, .eliminateInvariantTerms,
        .identifyEulerContribution, .eliminateWeylContribution,
        .eliminateSchemeTerm, .decomposeForwardCoefficient,
        .normalizeForwardAmplitude, .deriveLowEnergyTheorem] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .introduceBrokenConformalSetup
          .brokenConformalSetup stepIdsNodup (by decide) setupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .eliminateInvariantTerms
          [.brokenConformalSetup] .invariantTermsTrivial
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .brokenConformalSetup
            (.atom .dilatonRepresentsBrokenConformalSymmetry)
            (by rfl) (premises .brokenConformalSetup (by simp))
      exact invariantClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyEulerContribution
          [.brokenConformalSetup] .eulerContribution
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .brokenConformalSetup
            (.atom .dilatonRepresentsBrokenConformalSymmetry)
            (by rfl) (premises .brokenConformalSetup (by simp))
      exact eulerClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .eliminateWeylContribution
          [.brokenConformalSetup] .weylContributionAbsent
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .brokenConformalSetup
            (.atom .dilatonRepresentsBrokenConformalSymmetry)
            (by rfl) (premises .brokenConformalSetup (by simp))
      exact weylClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .eliminateSchemeTerm
          [.brokenConformalSetup] .schemeTermAbsent
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .brokenConformalSetup
            (.atom .dilatonRepresentsBrokenConformalSymmetry)
            (by rfl) (premises .brokenConformalSetup (by simp))
      exact schemeClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .decomposeForwardCoefficient
          .coefficientDecomposition stepIdsNodup (by decide)
            decompositionClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .normalizeForwardAmplitude
          .amplitudeNormalization stepIdsNodup (by decide)
            normalizationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLowEnergyTheorem
          [.invariantTermsTrivial, .eulerContribution,
            .weylContributionAbsent, .schemeTermAbsent,
            .coefficientDecomposition, .amplitudeNormalization]
          .lowEnergyTheorem stepIdsNodup (by decide)
      intro premises
      have invariant :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .invariantTermsTrivial
            (.atom .invariantFourDerivativeTermsAreOnShellTrivial)
            (by rfl) (premises .invariantTermsTrivial (by simp))
      have euler :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .eulerContribution
            (.atom .eulerAnomalyFixesFourDilatonCoefficient)
            (by rfl) (premises .eulerContribution (by simp))
      have weyl :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .weylContributionAbsent
            (.atom .weylAnomalyDropsOutInFlatSpace)
            (by rfl) (premises .weylContributionAbsent (by simp))
      have contact :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .schemeTermAbsent
            (.atom .schemeContactTermDropsOut)
            (by rfl) (premises .schemeTermAbsent (by simp))
      have decomposition :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .coefficientDecomposition
            (.atom .forwardCoefficientDecomposes)
            (by rfl) (premises .coefficientDecomposition (by simp))
      have normalization :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .amplitudeNormalization
            (.atom .forwardAmplitudeNormalizationIsFixed)
            (by rfl) (premises .amplitudeNormalization (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .lowEnergyTheorem
          (.atom .lowEnergyCoefficientEqualsAnomalyDifference)
          (by rfl)
          (context.flow.low_energy_theorem_from_components
            invariant euler weyl contact decomposition normalization)
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .dilatonLowEnergyTheorem
      dilatonLowEnergyTheoremRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument dilatonLowEnergyTheoremRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem moduli_space_route_is_semantically_realized
    (context : SemanticContext Scale Mass)
    (lowEnergyRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dilatonLowEnergyTheorem)
    (setup : context.flow.ModuliSpaceFlowSetup)
    (dispersiveAssumptions : context.flow.HasDispersiveAssumptions)
    (positiveDecayConstant : context.flow.PositiveDecayConstant)
    (unitary : context.flow.IsUnitary)
    (nontrivial : context.flow.IsNontrivial)
    (unitarityPrinciple :
      context.flow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple :
      context.flow.NontrivialScatteringPrinciple)
    (contour : context.flow.ContourDispersionCalculation)
    (conversion : context.flow.OpticalTheoremIntegralConversion)
    (integralPositivity :
      context.flow.PositiveCrossSectionIntegralCalculation)
    (runningFormula : context.flow.RunningAFromCrossSectionTail)
    (endpointCalculation :
      context.flow.CrossSectionTailEndpointCalculation)
    (nestingCalculation :
      context.flow.CrossSectionTailNestingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .moduliSpaceProof := by
  have lowEnergyLookup :
      routedArgument.route? .dilatonLowEnergyTheorem =
        some dilatonLowEnergyTheoremRoute := by
    rfl
  have lowEnergy : context.flow.DilatonLowEnergyTheorem :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dilatonLowEnergyTheorem
        .lowEnergyTheorem
        (.atom .lowEnergyCoefficientEqualsAnomalyDifference)
        lowEnergyRoute
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dilatonLowEnergyTheorem .lowEnergyTheorem
              dilatonLowEnergyTheoremRoute lowEnergyLookup
              (by simp [dilatonLowEnergyTheoremRoute]))
          (by rfl)
  rcases context.flow.cross_section_data_from_unitarity_and_nontriviality
      unitary nontrivial unitarityPrinciple scatteringPrinciple with
    ⟨optical, crossSection⟩
  have sumRule :=
    context.flow.cross_section_sum_rule_from_contour_and_optical_theorem
      lowEnergy dispersiveAssumptions optical contour conversion
  have positive :=
    context.flow.positive_dispersive_integral_from_cross_section
      crossSection integralPositivity
  have endpoints := endpointCalculation sumRule runningFormula
  have nesting := nestingCalculation crossSection runningFormula
  have aTheorem :=
    context.flow.a_theorem_from_positive_sum_rule
      sumRule positiveDecayConstant positive
  have monotone :=
    context.flow.monotone_interpolating_function_from_dispersion
      sumRule positiveDecayConstant
        ⟨runningFormula, endpoints, nesting⟩
  have matchingClaim :
      argument.ClaimHolds
        context.interpretAtom .moduliAnomalyMatching :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .moduliAnomalyMatching
        (.atom .moduliSpaceFlowHasMatchedTotalAnomaly)
        (by rfl) setup
  have decayClaim :
      argument.ClaimHolds
        context.interpretAtom .positiveDecayConstant :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .positiveDecayConstant
        (.atom .dilatonDecayConstantIsPositive)
        (by rfl) positiveDecayConstant
  have opticalClaim :
      argument.ClaimHolds context.interpretAtom .opticalTheorem :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .opticalTheorem
        (.atom .opticalTheoremRelatesDiscontinuityToCrossSection)
        (by rfl) optical
  have crossSectionClaim :
      argument.ClaimHolds
        context.interpretAtom .crossSectionPositivity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .crossSectionPositivity
        (.atom .crossSectionIsNonnegativeAndNontrivial)
        (by rfl) crossSection
  have sumRuleClaim :
      argument.ClaimHolds
        context.interpretAtom .moduliDispersionSumRule :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .moduliDispersionSumRule
        (.atom .forwardDispersionRelationGivesSumRule)
        (by rfl) sumRule
  have positivityClaim :
      argument.ClaimHolds context.interpretAtom .moduliPositivity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .moduliPositivity
        (.atom .unitarityMakesDispersiveIntegralPositive)
        (by rfl) positive
  have runningFormulaClaim :
      argument.ClaimHolds context.interpretAtom .runningTailFormula :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .runningTailFormula
        (.atom .runningFunctionUsesCrossSectionTail)
        (by rfl) runningFormula
  have endpointsClaim :
      argument.ClaimHolds context.interpretAtom .runningTailEndpoints :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .runningTailEndpoints
        (.atom .crossSectionTailHasFixedPointEndpoints)
        (by rfl) endpoints
  have nestingClaim :
      argument.ClaimHolds context.interpretAtom .runningTailNesting :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .runningTailNesting
        (.atom .crossSectionTailsAreNested)
        (by rfl) nesting
  have aTheoremClaim :
      argument.ClaimHolds context.interpretAtom .moduliATheorem :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .moduliATheorem
        (.atom .moduliSpaceFlowObeysATheorem)
        (by rfl) aTheorem
  have monotoneClaim :
      argument.ClaimHolds
        context.interpretAtom .moduliMonotoneFunction :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .moduliMonotoneFunction
        (.atom .dispersiveFunctionInterpolatesMonotonically)
        (by rfl) monotone
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
      [.matchModuliAnomaly, .identifyPositiveDecayConstant,
        .applyOpticalTheorem, .establishNontrivialCrossSection,
        .deriveModuliSumRule, .applyModuliPositivity,
        .defineRunningFunctionByTailIntegral,
        .establishTailIntegralEndpoints,
        .establishTailIntegralNesting, .proveModuliATheorem,
        .constructModuliMonotoneFunction] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .matchModuliAnomaly
          .moduliAnomalyMatching stepIdsNodup (by decide) matchingClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifyPositiveDecayConstant
          .positiveDecayConstant stepIdsNodup (by decide) decayClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .applyOpticalTheorem
          .opticalTheorem stepIdsNodup (by decide) opticalClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .establishNontrivialCrossSection
          .crossSectionPositivity stepIdsNodup (by decide)
            crossSectionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveModuliSumRule
          [.lowEnergyTheorem, .moduliAnomalyMatching,
            .opticalTheorem]
          .moduliDispersionSumRule stepIdsNodup (by decide)
      intro premises
      have lowEnergyInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .lowEnergyTheorem
            (.atom .lowEnergyCoefficientEqualsAnomalyDifference)
            (by rfl) (premises .lowEnergyTheorem (by simp))
      have _matchingSetup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .moduliAnomalyMatching
            (.atom .moduliSpaceFlowHasMatchedTotalAnomaly)
            (by rfl) (premises .moduliAnomalyMatching (by simp))
      have opticalInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .opticalTheorem
            (.atom .opticalTheoremRelatesDiscontinuityToCrossSection)
            (by rfl) (premises .opticalTheorem (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .moduliDispersionSumRule
          (.atom .forwardDispersionRelationGivesSumRule)
          (by rfl)
          (context.flow.cross_section_sum_rule_from_contour_and_optical_theorem
            lowEnergyInput dispersiveAssumptions opticalInput
              contour conversion)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .applyModuliPositivity
          [.crossSectionPositivity] .moduliPositivity
          stepIdsNodup (by decide)
      intro premises
      have positiveCrossSection :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .crossSectionPositivity
            (.atom .crossSectionIsNonnegativeAndNontrivial)
            (by rfl) (premises .crossSectionPositivity (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .moduliPositivity
          (.atom .unitarityMakesDispersiveIntegralPositive)
          (by rfl)
          (context.flow.positive_dispersive_integral_from_cross_section
            positiveCrossSection integralPositivity)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .defineRunningFunctionByTailIntegral
          .runningTailFormula stepIdsNodup (by decide) runningFormulaClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .establishTailIntegralEndpoints
          [.moduliDispersionSumRule, .runningTailFormula]
          .runningTailEndpoints stepIdsNodup (by decide)
      intro premises
      have sumRuleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .moduliDispersionSumRule
            (.atom .forwardDispersionRelationGivesSumRule)
            (by rfl) (premises .moduliDispersionSumRule (by simp))
      have formulaInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .runningTailFormula
            (.atom .runningFunctionUsesCrossSectionTail)
            (by rfl) (premises .runningTailFormula (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .runningTailEndpoints
          (.atom .crossSectionTailHasFixedPointEndpoints)
          (by rfl) (endpointCalculation sumRuleInput formulaInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .establishTailIntegralNesting
          [.crossSectionPositivity, .runningTailFormula]
          .runningTailNesting stepIdsNodup (by decide)
      intro premises
      have positiveCrossSection :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .crossSectionPositivity
            (.atom .crossSectionIsNonnegativeAndNontrivial)
            (by rfl) (premises .crossSectionPositivity (by simp))
      have formulaInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .runningTailFormula
            (.atom .runningFunctionUsesCrossSectionTail)
            (by rfl) (premises .runningTailFormula (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .runningTailNesting
          (.atom .crossSectionTailsAreNested)
          (by rfl) (nestingCalculation positiveCrossSection formulaInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .proveModuliATheorem
          [.positiveDecayConstant, .moduliDispersionSumRule,
            .moduliPositivity]
          .moduliATheorem stepIdsNodup (by decide)
      intro premises
      have decayConstant :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .positiveDecayConstant
            (.atom .dilatonDecayConstantIsPositive)
            (by rfl) (premises .positiveDecayConstant (by simp))
      have sumRuleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .moduliDispersionSumRule
            (.atom .forwardDispersionRelationGivesSumRule)
            (by rfl) (premises .moduliDispersionSumRule (by simp))
      have positiveIntegral :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .moduliPositivity
            (.atom .unitarityMakesDispersiveIntegralPositive)
            (by rfl) (premises .moduliPositivity (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .moduliATheorem
          (.atom .moduliSpaceFlowObeysATheorem)
          (by rfl)
          (context.flow.a_theorem_from_positive_sum_rule
            sumRuleInput decayConstant positiveIntegral)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .constructModuliMonotoneFunction
          [.positiveDecayConstant, .moduliDispersionSumRule,
            .runningTailFormula, .runningTailEndpoints,
            .runningTailNesting]
          .moduliMonotoneFunction stepIdsNodup (by decide)
      intro premises
      have decayConstant :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .positiveDecayConstant
            (.atom .dilatonDecayConstantIsPositive)
            (by rfl) (premises .positiveDecayConstant (by simp))
      have sumRuleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .moduliDispersionSumRule
            (.atom .forwardDispersionRelationGivesSumRule)
            (by rfl) (premises .moduliDispersionSumRule (by simp))
      have formulaInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .runningTailFormula
            (.atom .runningFunctionUsesCrossSectionTail)
            (by rfl) (premises .runningTailFormula (by simp))
      have endpointInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .runningTailEndpoints
            (.atom .crossSectionTailHasFixedPointEndpoints)
            (by rfl) (premises .runningTailEndpoints (by simp))
      have nestingInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .runningTailNesting
            (.atom .crossSectionTailsAreNested)
            (by rfl) (premises .runningTailNesting (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .moduliMonotoneFunction
          (.atom .dispersiveFunctionInterpolatesMonotonically)
          (by rfl)
          (context.flow.monotone_interpolating_function_from_dispersion
            sumRuleInput decayConstant
              ⟨formulaInput, endpointInput, nestingInput⟩)
  have dependencyIds :
      routedArgument.routeDependencyIds moduliSpaceProofRoute =
        [.dilatonLowEnergyTheorem] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .moduliSpaceProof
      moduliSpaceProofRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact lowEnergyRoute
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem general_flow_route_is_semantically_realized
    (context : SemanticContext Scale Mass)
    (construction : context.generalFlow.GeneralCompensatorConstruction)
    (totalMatching : context.generalFlow.totalAnomalyMatched .eulerA)
    (matching : context.generalFlow.CompensatorAnomalyMatchingPrinciple)
    (dispersiveAssumptions :
      context.generalFlow.HasDispersiveAssumptions)
    (positiveDecayConstant : context.generalFlow.PositiveDecayConstant)
    (unitary : context.generalFlow.IsUnitary)
    (nontrivial : context.generalFlow.IsNontrivial)
    (unitarityPrinciple :
      context.generalFlow.UnitarityCrossSectionPrinciple)
    (scatteringPrinciple :
      context.generalFlow.NontrivialScatteringPrinciple)
    (contour : context.generalFlow.ContourDispersionCalculation)
    (conversion : context.generalFlow.OpticalTheoremIntegralConversion)
    (integralPositivity :
      context.generalFlow.PositiveCrossSectionIntegralCalculation)
    (runningFormula :
      context.generalFlow.RunningAFromCrossSectionTail)
    (endpointCalculation :
      context.generalFlow.CrossSectionTailEndpointCalculation)
    (nestingCalculation :
      context.generalFlow.CrossSectionTailNestingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalFlowProof := by
  rcases construction with
    ⟨origin, replacement, unitVEV, recoveredFlow,
      anomalyAbsent, weakLimit, ultraviolet, infrared, vacuumEnergy⟩
  have massRecovery :=
    context.generalFlow.compensated_mass_values_recover_original_at_unit_vev
      replacement unitVEV
  have originClaim :
      argument.ClaimHolds
        context.interpretAtom .generalRelevantDeformation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .generalRelevantDeformation
        (.atom .generalFlowStartsFromRelevantDeformation)
        (by rfl) origin
  have replacementClaim :
      argument.ClaimHolds
        context.interpretAtom .compensatorReplacement :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .compensatorReplacement
        (.atom .relevantMassesArePromotedByCompensator)
        (by rfl) replacement
  have unitVEVClaim :
      argument.ClaimHolds
        context.interpretAtom .unitCompensatorVEV :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .unitCompensatorVEV
        (.atom .compensatorHasUnitVacuumExpectationValue)
        (by rfl) unitVEV
  have massRecoveryClaim :
      argument.ClaimHolds
        context.interpretAtom .massValueRecovery :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .massValueRecovery
        (.atom .compensatedMassesRecoverOriginalValues)
        (by rfl) massRecovery
  have anomalyRemovalClaim :
      argument.ClaimHolds
        context.interpretAtom .operatorialAnomalyRemoval :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .operatorialAnomalyRemoval
        (.atom .operatorialWeylAnomalyIsRemoved)
        (by rfl) anomalyAbsent
  have weakSpectatorClaim :
      argument.ClaimHolds
        context.interpretAtom .weakSpectatorLimit :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .weakSpectatorLimit
        (.atom .spectatorDilatonIsArbitrarilyWeaklyCoupled)
        (by rfl) weakLimit
  have recoveredFlowClaim :
      argument.ClaimHolds
        context.interpretAtom .originalFlowRecovery :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .originalFlowRecovery
        (.atom .originalMatterFlowIsRecovered)
        (by rfl) recoveredFlow
  have endpointClaim :
      argument.ClaimHolds
        context.interpretAtom .endpointDescriptions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .endpointDescriptions
        (.atom .ultravioletAndInfraredEndpointsGainDecoupledDilaton)
        (by rfl) ⟨ultraviolet, infrared⟩
  have vacuumEnergyClaim :
      argument.ClaimHolds
        context.interpretAtom .generalVacuumEnergyTuning :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .generalVacuumEnergyTuning
        (.atom .generalPhysicalCosmologicalConstantIsTunedAway)
        (by rfl) vacuumEnergy
  have matchingClaim :
      argument.ClaimHolds
        context.interpretAtom .generalAnomalyMatching :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .generalAnomalyMatching
        (.atom .compensatedFlowMatchesTotalAnomaly)
        (by rfl) totalMatching
  have dispersiveClaim :
      argument.ClaimHolds
        context.interpretAtom .generalDispersiveAssumptions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .generalDispersiveAssumptions
        (.atom .generalFlowHasDispersiveAssumptions)
        (by rfl) dispersiveAssumptions
  have positiveDecayClaim :
      argument.ClaimHolds
        context.interpretAtom .generalPositiveDecayConstant :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .generalPositiveDecayConstant
        (.atom .generalDilatonDecayConstantIsPositive)
        (by rfl) positiveDecayConstant
  have unitaryClaim :
      argument.ClaimHolds context.interpretAtom .generalUnitarity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .generalUnitarity
        (.atom .generalFlowIsUnitary) (by rfl) unitary
  have nontrivialClaim :
      argument.ClaimHolds context.interpretAtom .generalNontriviality :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .generalNontriviality
        (.atom .generalFlowIsNontrivial) (by rfl) nontrivial
  have runningFormulaClaim :
      argument.ClaimHolds
        context.interpretAtom .generalRunningTailFormula :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .generalRunningTailFormula
        (.atom .generalRunningFunctionUsesCrossSectionTail)
        (by rfl) runningFormula
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
      [.identifyGeneralRelevantDeformation,
        .promoteMasses, .fixUnitCompensatorVEV,
        .recoverOriginalMassValues, .removeOperatorialAnomaly,
        .takeWeakSpectatorLimit, .recoverOriginalFlow,
        .identifyEndpointDescriptions, .tuneGeneralVacuumEnergy,
        .matchGeneralFlowAnomaly, .deriveGeneralLowEnergyTheorem,
        .stateGeneralDispersiveAssumptions,
        .identifyGeneralPositiveDecayConstant,
        .stateGeneralUnitarity, .stateGeneralNontriviality,
        .deriveGeneralOpticalTheorem,
        .deriveGeneralCrossSectionPositivity,
        .deriveGeneralSumRule, .deriveGeneralPositiveIntegral,
        .defineGeneralRunningFunctionByTailIntegral,
        .establishGeneralTailIntegralEndpoints,
        .establishGeneralTailIntegralNesting,
        .proveGeneralStrictATheorem,
        .constructGeneralMonotoneFunction,
        .proveGeneralATheorem] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .identifyGeneralRelevantDeformation
          .generalRelevantDeformation stepIdsNodup (by decide)
            originClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .promoteMasses
          [.generalRelevantDeformation] .compensatorReplacement
          stepIdsNodup (by decide)
      intro premises
      have _origin :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalRelevantDeformation
            (.atom .generalFlowStartsFromRelevantDeformation)
            (by rfl) (premises .generalRelevantDeformation (by simp))
      exact replacementClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .fixUnitCompensatorVEV
          [.compensatorReplacement] .unitCompensatorVEV
          stepIdsNodup (by decide)
      intro premises
      have _replacement :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .compensatorReplacement
            (.atom .relevantMassesArePromotedByCompensator)
            (by rfl) (premises .compensatorReplacement (by simp))
      exact unitVEVClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .recoverOriginalMassValues
          [.compensatorReplacement, .unitCompensatorVEV]
          .massValueRecovery stepIdsNodup (by decide)
      intro premises
      have replacementInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .compensatorReplacement
            (.atom .relevantMassesArePromotedByCompensator)
            (by rfl) (premises .compensatorReplacement (by simp))
      have unitVEVInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .unitCompensatorVEV
            (.atom .compensatorHasUnitVacuumExpectationValue)
            (by rfl) (premises .unitCompensatorVEV (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .massValueRecovery
          (.atom .compensatedMassesRecoverOriginalValues)
          (by rfl)
          (context.generalFlow.compensated_mass_values_recover_original_at_unit_vev
            replacementInput unitVEVInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .removeOperatorialAnomaly
          [.compensatorReplacement] .operatorialAnomalyRemoval
          stepIdsNodup (by decide)
      intro premises
      have _replacement :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .compensatorReplacement
            (.atom .relevantMassesArePromotedByCompensator)
            (by rfl) (premises .compensatorReplacement (by simp))
      exact anomalyRemovalClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .takeWeakSpectatorLimit
          [.compensatorReplacement] .weakSpectatorLimit
          stepIdsNodup (by decide)
      intro premises
      have _replacement :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .compensatorReplacement
            (.atom .relevantMassesArePromotedByCompensator)
            (by rfl) (premises .compensatorReplacement (by simp))
      exact weakSpectatorClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .recoverOriginalFlow
          [.massValueRecovery, .weakSpectatorLimit]
          .originalFlowRecovery stepIdsNodup (by decide)
      intro premises
      have _massValues :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .massValueRecovery
            (.atom .compensatedMassesRecoverOriginalValues)
            (by rfl) (premises .massValueRecovery (by simp))
      have _weakLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .weakSpectatorLimit
            (.atom .spectatorDilatonIsArbitrarilyWeaklyCoupled)
            (by rfl) (premises .weakSpectatorLimit (by simp))
      exact recoveredFlowClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyEndpointDescriptions
          [.weakSpectatorLimit, .originalFlowRecovery]
          .endpointDescriptions stepIdsNodup (by decide)
      intro premises
      have _weakLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .weakSpectatorLimit
            (.atom .spectatorDilatonIsArbitrarilyWeaklyCoupled)
            (by rfl) (premises .weakSpectatorLimit (by simp))
      have _recoveredFlow :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .originalFlowRecovery
            (.atom .originalMatterFlowIsRecovered)
            (by rfl) (premises .originalFlowRecovery (by simp))
      exact endpointClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .tuneGeneralVacuumEnergy
          [.compensatorReplacement] .generalVacuumEnergyTuning
          stepIdsNodup (by decide)
      intro premises
      have _replacement :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .compensatorReplacement
            (.atom .relevantMassesArePromotedByCompensator)
            (by rfl) (premises .compensatorReplacement (by simp))
      exact vacuumEnergyClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .matchGeneralFlowAnomaly
          [.operatorialAnomalyRemoval, .endpointDescriptions]
          .generalAnomalyMatching stepIdsNodup (by decide)
      intro premises
      have _anomalyRemoved :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .operatorialAnomalyRemoval
            (.atom .operatorialWeylAnomalyIsRemoved)
            (by rfl) (premises .operatorialAnomalyRemoval (by simp))
      have _endpoints :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .endpointDescriptions
            (.atom .ultravioletAndInfraredEndpointsGainDecoupledDilaton)
            (by rfl) (premises .endpointDescriptions (by simp))
      exact matchingClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGeneralLowEnergyTheorem
          [.generalRelevantDeformation, .compensatorReplacement,
            .unitCompensatorVEV, .operatorialAnomalyRemoval,
            .weakSpectatorLimit, .originalFlowRecovery,
            .endpointDescriptions, .generalVacuumEnergyTuning,
            .generalAnomalyMatching]
          .generalLowEnergyTheorem stepIdsNodup (by decide)
      intro premises
      have originInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalRelevantDeformation
            (.atom .generalFlowStartsFromRelevantDeformation)
            (by rfl) (premises .generalRelevantDeformation (by simp))
      have replacementInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .compensatorReplacement
            (.atom .relevantMassesArePromotedByCompensator)
            (by rfl) (premises .compensatorReplacement (by simp))
      have unitVEVInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .unitCompensatorVEV
            (.atom .compensatorHasUnitVacuumExpectationValue)
            (by rfl) (premises .unitCompensatorVEV (by simp))
      have anomalyInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .operatorialAnomalyRemoval
            (.atom .operatorialWeylAnomalyIsRemoved)
            (by rfl) (premises .operatorialAnomalyRemoval (by simp))
      have weakInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .weakSpectatorLimit
            (.atom .spectatorDilatonIsArbitrarilyWeaklyCoupled)
            (by rfl) (premises .weakSpectatorLimit (by simp))
      have recoveryInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .originalFlowRecovery
            (.atom .originalMatterFlowIsRecovered)
            (by rfl) (premises .originalFlowRecovery (by simp))
      have endpointsInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .endpointDescriptions
            (.atom .ultravioletAndInfraredEndpointsGainDecoupledDilaton)
            (by rfl) (premises .endpointDescriptions (by simp))
      have vacuumInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalVacuumEnergyTuning
            (.atom .generalPhysicalCosmologicalConstantIsTunedAway)
            (by rfl) (premises .generalVacuumEnergyTuning (by simp))
      have matchingInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalAnomalyMatching
            (.atom .compensatedFlowMatchesTotalAnomaly)
            (by rfl) (premises .generalAnomalyMatching (by simp))
      have constructionInput :
          context.generalFlow.GeneralCompensatorConstruction :=
        ⟨originInput, replacementInput, unitVEVInput, recoveryInput,
          anomalyInput, weakInput, endpointsInput.1, endpointsInput.2,
          vacuumInput⟩
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .generalLowEnergyTheorem
          (.atom .generalLowEnergyCoefficientEqualsAnomalyDifference)
          (by rfl)
          (context.generalFlow.low_energy_theorem_from_anomaly_data
            (matching constructionInput matchingInput))
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateGeneralDispersiveAssumptions
          .generalDispersiveAssumptions stepIdsNodup (by decide)
            dispersiveClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .identifyGeneralPositiveDecayConstant
          .generalPositiveDecayConstant stepIdsNodup (by decide)
            positiveDecayClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateGeneralUnitarity
          .generalUnitarity stepIdsNodup (by decide) unitaryClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateGeneralNontriviality
          .generalNontriviality stepIdsNodup (by decide)
            nontrivialClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGeneralOpticalTheorem
          [.generalUnitarity] .generalOpticalTheorem
          stepIdsNodup (by decide)
      intro premises
      have unitaryInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalUnitarity
            (.atom .generalFlowIsUnitary)
            (by rfl) (premises .generalUnitarity (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .generalOpticalTheorem
          (.atom .generalOpticalTheoremRelatesDiscontinuityToCrossSection)
          (by rfl) (unitarityPrinciple unitaryInput).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .deriveGeneralCrossSectionPositivity
          [.generalUnitarity, .generalNontriviality]
          .generalCrossSectionPositivity stepIdsNodup (by decide)
      intro premises
      have unitaryInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalUnitarity
            (.atom .generalFlowIsUnitary)
            (by rfl) (premises .generalUnitarity (by simp))
      have nontrivialInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalNontriviality
            (.atom .generalFlowIsNontrivial)
            (by rfl) (premises .generalNontriviality (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .generalCrossSectionPositivity
          (.atom .generalCrossSectionIsNonnegativeAndNontrivial)
          (by rfl)
          (context.generalFlow.cross_section_data_from_unitarity_and_nontriviality
            unitaryInput nontrivialInput unitarityPrinciple
              scatteringPrinciple).2
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGeneralSumRule
          [.generalLowEnergyTheorem, .generalDispersiveAssumptions,
            .generalOpticalTheorem]
          .generalDispersionSumRule stepIdsNodup (by decide)
      intro premises
      have lowEnergyInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalLowEnergyTheorem
            (.atom .generalLowEnergyCoefficientEqualsAnomalyDifference)
            (by rfl) (premises .generalLowEnergyTheorem (by simp))
      have assumptionsInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalDispersiveAssumptions
            (.atom .generalFlowHasDispersiveAssumptions)
            (by rfl) (premises .generalDispersiveAssumptions (by simp))
      have opticalInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalOpticalTheorem
            (.atom .generalOpticalTheoremRelatesDiscontinuityToCrossSection)
            (by rfl) (premises .generalOpticalTheorem (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .generalDispersionSumRule
          (.atom .generalForwardDispersionRelationGivesSumRule)
          (by rfl)
          (context.generalFlow.cross_section_sum_rule_from_contour_and_optical_theorem
            lowEnergyInput assumptionsInput opticalInput contour conversion)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGeneralPositiveIntegral
          [.generalCrossSectionPositivity] .generalPositivity
          stepIdsNodup (by decide)
      intro premises
      have crossSectionInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalCrossSectionPositivity
            (.atom .generalCrossSectionIsNonnegativeAndNontrivial)
            (by rfl) (premises .generalCrossSectionPositivity (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .generalPositivity
          (.atom .generalDispersiveIntegralIsPositive)
          (by rfl)
          (context.generalFlow.positive_dispersive_integral_from_cross_section
            crossSectionInput integralPositivity)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .defineGeneralRunningFunctionByTailIntegral
          .generalRunningTailFormula stepIdsNodup (by decide)
            runningFormulaClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .establishGeneralTailIntegralEndpoints
          [.generalDispersionSumRule, .generalRunningTailFormula]
          .generalRunningTailEndpoints stepIdsNodup (by decide)
      intro premises
      have sumRuleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalDispersionSumRule
            (.atom .generalForwardDispersionRelationGivesSumRule)
            (by rfl) (premises .generalDispersionSumRule (by simp))
      have formulaInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalRunningTailFormula
            (.atom .generalRunningFunctionUsesCrossSectionTail)
            (by rfl) (premises .generalRunningTailFormula (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .generalRunningTailEndpoints
          (.atom .generalCrossSectionTailHasFixedPointEndpoints)
          (by rfl) (endpointCalculation sumRuleInput formulaInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .establishGeneralTailIntegralNesting
          [.generalCrossSectionPositivity, .generalRunningTailFormula]
          .generalRunningTailNesting stepIdsNodup (by decide)
      intro premises
      have crossSectionInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalCrossSectionPositivity
            (.atom .generalCrossSectionIsNonnegativeAndNontrivial)
            (by rfl) (premises .generalCrossSectionPositivity (by simp))
      have formulaInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalRunningTailFormula
            (.atom .generalRunningFunctionUsesCrossSectionTail)
            (by rfl) (premises .generalRunningTailFormula (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .generalRunningTailNesting
          (.atom .generalCrossSectionTailsAreNested)
          (by rfl) (nestingCalculation crossSectionInput formulaInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .proveGeneralStrictATheorem
          [.generalPositiveDecayConstant, .generalDispersionSumRule,
            .generalPositivity]
          .generalStrictATheorem stepIdsNodup (by decide)
      intro premises
      have decayInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalPositiveDecayConstant
            (.atom .generalDilatonDecayConstantIsPositive)
            (by rfl) (premises .generalPositiveDecayConstant (by simp))
      have sumRuleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalDispersionSumRule
            (.atom .generalForwardDispersionRelationGivesSumRule)
            (by rfl) (premises .generalDispersionSumRule (by simp))
      have positivityInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalPositivity
            (.atom .generalDispersiveIntegralIsPositive)
            (by rfl) (premises .generalPositivity (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .generalStrictATheorem
          (.atom .generalFlowObeysStrictATheorem)
          (by rfl)
          (context.generalFlow.a_theorem_from_positive_sum_rule
            sumRuleInput decayInput positivityInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .constructGeneralMonotoneFunction
          [.generalPositiveDecayConstant, .generalDispersionSumRule,
            .generalRunningTailFormula, .generalRunningTailEndpoints,
            .generalRunningTailNesting]
          .generalMonotoneFunction stepIdsNodup (by decide)
      intro premises
      have decayInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalPositiveDecayConstant
            (.atom .generalDilatonDecayConstantIsPositive)
            (by rfl) (premises .generalPositiveDecayConstant (by simp))
      have sumRuleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalDispersionSumRule
            (.atom .generalForwardDispersionRelationGivesSumRule)
            (by rfl) (premises .generalDispersionSumRule (by simp))
      have formulaInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalRunningTailFormula
            (.atom .generalRunningFunctionUsesCrossSectionTail)
            (by rfl) (premises .generalRunningTailFormula (by simp))
      have endpointsInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalRunningTailEndpoints
            (.atom .generalCrossSectionTailHasFixedPointEndpoints)
            (by rfl) (premises .generalRunningTailEndpoints (by simp))
      have nestingInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalRunningTailNesting
            (.atom .generalCrossSectionTailsAreNested)
            (by rfl) (premises .generalRunningTailNesting (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .generalMonotoneFunction
          (.atom .generalDispersiveFunctionInterpolatesMonotonically)
          (by rfl)
          (context.generalFlow.monotone_interpolating_function_from_dispersion
            sumRuleInput decayInput
              ⟨formulaInput, endpointsInput, nestingInput⟩)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .proveGeneralATheorem
          [.generalStrictATheorem, .generalMonotoneFunction]
          .generalATheorem stepIdsNodup (by decide)
      intro premises
      have strictInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalStrictATheorem
            (.atom .generalFlowObeysStrictATheorem)
            (by rfl) (premises .generalStrictATheorem (by simp))
      have monotoneInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .generalMonotoneFunction
            (.atom .generalDispersiveFunctionInterpolatesMonotonically)
            (by rfl) (premises .generalMonotoneFunction (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .generalATheorem
          (.atom .generalUnitaryFlowObeysATheorem)
          (by rfl) ⟨strictInput, monotoneInput⟩
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .generalFlowProof
      generalFlowProofRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument generalFlowProofRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem free_scalar_route_is_semantically_realized
    (context : SemanticContext Scale Mass)
    (calculation :
      context.freeScalarFlow.FreeMassiveScalarCalculation
        context.freeScalarData) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .freeScalarCheck := by
  have aTheorem :=
    context.freeScalarFlow.free_massive_scalar_check_obeys_a_theorem
      context.freeScalarData calculation
  rcases calculation with
    ⟨setup, loopCoefficients, threshold, endpoints⟩
  have anomalyCheck :=
    context.freeScalarFlow.free_scalar_anomaly_check_from_one_loop
      context.freeScalarData loopCoefficients endpoints
  have setupClaim :
      argument.ClaimHolds context.interpretAtom .freeScalarSetup :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .freeScalarSetup
        (.atom .freeScalarUsesCompensatedCoupling)
        (by rfl) setup
  have loopClaim :
      argument.ClaimHolds
        context.interpretAtom .freeScalarLoopCoefficients :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .freeScalarLoopCoefficients
        (.atom .freeScalarOneLoopHasPaperCoefficients)
        (by rfl) loopCoefficients
  have endpointsClaim :
      argument.ClaimHolds
        context.interpretAtom .freeScalarEndpoints :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .freeScalarEndpoints
        (.atom .freeScalarHasPaperEndpointAnomalies)
        (by rfl) endpoints
  have calculationClaim :
      argument.ClaimHolds context.interpretAtom .freeScalarCalculation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .freeScalarCalculation
        (.atom .freeMassiveScalarMatchesAnomalyDifference)
        (by rfl) anomalyCheck
  have thresholdClaim :
      argument.ClaimHolds context.interpretAtom .freeScalarThreshold :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .freeScalarThreshold
        (.atom .freeScalarDispersionStartsAtPairThreshold)
        (by rfl) threshold
  have aTheoremClaim :
      argument.ClaimHolds context.interpretAtom .freeScalarATheorem :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .freeScalarATheorem
        (.atom .freeMassiveScalarObeysATheorem)
        (by rfl) aTheorem
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
      [.setUpFreeScalar, .calculateFreeScalar,
        .identifyFreeScalarEndpoints, .readOffFreeScalarAnomaly,
        .identifyFreeScalarThreshold,
        .checkFreeScalarATheorem] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .setUpFreeScalar
          .freeScalarSetup stepIdsNodup (by decide) setupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .calculateFreeScalar
          [.freeScalarSetup] .freeScalarLoopCoefficients
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .freeScalarSetup
            (.atom .freeScalarUsesCompensatedCoupling)
            (by rfl) (premises .freeScalarSetup (by simp))
      exact loopClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifyFreeScalarEndpoints
          .freeScalarEndpoints stepIdsNodup (by decide) endpointsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .readOffFreeScalarAnomaly
          [.freeScalarLoopCoefficients, .freeScalarEndpoints]
          .freeScalarCalculation
          stepIdsNodup (by decide)
      intro premises
      have coefficients :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .freeScalarLoopCoefficients
            (.atom .freeScalarOneLoopHasPaperCoefficients)
            (by rfl) (premises .freeScalarLoopCoefficients (by simp))
      have endpointData :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .freeScalarEndpoints
            (.atom .freeScalarHasPaperEndpointAnomalies)
            (by rfl) (premises .freeScalarEndpoints (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .freeScalarCalculation
          (.atom .freeMassiveScalarMatchesAnomalyDifference)
          (by rfl)
          (context.freeScalarFlow.free_scalar_anomaly_check_from_one_loop
            context.freeScalarData coefficients endpointData)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyFreeScalarThreshold
          [.freeScalarSetup] .freeScalarThreshold
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .freeScalarSetup
            (.atom .freeScalarUsesCompensatedCoupling)
            (by rfl) (premises .freeScalarSetup (by simp))
      exact thresholdClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .checkFreeScalarATheorem
          [.freeScalarCalculation] .freeScalarATheorem
          stepIdsNodup (by decide)
      intro premises
      have anomalyCheck :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .freeScalarCalculation
            (.atom .freeMassiveScalarMatchesAnomalyDifference)
            (by rfl) (premises .freeScalarCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .freeScalarATheorem
          (.atom .freeMassiveScalarObeysATheorem)
          (by rfl)
          (context.freeScalarFlow.free_scalar_anomaly_check_obeys_a_theorem
            context.freeScalarData loopCoefficients anomalyCheck)
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .freeScalarCheck
      freeScalarCheckRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument freeScalarCheckRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem open_questions_route_is_semantically_realized
    (context : SemanticContext Scale Mass)
    (gradient : context.generalFlow.GradientFlowQuestionRemainsOpen)
    (cardy :
      context.generalFlow.CardyIntermediateScaleRelationRemainsOpen)
    (correlator : context.generalFlow.CorrelatorOnlyProofRemainsOpen)
    (oddDimensions : context.generalFlow.OddDimensionalAnalogueRemainsOpen) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .openQuestions := by
  have gradientClaim :
      argument.ClaimHolds context.interpretAtom .gradientFlowOpen :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .gradientFlowOpen
        (.atom .gradientFlowQuestionIsOpen)
        (by rfl) gradient
  have cardyClaim :
      argument.ClaimHolds context.interpretAtom .cardyRelationOpen :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .cardyRelationOpen
        (.atom .cardyIntermediateScaleQuestionIsOpen)
        (by rfl) cardy
  have correlatorClaim :
      argument.ClaimHolds context.interpretAtom .correlatorProofOpen :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .correlatorProofOpen
        (.atom .correlatorOnlyProofIsOpen)
        (by rfl) correlator
  have oddClaim :
      argument.ClaimHolds context.interpretAtom .oddDimensionalOpen :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .oddDimensionalOpen
        (.atom .oddDimensionalAnalogueIsOpen)
        (by rfl) oddDimensions
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
      [.leaveGradientFlowOpen, .leaveCardyRelationOpen,
        .leaveCorrelatorProofOpen, .leaveOddDimensionsOpen] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .leaveGradientFlowOpen
          .gradientFlowOpen stepIdsNodup (by decide) gradientClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .leaveCardyRelationOpen
          .cardyRelationOpen stepIdsNodup (by decide) cardyClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .leaveCorrelatorProofOpen
          .correlatorProofOpen stepIdsNodup (by decide) correlatorClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .leaveOddDimensionsOpen
          .oddDimensionalOpen stepIdsNodup (by decide) oddClaim
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .openQuestions
      openQuestionsRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument openQuestionsRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext Scale Mass)
    (lowEnergy :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dilatonLowEnergyTheorem)
    (moduli :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .moduliSpaceProof)
    (general :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalFlowProof)
    (freeScalar :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .freeScalarCheck)
    (openQuestions :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .openQuestions) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.KomargodskiSchwimmer2011
