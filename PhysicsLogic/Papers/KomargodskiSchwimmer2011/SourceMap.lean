import PhysicsLogic.Logic.Route

/-!
# Komargodski-Schwimmer 2011 Source Map

Auxiliary provenance and route order for the primary semantic formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KomargodskiSchwimmer2011

open PhysicsLogic.Logic

inductive Atom where
  | dilatonRepresentsBrokenConformalSymmetry
  | invariantFourDerivativeTermsAreOnShellTrivial
  | eulerAnomalyFixesFourDilatonCoefficient
  | weylAnomalyDropsOutInFlatSpace
  | schemeContactTermDropsOut
  | forwardCoefficientDecomposes
  | forwardAmplitudeNormalizationIsFixed
  | lowEnergyCoefficientEqualsAnomalyDifference
  | moduliSpaceFlowHasMatchedTotalAnomaly
  | dilatonDecayConstantIsPositive
  | moduliFlowIsUnitary
  | moduliFlowIsNontrivial
  | moduliFlowHasDispersiveAssumptions
  | moduliCrossSectionDerivationInputs
  | moduliDispersiveCalculationInputs
  | moduliPositiveIntegralCalculation
  | moduliRunningTailCalculationInputs
  | opticalTheoremRelatesDiscontinuityToCrossSection
  | crossSectionIsNonnegativeAndNontrivial
  | forwardDispersionRelationGivesSumRule
  | unitarityMakesDispersiveIntegralPositive
  | runningFunctionUsesCrossSectionTail
  | crossSectionTailHasFixedPointEndpoints
  | crossSectionTailsAreNested
  | moduliSpaceFlowObeysATheorem
  | dispersiveFunctionInterpolatesMonotonically
  | generalFlowStartsFromRelevantDeformation
  | relevantMassesArePromotedByCompensator
  | compensatorHasUnitVacuumExpectationValue
  | compensatedMassesRecoverOriginalValues
  | operatorialWeylAnomalyIsRemoved
  | spectatorDilatonIsArbitrarilyWeaklyCoupled
  | originalMatterFlowIsRecovered
  | ultravioletAndInfraredEndpointsGainDecoupledDilaton
  | generalPhysicalCosmologicalConstantIsTunedAway
  | compensatedFlowMatchesTotalAnomaly
  | generalCompensatorAnomalyMatchingPrinciple
  | generalLowEnergyCoefficientEqualsAnomalyDifference
  | generalFlowHasDispersiveAssumptions
  | generalDilatonDecayConstantIsPositive
  | generalFlowIsUnitary
  | generalFlowIsNontrivial
  | generalCrossSectionDerivationInputs
  | generalDispersiveCalculationInputs
  | generalPositiveIntegralCalculation
  | generalRunningTailCalculationInputs
  | generalOpticalTheoremRelatesDiscontinuityToCrossSection
  | generalCrossSectionIsNonnegativeAndNontrivial
  | generalForwardDispersionRelationGivesSumRule
  | generalDispersiveIntegralIsPositive
  | generalRunningFunctionUsesCrossSectionTail
  | generalCrossSectionTailHasFixedPointEndpoints
  | generalCrossSectionTailsAreNested
  | generalFlowObeysStrictATheorem
  | generalDispersiveFunctionInterpolatesMonotonically
  | generalUnitaryFlowObeysATheorem
  | freeScalarUsesCompensatedCoupling
  | freeScalarOneLoopHasPaperCoefficients
  | freeScalarHasPaperEndpointAnomalies
  | freeMassiveScalarMatchesAnomalyDifference
  | freeScalarDispersionStartsAtPairThreshold
  | freeMassiveScalarObeysATheorem
  | gradientFlowQuestionIsOpen
  | cardyIntermediateScaleQuestionIsOpen
  | correlatorOnlyProofIsOpen
  | oddDimensionalAnalogueIsOpen
deriving DecidableEq, Repr

inductive ClaimId where
  | brokenConformalSetup
  | invariantTermsTrivial
  | eulerContribution
  | weylContributionAbsent
  | schemeTermAbsent
  | coefficientDecomposition
  | amplitudeNormalization
  | lowEnergyTheorem
  | moduliAnomalyMatching
  | positiveDecayConstant
  | moduliUnitarity
  | moduliNontriviality
  | moduliDispersiveAssumptions
  | moduliCrossSectionInputs
  | moduliDispersiveInputs
  | moduliIntegralCalculation
  | moduliTailCalculations
  | opticalTheorem
  | crossSectionPositivity
  | moduliDispersionSumRule
  | moduliPositivity
  | runningTailFormula
  | runningTailEndpoints
  | runningTailNesting
  | moduliATheorem
  | moduliMonotoneFunction
  | generalRelevantDeformation
  | compensatorReplacement
  | unitCompensatorVEV
  | massValueRecovery
  | operatorialAnomalyRemoval
  | weakSpectatorLimit
  | originalFlowRecovery
  | endpointDescriptions
  | generalVacuumEnergyTuning
  | generalAnomalyMatching
  | generalMatchingPrinciple
  | generalLowEnergyTheorem
  | generalDispersiveAssumptions
  | generalPositiveDecayConstant
  | generalUnitarity
  | generalNontriviality
  | generalCrossSectionInputs
  | generalDispersiveInputs
  | generalIntegralCalculation
  | generalTailCalculations
  | generalOpticalTheorem
  | generalCrossSectionPositivity
  | generalDispersionSumRule
  | generalPositivity
  | generalRunningTailFormula
  | generalRunningTailEndpoints
  | generalRunningTailNesting
  | generalStrictATheorem
  | generalMonotoneFunction
  | generalATheorem
  | freeScalarSetup
  | freeScalarLoopCoefficients
  | freeScalarEndpoints
  | freeScalarCalculation
  | freeScalarThreshold
  | freeScalarATheorem
  | gradientFlowOpen
  | cardyRelationOpen
  | correlatorProofOpen
  | oddDimensionalOpen
deriving DecidableEq, Repr

inductive StepId where
  | introduceBrokenConformalSetup
  | eliminateInvariantTerms
  | identifyEulerContribution
  | eliminateWeylContribution
  | eliminateSchemeTerm
  | decomposeForwardCoefficient
  | normalizeForwardAmplitude
  | deriveLowEnergyTheorem
  | matchModuliAnomaly
  | identifyPositiveDecayConstant
  | stateModuliUnitarity
  | stateModuliNontriviality
  | stateModuliDispersiveAssumptions
  | stateModuliCrossSectionInputs
  | stateModuliDispersiveInputs
  | stateModuliIntegralCalculation
  | stateModuliTailCalculations
  | applyOpticalTheorem
  | establishNontrivialCrossSection
  | deriveModuliSumRule
  | applyModuliPositivity
  | defineRunningFunctionByTailIntegral
  | establishTailIntegralEndpoints
  | establishTailIntegralNesting
  | proveModuliATheorem
  | constructModuliMonotoneFunction
  | identifyGeneralRelevantDeformation
  | promoteMasses
  | fixUnitCompensatorVEV
  | recoverOriginalMassValues
  | removeOperatorialAnomaly
  | takeWeakSpectatorLimit
  | recoverOriginalFlow
  | identifyEndpointDescriptions
  | tuneGeneralVacuumEnergy
  | matchGeneralFlowAnomaly
  | stateGeneralMatchingPrinciple
  | deriveGeneralLowEnergyTheorem
  | stateGeneralDispersiveAssumptions
  | identifyGeneralPositiveDecayConstant
  | stateGeneralUnitarity
  | stateGeneralNontriviality
  | stateGeneralCrossSectionInputs
  | stateGeneralDispersiveInputs
  | stateGeneralIntegralCalculation
  | stateGeneralTailCalculations
  | deriveGeneralOpticalTheorem
  | deriveGeneralCrossSectionPositivity
  | deriveGeneralSumRule
  | deriveGeneralPositiveIntegral
  | defineGeneralRunningFunctionByTailIntegral
  | establishGeneralTailIntegralEndpoints
  | establishGeneralTailIntegralNesting
  | proveGeneralStrictATheorem
  | constructGeneralMonotoneFunction
  | proveGeneralATheorem
  | setUpFreeScalar
  | calculateFreeScalar
  | identifyFreeScalarEndpoints
  | readOffFreeScalarAnomaly
  | identifyFreeScalarThreshold
  | checkFreeScalarATheorem
  | leaveGradientFlowOpen
  | leaveCardyRelationOpen
  | leaveCorrelatorProofOpen
  | leaveOddDimensionsOpen
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "Z. Komargodski and A. Schwimmer, On Renormalization Group Flows in Four Dimensions, arXiv:1107.3987v1 (2011)"
    locator := locator
    relation := relation }

def section2 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§2, dilaton effective action, " ++ locator) relation

def section3 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§3, moduli-space a-theorem, " ++ locator) relation

def section4 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§4, general RG flows, " ++ locator) relation

def section5 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§5, discussion and open questions, " ++ locator) relation

def appendixB (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("Appendix B, free massive field, " ++ locator) relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .brokenConformalSetup
      formula := .atom .dilatonRepresentsBrokenConformalSymmetry
      role := .setupPremise
      sources :=
        [section2 "dilaton as the Nambu-Goldstone boson"
          .directStatement] },
    { id := .invariantTermsTrivial
      formula := .atom .invariantFourDerivativeTermsAreOnShellTrivial
      role := .intermediate
      sources :=
        [section2 "eqs. (2.6)-(2.8), invariant terms vanish on shell"
          .directStatement] },
    { id := .eulerContribution
      formula := .atom .eulerAnomalyFixesFourDilatonCoefficient
      role := .intermediate
      sources :=
        [section2 "eqs. (2.13)-(2.14), Weyl-invariant compensated metric ghat = exp(-2 tau) g and flat-space Euler-anomaly interaction 2(a_UV-a_IR)(partial tau)^4"
          .directStatement] },
    { id := .weylContributionAbsent
      formula := .atom .weylAnomalyDropsOutInFlatSpace
      role := .intermediate
      sources :=
        [section2 "the Weyl-squared term is algebraically trivial in flat space even when c_UV differs from c_IR"
          .directStatement] },
    { id := .schemeTermAbsent
      formula := .atom .schemeContactTermDropsOut
      role := .intermediate
      sources :=
        [section2 "b' is a removable contact term and does not affect scattering"
          .directStatement] },
    { id := .coefficientDecomposition
      formula := .atom .forwardCoefficientDecomposes
      role := .setupPremise
      sources :=
        [section2 "classification of all four-derivative sources"
          .normalizedStatement] },
    { id := .amplitudeNormalization
      formula := .atom .forwardAmplitudeNormalizationIsFixed
      role := .setupPremise
      sources :=
        [section3
          "eq. (3.4): the complex forward amplitude is 2(a_UV-a_IR)s^2/f^4 plus terms of order s^4"
          .directStatement] },
    { id := .lowEnergyTheorem
      formula := .atom .lowEnergyCoefficientEqualsAnomalyDifference
      role := .intermediate
      sources :=
        [section2 "low-energy theorem A(s,t) = (a_UV-a_IR)(s^2+t^2+u^2)/f^4 with s+t+u = 0, reducing in the forward limit to 2(a_UV-a_IR)s^2/f^4"
          .directStatement] },
    { id := .moduliAnomalyMatching
      formula := .atom .moduliSpaceFlowHasMatchedTotalAnomaly
      role := .setupPremise
      sources :=
        [section3 "total UV and IR anomalies match with the dilaton"
          .directStatement] },
    { id := .positiveDecayConstant
      formula := .atom .dilatonDecayConstantIsPositive
      role := .setupPremise
      sources :=
        [section2 "positive physical dilaton kinetic coefficient f^2"
          .normalizedStatement] },
    { id := .moduliUnitarity
      formula := .atom .moduliFlowIsUnitary
      role := .setupPremise
      sources :=
        [section3 "unitarity of the moduli-space RG flow"
          .directStatement] },
    { id := .moduliNontriviality
      formula := .atom .moduliFlowIsNontrivial
      role := .setupPremise
      sources :=
        [section3 "nonzero dilaton scattering for a nontrivial flow"
          .normalizedStatement] },
    { id := .moduliDispersiveAssumptions
      formula := .atom .moduliFlowHasDispersiveAssumptions
      role := .setupPremise
      sources :=
        [section3 "independently require analyticity on the physical sheet, crossing A(-s)=A(s), convergence, contour closure, and a strictly positive selected optical channel"
          .reconstructedStep] },
    { id := .moduliCrossSectionInputs
      formula := .atom .moduliCrossSectionDerivationInputs
      role := .setupPremise
      sources :=
        [section3
          "unitarity and nontrivial scattering inputs used with the optical theorem"
          .reconstructedStep] },
    { id := .moduliDispersiveInputs
      formula := .atom .moduliDispersiveCalculationInputs
      role := .setupPremise
      sources :=
        [section3
          "analytic contour, convergence, and optical-integral conversion used in eq. (3.6)"
          .reconstructedStep] },
    { id := .moduliIntegralCalculation
      formula := .atom .moduliPositiveIntegralCalculation
      role := .setupPremise
      sources :=
        [section3
          "strict positivity calculation for the weighted cross-section integral"
          .reconstructedStep] },
    { id := .moduliTailCalculations
      formula := .atom .moduliRunningTailCalculationInputs
      role := .setupPremise
      sources :=
        [section3
          "endpoint and nesting calculations for the spectral tail in eq. (3.7)"
          .reconstructedStep] },
    { id := .opticalTheorem
      formula := .atom .opticalTheoremRelatesDiscontinuityToCrossSection
      role := .intermediate
      sources :=
        [section3 "Im A(s)=s sigma(s)" .directStatement] },
    { id := .crossSectionPositivity
      formula := .atom .crossSectionIsNonnegativeAndNontrivial
      role := .setupPremise
      sources :=
        [section3
          "unitarity gives a nonnegative total dilaton cross section, nonzero on a nonempty scattering-energy range for a nontrivial flow"
          .directStatement] },
    { id := .moduliDispersionSumRule
      formula := .atom .forwardDispersionRelationGivesSumRule
      role := .intermediate
      sources :=
        [section3
          "eq. (3.6): a_UV-a_IR=(f^4/pi) integral_{s'>0} Im A(s')/s'^3=(f^4/pi) integral sigma(s')/s'^2"
          .directStatement] },
    { id := .moduliPositivity
      formula := .atom .unitarityMakesDispersiveIntegralPositive
      role := .setupPremise
      sources :=
        [section3 "Im A = s sigma and positive total cross section"
          .directStatement] },
    { id := .runningTailFormula
      formula := .atom .runningFunctionUsesCrossSectionTail
      role := .intermediate
      sources :=
        [section3
          "eq. (3.7): a(mu)=a_UV-(f^4/pi) integral_{s'>mu} sigma(s')/s'^2"
          .directStatement] },
    { id := .runningTailEndpoints
      formula := .atom .crossSectionTailHasFixedPointEndpoints
      role := .intermediate
      sources :=
        [section3
          "the spectral tail vanishes at the UV endpoint and equals the full sum-rule integral at the IR endpoint; a source-valued witness has tails 0, pi/16, pi/8 and running values 3, 2, 1"
          .reconstructedStep] },
    { id := .runningTailNesting
      formula := .atom .crossSectionTailsAreNested
      role := .intermediate
      sources :=
        [section3 "lowering mu includes a larger positive spectral tail"
          .reconstructedStep] },
    { id := .moduliATheorem
      formula := .atom .moduliSpaceFlowObeysATheorem
      role := .mainConclusion
      sources :=
        [section3 "conclusion a_IR < a_UV" .directStatement] },
    { id := .moduliMonotoneFunction
      formula := .atom .dispersiveFunctionInterpolatesMonotonically
      role := .mainConclusion
      sources :=
        [section3 "scale-dependent a(mu), eq. (3.7)"
          .directStatement] },
    { id := .generalRelevantDeformation
      formula := .atom .generalFlowStartsFromRelevantDeformation
      role := .setupPremise
      sources :=
        [section4
          "UV CFT perturbed by relevant or marginally relevant operators"
          .directStatement] },
    { id := .compensatorReplacement
      formula := .atom .relevantMassesArePromotedByCompensator
      role := .intermediate
      sources :=
        [section4 "replace every M_i by M_i Omega" .directStatement] },
    { id := .unitCompensatorVEV
      formula := .atom .compensatorHasUnitVacuumExpectationValue
      role := .setupPremise
      sources :=
        [section4 "set the compensator to its VEV Omega=1"
          .directStatement] },
    { id := .massValueRecovery
      formula := .atom .compensatedMassesRecoverOriginalValues
      role := .intermediate
      sources :=
        [section4 "Omega=1 restores every original mass parameter M_i"
          .reconstructedStep] },
    { id := .operatorialAnomalyRemoval
      formula := .atom .operatorialWeylAnomalyIsRemoved
      role := .intermediate
      sources :=
        [section4 "compensated theory satisfies T^mu_mu = 0, eq. (4.3)"
          .directStatement] },
    { id := .weakSpectatorLimit
      formula := .atom .spectatorDilatonIsArbitrarilyWeaklyCoupled
      role := .setupPremise
      sources :=
        [section4
          "M_i << f makes the dilaton spectator weakly coupled to the original matter flow, eq. (4.4), separately requiring M_i^2 << p^2 << Lambda_UV^2 and Omega = 1 recovery"
          .directStatement] },
    { id := .originalFlowRecovery
      formula := .atom .originalMatterFlowIsRecovered
      role := .intermediate
      sources :=
        [section4
          "the compensated matter description recovers the original matter dynamics in the weak-spectator limit"
          .directStatement] },
    { id := .endpointDescriptions
      formula := .atom .ultravioletAndInfraredEndpointsGainDecoupledDilaton
      role := .intermediate
      sources :=
        [section4 "UV and IR are the respective CFT plus a decoupled dilaton"
          .directStatement] },
    { id := .generalVacuumEnergyTuning
      formula := .atom .generalPhysicalCosmologicalConstantIsTunedAway
      role := .setupPremise
      sources :=
        [section4
          "physical cosmological constant tuned to zero by a bare vacuum-energy term, independently of the weak-spectator hierarchy and operatorial anomaly removal"
          .directStatement] },
    { id := .generalAnomalyMatching
      formula := .atom .compensatedFlowMatchesTotalAnomaly
      role := .intermediate
      sources :=
        [section4 "total trace anomalies match and fix the IR effective action"
          .directStatement] },
    { id := .generalMatchingPrinciple
      formula := .atom .generalCompensatorAnomalyMatchingPrinciple
      role := .setupPremise
      sources :=
        [section4
          "compensator construction and total anomaly matching supply the low-energy dilaton data"
          .reconstructedStep] },
    { id := .generalLowEnergyTheorem
      formula := .atom .generalLowEnergyCoefficientEqualsAnomalyDifference
      role := .intermediate
      sources :=
        [section4
          "eq. (4.7): low-energy four-dilaton amplitude fixed by a_UV-a_IR"
          .directStatement] },
    { id := .generalDispersiveAssumptions
      formula := .atom .generalFlowHasDispersiveAssumptions
      role := .setupPremise
      sources :=
        [section4
          "the section 3 analyticity, crossing, and convergence argument is applied to the compensated flow"
          .directStatement] },
    { id := .generalPositiveDecayConstant
      formula := .atom .generalDilatonDecayConstantIsPositive
      role := .setupPremise
      sources :=
        [section4 "f is the physical positive dilaton decay constant"
          .normalizedStatement] },
    { id := .generalUnitarity
      formula := .atom .generalFlowIsUnitary
      role := .setupPremise
      sources :=
        [section4 "application to unitary four-dimensional RG flows"
          .directStatement] },
    { id := .generalNontriviality
      formula := .atom .generalFlowIsNontrivial
      role := .setupPremise
      sources :=
        [section4
          "strict inequality excludes the trivial zero-cross-section flow"
          .normalizedStatement] },
    { id := .generalCrossSectionInputs
      formula := .atom .generalCrossSectionDerivationInputs
      role := .setupPremise
      sources :=
        [section4
          "unitarity and nontrivial-scattering principles reused in the compensated flow"
          .reconstructedStep] },
    { id := .generalDispersiveInputs
      formula := .atom .generalDispersiveCalculationInputs
      role := .setupPremise
      sources :=
        [section4
          "analytic contour and optical-integral conversion reused for eq. (4.8)"
          .reconstructedStep] },
    { id := .generalIntegralCalculation
      formula := .atom .generalPositiveIntegralCalculation
      role := .setupPremise
      sources :=
        [section4
          "strict weighted-integral positivity calculation for the compensated flow"
          .reconstructedStep] },
    { id := .generalTailCalculations
      formula := .atom .generalRunningTailCalculationInputs
      role := .setupPremise
      sources :=
        [section4
          "endpoint and nesting calculations for the running tail in eq. (4.9)"
          .reconstructedStep] },
    { id := .generalOpticalTheorem
      formula :=
        .atom .generalOpticalTheoremRelatesDiscontinuityToCrossSection
      role := .intermediate
      sources :=
        [section4
          "reuse of Im A(s)=s sigma(s) in the general-flow dispersion relation"
          .directStatement] },
    { id := .generalCrossSectionPositivity
      formula :=
        .atom .generalCrossSectionIsNonnegativeAndNontrivial
      role := .intermediate
      sources :=
        [section4
          "unitarity and nontrivial dilaton scattering give a positive cross section"
          .directStatement] },
    { id := .generalDispersionSumRule
      formula := .atom .generalForwardDispersionRelationGivesSumRule
      role := .intermediate
      sources :=
        [section4
          "eq. (4.8): a_UV-a_IR as the weighted positive cross-section integral"
          .directStatement] },
    { id := .generalPositivity
      formula := .atom .generalDispersiveIntegralIsPositive
      role := .intermediate
      sources :=
        [section4
          "strict positivity of the weighted integral for a nontrivial unitary flow"
          .directStatement] },
    { id := .generalRunningTailFormula
      formula := .atom .generalRunningFunctionUsesCrossSectionTail
      role := .intermediate
      sources :=
        [section4 "eq. (4.9): running a from the cross-section tail"
          .directStatement] },
    { id := .generalRunningTailEndpoints
      formula :=
        .atom .generalCrossSectionTailHasFixedPointEndpoints
      role := .intermediate
      sources :=
        [section4
          "fixed-point endpoint values of the tail integral in eq. (4.9)"
          .reconstructedStep] },
    { id := .generalRunningTailNesting
      formula := .atom .generalCrossSectionTailsAreNested
      role := .intermediate
      sources :=
        [section4
          "lowering the scale includes a larger nonnegative spectral tail"
          .reconstructedStep] },
    { id := .generalStrictATheorem
      formula := .atom .generalFlowObeysStrictATheorem
      role := .mainConclusion
      sources :=
        [section4 "strict conclusion a_IR < a_UV" .directStatement] },
    { id := .generalMonotoneFunction
      formula :=
        .atom .generalDispersiveFunctionInterpolatesMonotonically
      role := .mainConclusion
      sources :=
        [section4 "monotone interpolating function, eq. (4.9)"
          .directStatement] },
    { id := .generalATheorem
      formula := .atom .generalUnitaryFlowObeysATheorem
      role := .mainConclusion
      sources :=
        [section4 "eqs. (4.7)-(4.9), completion of the a-theorem proof"
          .directStatement] },
    { id := .freeScalarSetup
      formula := .atom .freeScalarUsesCompensatedCoupling
      role := .setupPremise
      sources :=
        [appendixB "massive scalar action and M^2 Omega^2 Phi^2 coupling, eqs. (B.1)-(B.2)"
         .directStatement,
         appendixB "weak-spectator limit f much greater than M, eq. (B.3)"
          .directStatement,
         appendixB "Omega=1-phi and J=phi^2/2-phi, eqs. (B.4)-(B.5)"
          .directStatement] },
    { id := .freeScalarLoopCoefficients
      formula := .atom .freeScalarOneLoopHasPaperCoefficients
      role := .intermediate
      sources :=
        [appendixB "p^4 two-source integral coefficient pi^2/60 and J box^2 J coefficient pi^2/[60(2 pi)^4], eqs. (B.6)-(B.7)"
          .directStatement,
         appendixB "J box^2 J and full four-derivative coefficient 1/(2880 pi^2), eq. (B.8)"
          .directStatement] },
    { id := .freeScalarEndpoints
      formula := .atom .freeScalarHasPaperEndpointAnomalies
      role := .setupPremise
      sources :=
        [appendixB
          "the massive scalar flows from one free massless UV scalar to the empty IR theory, giving eq. (B.9)"
          .directStatement] },
    { id := .freeScalarCalculation
      formula := .atom .freeMassiveScalarMatchesAnomalyDifference
      role := .intermediate
      sources :=
        [appendixB "one-loop coefficient and anomaly difference a_UV-a_IR = 1/(5760 pi^2), eqs. (B.8)-(B.9)"
          .directStatement] },
    { id := .freeScalarThreshold
      formula := .atom .freeScalarDispersionStartsAtPairThreshold
      role := .intermediate
      sources :=
        [appendixB "dispersion branch cut begins at 4 M^2"
          .directStatement] },
    { id := .freeScalarATheorem
      formula := .atom .freeMassiveScalarObeysATheorem
      role := .evidence
      sources :=
        [appendixB "free scalar runs from a massless UV field to the empty IR"
          .directStatement] },
    { id := .gradientFlowOpen
      formula := .atom .gradientFlowQuestionIsOpen
      role := .intermediate
      sources :=
        [section5 "gradient-flow question not addressed"
          .directStatement] },
    { id := .cardyRelationOpen
      formula := .atom .cardyIntermediateScaleQuestionIsOpen
      role := .intermediate
      sources :=
        [section5
          "local running a(mu) versus Cardy's global sphere integral at an intermediate scale remains open"
          .directStatement] },
    { id := .correlatorProofOpen
      formula := .atom .correlatorOnlyProofIsOpen
      role := .intermediate
      sources :=
        [section5 "correlator-only reformulation proposed for future work"
          .directStatement] },
    { id := .oddDimensionalOpen
      formula := .atom .oddDimensionalAnalogueIsOpen
      role := .intermediate
      sources :=
        [section5 "odd-dimensional analogue remains open"
          .directStatement] } ]

def steps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .introduceBrokenConformalSetup
      premises := []
      conclusion := .brokenConformalSetup
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section2 "spontaneously broken CFT" .directStatement] },
    { id := .eliminateInvariantTerms
      premises := []
      conclusion := .invariantTermsTrivial
      inference := .computation
      justification := .deferredCalculation
      sources := [section2 "on-shell use of eq. (2.4)" .directStatement] },
    { id := .identifyEulerContribution
      premises := []
      conclusion := .eulerContribution
      inference := .computation
      justification := .deferredCalculation
      sources := [section2 "anomaly functional in flat space" .directStatement] },
    { id := .eliminateWeylContribution
      premises := []
      conclusion := .weylContributionAbsent
      inference := .reduction
      justification := .paperDerivation
      sources := [section2 "Weyl tensor vanishes for conformally flat metric" .directStatement] },
    { id := .eliminateSchemeTerm
      premises := []
      conclusion := .schemeTermAbsent
      inference := .reduction
      justification := .paperDerivation
      sources := [section2 "local R^2 counterterm" .directStatement] },
    { id := .decomposeForwardCoefficient
      premises := []
      conclusion := .coefficientDecomposition
      inference := .introduce
      justification := .definition
      sources := [section2 "four-derivative effective-action classification" .normalizedStatement] },
    { id := .normalizeForwardAmplitude
      premises := []
      conclusion := .amplitudeNormalization
      inference := .introduce
      justification := .definition
      sources :=
        [section3
          "eq. (3.4), including the actual complex amplitude and its order-s^4 remainder"
          .directStatement] },
    { id := .deriveLowEnergyTheorem
      premises :=
        [.brokenConformalSetup, .invariantTermsTrivial, .eulerContribution,
         .weylContributionAbsent, .schemeTermAbsent,
         .coefficientDecomposition, .amplitudeNormalization]
      conclusion := .lowEnergyTheorem
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section2 "low-energy theorem" .directStatement] },
    { id := .matchModuliAnomaly
      premises := []
      conclusion := .moduliAnomalyMatching
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section3 "anomaly matching on moduli space" .directStatement] },
    { id := .identifyPositiveDecayConstant
      premises := []
      conclusion := .positiveDecayConstant
      inference := .introduce
      justification := .definition
      sources := [section2 "physical decay constant f" .normalizedStatement] },
    { id := .stateModuliUnitarity
      premises := []
      conclusion := .moduliUnitarity
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section3 "unitary moduli-space flow" .directStatement] },
    { id := .stateModuliNontriviality
      premises := []
      conclusion := .moduliNontriviality
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section3 "nontrivial dilaton scattering" .normalizedStatement] },
    { id := .stateModuliDispersiveAssumptions
      premises := []
      conclusion := .moduliDispersiveAssumptions
      inference := .introduce
      justification := .importedResult
      sources := [section3 "analytic dispersive assumptions" .reconstructedStep] },
    { id := .stateModuliCrossSectionInputs
      premises := []
      conclusion := .moduliCrossSectionInputs
      inference := .introduce
      justification := .importedResult
      sources :=
        [section3 "unitarity and nontrivial scattering inputs"
          .reconstructedStep] },
    { id := .stateModuliDispersiveInputs
      premises := []
      conclusion := .moduliDispersiveInputs
      inference := .introduce
      justification := .importedResult
      sources :=
        [section3 "contour and optical-integral conversion inputs"
          .reconstructedStep] },
    { id := .stateModuliIntegralCalculation
      premises := []
      conclusion := .moduliIntegralCalculation
      inference := .introduce
      justification := .importedResult
      sources :=
        [section3 "weighted cross-section positivity calculation"
          .reconstructedStep] },
    { id := .stateModuliTailCalculations
      premises := []
      conclusion := .moduliTailCalculations
      inference := .introduce
      justification := .deferredCalculation
      sources :=
        [section3 "spectral-tail endpoint and nesting calculations"
          .reconstructedStep] },
    { id := .applyOpticalTheorem
      premises := [.moduliUnitarity, .moduliCrossSectionInputs]
      conclusion := .opticalTheorem
      inference := .logicalComposition
      justification := .importedResult
      sources :=
        [section3
          "unitarity relation Im A(s)=s sigma(s), identifying Im A(s)/s^3 with sigma(s)/s^2 at positive s"
          .directStatement] },
    { id := .establishNontrivialCrossSection
      premises := [.moduliUnitarity, .moduliNontriviality,
        .moduliCrossSectionInputs]
      conclusion := .crossSectionPositivity
      inference := .logicalComposition
      justification := .importedResult
      sources := [section3 "positive nonzero total cross section" .directStatement] },
    { id := .deriveModuliSumRule
      premises :=
        [.lowEnergyTheorem, .moduliDispersiveAssumptions,
         .opticalTheorem,
         .moduliDispersiveInputs]
      conclusion := .moduliDispersionSumRule
      inference := .computation
      justification := .importedResult
      sources := [section3 "contour dispersion relation" .directStatement] },
    { id := .applyModuliPositivity
      premises := [.crossSectionPositivity, .moduliIntegralCalculation]
      conclusion := .moduliPositivity
      inference := .introduce
      justification := .importedResult
      sources := [section3 "optical theorem and cross-section positivity" .directStatement] },
    { id := .defineRunningFunctionByTailIntegral
      premises := []
      conclusion := .runningTailFormula
      inference := .introduce
      justification := .definition
      sources := [section3 "definition of a(mu), eq. (3.7)" .directStatement] },
    { id := .establishTailIntegralEndpoints
      premises := [.moduliDispersionSumRule, .runningTailFormula,
        .moduliTailCalculations]
      conclusion := .runningTailEndpoints
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [section3 "fixed-point limits of the spectral tail in eq. (3.7)"
          .reconstructedStep] },
    { id := .establishTailIntegralNesting
      premises := [.crossSectionPositivity, .runningTailFormula,
        .moduliTailCalculations]
      conclusion := .runningTailNesting
      inference := .computation
      justification := .deferredCalculation
      sources := [section3 "nested positive spectral integrals" .reconstructedStep] },
    { id := .proveModuliATheorem
      premises :=
        [.moduliAnomalyMatching, .positiveDecayConstant,
         .moduliDispersionSumRule,
         .moduliPositivity]
      conclusion := .moduliATheorem
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section3 "a_IR < a_UV" .directStatement] },
    { id := .constructModuliMonotoneFunction
      premises :=
        [.moduliAnomalyMatching, .positiveDecayConstant,
         .moduliDispersionSumRule,
         .runningTailFormula, .runningTailEndpoints,
         .runningTailNesting]
      conclusion := .moduliMonotoneFunction
      inference := .computation
      justification := .importedResult
      sources := [section3 "scale-dependent dispersive integral" .directStatement] },
    { id := .identifyGeneralRelevantDeformation
      premises := []
      conclusion := .generalRelevantDeformation
      inference := .introduce
      justification := .physicalPrinciple
      sources :=
        [section4 "relevant or marginally relevant deformation"
          .directStatement] },
    { id := .promoteMasses
      premises := []
      conclusion := .compensatorReplacement
      inference := .deformation
      justification := .paperDerivation
      sources := [section4 "M_i -> M_i Omega" .directStatement] },
    { id := .fixUnitCompensatorVEV
      premises := []
      conclusion := .unitCompensatorVEV
      inference := .introduce
      justification := .definition
      sources := [section4 "Omega=1 vacuum expectation value"
        .directStatement] },
    { id := .recoverOriginalMassValues
      premises := [.compensatorReplacement, .unitCompensatorVEV]
      conclusion := .massValueRecovery
      inference := .computation
      justification := .paperDerivation
      sources :=
        [section4 "substitute Omega=1 into M_i Omega"
          .reconstructedStep] },
    { id := .removeOperatorialAnomaly
      premises := []
      conclusion := .operatorialAnomalyRemoval
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section4 "operator equation T^mu_mu = 0" .directStatement] },
    { id := .takeWeakSpectatorLimit
      premises := []
      conclusion := .weakSpectatorLimit
      inference := .approximation
      justification := .controlledApproximation
      sources := [section4 "M_i << f" .directStatement] },
    { id := .recoverOriginalFlow
      premises := []
      conclusion := .originalFlowRecovery
      inference := .reduction
      justification := .controlledApproximation
      sources := [section4 "essential matter dynamics remains intact" .directStatement] },
    { id := .identifyEndpointDescriptions
      premises := []
      conclusion := .endpointDescriptions
      inference := .reduction
      justification := .controlledApproximation
      sources := [section4 "CFT_UV/IR plus dilaton" .directStatement] },
    { id := .tuneGeneralVacuumEnergy
      premises := []
      conclusion := .generalVacuumEnergyTuning
      inference := .deformation
      justification := .physicalPrinciple
      sources :=
        [section4
          "add a bare vacuum-energy term to tune the physical cosmological constant to zero"
          .directStatement] },
    { id := .matchGeneralFlowAnomaly
      premises := []
      conclusion := .generalAnomalyMatching
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources := [section4 "total anomaly matching" .directStatement] },
    { id := .stateGeneralMatchingPrinciple
      premises := []
      conclusion := .generalMatchingPrinciple
      inference := .introduce
      justification := .physicalPrinciple
      sources :=
        [section4 "compensator anomaly-matching principle"
          .reconstructedStep] },
    { id := .deriveGeneralLowEnergyTheorem
      premises :=
        [.generalRelevantDeformation, .compensatorReplacement,
         .unitCompensatorVEV, .operatorialAnomalyRemoval,
         .weakSpectatorLimit, .originalFlowRecovery,
         .endpointDescriptions, .generalVacuumEnergyTuning,
         .generalAnomalyMatching, .generalMatchingPrinciple]
      conclusion := .generalLowEnergyTheorem
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section4
          "anomaly matching fixes the low-energy amplitude, eq. (4.7)"
          .directStatement] },
    { id := .stateGeneralDispersiveAssumptions
      premises := []
      conclusion := .generalDispersiveAssumptions
      inference := .introduce
      justification := .importedResult
      sources :=
        [section4
          "reuse of the analytic dispersion argument of section 3"
          .directStatement] },
    { id := .identifyGeneralPositiveDecayConstant
      premises := []
      conclusion := .generalPositiveDecayConstant
      inference := .introduce
      justification := .definition
      sources := [section4 "physical dilaton decay constant f"
        .normalizedStatement] },
    { id := .stateGeneralUnitarity
      premises := []
      conclusion := .generalUnitarity
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section4 "unitary RG flow" .directStatement] },
    { id := .stateGeneralNontriviality
      premises := []
      conclusion := .generalNontriviality
      inference := .introduce
      justification := .physicalPrinciple
      sources :=
        [section4 "nonzero scattering required for strict inequality"
          .normalizedStatement] },
    { id := .stateGeneralCrossSectionInputs
      premises := []
      conclusion := .generalCrossSectionInputs
      inference := .introduce
      justification := .importedResult
      sources :=
        [section4 "unitarity and nontrivial-scattering inputs"
          .reconstructedStep] },
    { id := .stateGeneralDispersiveInputs
      premises := []
      conclusion := .generalDispersiveInputs
      inference := .introduce
      justification := .importedResult
      sources :=
        [section4 "contour and optical-integral conversion inputs"
          .reconstructedStep] },
    { id := .stateGeneralIntegralCalculation
      premises := []
      conclusion := .generalIntegralCalculation
      inference := .introduce
      justification := .importedResult
      sources :=
        [section4 "weighted cross-section positivity calculation"
          .reconstructedStep] },
    { id := .stateGeneralTailCalculations
      premises := []
      conclusion := .generalTailCalculations
      inference := .introduce
      justification := .deferredCalculation
      sources :=
        [section4 "spectral-tail endpoint and nesting calculations"
          .reconstructedStep] },
    { id := .deriveGeneralOpticalTheorem
      premises := [.generalUnitarity, .generalCrossSectionInputs]
      conclusion := .generalOpticalTheorem
      inference := .logicalComposition
      justification := .importedResult
      sources := [section4 "optical theorem in eq. (4.8)"
        .directStatement] },
    { id := .deriveGeneralCrossSectionPositivity
      premises := [.generalUnitarity, .generalNontriviality,
        .generalCrossSectionInputs]
      conclusion := .generalCrossSectionPositivity
      inference := .logicalComposition
      justification := .importedResult
      sources :=
        [section4
          "unitarity and nontriviality make the dilaton cross section nonnegative and nonzero"
          .directStatement] },
    { id := .deriveGeneralSumRule
      premises :=
        [.generalLowEnergyTheorem, .generalDispersiveAssumptions,
         .generalOpticalTheorem, .generalDispersiveInputs]
      conclusion := .generalDispersionSumRule
      inference := .computation
      justification := .importedResult
      sources := [section4 "dispersion sum rule, eq. (4.8)"
        .directStatement] },
    { id := .deriveGeneralPositiveIntegral
      premises := [.generalCrossSectionPositivity,
        .generalIntegralCalculation]
      conclusion := .generalPositivity
      inference := .computation
      justification := .importedResult
      sources :=
        [section4 "positive weighted cross-section integral"
          .directStatement] },
    { id := .defineGeneralRunningFunctionByTailIntegral
      premises := []
      conclusion := .generalRunningTailFormula
      inference := .introduce
      justification := .definition
      sources := [section4 "definition of a(mu), eq. (4.9)"
        .directStatement] },
    { id := .establishGeneralTailIntegralEndpoints
      premises :=
        [.generalDispersionSumRule, .generalRunningTailFormula,
         .generalTailCalculations]
      conclusion := .generalRunningTailEndpoints
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [section4 "fixed-point limits of the spectral tail in eq. (4.9)"
          .reconstructedStep] },
    { id := .establishGeneralTailIntegralNesting
      premises :=
        [.generalCrossSectionPositivity, .generalRunningTailFormula,
         .generalTailCalculations]
      conclusion := .generalRunningTailNesting
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [section4 "nested positive spectral tails in eq. (4.9)"
          .reconstructedStep] },
    { id := .proveGeneralStrictATheorem
      premises :=
        [.generalPositiveDecayConstant, .generalDispersionSumRule,
         .generalPositivity]
      conclusion := .generalStrictATheorem
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section4 "strict conclusion a_IR < a_UV"
        .directStatement] },
    { id := .constructGeneralMonotoneFunction
      premises :=
        [.generalPositiveDecayConstant, .generalDispersionSumRule,
         .generalRunningTailFormula, .generalRunningTailEndpoints,
         .generalRunningTailNesting]
      conclusion := .generalMonotoneFunction
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section4 "monotone a(mu), eq. (4.9)"
        .directStatement] },
    { id := .proveGeneralATheorem
      premises := [.generalStrictATheorem, .generalMonotoneFunction]
      conclusion := .generalATheorem
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section4 "completion of proof" .directStatement] },
    { id := .setUpFreeScalar
      premises := []
      conclusion := .freeScalarSetup
      inference := .deformation
      justification := .controlledApproximation
      sources :=
        [appendixB "eqs. (B.1)-(B.5), compensated scalar and weak-spectator expansion"
          .directStatement] },
    { id := .calculateFreeScalar
      premises := []
      conclusion := .freeScalarLoopCoefficients
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [appendixB "one-loop momentum expansion, eqs. (B.6)-(B.8)"
          .directStatement] },
    { id := .identifyFreeScalarEndpoints
      premises := []
      conclusion := .freeScalarEndpoints
      inference := .introduce
      justification := .physicalPrinciple
      sources :=
        [appendixB
          "free massless scalar in the UV and empty matter theory in the IR, eq. (B.9)"
          .directStatement] },
    { id := .readOffFreeScalarAnomaly
      premises := [.freeScalarLoopCoefficients, .freeScalarEndpoints]
      conclusion := .freeScalarCalculation
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [appendixB "comparison of eq. (B.8) with anomaly value in eq. (B.9)"
          .directStatement] },
    { id := .identifyFreeScalarThreshold
      premises := []
      conclusion := .freeScalarThreshold
      inference := .computation
      justification := .paperDerivation
      sources :=
        [appendixB "pair-production branch cut from 4 M^2 to infinity"
          .directStatement] },
    { id := .checkFreeScalarATheorem
      premises := [.freeScalarSetup, .freeScalarLoopCoefficients,
        .freeScalarCalculation]
      conclusion := .freeScalarATheorem
      inference := .evidentialSupport
      justification := .paperDerivation
      sources := [appendixB "expected anomaly difference reproduced" .directStatement] },
    { id := .leaveGradientFlowOpen
      premises := []
      conclusion := .gradientFlowOpen
      inference := .obstruction
      justification := .openObligation
      sources := [section5 "question 2" .directStatement] },
    { id := .leaveCardyRelationOpen
      premises := []
      conclusion := .cardyRelationOpen
      inference := .obstruction
      justification := .openObligation
      sources := [section5 "question 3" .directStatement] },
    { id := .leaveCorrelatorProofOpen
      premises := []
      conclusion := .correlatorProofOpen
      inference := .obstruction
      justification := .openObligation
      sources := [section5 "correlator reformulation" .directStatement] },
    { id := .leaveOddDimensionsOpen
      premises := []
      conclusion := .oddDimensionalOpen
      inference := .obstruction
      justification := .openObligation
      sources := [section5 "question 6" .directStatement] } ]

inductive RouteId where
  | dilatonLowEnergyTheorem
  | moduliSpaceProof
  | generalFlowProof
  | freeScalarCheck
  | openQuestions
deriving DecidableEq, Repr

inductive RouteKind where
  | effectiveActionDerivation
  | specialCaseProof
  | generalCompensatorProof
  | explicitCalculationCheck
  | openObligations
deriving DecidableEq, Repr

def dilatonLowEnergyTheoremRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dilatonLowEnergyTheorem
    kind := .effectiveActionDerivation
    dependsOn := []
    steps :=
      [.introduceBrokenConformalSetup, .eliminateInvariantTerms,
       .identifyEulerContribution, .eliminateWeylContribution,
       .eliminateSchemeTerm, .decomposeForwardCoefficient,
       .normalizeForwardAmplitude, .deriveLowEnergyTheorem]
    outputs := [.lowEnergyTheorem] }

def moduliSpaceProofRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .moduliSpaceProof
    kind := .specialCaseProof
    dependsOn := [.dilatonLowEnergyTheorem]
    steps :=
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
    outputs :=
      [.moduliAnomalyMatching, .positiveDecayConstant,
       .moduliDispersionSumRule,
       .moduliPositivity, .runningTailFormula,
       .runningTailEndpoints, .runningTailNesting,
       .moduliATheorem, .moduliMonotoneFunction] }

def generalFlowProofRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalFlowProof
    kind := .generalCompensatorProof
    dependsOn := []
    steps :=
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
    outputs :=
      [.generalRelevantDeformation,
       .compensatorReplacement, .unitCompensatorVEV,
       .massValueRecovery, .originalFlowRecovery,
       .generalLowEnergyTheorem, .generalDispersiveAssumptions,
       .generalOpticalTheorem, .generalCrossSectionPositivity,
       .generalDispersionSumRule, .generalPositivity,
       .generalRunningTailFormula, .generalRunningTailEndpoints,
       .generalRunningTailNesting, .generalStrictATheorem,
       .generalMonotoneFunction,
       .generalATheorem] }

def freeScalarCheckRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .freeScalarCheck
    kind := .explicitCalculationCheck
    dependsOn := []
    steps :=
      [.setUpFreeScalar, .calculateFreeScalar,
       .identifyFreeScalarEndpoints, .readOffFreeScalarAnomaly,
       .identifyFreeScalarThreshold,
       .checkFreeScalarATheorem]
    outputs :=
      [.freeScalarSetup, .freeScalarLoopCoefficients,
       .freeScalarEndpoints, .freeScalarCalculation, .freeScalarThreshold,
       .freeScalarATheorem] }

def openQuestionsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .openQuestions
    kind := .openObligations
    dependsOn := []
    steps :=
      [.leaveGradientFlowOpen, .leaveCardyRelationOpen,
       .leaveCorrelatorProofOpen, .leaveOddDimensionsOpen]
    outputs :=
      [.gradientFlowOpen, .cardyRelationOpen,
       .correlatorProofOpen, .oddDimensionalOpen] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [dilatonLowEnergyTheoremRoute, moduliSpaceProofRoute,
   generalFlowProofRoute, freeScalarCheckRoute, openQuestionsRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Komargodski-Schwimmer 2011: The Four-Dimensional a-Theorem"
    sources :=
      [originalPaper "arXiv v1, submitted July 20, 2011"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .generalATheorem }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    dilatonLowEnergyTheoremRoute.dependsOn = [] ∧
      moduliSpaceProofRoute.dependsOn = [.dilatonLowEnergyTheorem] ∧
      generalFlowProofRoute.dependsOn = [] ∧
      freeScalarCheckRoute.dependsOn = [] ∧
      openQuestionsRoute.dependsOn = [] := by
  native_decide

theorem low_energy_source_contracts_are_independent_hypotheses :
    argument.stepRule? .introduceBrokenConformalSetup =
        some ([], .brokenConformalSetup) ∧
      argument.stepRule? .eliminateInvariantTerms =
        some ([], .invariantTermsTrivial) ∧
      argument.stepRule? .identifyEulerContribution =
        some ([], .eulerContribution) ∧
      argument.stepRule? .eliminateWeylContribution =
        some ([], .weylContributionAbsent) ∧
      argument.stepRule? .eliminateSchemeTerm =
        some ([], .schemeTermAbsent) ∧
      argument.stepRule? .decomposeForwardCoefficient =
        some ([], .coefficientDecomposition) ∧
      argument.stepRule? .normalizeForwardAmplitude =
        some ([], .amplitudeNormalization) := by
  native_decide

theorem moduli_source_contracts_are_independent_hypotheses :
    argument.stepRule? .matchModuliAnomaly =
        some ([], .moduliAnomalyMatching) ∧
      argument.stepRule? .identifyPositiveDecayConstant =
        some ([], .positiveDecayConstant) ∧
      argument.stepRule? .stateModuliUnitarity =
        some ([], .moduliUnitarity) ∧
      argument.stepRule? .stateModuliNontriviality =
        some ([], .moduliNontriviality) ∧
      argument.stepRule? .stateModuliDispersiveAssumptions =
        some ([], .moduliDispersiveAssumptions) ∧
      argument.stepRule? .stateModuliCrossSectionInputs =
        some ([], .moduliCrossSectionInputs) ∧
      argument.stepRule? .stateModuliDispersiveInputs =
        some ([], .moduliDispersiveInputs) ∧
      argument.stepRule? .stateModuliIntegralCalculation =
        some ([], .moduliIntegralCalculation) ∧
      argument.stepRule? .stateModuliTailCalculations =
        some ([], .moduliTailCalculations) ∧
      argument.stepRule? .defineRunningFunctionByTailIntegral =
        some ([], .runningTailFormula) := by
  native_decide

theorem early_general_source_contracts_are_independent_hypotheses :
    argument.stepRule? .identifyGeneralRelevantDeformation =
        some ([], .generalRelevantDeformation) ∧
      argument.stepRule? .promoteMasses =
        some ([], .compensatorReplacement) ∧
      argument.stepRule? .fixUnitCompensatorVEV =
        some ([], .unitCompensatorVEV) ∧
      argument.stepRule? .removeOperatorialAnomaly =
        some ([], .operatorialAnomalyRemoval) ∧
      argument.stepRule? .takeWeakSpectatorLimit =
        some ([], .weakSpectatorLimit) ∧
      argument.stepRule? .recoverOriginalFlow =
        some ([], .originalFlowRecovery) ∧
      argument.stepRule? .identifyEndpointDescriptions =
        some ([], .endpointDescriptions) ∧
      argument.stepRule? .tuneGeneralVacuumEnergy =
        some ([], .generalVacuumEnergyTuning) ∧
      argument.stepRule? .matchGeneralFlowAnomaly =
        some ([], .generalAnomalyMatching) ∧
      argument.stepRule? .stateGeneralMatchingPrinciple =
        some ([], .generalMatchingPrinciple) := by
  native_decide

theorem late_general_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateGeneralDispersiveAssumptions =
        some ([], .generalDispersiveAssumptions) ∧
      argument.stepRule? .identifyGeneralPositiveDecayConstant =
        some ([], .generalPositiveDecayConstant) ∧
      argument.stepRule? .stateGeneralUnitarity =
        some ([], .generalUnitarity) ∧
      argument.stepRule? .stateGeneralNontriviality =
        some ([], .generalNontriviality) ∧
      argument.stepRule? .stateGeneralCrossSectionInputs =
        some ([], .generalCrossSectionInputs) ∧
      argument.stepRule? .stateGeneralDispersiveInputs =
        some ([], .generalDispersiveInputs) ∧
      argument.stepRule? .stateGeneralIntegralCalculation =
        some ([], .generalIntegralCalculation) ∧
      argument.stepRule? .stateGeneralTailCalculations =
        some ([], .generalTailCalculations) ∧
      argument.stepRule? .defineGeneralRunningFunctionByTailIntegral =
        some ([], .generalRunningTailFormula) := by
  native_decide

theorem free_and_open_source_contracts_are_independent_hypotheses :
    argument.stepRule? .setUpFreeScalar =
        some ([], .freeScalarSetup) ∧
      argument.stepRule? .calculateFreeScalar =
        some ([], .freeScalarLoopCoefficients) ∧
      argument.stepRule? .identifyFreeScalarEndpoints =
        some ([], .freeScalarEndpoints) ∧
      argument.stepRule? .identifyFreeScalarThreshold =
        some ([], .freeScalarThreshold) ∧
      argument.stepRule? .leaveGradientFlowOpen =
        some ([], .gradientFlowOpen) ∧
      argument.stepRule? .leaveCardyRelationOpen =
        some ([], .cardyRelationOpen) ∧
      argument.stepRule? .leaveCorrelatorProofOpen =
        some ([], .correlatorProofOpen) ∧
      argument.stepRule? .leaveOddDimensionsOpen =
        some ([], .oddDimensionalOpen) := by
  native_decide

theorem low_energy_and_moduli_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveLowEnergyTheorem =
        some ([.brokenConformalSetup, .invariantTermsTrivial,
          .eulerContribution,
          .weylContributionAbsent, .schemeTermAbsent,
          .coefficientDecomposition, .amplitudeNormalization],
          .lowEnergyTheorem) ∧
      argument.stepRule? .applyOpticalTheorem =
        some ([.moduliUnitarity, .moduliCrossSectionInputs],
          .opticalTheorem) ∧
      argument.stepRule? .establishNontrivialCrossSection =
        some ([.moduliUnitarity, .moduliNontriviality,
          .moduliCrossSectionInputs], .crossSectionPositivity) ∧
      argument.stepRule? .deriveModuliSumRule =
        some ([.lowEnergyTheorem, .moduliDispersiveAssumptions,
          .opticalTheorem, .moduliDispersiveInputs],
          .moduliDispersionSumRule) ∧
      argument.stepRule? .applyModuliPositivity =
        some ([.crossSectionPositivity, .moduliIntegralCalculation],
          .moduliPositivity) ∧
      argument.stepRule? .establishTailIntegralEndpoints =
        some ([.moduliDispersionSumRule, .runningTailFormula,
          .moduliTailCalculations], .runningTailEndpoints) ∧
      argument.stepRule? .establishTailIntegralNesting =
        some ([.crossSectionPositivity, .runningTailFormula,
          .moduliTailCalculations], .runningTailNesting) ∧
      argument.stepRule? .proveModuliATheorem =
        some ([.moduliAnomalyMatching, .positiveDecayConstant,
          .moduliDispersionSumRule,
          .moduliPositivity], .moduliATheorem) ∧
      argument.stepRule? .constructModuliMonotoneFunction =
        some ([.moduliAnomalyMatching, .positiveDecayConstant,
          .moduliDispersionSumRule,
          .runningTailFormula, .runningTailEndpoints,
          .runningTailNesting], .moduliMonotoneFunction) := by
  native_decide

theorem general_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .recoverOriginalMassValues =
        some ([.compensatorReplacement, .unitCompensatorVEV],
          .massValueRecovery) ∧
      argument.stepRule? .deriveGeneralLowEnergyTheorem =
        some ([.generalRelevantDeformation, .compensatorReplacement,
          .unitCompensatorVEV, .operatorialAnomalyRemoval,
          .weakSpectatorLimit, .originalFlowRecovery,
          .endpointDescriptions, .generalVacuumEnergyTuning,
          .generalAnomalyMatching, .generalMatchingPrinciple],
          .generalLowEnergyTheorem) ∧
      argument.stepRule? .deriveGeneralOpticalTheorem =
        some ([.generalUnitarity, .generalCrossSectionInputs],
          .generalOpticalTheorem) ∧
      argument.stepRule? .deriveGeneralCrossSectionPositivity =
        some ([.generalUnitarity, .generalNontriviality,
          .generalCrossSectionInputs], .generalCrossSectionPositivity) ∧
      argument.stepRule? .deriveGeneralSumRule =
        some ([.generalLowEnergyTheorem, .generalDispersiveAssumptions,
          .generalOpticalTheorem, .generalDispersiveInputs],
          .generalDispersionSumRule) ∧
      argument.stepRule? .deriveGeneralPositiveIntegral =
        some ([.generalCrossSectionPositivity,
          .generalIntegralCalculation], .generalPositivity) ∧
      argument.stepRule? .establishGeneralTailIntegralEndpoints =
        some ([.generalDispersionSumRule, .generalRunningTailFormula,
          .generalTailCalculations], .generalRunningTailEndpoints) ∧
      argument.stepRule? .establishGeneralTailIntegralNesting =
        some ([.generalCrossSectionPositivity, .generalRunningTailFormula,
          .generalTailCalculations], .generalRunningTailNesting) ∧
      argument.stepRule? .proveGeneralStrictATheorem =
        some ([.generalPositiveDecayConstant, .generalDispersionSumRule,
          .generalPositivity], .generalStrictATheorem) ∧
      argument.stepRule? .constructGeneralMonotoneFunction =
        some ([.generalPositiveDecayConstant, .generalDispersionSumRule,
          .generalRunningTailFormula, .generalRunningTailEndpoints,
          .generalRunningTailNesting], .generalMonotoneFunction) ∧
      argument.stepRule? .proveGeneralATheorem =
        some ([.generalStrictATheorem, .generalMonotoneFunction],
          .generalATheorem) := by
  native_decide

theorem free_scalar_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .readOffFreeScalarAnomaly =
        some ([.freeScalarLoopCoefficients, .freeScalarEndpoints],
          .freeScalarCalculation) ∧
      argument.stepRule? .checkFreeScalarATheorem =
        some ([.freeScalarSetup, .freeScalarLoopCoefficients,
          .freeScalarCalculation],
          .freeScalarATheorem) := by
  native_decide

theorem general_flow_low_energy_step_exposes_complete_compensator_basis :
    argument.stepRule? .deriveGeneralLowEnergyTheorem =
      some
        ([.generalRelevantDeformation, .compensatorReplacement,
          .unitCompensatorVEV, .operatorialAnomalyRemoval,
          .weakSpectatorLimit, .originalFlowRecovery,
          .endpointDescriptions, .generalVacuumEnergyTuning,
          .generalAnomalyMatching, .generalMatchingPrinciple],
         .generalLowEnergyTheorem) := by
  rfl

theorem general_flow_final_conclusion_uses_dispersive_outputs :
    argument.stepRule? .proveGeneralATheorem =
      some
        ([.generalStrictATheorem, .generalMonotoneFunction],
         .generalATheorem) := by
  rfl

theorem general_flow_route_contains_complete_dispersive_chain :
    generalFlowProofRoute.steps =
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
       .proveGeneralATheorem] := by
  rfl

theorem open_questions_retain_open_obligation_status :
    argument.ClaimReliesOnJustification
        .gradientFlowOpen .openObligation ∧
      argument.ClaimReliesOnJustification
        .cardyRelationOpen .openObligation ∧
      argument.ClaimReliesOnJustification
        .correlatorProofOpen .openObligation ∧
      argument.ClaimReliesOnJustification
        .oddDimensionalOpen .openObligation := by
  native_decide

end PhysicsLogic.Papers.KomargodskiSchwimmer2011
