import PhysicsLogic.Papers.StromingerVafa1996.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for StromingerVafa1996

Selected D-brane charge sectors, printed Cardy degeneracy, protected indices versus actual degeneracy, weak/strong validity, macroscopic entropy, leading large-charge agreement, microscopic origin, and universal black-hole scope remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.StromingerVafa1996

open PhysicsLogic.Logic

namespace Fidelity

open Framework.Countermodels

def macroEntropyDependencySteps : List StepId :=
  [.deriveMacroEntropy, .stateMacroSetup, .supplyNearHorizonCalculation,
   .supplyAreaCalculation, .supplyEntropyCalculation, .stateMacroReliability]

def microGrowthDependencySteps : List StepId :=
  [.deriveMicroGrowth, .stateMicroSetup, .stateSelectedSymmetricProduct,
   .stateMomentumCharge, .stateEllipticProperties, .stateCardyRegime,
   .supplyMicroData, .supplyCardyGrowth, .supplyEllipticCalculation]

def targetGrowthDependencySteps : List StepId :=
  [.deriveTargetGrowth, .stateMacroReliability, .deriveMicroGrowth,
   .stateMicroSetup, .stateSelectedSymmetricProduct, .stateMomentumCharge,
   .stateEllipticProperties, .stateCardyRegime, .supplyMicroData,
   .supplyCardyGrowth, .supplyEllipticCalculation, .stateCouplingConnection,
   .stateIndexProtection, .stateGrowthEquality, .supplyTransferBridge]

def entropyMatchDependencySteps : List StepId :=
  [.deriveEntropyMatch, .deriveMacroEntropy, .stateMacroSetup,
   .supplyNearHorizonCalculation, .supplyAreaCalculation,
   .supplyEntropyCalculation, .stateMacroReliability, .deriveMicroGrowth,
   .stateMicroSetup, .stateSelectedSymmetricProduct, .stateMomentumCharge,
   .stateEllipticProperties, .stateCardyRegime, .supplyMicroData,
   .supplyCardyGrowth, .supplyEllipticCalculation, .deriveTargetGrowth,
   .stateCouplingConnection, .stateIndexProtection, .stateGrowthEquality,
   .supplyTransferBridge, .supplyLeadingCalculation]

def scopedConclusionDependencySteps : List StepId :=
  [.deriveScopedConclusion, .deriveEntropyMatch, .deriveMacroEntropy,
   .stateMacroSetup, .supplyNearHorizonCalculation, .supplyAreaCalculation,
   .supplyEntropyCalculation, .stateMacroReliability, .deriveMicroGrowth,
   .stateMicroSetup, .stateSelectedSymmetricProduct, .stateMomentumCharge,
   .stateEllipticProperties, .stateCardyRegime, .supplyMicroData,
   .supplyCardyGrowth, .supplyEllipticCalculation, .deriveTargetGrowth,
   .stateCouplingConnection, .stateIndexProtection, .stateGrowthEquality,
   .supplyTransferBridge, .supplyLeadingCalculation,
   .stateGeneralSymmetricProductConjecture, .stateModuliScope, .stateRegimeScope,
   .stateFiniteChargeScope, .stateInformationScope, .stateCompactificationScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .macroSetup, expectedSteps := [.stateMacroSetup] },
   { claim := .nearHorizon, expectedSteps := [.supplyNearHorizonCalculation] },
   { claim := .areaCalculation, expectedSteps := [.supplyAreaCalculation] },
   { claim := .entropyCalculation, expectedSteps := [.supplyEntropyCalculation] },
   { claim := .macroReliability, expectedSteps := [.stateMacroReliability] },
   { claim := .macroEntropy, expectedSteps := macroEntropyDependencySteps },
   { claim := .microSetup, expectedSteps := [.stateMicroSetup] },
   { claim := .selectedSymmetricProduct, expectedSteps := [.stateSelectedSymmetricProduct] },
   { claim := .momentumCharge, expectedSteps := [.stateMomentumCharge] },
   { claim := .ellipticProperties, expectedSteps := [.stateEllipticProperties] },
   { claim := .cardyRegime, expectedSteps := [.stateCardyRegime] },
   { claim := .microData, expectedSteps := [.supplyMicroData] },
   { claim := .cardyGrowth, expectedSteps := [.supplyCardyGrowth] },
   { claim := .ellipticCalculation, expectedSteps := [.supplyEllipticCalculation] },
   { claim := .microGrowth, expectedSteps := microGrowthDependencySteps },
   { claim := .couplingConnection, expectedSteps := [.stateCouplingConnection] },
   { claim := .indexProtection, expectedSteps := [.stateIndexProtection] },
   { claim := .growthEquality, expectedSteps := [.stateGrowthEquality] },
   { claim := .transferBridge, expectedSteps := [.supplyTransferBridge] },
   { claim := .targetGrowth, expectedSteps := targetGrowthDependencySteps },
   { claim := .leadingCalculation, expectedSteps := [.supplyLeadingCalculation] },
   { claim := .entropyMatch, expectedSteps := entropyMatchDependencySteps },
   { claim := .generalSymmetricProduct, expectedSteps := [.stateGeneralSymmetricProductConjecture] },
   { claim := .moduliScope, expectedSteps := [.stateModuliScope] },
   { claim := .regimeScope, expectedSteps := [.stateRegimeScope] },
   { claim := .finiteChargeScope, expectedSteps := [.stateFiniteChargeScope] },
   { claim := .informationScope, expectedSteps := [.stateInformationScope] },
   { claim := .compactificationScope, expectedSteps := [.stateCompactificationScope] },
   { claim := .scopedConclusion, expectedSteps := scopedConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .macroSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .nearHorizon, expectedStatuses := [.paperDerivation] },
   { claim := .areaCalculation, expectedStatuses := [.importedResult] },
   { claim := .entropyCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .macroReliability, expectedStatuses := [.controlledApproximation] },
   { claim := .macroEntropy, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult,
       .controlledApproximation] },
   { claim := .microSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .selectedSymmetricProduct, expectedStatuses := [.importedResult] },
   { claim := .momentumCharge, expectedStatuses := [.paperDerivation] },
   { claim := .ellipticProperties, expectedStatuses := [.importedResult] },
   { claim := .cardyRegime, expectedStatuses := [.controlledApproximation] },
   { claim := .microData, expectedStatuses := [.paperDerivation] },
   { claim := .cardyGrowth, expectedStatuses := [.importedResult] },
   { claim := .ellipticCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .microGrowth, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult,
       .controlledApproximation] },
   { claim := .couplingConnection, expectedStatuses := [.deformationArgument] },
   { claim := .indexProtection, expectedStatuses := [.physicalPrinciple] },
   { claim := .growthEquality, expectedStatuses := [.deformationArgument] },
   { claim := .transferBridge, expectedStatuses := [.logicalRule] },
   { claim := .targetGrowth, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple,
       .importedResult, .deformationArgument, .logicalRule] },
   { claim := .leadingCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .entropyMatch, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult,
       .controlledApproximation, .deformationArgument, .logicalRule] },
   { claim := .generalSymmetricProduct, expectedStatuses := [.conjecture] },
   { claim := .moduliScope, expectedStatuses := [.physicalPrinciple] },
   { claim := .regimeScope, expectedStatuses := [.controlledApproximation] },
   { claim := .finiteChargeScope, expectedStatuses := [.controlledApproximation] },
   { claim := .informationScope, expectedStatuses := [.openObligation] },
   { claim := .compactificationScope, expectedStatuses := [.openObligation] },
   { claim := .scopedConclusion, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult,
       .controlledApproximation, .deformationArgument, .logicalRule, .conjecture,
       .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .macroscopicEntropy, expectedRoutes := [] },
   { route := .microscopicIndex, expectedRoutes := [] },
   { route := .protectedTransport, expectedRoutes := [.macroscopicEntropy, .microscopicIndex] },
   { route := .entropyMatch, expectedRoutes := [.macroscopicEntropy, .microscopicIndex, .protectedTransport] },
   { route := .scopeQualifications, expectedRoutes := [.entropyMatch] }]

inductive BoundaryId where
  | namedCardyGrowthNotPrintedFormula
  | generalSymmetricProductNotSelectedCase
  | protectedIndexNotActualDegeneracy
  | indexGrowthNotBlackHoleEntropyEquality
  | strongValidityNotMacroscopicEntropy
  | leadingAgreementNotFiniteChargeEquality
  | separateValidityNotOverlappingRegime
  | macroscopicEntropyNotMicroscopicOrigin
  | selectedChargeSectorNotAllBlackHoles
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedCardyGrowthNotPrintedFormula =>
      PaperFidelity.Separates
        (namedCardyGrowthWithoutDisplayedFormula.HasNamedCardyGrowthAt)
        (namedCardyGrowthWithoutDisplayedFormula.HasDisplayedCardyFormulaAt)
  | .generalSymmetricProductNotSelectedCase =>
      PaperFidelity.Separates
        (generalConjectureWithoutSelectedCaseInput.HasGeneralSymmetricProductConjectureAt)
        (generalConjectureWithoutSelectedCaseInput.HasSelectedCaseCountingInputAt)
  | .protectedIndexNotActualDegeneracy =>
      PaperFidelity.Separates
        (protectedIndexWithModuliDependentDegeneracy.HasModuliIndependentIndexAt)
        (protectedIndexWithModuliDependentDegeneracy.HasModuliIndependentDegeneracyAt)
  | .indexGrowthNotBlackHoleEntropyEquality =>
      PaperFidelity.Separates
        (completeReducedStromingerVafaEntropyReadout.HasProtectedIndexGrowthAt)
        (completeReducedStromingerVafaEntropyReadout.HasProtectedEntropyEqualityAt)
  | .strongValidityNotMacroscopicEntropy =>
      PaperFidelity.Separates
        (strongReliabilityWithoutMacroscopicEntropy.HasStrongDescriptionReliabilityAt)
        (strongReliabilityWithoutMacroscopicEntropy.HasMacroscopicEntropyAt)
  | .leadingAgreementNotFiniteChargeEquality =>
      PaperFidelity.Separates
        (completeReducedStromingerVafaEntropyReadout.HasLeadingLargeChargeAgreementAt)
        (completeReducedStromingerVafaEntropyReadout.HasExactFiniteChargeEqualityAt)
  | .separateValidityNotOverlappingRegime =>
      PaperFidelity.Separates
        (completeReducedStromingerVafaEntropyReadout.HasWeakDescriptionValidityAt ∧ completeReducedStromingerVafaEntropyReadout.HasStrongDescriptionReliabilityAt)
        (completeReducedStromingerVafaEntropyReadout.HasOverlappingValidityAt)
  | .macroscopicEntropyNotMicroscopicOrigin =>
      PaperFidelity.Separates
        (macroscopicEntropyWithoutMicroscopicOrigin.HasMacroscopicEntropyAt)
        (macroscopicEntropyWithoutMicroscopicOrigin.HasMicroscopicOriginAt)
  | .selectedChargeSectorNotAllBlackHoles =>
      PaperFidelity.Separates
        (completeReducedStromingerVafaEntropyReadout.HasLeadingLargeChargeAgreementAt)
        (completeReducedStromingerVafaEntropyReadout.HasUniversalBlackHoleAccountAt)

set_option maxRecDepth 3000000 in
set_option maxHeartbeats 2500000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedCardyGrowthNotPrintedFormula =>
      exact named_cardy_growth_does_not_supply_log_degeneracy_formula
  | generalSymmetricProductNotSelectedCase =>
      exact general_symmetric_product_conjecture_does_not_supply_selected_case_input
  | protectedIndexNotActualDegeneracy =>
      exact moduli_independent_index_does_not_make_actual_degeneracy_invariant
  | indexGrowthNotBlackHoleEntropyEquality =>
      exact protected_index_growth_does_not_by_itself_equal_black_hole_entropy
  | strongValidityNotMacroscopicEntropy =>
      exact strong_description_reliability_does_not_supply_macroscopic_entropy
  | leadingAgreementNotFiniteChargeEquality =>
      exact leading_large_charge_agreement_does_not_imply_finite_charge_equality
  | separateValidityNotOverlappingRegime =>
      exact by have w := distinct_weak_and_strong_descriptions_need_not_share_validity_regime; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | macroscopicEntropyNotMicroscopicOrigin =>
      exact macroscopic_entropy_without_microscopic_count_does_not_establish_origin
  | selectedChargeSectorNotAllBlackHoles =>
      exact one_charge_sector_match_does_not_establish_all_black_holes

theorem fidelity_certificate
    (context : SemanticContext)
    (macroscopicEntropy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .macroscopicEntropy)
    (microscopicIndex : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .microscopicIndex)
    (protectedTransport : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .protectedTransport)
    (entropyMatch : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entropyMatch)
    (scopeQualifications : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualifications)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | macroscopicEntropy => exact macroscopicEntropy
  | microscopicIndex => exact microscopicIndex
  | protectedTransport => exact protectedTransport
  | entropyMatch => exact entropyMatch
  | scopeQualifications => exact scopeQualifications

end Fidelity

end PhysicsLogic.Papers.StromingerVafa1996
