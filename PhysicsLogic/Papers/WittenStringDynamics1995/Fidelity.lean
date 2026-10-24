import PhysicsLogic.Papers.WittenStringDynamics1995.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for WittenStringDynamics1995

The printed RR kinetic-prefactor and BPS mass formulas, seed charged-state assumption, Kaluza-Klein identity and decompactification, conjectural dualities, BPS versus non-BPS dynamics, degeneration classes, charge sectors, ordered limits, and missing spinor states remain independent.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenStringDynamics1995

open PhysicsLogic.Logic

namespace Fidelity

open RRBPSMassFormulaReadout.Countermodels
open PaperFramework.Countermodels

def iibResultDependencySteps : List StepId :=
  [.deriveIIBResult, .stateIIBSetup, .assumeIIBConjecture, .supplyIIBCalculation]

def rrChargeResultDependencySteps : List StepId :=
  [.deriveRRChargeResult, .stateRRChargeSetup, .assumeRRSeed,
   .supplyRRChargeCalculation, .retainRRCompletionExpectation]

def rrTowerResultDependencySteps : List StepId :=
  [.deriveRRTowerResult, .deriveRRChargeResult, .stateRRChargeSetup,
   .assumeRRSeed, .supplyRRChargeCalculation, .retainRRCompletionExpectation,
   .supplyRRTowerCalculation]

def rrTowerFormulaPackageDependencySteps : List StepId :=
  [.retainRRTowerFormulaPackage, .deriveRRTowerResult, .deriveRRChargeResult,
   .stateRRChargeSetup, .assumeRRSeed, .supplyRRChargeCalculation,
   .retainRRCompletionExpectation, .supplyRRTowerCalculation]

def spectrumResultDependencySteps : List StepId :=
  [.deriveSpectrumResult, .deriveRRTowerResult, .deriveRRChargeResult,
   .stateRRChargeSetup, .assumeRRSeed, .supplyRRChargeCalculation,
   .retainRRCompletionExpectation, .supplyRRTowerCalculation,
   .supplySpectrumCalculation, .supplySpectrumInterpretation]

def kaluzaKleinResultDependencySteps : List StepId :=
  [.deriveKaluzaKleinResult, .deriveRRTowerResult, .deriveRRChargeResult,
   .stateRRChargeSetup, .assumeRRSeed, .supplyRRChargeCalculation,
   .retainRRCompletionExpectation, .supplyRRTowerCalculation,
   .deriveSpectrumResult, .supplySpectrumCalculation,
   .supplySpectrumInterpretation, .stateKaluzaKleinLocalSetup,
   .supplyKaluzaKleinCalculation, .supplyKaluzaKleinInterpretation]

def radiusResultDependencySteps : List StepId :=
  [.deriveRadiusResult, .deriveKaluzaKleinResult, .deriveRRTowerResult,
   .deriveRRChargeResult, .stateRRChargeSetup, .assumeRRSeed,
   .supplyRRChargeCalculation, .retainRRCompletionExpectation,
   .supplyRRTowerCalculation, .deriveSpectrumResult, .supplySpectrumCalculation,
   .supplySpectrumInterpretation, .stateKaluzaKleinLocalSetup,
   .supplyKaluzaKleinCalculation, .supplyKaluzaKleinInterpretation,
   .stateRadiusLocalSetup, .supplyRadiusCalculation, .supplyRadiusInterpretation]

def lowerUDualityResultDependencySteps : List StepId :=
  [.deriveLowerUDualityResult, .deriveIIBResult, .stateIIBSetup,
   .assumeIIBConjecture, .supplyIIBCalculation, .deriveRadiusResult,
   .deriveKaluzaKleinResult, .deriveRRTowerResult, .deriveRRChargeResult,
   .stateRRChargeSetup, .assumeRRSeed, .supplyRRChargeCalculation,
   .retainRRCompletionExpectation, .supplyRRTowerCalculation,
   .deriveSpectrumResult, .supplySpectrumCalculation,
   .supplySpectrumInterpretation, .stateKaluzaKleinLocalSetup,
   .supplyKaluzaKleinCalculation, .supplyKaluzaKleinInterpretation,
   .stateRadiusLocalSetup, .supplyRadiusCalculation, .supplyRadiusInterpretation,
   .stateLowerUDualityLocalSetup, .assumeLowerDynamics,
   .supplyLowerUDualityCalculation]

def infinityResultDependencySteps : List StepId :=
  [.deriveInfinityResult, .deriveLowerUDualityResult, .deriveIIBResult,
   .stateIIBSetup, .assumeIIBConjecture, .supplyIIBCalculation,
   .deriveRadiusResult, .deriveKaluzaKleinResult, .deriveRRTowerResult,
   .deriveRRChargeResult, .stateRRChargeSetup, .assumeRRSeed,
   .supplyRRChargeCalculation, .retainRRCompletionExpectation,
   .supplyRRTowerCalculation, .deriveSpectrumResult, .supplySpectrumCalculation,
   .supplySpectrumInterpretation, .stateKaluzaKleinLocalSetup,
   .supplyKaluzaKleinCalculation, .supplyKaluzaKleinInterpretation,
   .stateRadiusLocalSetup, .supplyRadiusCalculation, .supplyRadiusInterpretation,
   .stateLowerUDualityLocalSetup, .assumeLowerDynamics,
   .supplyLowerUDualityCalculation, .supplyInfinityCalculation]

def sevenTypeIIResultDependencySteps : List StepId :=
  [.deriveSevenTypeIIResult, .deriveInfinityResult, .deriveLowerUDualityResult,
   .deriveIIBResult, .stateIIBSetup, .assumeIIBConjecture, .supplyIIBCalculation,
   .deriveRadiusResult, .deriveKaluzaKleinResult, .deriveRRTowerResult,
   .deriveRRChargeResult, .stateRRChargeSetup, .assumeRRSeed,
   .supplyRRChargeCalculation, .retainRRCompletionExpectation,
   .supplyRRTowerCalculation, .deriveSpectrumResult, .supplySpectrumCalculation,
   .supplySpectrumInterpretation, .stateKaluzaKleinLocalSetup,
   .supplyKaluzaKleinCalculation, .supplyKaluzaKleinInterpretation,
   .stateRadiusLocalSetup, .supplyRadiusCalculation, .supplyRadiusInterpretation,
   .stateLowerUDualityLocalSetup, .assumeLowerDynamics,
   .supplyLowerUDualityCalculation, .supplyInfinityCalculation,
   .supplySevenTypeIICalculation]

def partiallySaturatedResultDependencySteps : List StepId :=
  [.derivePartiallySaturatedResult, .deriveSevenTypeIIResult,
   .deriveInfinityResult, .deriveLowerUDualityResult, .deriveIIBResult,
   .stateIIBSetup, .assumeIIBConjecture, .supplyIIBCalculation,
   .deriveRadiusResult, .deriveKaluzaKleinResult, .deriveRRTowerResult,
   .deriveRRChargeResult, .stateRRChargeSetup, .assumeRRSeed,
   .supplyRRChargeCalculation, .retainRRCompletionExpectation,
   .supplyRRTowerCalculation, .deriveSpectrumResult, .supplySpectrumCalculation,
   .supplySpectrumInterpretation, .stateKaluzaKleinLocalSetup,
   .supplyKaluzaKleinCalculation, .supplyKaluzaKleinInterpretation,
   .stateRadiusLocalSetup, .supplyRadiusCalculation, .supplyRadiusInterpretation,
   .stateLowerUDualityLocalSetup, .assumeLowerDynamics,
   .supplyLowerUDualityCalculation, .supplyInfinityCalculation,
   .supplySevenTypeIICalculation, .statePartiallySaturatedLocalSetup,
   .supplyPartiallySaturatedCalculation]

def generalTypeIIResultDependencySteps : List StepId :=
  [.deriveGeneralTypeIIResult, .deriveInfinityResult, .deriveLowerUDualityResult,
   .deriveIIBResult, .stateIIBSetup, .assumeIIBConjecture, .supplyIIBCalculation,
   .deriveRadiusResult, .deriveKaluzaKleinResult, .deriveRRTowerResult,
   .deriveRRChargeResult, .stateRRChargeSetup, .assumeRRSeed,
   .supplyRRChargeCalculation, .retainRRCompletionExpectation,
   .supplyRRTowerCalculation, .deriveSpectrumResult, .supplySpectrumCalculation,
   .supplySpectrumInterpretation, .stateKaluzaKleinLocalSetup,
   .supplyKaluzaKleinCalculation, .supplyKaluzaKleinInterpretation,
   .stateRadiusLocalSetup, .supplyRadiusCalculation, .supplyRadiusInterpretation,
   .stateLowerUDualityLocalSetup, .assumeLowerDynamics,
   .supplyLowerUDualityCalculation, .supplyInfinityCalculation,
   .deriveSevenTypeIIResult, .supplySevenTypeIICalculation,
   .derivePartiallySaturatedResult, .statePartiallySaturatedLocalSetup,
   .supplyPartiallySaturatedCalculation, .supplyGeneralTypeIICalculation]

def heteroticPuzzleResultDependencySteps : List StepId :=
  [.deriveHeteroticPuzzleResult, .stateHeteroticPuzzleSetup,
   .supplyHeteroticPuzzleCalculation, .assessHeteroticPuzzle]

def sixDualityResultDependencySteps : List StepId :=
  [.deriveSixDualityResult, .stateSixDualitySetup, .assumeSixDualityConjecture,
   .supplySixDualityCalculation]

def fiveScalingResultDependencySteps : List StepId :=
  [.deriveFiveScalingResult, .deriveHeteroticPuzzleResult,
   .stateHeteroticPuzzleSetup, .supplyHeteroticPuzzleCalculation,
   .assessHeteroticPuzzle, .deriveSixDualityResult, .stateSixDualitySetup,
   .assumeSixDualityConjecture, .supplySixDualityCalculation,
   .stateFiveScalingLocalSetup, .supplyFiveScalingCalculation]

def fiveStateResultDependencySteps : List StepId :=
  [.deriveFiveStateResult, .deriveFiveScalingResult, .deriveHeteroticPuzzleResult,
   .stateHeteroticPuzzleSetup, .supplyHeteroticPuzzleCalculation,
   .assessHeteroticPuzzle, .deriveSixDualityResult, .stateSixDualitySetup,
   .assumeSixDualityConjecture, .supplySixDualityCalculation,
   .stateFiveScalingLocalSetup, .supplyFiveScalingCalculation,
   .stateFiveStateLocalSetup, .supplyFiveStateCalculation]

def fiveResolutionResultDependencySteps : List StepId :=
  [.deriveFiveResolutionResult, .deriveFiveScalingResult,
   .deriveHeteroticPuzzleResult, .stateHeteroticPuzzleSetup,
   .supplyHeteroticPuzzleCalculation, .assessHeteroticPuzzle,
   .deriveSixDualityResult, .stateSixDualitySetup, .assumeSixDualityConjecture,
   .supplySixDualityCalculation, .stateFiveScalingLocalSetup,
   .supplyFiveScalingCalculation, .deriveFiveStateResult,
   .stateFiveStateLocalSetup, .supplyFiveStateCalculation,
   .supplyFiveResolutionInterpretation]

def fourSDualityResultDependencySteps : List StepId :=
  [.deriveFourSDualityResult, .deriveSixDualityResult, .stateSixDualitySetup,
   .assumeSixDualityConjecture, .supplySixDualityCalculation,
   .stateFourSDualityLocalSetup, .supplyFourSDualityCalculation]

def gaugeResultDependencySteps : List StepId :=
  [.deriveGaugeResult, .deriveSixDualityResult, .stateSixDualitySetup,
   .assumeSixDualityConjecture, .supplySixDualityCalculation,
   .stateGaugeLocalSetup, .supplyGaugeCalculation, .retainGaugeLimitOrder,
   .retainGaugeMechanismOpen]

def sevenProposalResultDependencySteps : List StepId :=
  [.deriveSevenProposalResult, .stateSevenProposalSetup,
   .supplySevenActionCalculation]

def sevenLimitResultDependencySteps : List StepId :=
  [.deriveSevenLimitResult, .deriveSixDualityResult, .stateSixDualitySetup,
   .assumeSixDualityConjecture, .supplySixDualityCalculation, .deriveRadiusResult,
   .deriveKaluzaKleinResult, .deriveRRTowerResult, .deriveRRChargeResult,
   .stateRRChargeSetup, .assumeRRSeed, .supplyRRChargeCalculation,
   .retainRRCompletionExpectation, .supplyRRTowerCalculation,
   .deriveSpectrumResult, .supplySpectrumCalculation,
   .supplySpectrumInterpretation, .stateKaluzaKleinLocalSetup,
   .supplyKaluzaKleinCalculation, .supplyKaluzaKleinInterpretation,
   .stateRadiusLocalSetup, .supplyRadiusCalculation, .supplyRadiusInterpretation,
   .deriveSevenProposalResult, .stateSevenProposalSetup,
   .supplySevenActionCalculation, .stateSevenLimitLocalSetup,
   .assumeScaledK3Applicability, .supplySevenLimitCalculation]

def typeIResultDependencySteps : List StepId :=
  [.deriveTypeIResult, .stateTypeISetup, .assumeTypeIConjecture,
   .supplyTypeICalculation, .retainTypeISpinorOpen, .retainTypeIE8Open]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveIIBResult, .stateIIBSetup,
   .assumeIIBConjecture, .supplyIIBCalculation, .deriveRRChargeResult,
   .stateRRChargeSetup, .assumeRRSeed, .supplyRRChargeCalculation,
   .retainRRCompletionExpectation, .deriveRRTowerResult,
   .supplyRRTowerCalculation, .deriveSpectrumResult, .supplySpectrumCalculation,
   .supplySpectrumInterpretation, .deriveKaluzaKleinResult,
   .stateKaluzaKleinLocalSetup, .supplyKaluzaKleinCalculation,
   .supplyKaluzaKleinInterpretation, .deriveRadiusResult, .stateRadiusLocalSetup,
   .supplyRadiusCalculation, .supplyRadiusInterpretation,
   .deriveLowerUDualityResult, .stateLowerUDualityLocalSetup,
   .assumeLowerDynamics, .supplyLowerUDualityCalculation, .deriveInfinityResult,
   .supplyInfinityCalculation, .deriveSevenTypeIIResult,
   .supplySevenTypeIICalculation, .derivePartiallySaturatedResult,
   .statePartiallySaturatedLocalSetup, .supplyPartiallySaturatedCalculation,
   .deriveGeneralTypeIIResult, .supplyGeneralTypeIICalculation,
   .deriveHeteroticPuzzleResult, .stateHeteroticPuzzleSetup,
   .supplyHeteroticPuzzleCalculation, .assessHeteroticPuzzle,
   .deriveSixDualityResult, .stateSixDualitySetup, .assumeSixDualityConjecture,
   .supplySixDualityCalculation, .deriveFiveScalingResult,
   .stateFiveScalingLocalSetup, .supplyFiveScalingCalculation,
   .deriveFiveStateResult, .stateFiveStateLocalSetup, .supplyFiveStateCalculation,
   .deriveFiveResolutionResult, .supplyFiveResolutionInterpretation,
   .deriveFourSDualityResult, .stateFourSDualityLocalSetup,
   .supplyFourSDualityCalculation, .deriveGaugeResult, .stateGaugeLocalSetup,
   .supplyGaugeCalculation, .retainGaugeLimitOrder, .retainGaugeMechanismOpen,
   .deriveSevenProposalResult, .stateSevenProposalSetup,
   .supplySevenActionCalculation, .deriveSevenLimitResult,
   .stateSevenLimitLocalSetup, .assumeScaledK3Applicability,
   .supplySevenLimitCalculation, .deriveTypeIResult, .stateTypeISetup,
   .assumeTypeIConjecture, .supplyTypeICalculation, .retainTypeISpinorOpen,
   .retainTypeIE8Open, .recordScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .iibSetup, expectedSteps := [.stateIIBSetup] },
   { claim := .iibConjecture, expectedSteps := [.assumeIIBConjecture] },
   { claim := .iibCalculation, expectedSteps := [.supplyIIBCalculation] },
   { claim := .iibResult, expectedSteps := iibResultDependencySteps },
   { claim := .rrChargeSetup, expectedSteps := [.stateRRChargeSetup] },
   { claim := .rrSeedAssumption, expectedSteps := [.assumeRRSeed] },
   { claim := .rrChargeCalculation, expectedSteps := [.supplyRRChargeCalculation] },
   { claim := .rrCompletionExpectation, expectedSteps := [.retainRRCompletionExpectation] },
   { claim := .rrChargeResult, expectedSteps := rrChargeResultDependencySteps },
   { claim := .rrTowerCalculation, expectedSteps := [.supplyRRTowerCalculation] },
   { claim := .rrTowerResult, expectedSteps := rrTowerResultDependencySteps },
   { claim := .rrTowerFormulaPackage, expectedSteps := rrTowerFormulaPackageDependencySteps },
   { claim := .spectrumCalculation, expectedSteps := [.supplySpectrumCalculation] },
   { claim := .spectrumInterpretation, expectedSteps := [.supplySpectrumInterpretation] },
   { claim := .spectrumResult, expectedSteps := spectrumResultDependencySteps },
   { claim := .kaluzaKleinLocalSetup, expectedSteps := [.stateKaluzaKleinLocalSetup] },
   { claim := .kaluzaKleinCalculation, expectedSteps := [.supplyKaluzaKleinCalculation] },
   { claim := .kaluzaKleinInterpretation, expectedSteps := [.supplyKaluzaKleinInterpretation] },
   { claim := .kaluzaKleinResult, expectedSteps := kaluzaKleinResultDependencySteps },
   { claim := .radiusLocalSetup, expectedSteps := [.stateRadiusLocalSetup] },
   { claim := .radiusCalculation, expectedSteps := [.supplyRadiusCalculation] },
   { claim := .radiusInterpretation, expectedSteps := [.supplyRadiusInterpretation] },
   { claim := .radiusResult, expectedSteps := radiusResultDependencySteps },
   { claim := .lowerUDualityLocalSetup, expectedSteps := [.stateLowerUDualityLocalSetup] },
   { claim := .lowerDynamicsAssumption, expectedSteps := [.assumeLowerDynamics] },
   { claim := .lowerUDualityCalculation, expectedSteps := [.supplyLowerUDualityCalculation] },
   { claim := .lowerUDualityResult, expectedSteps := lowerUDualityResultDependencySteps },
   { claim := .infinityCalculation, expectedSteps := [.supplyInfinityCalculation] },
   { claim := .infinityResult, expectedSteps := infinityResultDependencySteps },
   { claim := .sevenTypeIICalculation, expectedSteps := [.supplySevenTypeIICalculation] },
   { claim := .sevenTypeIIResult, expectedSteps := sevenTypeIIResultDependencySteps },
   { claim := .partiallySaturatedLocalSetup, expectedSteps := [.statePartiallySaturatedLocalSetup] },
   { claim := .partiallySaturatedCalculation, expectedSteps := [.supplyPartiallySaturatedCalculation] },
   { claim := .partiallySaturatedResult, expectedSteps := partiallySaturatedResultDependencySteps },
   { claim := .generalTypeIICalculation, expectedSteps := [.supplyGeneralTypeIICalculation] },
   { claim := .generalTypeIIResult, expectedSteps := generalTypeIIResultDependencySteps },
   { claim := .heteroticPuzzleSetup, expectedSteps := [.stateHeteroticPuzzleSetup] },
   { claim := .heteroticPuzzleCalculation, expectedSteps := [.supplyHeteroticPuzzleCalculation] },
   { claim := .heteroticPuzzleAssessment, expectedSteps := [.assessHeteroticPuzzle] },
   { claim := .heteroticPuzzleResult, expectedSteps := heteroticPuzzleResultDependencySteps },
   { claim := .sixDualitySetup, expectedSteps := [.stateSixDualitySetup] },
   { claim := .sixDualityConjecture, expectedSteps := [.assumeSixDualityConjecture] },
   { claim := .sixDualityCalculation, expectedSteps := [.supplySixDualityCalculation] },
   { claim := .sixDualityResult, expectedSteps := sixDualityResultDependencySteps },
   { claim := .fiveScalingLocalSetup, expectedSteps := [.stateFiveScalingLocalSetup] },
   { claim := .fiveScalingCalculation, expectedSteps := [.supplyFiveScalingCalculation] },
   { claim := .fiveScalingResult, expectedSteps := fiveScalingResultDependencySteps },
   { claim := .fiveStateLocalSetup, expectedSteps := [.stateFiveStateLocalSetup] },
   { claim := .fiveStateCalculation, expectedSteps := [.supplyFiveStateCalculation] },
   { claim := .fiveStateResult, expectedSteps := fiveStateResultDependencySteps },
   { claim := .fiveResolutionInterpretation, expectedSteps := [.supplyFiveResolutionInterpretation] },
   { claim := .fiveResolutionResult, expectedSteps := fiveResolutionResultDependencySteps },
   { claim := .fourSDualityLocalSetup, expectedSteps := [.stateFourSDualityLocalSetup] },
   { claim := .fourSDualityCalculation, expectedSteps := [.supplyFourSDualityCalculation] },
   { claim := .fourSDualityResult, expectedSteps := fourSDualityResultDependencySteps },
   { claim := .gaugeLocalSetup, expectedSteps := [.stateGaugeLocalSetup] },
   { claim := .gaugeCalculation, expectedSteps := [.supplyGaugeCalculation] },
   { claim := .gaugeLimitOrder, expectedSteps := [.retainGaugeLimitOrder] },
   { claim := .gaugeMechanismOpen, expectedSteps := [.retainGaugeMechanismOpen] },
   { claim := .gaugeResult, expectedSteps := gaugeResultDependencySteps },
   { claim := .sevenProposalSetup, expectedSteps := [.stateSevenProposalSetup] },
   { claim := .sevenActionCalculation, expectedSteps := [.supplySevenActionCalculation] },
   { claim := .sevenProposalResult, expectedSteps := sevenProposalResultDependencySteps },
   { claim := .sevenLimitLocalSetup, expectedSteps := [.stateSevenLimitLocalSetup] },
   { claim := .scaledK3Assumption, expectedSteps := [.assumeScaledK3Applicability] },
   { claim := .sevenLimitCalculation, expectedSteps := [.supplySevenLimitCalculation] },
   { claim := .sevenLimitResult, expectedSteps := sevenLimitResultDependencySteps },
   { claim := .typeISetup, expectedSteps := [.stateTypeISetup] },
   { claim := .typeIConjecture, expectedSteps := [.assumeTypeIConjecture] },
   { claim := .typeICalculation, expectedSteps := [.supplyTypeICalculation] },
   { claim := .typeISpinorOpen, expectedSteps := [.retainTypeISpinorOpen] },
   { claim := .typeIE8Open, expectedSteps := [.retainTypeIE8Open] },
   { claim := .typeIResult, expectedSteps := typeIResultDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.recordScopeAssessment] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .iibSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .iibConjecture, expectedStatuses := [.conjecture] },
   { claim := .iibCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .iibResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .conjecture] },
   { claim := .rrChargeSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .rrSeedAssumption, expectedStatuses := [.authorExpectation] },
   { claim := .rrChargeCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .rrCompletionExpectation, expectedStatuses := [.authorExpectation] },
   { claim := .rrChargeResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .authorExpectation] },
   { claim := .rrTowerCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .rrTowerResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .authorExpectation] },
   { claim := .rrTowerFormulaPackage, expectedStatuses := [.paperDerivation, .physicalPrinciple, .authorExpectation] },
   { claim := .spectrumCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .spectrumInterpretation, expectedStatuses := [.interpretiveInference] },
   { claim := .spectrumResult, expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple,
       .authorExpectation] },
   { claim := .kaluzaKleinLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .kaluzaKleinCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .kaluzaKleinInterpretation, expectedStatuses := [.interpretiveInference] },
   { claim := .kaluzaKleinResult, expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple,
       .authorExpectation] },
   { claim := .radiusLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .radiusCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .radiusInterpretation, expectedStatuses := [.interpretiveInference] },
   { claim := .radiusResult, expectedStatuses := [.paperDerivation, .interpretiveInference, .physicalPrinciple,
       .authorExpectation] },
   { claim := .lowerUDualityLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .lowerDynamicsAssumption, expectedStatuses := [.authorExpectation] },
   { claim := .lowerUDualityCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .lowerUDualityResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .conjecture, .interpretiveInference,
       .authorExpectation] },
   { claim := .infinityCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .infinityResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .conjecture, .interpretiveInference,
       .authorExpectation] },
   { claim := .sevenTypeIICalculation, expectedStatuses := [.paperDerivation] },
   { claim := .sevenTypeIIResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .conjecture, .interpretiveInference,
       .authorExpectation] },
   { claim := .partiallySaturatedLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .partiallySaturatedCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .partiallySaturatedResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .conjecture, .interpretiveInference,
       .authorExpectation] },
   { claim := .generalTypeIICalculation, expectedStatuses := [.paperDerivation] },
   { claim := .generalTypeIIResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .conjecture, .interpretiveInference,
       .authorExpectation] },
   { claim := .heteroticPuzzleSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .heteroticPuzzleCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .heteroticPuzzleAssessment, expectedStatuses := [.openObligation] },
   { claim := .heteroticPuzzleResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .openObligation] },
   { claim := .sixDualitySetup, expectedStatuses := [.importedResult] },
   { claim := .sixDualityConjecture, expectedStatuses := [.conjecture] },
   { claim := .sixDualityCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .sixDualityResult, expectedStatuses := [.paperDerivation, .importedResult, .conjecture] },
   { claim := .fiveScalingLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .fiveScalingCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .fiveScalingResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .openObligation, .importedResult,
       .conjecture] },
   { claim := .fiveStateLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .fiveStateCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .fiveStateResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .openObligation, .importedResult,
       .conjecture] },
   { claim := .fiveResolutionInterpretation, expectedStatuses := [.interpretiveInference] },
   { claim := .fiveResolutionResult, expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .openObligation,
       .importedResult, .conjecture] },
   { claim := .fourSDualityLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .fourSDualityCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .fourSDualityResult, expectedStatuses := [.paperDerivation, .importedResult, .conjecture, .physicalPrinciple] },
   { claim := .gaugeLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .gaugeCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .gaugeLimitOrder, expectedStatuses := [.paperDerivation] },
   { claim := .gaugeMechanismOpen, expectedStatuses := [.openObligation] },
   { claim := .gaugeResult, expectedStatuses := [.paperDerivation, .importedResult, .conjecture, .physicalPrinciple,
       .openObligation] },
   { claim := .sevenProposalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .sevenActionCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .sevenProposalResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .sevenLimitLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .scaledK3Assumption, expectedStatuses := [.authorExpectation] },
   { claim := .sevenLimitCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .sevenLimitResult, expectedStatuses := [.paperDerivation, .importedResult, .conjecture, .interpretiveInference,
       .physicalPrinciple, .authorExpectation] },
   { claim := .typeISetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .typeIConjecture, expectedStatuses := [.conjecture] },
   { claim := .typeICalculation, expectedStatuses := [.paperDerivation] },
   { claim := .typeISpinorOpen, expectedStatuses := [.openObligation] },
   { claim := .typeIE8Open, expectedStatuses := [.openObligation] },
   { claim := .typeIResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .conjecture, .openObligation] },
   { claim := .scopeAssessment, expectedStatuses := [.openObligation] },
   { claim := .completeResult, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .conjecture,
       .authorExpectation, .interpretiveInference, .openObligation, .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .typeIIBDuality, expectedRoutes := [] },
   { route := .ramondRamondChargeProvenance, expectedRoutes := [] },
   { route := .ramondRamondTower, expectedRoutes := [.ramondRamondChargeProvenance] },
   { route := .strongCouplingSpectrum, expectedRoutes := [.ramondRamondTower] },
   { route := .kaluzaKleinIdentification, expectedRoutes := [.ramondRamondTower, .strongCouplingSpectrum] },
   { route := .strongCouplingRadius, expectedRoutes := [.kaluzaKleinIdentification] },
   { route := .lowerDimensionalUDuality, expectedRoutes := [.typeIIBDuality, .strongCouplingRadius] },
   { route := .moduliInfinityReduction, expectedRoutes := [.lowerDimensionalUDuality] },
   { route := .sevenDimensionalTypeII, expectedRoutes := [.moduliInfinityReduction] },
   { route := .partiallySaturatedStates, expectedRoutes := [.sevenDimensionalTypeII] },
   { route := .lowerDimensionalTypeII, expectedRoutes := [.moduliInfinityReduction, .sevenDimensionalTypeII, .partiallySaturatedStates] },
   { route := .heteroticFivePuzzle, expectedRoutes := [] },
   { route := .sixDimensionalStringDuality, expectedRoutes := [] },
   { route := .heteroticFiveScaling, expectedRoutes := [.heteroticFivePuzzle, .sixDimensionalStringDuality] },
   { route := .heteroticFiveStateMatching, expectedRoutes := [.heteroticFiveScaling] },
   { route := .heteroticFiveResolution, expectedRoutes := [.heteroticFiveScaling, .heteroticFiveStateMatching] },
   { route := .fourDimensionalSDuality, expectedRoutes := [.sixDimensionalStringDuality] },
   { route := .enhancedGaugeSymmetry, expectedRoutes := [.sixDimensionalStringDuality] },
   { route := .heteroticSevenProposal, expectedRoutes := [] },
   { route := .heteroticSevenLimit, expectedRoutes := [.sixDimensionalStringDuality, .strongCouplingRadius, .heteroticSevenProposal] },
   { route := .heteroticTypeIProposal, expectedRoutes := [] },
   { route := .scope, expectedRoutes := [] },
   { route := .completeAssessment, expectedRoutes := [.typeIIBDuality, .ramondRamondChargeProvenance, .ramondRamondTower,
       .strongCouplingSpectrum, .kaluzaKleinIdentification, .strongCouplingRadius,
       .lowerDimensionalUDuality, .moduliInfinityReduction, .sevenDimensionalTypeII,
       .partiallySaturatedStates, .lowerDimensionalTypeII, .heteroticFivePuzzle,
       .sixDimensionalStringDuality, .heteroticFiveScaling,
       .heteroticFiveStateMatching, .heteroticFiveResolution,
       .fourDimensionalSDuality, .enhancedGaugeSymmetry, .heteroticSevenProposal,
       .heteroticSevenLimit, .heteroticTypeIProposal, .scope] }]

inductive BoundaryId where
  | namedRRTowerNotPrintedMassFormula
  | protectedTowerNotKaluzaKleinIdentity
  | vacuousTowerContractsNotElevenDimensionalOrigin
  | towerIdentityNotDecompactification
  | radiusPowerLawNotPrintedWeylMassChain
  | actionMatchingNotQuantumDuality
  | enhancementLocusNotMasslessMechanism
  | BPSClassificationNotCompleteNonBPSDynamics
  | so32TypeIProposalNotE8Dual
  | continuousSupergravitySymmetryNotDiscreteStringDuality
  | centralChargeBoundNotChargedBPSState
  | protectedBPSMassNotDynamicalScale
  | fullySaturatedClassificationNotPartialStates
  | largeDualCircleNotAllScaleWeakCoupling
  | matchingModuliNotThreeChargeSectors
  | actionScalingNotOrderedSevenDimensionalLimit
  | heteroticTypeIActionNotMissingSpinors
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedRRTowerNotPrintedMassFormula =>
      PaperFidelity.Separates
        (NamedProtectedRRTowerOutputAt wrongNamedRRBPSMassFormulaReadout)
        (wrongNamedRRBPSMassFormulaReadout.SourceFormulaAt)
  | .protectedTowerNotKaluzaKleinIdentity =>
      PaperFidelity.Separates
        (protectedTower protectedRRTowerWithoutKaluzaKleinIdentity)
        (higherDimensionalIdentity protectedRRTowerWithoutKaluzaKleinIdentity)
  | .vacuousTowerContractsNotElevenDimensionalOrigin =>
      PaperFidelity.Separates
        (testKaluzaKleinTowerMatchingCalculation failedWittenTowerRoute ∧ testKaluzaKleinStateIdentificationBridge failedWittenTowerRoute ∧ testElevenDimensionalOriginInterpretationBridge failedWittenTowerRoute)
        (testSupportedElevenDimensionalTowerOrigin failedWittenTowerRoute)
  | .towerIdentityNotDecompactification =>
      PaperFidelity.Separates
        (towerIdentity matchedTowerWithBoundedRadius)
        (decompactification matchedTowerWithBoundedRadius)
  | .radiusPowerLawNotPrintedWeylMassChain =>
      PaperFidelity.Separates
        (retainsRadiusPowerLaw wrongMassScaleRadiusModel)
        (retainsWeylAndMassFormulaChain wrongMassScaleRadiusModel)
  | .actionMatchingNotQuantumDuality =>
      PaperFidelity.Separates
        (lowEnergyActionMatch matchedActionWithoutQuantumDuality)
        (exactDuality matchedActionWithoutQuantumDuality)
  | .enhancementLocusNotMasslessMechanism =>
      PaperFidelity.Separates
        (matchedEnhancedGaugeLocus matchedLocusWithoutMasslessStates)
        (microscopicMasslessMechanism matchedLocusWithoutMasslessStates)
  | .BPSClassificationNotCompleteNonBPSDynamics =>
      PaperFidelity.Separates
        (bpsDegenerationClassification bpsClassificationWithoutNonBpsDynamics)
        (completeNonBpsDynamics bpsClassificationWithoutNonBpsDynamics)
  | .so32TypeIProposalNotE8Dual =>
      PaperFidelity.Separates
        (so32TypeIProposal so32ProposalWithoutE8xE8Dual)
        (e8xE8TenDimensionalProposal so32ProposalWithoutE8xE8Dual)
  | .continuousSupergravitySymmetryNotDiscreteStringDuality =>
      PaperFidelity.Separates
        (continuousSupergravitySymmetry continuousSymmetryWithoutChargeLattice)
        (exactDiscreteStringSymmetry continuousSymmetryWithoutChargeLattice)
  | .centralChargeBoundNotChargedBPSState =>
      PaperFidelity.Separates
        (centralChargeBoundAvailable centralChargeBoundWithoutSaturatedState)
        (chargedBPSStateExists centralChargeBoundWithoutSaturatedState)
  | .protectedBPSMassNotDynamicalScale =>
      PaperFidelity.Separates
        (protectedBPSClassification protectedMassAboveDynamicalScale)
        (smallestMassControlsDynamics protectedMassAboveDynamicalScale)
  | .fullySaturatedClassificationNotPartialStates =>
      PaperFidelity.Separates
        (fullyBPSLimitClassified fullySaturatedWithoutPartialClassification)
        (partiallySaturatedLimitClassified fullySaturatedWithoutPartialClassification)
  | .largeDualCircleNotAllScaleWeakCoupling =>
      PaperFidelity.Separates
        (largeDualCircle largeCircleWithStrongUltraviolet)
        (weakAtEveryLengthScale largeCircleWithStrongUltraviolet)
  | .matchingModuliNotThreeChargeSectors =>
      PaperFidelity.Separates
        (moduliSpacesMatch matchedModuliWithoutThreeChargeSectors)
        (threeChargeSectorsMapped matchedModuliWithoutThreeChargeSectors)
  | .actionScalingNotOrderedSevenDimensionalLimit =>
      PaperFidelity.Separates
        (sevenDimensionalActionScales actionScalingWithoutOrderedSevenLimit)
        (orderedSevenDimensionalLimitDerived actionScalingWithoutOrderedSevenLimit)
  | .heteroticTypeIActionNotMissingSpinors =>
      PaperFidelity.Separates
        (heteroticTypeIActionsMatch matchedActionsWithMissingTypeISpinors)
        (missingTypeISpinorsAccountedFor matchedActionsWithMissingTypeISpinors)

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
  | namedRRTowerNotPrintedMassFormula =>
      exact named_protected_rr_tower_output_does_not_supply_bps_mass_formulae
  | protectedTowerNotKaluzaKleinIdentity =>
      exact protected_mass_tower_does_not_identify_kaluza_klein_states
  | vacuousTowerContractsNotElevenDimensionalOrigin =>
      exact by have w := vacuous_witten_tower_contracts_do_not_establish_origin; exact ⟨⟨w.1, w.2.1, w.2.2.1⟩, w.2.2.2⟩
  | towerIdentityNotDecompactification =>
      exact tower_identity_does_not_supply_the_coupling_radius_limit
  | radiusPowerLawNotPrintedWeylMassChain =>
      exact radius_power_law_does_not_supply_weyl_and_mass_formula_chain
  | actionMatchingNotQuantumDuality =>
      exact low_energy_action_matching_does_not_prove_quantum_duality
  | enhancementLocusNotMasslessMechanism =>
      exact matched_enhancement_locus_does_not_supply_the_massless_state_mechanism
  | BPSClassificationNotCompleteNonBPSDynamics =>
      exact bps_degenerations_do_not_determine_the_complete_non_bps_theory
  | so32TypeIProposalNotE8Dual =>
      exact the_so32_type_i_proposal_does_not_supply_an_e8xE8_dual
  | continuousSupergravitySymmetryNotDiscreteStringDuality =>
      exact continuous_supergravity_symmetry_does_not_supply_exact_string_duality
  | centralChargeBoundNotChargedBPSState =>
      exact a_central_charge_bound_does_not_supply_a_charged_bps_state
  | protectedBPSMassNotDynamicalScale =>
      exact protected_bps_masses_do_not_supply_the_dynamical_scale_assumption
  | fullySaturatedClassificationNotPartialStates =>
      exact fully_bps_degenerations_do_not_determine_partially_saturated_states
  | largeDualCircleNotAllScaleWeakCoupling =>
      exact a_large_dual_circle_does_not_imply_weak_coupling_at_all_scales
  | matchingModuliNotThreeChargeSectors =>
      exact matching_moduli_spaces_do_not_map_the_three_charge_sectors
  | actionScalingNotOrderedSevenDimensionalLimit =>
      exact action_scaling_does_not_supply_the_ordered_seven_dimensional_limit
  | heteroticTypeIActionNotMissingSpinors =>
      exact heterotic_type_i_action_matching_does_not_supply_missing_spinor_states

theorem fidelity_certificate
    (context : SemanticContext)
    (typeIIBDuality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .typeIIBDuality)
    (ramondRamondChargeProvenance : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ramondRamondChargeProvenance)
    (ramondRamondTower : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ramondRamondTower)
    (strongCouplingSpectrum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .strongCouplingSpectrum)
    (kaluzaKleinIdentification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kaluzaKleinIdentification)
    (strongCouplingRadius : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .strongCouplingRadius)
    (lowerDimensionalUDuality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowerDimensionalUDuality)
    (moduliInfinityReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .moduliInfinityReduction)
    (sevenDimensionalTypeII : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sevenDimensionalTypeII)
    (partiallySaturatedStates : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .partiallySaturatedStates)
    (lowerDimensionalTypeII : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowerDimensionalTypeII)
    (heteroticFivePuzzle : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticFivePuzzle)
    (sixDimensionalStringDuality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sixDimensionalStringDuality)
    (heteroticFiveScaling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticFiveScaling)
    (heteroticFiveStateMatching : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticFiveStateMatching)
    (heteroticFiveResolution : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticFiveResolution)
    (fourDimensionalSDuality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fourDimensionalSDuality)
    (enhancedGaugeSymmetry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .enhancedGaugeSymmetry)
    (heteroticSevenProposal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticSevenProposal)
    (heteroticSevenLimit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticSevenLimit)
    (heteroticTypeIProposal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticTypeIProposal)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | typeIIBDuality => exact typeIIBDuality
  | ramondRamondChargeProvenance => exact ramondRamondChargeProvenance
  | ramondRamondTower => exact ramondRamondTower
  | strongCouplingSpectrum => exact strongCouplingSpectrum
  | kaluzaKleinIdentification => exact kaluzaKleinIdentification
  | strongCouplingRadius => exact strongCouplingRadius
  | lowerDimensionalUDuality => exact lowerDimensionalUDuality
  | moduliInfinityReduction => exact moduliInfinityReduction
  | sevenDimensionalTypeII => exact sevenDimensionalTypeII
  | partiallySaturatedStates => exact partiallySaturatedStates
  | lowerDimensionalTypeII => exact lowerDimensionalTypeII
  | heteroticFivePuzzle => exact heteroticFivePuzzle
  | sixDimensionalStringDuality => exact sixDimensionalStringDuality
  | heteroticFiveScaling => exact heteroticFiveScaling
  | heteroticFiveStateMatching => exact heteroticFiveStateMatching
  | heteroticFiveResolution => exact heteroticFiveResolution
  | fourDimensionalSDuality => exact fourDimensionalSDuality
  | enhancedGaugeSymmetry => exact enhancedGaugeSymmetry
  | heteroticSevenProposal => exact heteroticSevenProposal
  | heteroticSevenLimit => exact heteroticSevenLimit
  | heteroticTypeIProposal => exact heteroticTypeIProposal
  | scope => exact scope
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.WittenStringDynamics1995
