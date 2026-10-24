import PhysicsLogic.Papers.Mayer1949.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Mayer's 1949 Nuclear Shell Model

The reviewed ledgers preserve odd-nucleus spin evidence, qualified
spin-orbit level ordering and filling, Table I capacities, explicitly
incomplete isotope evidence, and shell-end isomerism and parity premises.
The neighboring letter's open theory discussion is not a Mayer premise or
conclusion. The finite energy countermodel below is an independent diagnostic,
not a claim that Mayer stated a nonzero many-body correction.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Mayer1949

open PhysicsLogic.Logic

namespace Fidelity

def spinMomentEvidenceDependencySteps : List StepId :=
  [.deriveSpinResult, .stateSpinSetup, .supplySpinCalculation]

def spinOrbitLevelOrderingDependencySteps : List StepId :=
  [.deriveLevelResult, .stateShellSetup, .supplyLevelCalculation]

def physicalBindingEnergyOrderingDependencySteps : List StepId :=
  [.deriveBindingEnergyOrder, .deriveLevelResult,
    .stateShellSetup, .supplyLevelCalculation]

def qualifiedShellClosureDependencySteps : List StepId :=
  [.deriveShellResult, .stateShellSetup, .stateTableOrderQualification,
    .deriveLevelResult, .supplyLevelCalculation,
    .deriveBindingEnergyOrder,
    .supplyFillingCalculation]

def tableOneCapacityFormulaDependencySteps : List StepId :=
  [.retainTableOneHighJCapacityFormulae, .deriveShellResult,
    .stateShellSetup, .stateTableOrderQualification, .deriveLevelResult,
    .supplyLevelCalculation, .deriveBindingEnergyOrder,
    .supplyFillingCalculation]

def qualifiedOrderingEvidenceDependencySteps : List StepId :=
  [.deriveOrderingQualificationEvidence, .assembleEmpiricalSetup,
    .deriveShellResult, .stateShellSetup, .stateTableOrderQualification,
    .deriveLevelResult, .supplyLevelCalculation,
    .deriveBindingEnergyOrder,
    .supplyFillingCalculation, .stateObservedStability,
    .supplyOrderingQualificationCalculation]

def qualifiedIsotopeAgreementDependencySteps : List StepId :=
  [.deriveEmpiricalResult, .assembleEmpiricalSetup, .deriveShellResult,
    .stateShellSetup, .stateTableOrderQualification, .deriveLevelResult,
    .supplyLevelCalculation, .deriveBindingEnergyOrder,
    .supplyFillingCalculation,
    .stateObservedStability, .stateDataScopeQualification,
    .supplyIsotopeCalculation, .deriveOrderingQualificationEvidence,
    .supplyOrderingQualificationCalculation]

def completeScopedShellModelDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveSpinResult, .stateSpinSetup,
    .supplySpinCalculation, .deriveShellResult, .stateShellSetup,
    .stateTableOrderQualification, .deriveLevelResult,
    .supplyLevelCalculation, .deriveBindingEnergyOrder,
    .supplyFillingCalculation,
    .deriveEmpiricalResult, .assembleEmpiricalSetup,
    .stateObservedStability, .stateDataScopeQualification,
    .supplyIsotopeCalculation, .deriveOrderingQualificationEvidence,
    .supplyOrderingQualificationCalculation,
    .supplyInterpretationScopeCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .spinResult,
     expectedSteps := spinMomentEvidenceDependencySteps },
   { claim := .levelResult,
     expectedSteps := spinOrbitLevelOrderingDependencySteps },
   { claim := .bindingEnergyOrder,
     expectedSteps := physicalBindingEnergyOrderingDependencySteps },
   { claim := .shellResult,
     expectedSteps := qualifiedShellClosureDependencySteps },
   { claim := .tableOneCapacityFormulae,
     expectedSteps := tableOneCapacityFormulaDependencySteps },
   { claim := .orderingQualificationEvidence,
     expectedSteps := qualifiedOrderingEvidenceDependencySteps },
   { claim := .empiricalResult,
     expectedSteps := qualifiedIsotopeAgreementDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedShellModelDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .spinResult,
     expectedStatuses :=
       [.interpretiveInference, .physicalPrinciple, .paperDerivation] },
   { claim := .levelResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .bindingEnergyOrder,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .shellResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .tableOneCapacityFormulae,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .orderingQualificationEvidence,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation,
         .physicalPrinciple] },
   { claim := .empiricalResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation,
         .controlledApproximation, .physicalPrinciple] },
   { claim := .completeResult,
     expectedStatuses :=
       [.interpretiveInference, .physicalPrinciple, .paperDerivation,
         .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .spinMomentEvidence, expectedRoutes := [] },
   { route := .spinOrbitShellClosure, expectedRoutes := [] },
   { route := .isotopeAssessment,
     expectedRoutes := [.spinOrbitShellClosure] },
   { route := .qualifiedConclusion,
     expectedRoutes := [.spinMomentEvidence, .spinOrbitShellClosure,
       .isotopeAssessment] }]

inductive BoundaryId where
  | higherJQuantumNumbersNotBindingEnergyOrder
  | positiveHigherJPreferenceNotIncreasingSpinOrbitSplitting
  | namedTableStateCountNotTwiceJCapacityFormula
  | namedSpinOrbitPartnersNotSpinHalfJRule
  | orderedFillingNotDisplayedShellPattern
  | observedMagicNumbersNotWithinShellLevelOrdering
  | calculatedClosuresNotExactWithinShellOrder
  | manyFittedAssignmentsNotExactManyBodyModel
  | absentReportedTailExceptionsNotCompleteTailData
  | spinOrbitLevelBreakNotShellEndIsomerism
  | increasingGapsNotGrowingCouplingMagnitudes
  | nonzeroFSplittingNotTwentyEightFilling
  | manganeseSpinNotUniqueOrbitalAssignment
  | cobaltSpinAgreementNotExpectedOrbital
  | europiumSpinAgreementNotExpectedOrbital
  | doubtfulMolybdenumReportNotConfirmedException
deriving DecidableEq, Repr

open ShellFramework.Countermodels
open ShellFramework.Countermodels.InteractionControls

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .higherJQuantumNumbersNotBindingEnergyOrder =>
      PaperFidelity.Separates
        (fPFragment 1).fDoublet.PhysicalPartners
        (-(fPFragment 1).fDoublet.lowerEnergy < -(fPFragment 1).fDoublet.higherEnergy)
  | .positiveHigherJPreferenceNotIncreasingSpinOrbitSplitting =>
      PaperFidelity.Separates
        (strongF.higherEnergy < strongF.lowerEnergy ∧ weakG.higherEnergy < weakG.lowerEnergy)
        (gap strongF < gap weakG)
  | .namedTableStateCountNotTwiceJCapacityFormula =>
      PaperFidelity.Separates
        (hasNamedTableOneStateCount wrongNamedTableOneCapacity)
        (realizesTwiceJCapacityFormula wrongNamedTableOneCapacity)
  | .namedSpinOrbitPartnersNotSpinHalfJRule =>
      PaperFidelity.Separates
        (realizesTwiceJCapacityFormula
          { orbitalAngularMomentum := 3, twiceJ := 6, stateCount := 7 })
        (PhysicsLogic.Framework.SpinHalfOrbitalPartnerRule 6 3)
  | .orderedFillingNotDisplayedShellPattern =>
      PaperFidelity.Separates
        (hasOrderedMayerFilling unassembledMayerFilling)
        (hasAssembledMayerPattern unassembledMayerFilling)
  | .observedMagicNumbersNotWithinShellLevelOrdering =>
      PaperFidelity.Separates
        (hasObservedHigherClosures unassembledMayerFilling)
        (hasFavoredWithinShellOrder unassembledMayerFilling)
  | .calculatedClosuresNotExactWithinShellOrder =>
      PaperFidelity.Separates
        (hasAssembledMayerPattern calculatedClosuresWithUnfixedTableOrder)
        (hasFavoredWithinShellOrder calculatedClosuresWithUnfixedTableOrder)
  | .manyFittedAssignmentsNotExactManyBodyModel =>
      PaperFidelity.Separates
        (fitsManyKnownAssignments limitedMayerEvidenceScope)
        (hasExactParticleModel limitedMayerEvidenceScope)
  | .absentReportedTailExceptionsNotCompleteTailData =>
      PaperFidelity.Separates
        (reportsNoTailExceptions limitedMayerEvidenceScope)
        (hasCompleteTailData limitedMayerEvidenceScope)
  | .spinOrbitLevelBreakNotShellEndIsomerism =>
      PaperFidelity.Separates
        (hasSpinOrbitLevelBreak isolatedMayerLevelBreak)
        (hasShellEndIsomerismPremises isolatedMayerLevelBreak)
  | .increasingGapsNotGrowingCouplingMagnitudes =>
      PaperFidelity.Separates
        (gap (constantCoupling 3) < gap (constantCoupling 4) ∧
          gap (constantCoupling 4) < gap (constantCoupling 5) ∧
            gap (constantCoupling 5) < gap (constantCoupling 6))
        (|(constantCoupling 3).coefficient| < |(constantCoupling 4).coefficient|)
  | .nonzeroFSplittingNotTwentyEightFilling =>
      PaperFidelity.Separates
        (fPFragment 1).fDoublet.NonvacuousSpinOrbitDoublet
        ((fPFragment 1).occupation 1 = 28)
  | .manganeseSpinNotUniqueOrbitalAssignment =>
      PaperFidelity.Separates
        (SpinMomentRecord.manganese55Report.AllowsSpinHalfOrbital 3)
        (SpinMomentRecord.manganese55Report.DeterminesSpinHalfOrbital 3)
  | .cobaltSpinAgreementNotExpectedOrbital =>
      PaperFidelity.Separates
        (SpinMomentRecord.cobalt59Report.twiceNuclearSpin = 7 ∧
          PhysicsLogic.Framework.SpinHalfOrbitalPartnerRule 7 3 ∧
            SpinMomentRecord.cobalt59Report.AllowsSpinHalfOrbital 4)
        (SpinMomentRecord.cobalt59Report.AllowsSpinHalfOrbital 3)
  | .europiumSpinAgreementNotExpectedOrbital =>
      PaperFidelity.Separates
        (SpinMomentRecord.europium153Report.twiceNuclearSpin = 5 ∧
          PhysicsLogic.Framework.SpinHalfOrbitalPartnerRule 5 2 ∧
            SpinMomentRecord.europium153Report.AllowsSpinHalfOrbital 3)
        (SpinMomentRecord.europium153Report.AllowsSpinHalfOrbital 2)
  | .doubtfulMolybdenumReportNotConfirmedException =>
      PaperFidelity.Separates
        (SpinMomentRecord.molybdenum95Report.HasReportedSpinDiscrepancy 5)
        (SpinMomentRecord.molybdenum95Report.HasConfirmedSpinDiscrepancy 5)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | higherJQuantumNumbersNotBindingEnergyOrder =>
      exact reversing_the_interaction_preserves_labels_but_not_binding_order
  | positiveHigherJPreferenceNotIncreasingSpinOrbitSplitting =>
      exact actual_higher_j_preferences_do_not_supply_increasing_splittings
  | namedTableStateCountNotTwiceJCapacityFormula =>
      exact named_table_one_state_count_does_not_supply_twice_j_capacity_formula
  | namedSpinOrbitPartnersNotSpinHalfJRule =>
      exact named_spin_orbit_partners_do_not_supply_the_j_rule
  | orderedFillingNotDisplayedShellPattern =>
      exact ordered_filling_without_assembly_does_not_supply_a_displayed_pattern
  | observedMagicNumbersNotWithinShellLevelOrdering =>
      exact observed_magic_numbers_do_not_supply_a_level_ordering
  | calculatedClosuresNotExactWithinShellOrder =>
      exact calculated_shell_closures_do_not_fix_exact_within_shell_table_order
  | manyFittedAssignmentsNotExactManyBodyModel =>
      exact a_shell_assignment_can_fit_many_data_without_being_exact
  | absentReportedTailExceptionsNotCompleteTailData =>
      exact no_reported_exceptions_beyond_eighty_three_do_not_supply_complete_tail_data
  | spinOrbitLevelBreakNotShellEndIsomerism =>
      exact a_spin_orbit_level_break_does_not_explain_isomerism_without_adjacency
  | increasingGapsNotGrowingCouplingMagnitudes =>
      exact increasing_splittings_do_not_require_increasing_coupling_magnitudes
  | nonzeroFSplittingNotTwentyEightFilling =>
      exact a_nonzero_f_splitting_does_not_supply_the_twenty_eight_closure
  | manganeseSpinNotUniqueOrbitalAssignment =>
      exact SpinMomentRecord.manganese_spin_does_not_establish_an_f_five_half_assignment
  | cobaltSpinAgreementNotExpectedOrbital =>
      obtain ⟨spin, rule, allowed, excluded⟩ :=
        SpinMomentRecord.cobalt_spin_agreement_does_not_supply_the_expected_f_orbital
      exact ⟨⟨spin, rule, allowed⟩, excluded⟩
  | europiumSpinAgreementNotExpectedOrbital =>
      obtain ⟨spin, rule, allowed, excluded⟩ :=
        SpinMomentRecord.europium_spin_agreement_does_not_supply_the_expected_d_orbital
      exact ⟨⟨spin, rule, allowed⟩, excluded⟩
  | doubtfulMolybdenumReportNotConfirmedException =>
      exact SpinMomentRecord.doubtful_molybdenum_spin_is_not_a_confirmed_assignment_exception

theorem fidelity_certificate
    {T : MayerTypes}
    (context : SemanticContext T)
    (spin : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinMomentEvidence)
    (closure : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinOrbitShellClosure)
    (isotopes : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .isotopeAssessment)
    (qualified : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedConclusion) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | spinMomentEvidence => exact spin
  | spinOrbitShellClosure => exact closure
  | isotopeAssessment => exact isotopes
  | qualifiedConclusion => exact qualified

end Fidelity

end PhysicsLogic.Papers.Mayer1949
