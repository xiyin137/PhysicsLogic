import PhysicsLogic.Papers.HaxelJensenSuess1949.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for the 1949 Haxel-Jensen-Suess Shell Model

The printed oscillator table, selected spin-orbit reordering, assembled
magic-number pattern, empirical comparison, and qualified schematic
one-particle potential remain logically independent ingredients.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HaxelJensenSuess1949

open PhysicsLogic.Logic

namespace Fidelity

def spinOrbitClassificationDependencySteps : List StepId :=
  [.deriveClassificationResult, .stateClassificationSetup,
    .supplyOscillatorTableCalculation, .supplyClassificationCalculation]

def physicalSuccessorEnergyPlacementDependencySteps : List StepId :=
  [.deriveHighJEnergyPlacement] ++ spinOrbitClassificationDependencySteps ++
    [.supplyClosureCalculation]

def assembledMagicClosuresDependencySteps : List StepId :=
  [.deriveClosureResult] ++ spinOrbitClassificationDependencySteps ++
    [.deriveHighJEnergyPlacement, .supplyClosureCalculation]

def qualifiedShellArgumentDependencySteps : List StepId :=
  [.deriveCompleteResult] ++ assembledMagicClosuresDependencySteps ++
    [.stateAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .classificationSetup,
     expectedSteps := [.stateClassificationSetup] },
   { claim := .oscillatorTable,
     expectedSteps := [.supplyOscillatorTableCalculation] },
   { claim := .classificationCalculation,
     expectedSteps := [.supplyClassificationCalculation] },
   { claim := .classificationResult,
     expectedSteps := spinOrbitClassificationDependencySteps },
   { claim := .closureCalculation,
     expectedSteps := [.supplyClosureCalculation] },
   { claim := .highJEnergyPlacement,
     expectedSteps := physicalSuccessorEnergyPlacementDependencySteps },
   { claim := .closureResult,
     expectedSteps := assembledMagicClosuresDependencySteps },
   { claim := .assessment, expectedSteps := [.stateAssessment] },
   { claim := .completeResult,
     expectedSteps := qualifiedShellArgumentDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .classificationSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .oscillatorTable,
     expectedStatuses := [.paperDerivation] },
   { claim := .classificationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .classificationResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .closureCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .highJEnergyPlacement,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .closureResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .assessment, expectedStatuses := [.openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .levelClassification, expectedRoutes := [] },
   { route := .magicClosures, expectedRoutes := [.levelClassification] },
   { route := .qualifiedAssessment, expectedRoutes := [.magicClosures] }]

inductive BoundaryId where
  | successiveGroupLabelsNotPhysicalHighJEnergyPlacement
  | oscillatorMultiplicityNotSpinOrbitReordering
  | sourceShellLabelNotZeroBasedExcitation
  | sourceShellLabelNotZeroBasedSpatialDegeneracy
  | sourceShellLabelNotZeroBasedOrbitalParity
  | printedGroundCoordinatesNotPhysicalGroundOccupations
  | physicalGroundOccupationsNotPrintedSourceCoordinates
  | physicalCartesianAssignmentNotCompleteOccupationSpectrum
  | completeCartesianOccupationSetNotFalseSpatialCount
  | printedGroundShellLabelNotThreePhysicalGroundStates
  | printedGroupOccupancyNotTwoNucleonSpinStates
  | printedGroupOccupancyNotSpinDoubledCounting
  | twoSpinStatesNotThreeDimensionalSpatialDegeneracy
  | spinDoubledGroupOccupancyNotCumulativeFilling
  | cumulativeArithmeticNotActualPredecessorGroup
  | markedJAssignmentNotTwoJPlusOneCapacity
  | markedJCapacityNotCompletedMagicClosure
  | namedJMultiplicityNotSpinOrbitQuantumNumber
  | oscillatorLabelNotThreeCoordinateQuantumNumber
  | selectedClosedShellNotAssembledMagicPattern
  | selectedClosedShellNotEmpiricalAgreement
  | schematicPotentialNotExactManyBodyDerivation
  | structuralExplanationNotEmpiricalAgreement
  | structuralExplanationNotExactManyBodyDerivation
  | assignedEnergyBoundsNotActualLowerPartnerLocation
  | negativeCouplingNotHighJIsolation
  | fourteenStateCapacityNotFourteenStateFilling
deriving DecidableEq, Repr

open ShellFramework.Countermodels
open ShellFramework.Countermodels.InteractionControls

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .successiveGroupLabelsNotPhysicalHighJEnergyPlacement =>
      PaperFidelity.Separates
        (hasSuccessiveOscillatorGroupLabels
          correctlyLabeledUnshiftedHighJEnergyReadout)
        (hasPhysicalMarkedHighJEnergyPlacement
          correctlyLabeledUnshiftedHighJEnergyReadout)
  | .oscillatorMultiplicityNotSpinOrbitReordering =>
      PaperFidelity.Separates
        (hasPrintedOscillatorMultiplicity hjsMultiplicityWithoutReordering)
        (hasMarkedHighJReordering hjsMultiplicityWithoutReordering)
  | .sourceShellLabelNotZeroBasedExcitation =>
      PaperFidelity.Separates
        (sourceShellLabelMistakenForZeroBasedExcitation.HasPrintedFourthGroupLabelAt ∧
          sourceShellLabelMistakenForZeroBasedExcitation.HasPrintedFourthGroupOccupancyAt ∧
            sourceShellLabelMistakenForZeroBasedExcitation.HasThreeDimensionalSpatialDegeneracyAt)
        sourceShellLabelMistakenForZeroBasedExcitation.HasZeroBasedExcitationShiftAt
  | .sourceShellLabelNotZeroBasedSpatialDegeneracy =>
      PaperFidelity.Separates
        (sourceShellLabelMistakenForZeroBasedExcitation.HasPrintedFourthGroupLabelAt ∧
          sourceShellLabelMistakenForZeroBasedExcitation.HasPrintedFourthGroupOccupancyAt ∧
            sourceShellLabelMistakenForZeroBasedExcitation.HasThreeDimensionalSpatialDegeneracyAt)
        sourceShellLabelMistakenForZeroBasedExcitation.HasZeroBasedSpatialDegeneracyAt
  | .sourceShellLabelNotZeroBasedOrbitalParity =>
      PaperFidelity.Separates
        (sourceShellLabelMistakenForZeroBasedExcitation.HasPrintedFourthGroupLabelAt ∧
          sourceShellLabelMistakenForZeroBasedExcitation.HasMarkedFOrbitalAssignmentAt)
        sourceShellLabelMistakenForZeroBasedExcitation.HasZeroBasedOrbitalParityAt
  | .printedGroundCoordinatesNotPhysicalGroundOccupations =>
      PaperFidelity.Separates
        (printedGroundCoordinatesMistakenForPhysicalOccupations.SourcePrintedCoordinateEquationAt ∧
          printedGroundCoordinatesMistakenForPhysicalOccupations.OneBasedSourceShellOffsetAt ∧
            printedGroundCoordinatesMistakenForPhysicalOccupations.CompletePhysicalOccupationSpectrumAt)
        printedGroundCoordinatesMistakenForPhysicalOccupations.PhysicalCartesianExcitationAt
  | .physicalGroundOccupationsNotPrintedSourceCoordinates =>
      PaperFidelity.Separates
        (physicalGroundOccupationsMistakenForPrintedCoordinates.PhysicalCartesianExcitationAt ∧
          physicalGroundOccupationsMistakenForPrintedCoordinates.OneBasedSourceShellOffsetAt ∧
            physicalGroundOccupationsMistakenForPrintedCoordinates.CompletePhysicalOccupationSpectrumAt)
        physicalGroundOccupationsMistakenForPrintedCoordinates.SourcePrintedCoordinateEquationAt
  | .physicalCartesianAssignmentNotCompleteOccupationSpectrum =>
      PaperFidelity.Separates
        (fourthShellWithMissingCartesianOccupation.SourcePrintedCoordinateEquationAt ∧
          fourthShellWithMissingCartesianOccupation.PhysicalCartesianExcitationAt ∧
            fourthShellWithMissingCartesianOccupation.OneBasedSourceShellOffsetAt ∧
              fourthShellWithMissingCartesianOccupation.SelectedPhysicalOccupationOccursAt ∧
                fourthShellWithMissingCartesianOccupation.spatialMultiplicity = 10)
        fourthShellWithMissingCartesianOccupation.CompletePhysicalOccupationSpectrumAt
  | .completeCartesianOccupationSetNotFalseSpatialCount =>
      PaperFidelity.Separates
        ((∀ occupations,
            occupations ∈ fourthShellWithIncorrectSpatialMultiplicity.physicalOccupationStates ↔
              ShellFramework.PhysicalCartesianExcitationIsOccupationSum
                fourthShellWithIncorrectSpatialMultiplicity.zeroBasedExcitation
                  occupations) ∧
          fourthShellWithIncorrectSpatialMultiplicity.SourcePrintedCoordinateEquationAt ∧
            fourthShellWithIncorrectSpatialMultiplicity.PhysicalCartesianExcitationAt)
        fourthShellWithIncorrectSpatialMultiplicity.CompletePhysicalOccupationSpectrumAt
  | .printedGroundShellLabelNotThreePhysicalGroundStates =>
      PaperFidelity.Separates
        (printedGroundLabelMisreadAsThreePhysicalGroundStates.SourcePrintedCoordinateEquationAt ∧
          printedGroundLabelMisreadAsThreePhysicalGroundStates.PhysicalCartesianExcitationAt ∧
            printedGroundLabelMisreadAsThreePhysicalGroundStates.OneBasedSourceShellOffsetAt ∧
              printedGroundLabelMisreadAsThreePhysicalGroundStates.physicalOccupationStates.card = 3)
        printedGroundLabelMisreadAsThreePhysicalGroundStates.CompletePhysicalOccupationSpectrumAt
  | .printedGroupOccupancyNotTwoNucleonSpinStates =>
      PaperFidelity.Separates
        (printedOccupancyWithoutTwoSpinStates.HasPrintedFourthGroupLabelAt ∧
          printedOccupancyWithoutTwoSpinStates.HasPrintedFourthGroupOccupancyAt ∧
            printedOccupancyWithoutTwoSpinStates.HasThreeDimensionalSpatialDegeneracyAt)
        printedOccupancyWithoutTwoSpinStates.HasTwoNucleonSpinStatesAt
  | .printedGroupOccupancyNotSpinDoubledCounting =>
      PaperFidelity.Separates
        (printedOccupancyWithoutTwoSpinStates.HasPrintedFourthGroupLabelAt ∧
          printedOccupancyWithoutTwoSpinStates.HasPrintedFourthGroupOccupancyAt ∧
            printedOccupancyWithoutTwoSpinStates.HasThreeDimensionalSpatialDegeneracyAt)
        printedOccupancyWithoutTwoSpinStates.HasSpinDoubledGroupOccupancyAt
  | .twoSpinStatesNotThreeDimensionalSpatialDegeneracy =>
      PaperFidelity.Separates
        (spinStatesWithoutCorrectSpatialDegeneracy.HasPrintedFourthGroupLabelAt ∧
          spinStatesWithoutCorrectSpatialDegeneracy.HasTwoNucleonSpinStatesAt ∧
            spinStatesWithoutCorrectSpatialDegeneracy.HasPrintedFourthGroupOccupancyAt)
        spinStatesWithoutCorrectSpatialDegeneracy.HasThreeDimensionalSpatialDegeneracyAt
  | .spinDoubledGroupOccupancyNotCumulativeFilling =>
      PaperFidelity.Separates
        (correctGroupOccupancyWithoutCumulativeAddition.HasThreeDimensionalSpatialDegeneracyAt ∧
          correctGroupOccupancyWithoutCumulativeAddition.HasTwoNucleonSpinStatesAt ∧
            correctGroupOccupancyWithoutCumulativeAddition.HasSpinDoubledGroupOccupancyAt ∧
              correctGroupOccupancyWithoutCumulativeAddition.HasSuccessivePhysicalPredecessorAt)
        correctGroupOccupancyWithoutCumulativeAddition.HasCumulativeShellAdditionAt
  | .cumulativeArithmeticNotActualPredecessorGroup =>
      PaperFidelity.Separates
        (correctCumulativeSumWithoutSuccessivePredecessor.HasPrintedFourthGroupOccupancyAt ∧
          correctCumulativeSumWithoutSuccessivePredecessor.HasPrintedFourthGroupCumulativeOccupancyAt ∧
            correctCumulativeSumWithoutSuccessivePredecessor.HasCumulativeShellAdditionAt)
        correctCumulativeSumWithoutSuccessivePredecessor.HasSuccessivePhysicalPredecessorAt
  | .markedJAssignmentNotTwoJPlusOneCapacity =>
      PaperFidelity.Separates
        (correctJAssignmentWithoutMarkedCapacity.HasMarkedFSevenHalfAssignmentAt ∧
          correctJAssignmentWithoutMarkedCapacity.HasPrintedFourthGroupOccupancyAt)
        correctJAssignmentWithoutMarkedCapacity.HasTwoJPlusOneMarkedCapacityAt
  | .markedJCapacityNotCompletedMagicClosure =>
      PaperFidelity.Separates
        (correctMarkedCapacityWithoutMagicClosure.HasMarkedFSevenHalfAssignmentAt ∧
          correctMarkedCapacityWithoutMagicClosure.HasTwoJPlusOneMarkedCapacityAt ∧
            correctMarkedCapacityWithoutMagicClosure.HasCumulativeShellAdditionAt)
        correctMarkedCapacityWithoutMagicClosure.HasPhysicalTwentyEightClosureAt
  | .namedJMultiplicityNotSpinOrbitQuantumNumber =>
      PaperFidelity.Separates
        (hasListedJTermMultiplicity hjsJTermWithWrongOrbitalAssignment)
        (PhysicsLogic.Framework.SpinHalfOrbitalPartnerRule
          hjsJTermWithWrongOrbitalAssignment.twiceJ
          hjsJTermWithWrongOrbitalAssignment.orbitalAngularMomentum)
  | .oscillatorLabelNotThreeCoordinateQuantumNumber =>
      PaperFidelity.Separates
        (hasPrintedRLabel hjsPrintedRWithoutCoordinateSum)
        (hasThreeCoordinateQuantumNumberRule
          hjsPrintedRWithoutCoordinateSum)
  | .selectedClosedShellNotAssembledMagicPattern =>
      PaperFidelity.Separates
        (hasClosedShellCount hjsClosedCountWithoutAssembly)
        (hasDisplayedMagicPattern hjsClosedCountWithoutAssembly)
  | .selectedClosedShellNotEmpiricalAgreement =>
      PaperFidelity.Separates
        (hasClosedShellCount hjsClosedCountWithoutEmpiricalAgreement)
        (hasHJSEmpiricalAgreement hjsClosedCountWithoutEmpiricalAgreement)
  | .schematicPotentialNotExactManyBodyDerivation =>
      PaperFidelity.Separates
        (hasPreferredAnharmonicPotential completeHJSTableReadout)
        (hasExactManyBodyDerivation completeHJSTableReadout)
  | .structuralExplanationNotEmpiricalAgreement =>
      PaperFidelity.Separates
        (structuralPatternWithoutEmpiricalOrManyBodyEstablishment
          |>.StructurallyExplains
            structuralClosureWithoutEmpiricalOrManyBodyEstablishment () ())
        (structuralCountermodelEmpiricalAgreement
          structuralClosureWithoutEmpiricalOrManyBodyEstablishment)
  | .structuralExplanationNotExactManyBodyDerivation =>
      PaperFidelity.Separates
        (structuralPatternWithoutEmpiricalOrManyBodyEstablishment
          |>.StructurallyExplains
            structuralClosureWithoutEmpiricalOrManyBodyEstablishment () ())
        (structuralCountermodelExactManyBodyDerivation
          structuralClosureWithoutEmpiricalOrManyBodyEstablishment)
  | .assignedEnergyBoundsNotActualLowerPartnerLocation =>
      PaperFidelity.Separates
        (reversedD.NonvacuousSpinOrbitDoublet ∧
          (0 : Real) < reversedD.higherEnergy ∧ reversedD.higherEnergy < 6)
        ((6 : Real) ≤ reversedD.lowerEnergy)
  | .negativeCouplingNotHighJIsolation =>
      PaperFidelity.Separates
        (weaklySplitD.dDoublet.NonvacuousSpinOrbitDoublet ∧
          weaklySplitD.dDoublet.coefficient < 0)
        weaklySplitD.IsolatedHigherJ
  | .fourteenStateCapacityNotFourteenStateFilling =>
      PaperFidelity.Separates
        (weaklySplitD.dDoublet.NonvacuousSpinOrbitDoublet ∧
          8 + weaklySplitD.dDoublet.higherCapacity = 14)
        (weaklySplitD.occupation 2 = 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | successiveGroupLabelsNotPhysicalHighJEnergyPlacement =>
      exact successive_group_labels_do_not_supply_marked_high_j_energy_placement
  | oscillatorMultiplicityNotSpinOrbitReordering =>
      exact oscillator_multiplicities_do_not_supply_spin_orbit_reordering
  | sourceShellLabelNotZeroBasedExcitation =>
      obtain ⟨label, occupancy, spatial, _orbital, notShift,
          _notDegeneracy, _notParity⟩ :=
        source_shell_label_is_not_zero_based_oscillator_excitation
      exact ⟨⟨label, occupancy, spatial⟩, notShift⟩
  | sourceShellLabelNotZeroBasedSpatialDegeneracy =>
      obtain ⟨label, occupancy, spatial, _orbital, _notShift,
          notDegeneracy, _notParity⟩ :=
        source_shell_label_is_not_zero_based_oscillator_excitation
      exact ⟨⟨label, occupancy, spatial⟩, notDegeneracy⟩
  | sourceShellLabelNotZeroBasedOrbitalParity =>
      obtain ⟨label, _occupancy, _spatial, orbital, _notShift,
          _notDegeneracy, notParity⟩ :=
        source_shell_label_is_not_zero_based_oscillator_excitation
      exact ⟨⟨label, orbital⟩, notParity⟩
  | printedGroundCoordinatesNotPhysicalGroundOccupations =>
      exact printed_ground_coordinates_do_not_supply_physical_ground_occupations
  | physicalGroundOccupationsNotPrintedSourceCoordinates =>
      exact physical_ground_occupations_do_not_supply_printed_source_coordinates
  | physicalCartesianAssignmentNotCompleteOccupationSpectrum =>
      exact physical_cartesian_assignment_does_not_supply_complete_occupation_spectrum
  | completeCartesianOccupationSetNotFalseSpatialCount =>
      exact complete_cartesian_occupation_set_does_not_supply_false_spatial_count
  | printedGroundShellLabelNotThreePhysicalGroundStates =>
      exact printed_one_based_ground_label_does_not_create_three_ground_states
  | printedGroupOccupancyNotTwoNucleonSpinStates =>
      obtain ⟨label, occupancy, spatial, notSpin, _notDoubling⟩ :=
        printed_oscillator_occupancy_does_not_supply_two_spin_states
      exact ⟨⟨label, occupancy, spatial⟩, notSpin⟩
  | printedGroupOccupancyNotSpinDoubledCounting =>
      obtain ⟨label, occupancy, spatial, _notSpin, notDoubling⟩ :=
        printed_oscillator_occupancy_does_not_supply_two_spin_states
      exact ⟨⟨label, occupancy, spatial⟩, notDoubling⟩
  | twoSpinStatesNotThreeDimensionalSpatialDegeneracy =>
      obtain ⟨label, spin, occupancy, notSpatial, _notDoubling⟩ :=
        two_spin_states_do_not_supply_three_dimensional_spatial_degeneracy
      exact ⟨⟨label, spin, occupancy⟩, notSpatial⟩
  | spinDoubledGroupOccupancyNotCumulativeFilling =>
      obtain ⟨spatial, spin, doubling, predecessor, notAddition,
          _notCumulative⟩ :=
        spin_doubled_group_occupancy_does_not_supply_cumulative_filling
      exact ⟨⟨spatial, spin, doubling, predecessor⟩, notAddition⟩
  | cumulativeArithmeticNotActualPredecessorGroup =>
      obtain ⟨occupancy, cumulative, addition, notPredecessor⟩ :=
        cumulative_arithmetic_does_not_supply_actual_predecessor_group
      exact ⟨⟨occupancy, cumulative, addition⟩, notPredecessor⟩
  | markedJAssignmentNotTwoJPlusOneCapacity =>
      obtain ⟨assignment, occupancy, notCapacity, _notClosure⟩ :=
        marked_j_assignment_does_not_supply_two_j_plus_one_capacity
      exact ⟨⟨assignment, occupancy⟩, notCapacity⟩
  | markedJCapacityNotCompletedMagicClosure =>
      obtain ⟨assignment, capacity, addition, notClosure⟩ :=
        marked_j_capacity_does_not_supply_completed_magic_shell
      exact ⟨⟨assignment, capacity, addition⟩, notClosure⟩
  | namedJMultiplicityNotSpinOrbitQuantumNumber =>
      exact named_j_terms_do_not_supply_the_spin_orbit_quantum_number_rule
  | oscillatorLabelNotThreeCoordinateQuantumNumber =>
      exact printed_r_labels_do_not_supply_three_coordinate_quantum_number_rule
  | selectedClosedShellNotAssembledMagicPattern =>
      exact closed_shell_counts_without_assembly_do_not_supply_displayed_pattern
  | selectedClosedShellNotEmpiricalAgreement =>
      exact a_closed_shell_count_does_not_supply_empirical_agreement
  | schematicPotentialNotExactManyBodyDerivation =>
      exact a_preferred_schematic_potential_is_not_an_exact_many_body_derivation
  | structuralExplanationNotEmpiricalAgreement =>
      obtain ⟨explains, notAgreement, _notExact⟩ :=
        structural_explanation_does_not_supply_empirical_or_exact_many_body_establishment
      exact ⟨explains, notAgreement⟩
  | structuralExplanationNotExactManyBodyDerivation =>
      obtain ⟨explains, _notAgreement, notExact⟩ :=
        structural_explanation_does_not_supply_empirical_or_exact_many_body_establishment
      exact ⟨explains, notExact⟩
  | assignedEnergyBoundsNotActualLowerPartnerLocation =>
      exact independently_assigned_bounds_do_not_locate_the_actual_lower_partner
  | negativeCouplingNotHighJIsolation =>
      exact negative_coupling_does_not_isolate_high_j_from_other_orbitals
  | fourteenStateCapacityNotFourteenStateFilling =>
      exact a_fourteen_state_core_plus_high_j_capacity_does_not_supply_fourteen_filling

theorem fidelity_certificate
    {T : HJSTypes}
    (context : SemanticContext T)
    (classification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .levelClassification)
    (closures : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magicClosures)
    (assessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | levelClassification => exact classification
  | magicClosures => exact closures
  | qualifiedAssessment => exact assessment

end Fidelity

end PhysicsLogic.Papers.HaxelJensenSuess1949
