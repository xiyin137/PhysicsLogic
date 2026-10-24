import PhysicsLogic.Papers.Kadanoff1966.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Kadanoff's 1966 Cell-Scaling Paper

The reviewed ledgers retain approximate cell-spin construction, the
effective scaling comparison, singular-free-energy homogeneity, distinct
one- and two-sided logarithmic branches, correlation/coherence/exponent
calculations, and the separately tentative effective-coupling premise.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kadanoff1966

open PhysicsLogic.Logic

namespace Fidelity

def cellVariableConstructionDependencySteps : List StepId :=
  [.deriveCellVariableConstruction, .stateCellVariableSetup,
    .supplyCellVariableConstructionCalculation]

def cellScalingTransformationDependencySteps : List StepId :=
  [.establishScaling, .deriveCellVariableConstruction,
    .stateCellVariableSetup, .supplyCellVariableConstructionCalculation,
    .supplyTransformationCalculation]

def singularFreeEnergyHomogeneityDependencySteps : List StepId :=
  [.deriveFreeEnergyHomogeneity, .establishScaling,
    .deriveCellVariableConstruction, .stateCellVariableSetup,
    .supplyCellVariableConstructionCalculation,
    .supplyTransformationCalculation, .supplyHomogeneityCalculation]

def logarithmicCompensationDependencySteps : List StepId :=
  [.deriveLogarithmicCompensation, .deriveCellVariableConstruction,
    .stateCellVariableSetup, .supplyCellVariableConstructionCalculation,
    .stateAboveLogarithmicSpecificHeat,
    .supplyLogarithmicSpecificHeatCalculation]

def modifiedHomogeneityContinuationDependencySteps : List StepId :=
  [.deriveModifiedHomogeneityContinuation,
    .deriveCellVariableConstruction, .stateCellVariableSetup,
    .supplyCellVariableConstructionCalculation,
    .stateAboveLogarithmicSpecificHeat,
    .supplyLogarithmicSpecificHeatCalculation]

def twoSidedLogAmplitudeEqualityDependencySteps : List StepId :=
  [.deriveTwoSidedLogAmplitudeEquality, .deriveCellVariableConstruction,
    .stateCellVariableSetup, .supplyCellVariableConstructionCalculation,
    .stateAboveLogarithmicSpecificHeat,
    .supplyLogarithmicSpecificHeatCalculation]

def correlationHomogeneityDependencySteps : List StepId :=
  [.deriveCorrelationHomogeneity, .establishScaling,
    .deriveCellVariableConstruction, .stateCellVariableSetup,
    .supplyCellVariableConstructionCalculation,
    .supplyTransformationCalculation, .supplyCorrelationCalculation]

def coherenceLengthScalingDependencySteps : List StepId :=
  [.deriveCoherenceScaling, .establishScaling,
    .deriveCellVariableConstruction, .stateCellVariableSetup,
    .supplyCellVariableConstructionCalculation,
    .supplyTransformationCalculation, .supplyCorrelationCalculation]

def directCriticalExponentRelationsDependencySteps : List StepId :=
  [.deriveExponentRelations, .deriveFreeEnergyHomogeneity,
    .establishScaling, .deriveCellVariableConstruction,
    .stateCellVariableSetup, .supplyCellVariableConstructionCalculation,
    .supplyTransformationCalculation, .supplyHomogeneityCalculation,
    .deriveCorrelationHomogeneity, .supplyCorrelationCalculation,
    .deriveCoherenceScaling, .supplyExponentCalculation]

def tentativeCouplingRegularityDependencySteps : List StepId :=
  [.deriveTentativeEqualities, .assumeCouplingRegularity,
    .supplyTentativeRegularityCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .cellVariableConstruction,
     expectedSteps := cellVariableConstructionDependencySteps },
   { claim := .scaling,
     expectedSteps := cellScalingTransformationDependencySteps },
   { claim := .freeEnergyHomogeneity,
     expectedSteps := singularFreeEnergyHomogeneityDependencySteps },
   { claim := .logarithmicCompensation,
     expectedSteps := logarithmicCompensationDependencySteps },
   { claim := .modifiedHomogeneityContinuation,
     expectedSteps := modifiedHomogeneityContinuationDependencySteps },
   { claim := .logAmplitudeEquality,
     expectedSteps := twoSidedLogAmplitudeEqualityDependencySteps },
   { claim := .correlationHomogeneity,
     expectedSteps := correlationHomogeneityDependencySteps },
   { claim := .coherenceScaling,
     expectedSteps := coherenceLengthScalingDependencySteps },
   { claim := .exponentRelations,
     expectedSteps := directCriticalExponentRelationsDependencySteps },
   { claim := .tentativeEqualities,
     expectedSteps := tentativeCouplingRegularityDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .cellVariableConstruction,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .scaling,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .freeEnergyHomogeneity,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .logarithmicCompensation,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation,
         .physicalPrinciple] },
   { claim := .modifiedHomogeneityContinuation,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation,
         .physicalPrinciple] },
   { claim := .logAmplitudeEquality,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation,
         .physicalPrinciple] },
   { claim := .correlationHomogeneity,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .coherenceScaling,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .exponentRelations,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .tentativeEqualities,
     expectedStatuses := [.authorExpectation, .paperDerivation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .cellConstruction, expectedRoutes := [] },
   { route := .scalingTransformation,
     expectedRoutes := [.cellConstruction] },
   { route := .freeEnergyHomogeneity,
     expectedRoutes := [.scalingTransformation] },
   { route := .logarithmicSpecificHeat,
     expectedRoutes := [.cellConstruction] },
   { route := .correlationAndExponents,
     expectedRoutes := [.scalingTransformation,
       .freeEnergyHomogeneity] },
   { route := .tentativeRegularity, expectedRoutes := [] }]

inductive BoundaryId where
  | twoValuedCellSpinNotEffectiveScalingEquations
  | twoValuedSpinNotPrintedEquationFourSpinSum
  | pointwiseProportionalityNotFixedObservableNormalization
  | fixedObservableNormalizationNotLiteralEquality
  | directEquationsFourteenNotTentativeEquationFifteen
  | aboveLogarithmicFormulaNotTwoSidedEquationTwentyOne
  | correlationEquationThirtyTwoNotThermodynamicEquationTwentyFiveA
  | oneSidedLogarithmicCompensationNotAmplitudeEquality
  | originalCriticalFieldNotTransformedCriticalField
  | printedFieldPowerNotLengthCovariance
  | lengthCovarianceNotPrintedFieldPower
  | connectedFiniteLengthNotRawFiniteLength
  | absoluteTailAgreementNotEqualDecayLength
  | rawRelativeAgreementNotConnectedLength
deriving DecidableEq, Repr

open CellScalingFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .twoValuedCellSpinNotEffectiveScalingEquations =>
      PaperFidelity.Separates
        bareCellSpinWithoutEffectiveScaling.TwoValuedCellSpin
        bareCellSpinWithoutEffectiveScaling.EffectiveScalingEquations
  | .twoValuedSpinNotPrintedEquationFourSpinSum =>
      PaperFidelity.Separates
        (hasTwoValuedSpin wrongEquationFourSpinSumModel)
        (retainsEquationFourSpinSum wrongEquationFourSpinSumModel)
  | .pointwiseProportionalityNotFixedObservableNormalization =>
      PaperFidelity.Separates
        (ReducedObservableNormalizationReadout.HasPointwiseNonzeroProportionalityAt
          pointwiseProportionalityWithoutFixedNormalization)
        (ReducedObservableNormalizationReadout.HasFixedNonzeroNormalizationAt
          pointwiseProportionalityWithoutFixedNormalization)
  | .fixedObservableNormalizationNotLiteralEquality =>
      PaperFidelity.Separates
        (ReducedObservableNormalizationReadout.HasFixedNonzeroNormalizationAt
          fixedNonunitObservableNormalization)
        (ReducedObservableNormalizationReadout.HasLiteralObservableEqualityAt
          fixedNonunitObservableNormalization)
  | .directEquationsFourteenNotTentativeEquationFifteen =>
      PaperFidelity.Separates
        (retainsEquationsFourteen unequalAboveBelowExponentModel)
        (retainsEquationFifteen unequalAboveBelowExponentModel)
  | .aboveLogarithmicFormulaNotTwoSidedEquationTwentyOne =>
      PaperFidelity.Separates
        (retainsEquationTwelveBAtSelectedTemperature
          unequalLogarithmicAmplitudeModel)
        (retainsEquationTwentyOneAmplitudeEquality
          unequalLogarithmicAmplitudeModel)
  | .correlationEquationThirtyTwoNotThermodynamicEquationTwentyFiveA =>
      PaperFidelity.Separates
        (retainsEquationThirtyTwo correlationOnlyExponentModel)
        (retainsEquationTwentyFiveA correlationOnlyExponentModel)
  | .oneSidedLogarithmicCompensationNotAmplitudeEquality =>
      PaperFidelity.Separates
        oneSidedLogarithmicCompensation.RegularCompensationAvailable
        oneSidedLogarithmicCompensation.LogarithmicAmplitudeEqualityAvailable
  | .originalCriticalFieldNotTransformedCriticalField =>
      PaperFidelity.Separates
        (FieldPowerScaling.OriginalFieldWindowAt FieldPowerScaling.printedPowerWindow (1 / 8))
        (FieldPowerScaling.printedPowerWindow.FieldTransportDomainAt 2 (1 / 8))
  | .printedFieldPowerNotLengthCovariance =>
      PaperFidelity.Separates
        ((∃ field, FieldPowerScaling.printedPowerWindow.FieldTransportDomainAt 2 field) ∧
          FieldPowerScaling.PrintedFieldPower FieldPowerScaling.printedPowerWindow 2)
        (FieldPowerScaling.LengthCovariance FieldPowerScaling.printedPowerWindow 2)
  | .lengthCovarianceNotPrintedFieldPower =>
      PaperFidelity.Separates
        (FieldPowerScaling.LengthCovariance FieldPowerScaling.reciprocalPowerWindow 2)
        (FieldPowerScaling.PrintedFieldPower FieldPowerScaling.reciprocalPowerWindow 2)
  | .connectedFiniteLengthNotRawFiniteLength =>
      PaperFidelity.Separates
        (ConnectedCorrelationLength.FiniteExponentialLength
          ConnectedCorrelationLength.magnetizedConnectedProfile 2)
        (∃ length, ConnectedCorrelationLength.FiniteExponentialLength
          ConnectedCorrelationLength.magnetizedRawProfile length)
  | .absoluteTailAgreementNotEqualDecayLength =>
      PaperFidelity.Separates
        ConnectedCorrelationLength.AbsoluteTailAgreementWithDifferentLengths
        (ConnectedCorrelationLength.FiniteExponentialLength
          ConnectedCorrelationLength.slowProfile 1)
  | .rawRelativeAgreementNotConnectedLength =>
      PaperFidelity.Separates
        (ConnectedCorrelationLength.RelativeTailAgreement (1 / 100)
          (ConnectedCorrelationLength.rawProfileWithTail (1 / 100) 1)
          (ConnectedCorrelationLength.rawProfileWithTail (1 / 100) 2) ∧
          ConnectedCorrelationLength.FiniteExponentialLength
            (ConnectedCorrelationLength.connectedProfileWithTail (1 / 100) 1) 1 ∧
          ConnectedCorrelationLength.FiniteExponentialLength
            (ConnectedCorrelationLength.connectedProfileWithTail (1 / 100) 2) 2)
        (ConnectedCorrelationLength.FiniteExponentialLength
          (ConnectedCorrelationLength.connectedProfileWithTail (1 / 100) 1) 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | twoValuedCellSpinNotEffectiveScalingEquations =>
      obtain ⟨spin, _field, _freeEnergy, _correlation, notScaling⟩ :=
        two_valued_cell_spin_does_not_supply_effective_scaling_equations
      exact ⟨spin, notScaling⟩
  | twoValuedSpinNotPrintedEquationFourSpinSum =>
      exact two_valued_spin_does_not_supply_equation_four_spin_sum
  | pointwiseProportionalityNotFixedObservableNormalization =>
      exact
        pointwise_proportionality_does_not_supply_fixed_observable_normalization
  | fixedObservableNormalizationNotLiteralEquality =>
      exact
        fixed_nonzero_observable_normalization_does_not_imply_literal_equality
  | directEquationsFourteenNotTentativeEquationFifteen =>
      exact equations_fourteen_do_not_supply_tentative_equation_fifteen
  | aboveLogarithmicFormulaNotTwoSidedEquationTwentyOne =>
      exact above_logarithmic_formula_does_not_supply_equation_twenty_one
  | correlationEquationThirtyTwoNotThermodynamicEquationTwentyFiveA =>
      exact equation_thirty_two_does_not_supply_equation_twenty_five_a
  | oneSidedLogarithmicCompensationNotAmplitudeEquality =>
      exact one_sided_logarithmic_branch_does_not_supply_amplitude_equality
  | originalCriticalFieldNotTransformedCriticalField =>
      exact FieldPowerScaling.an_original_critical_field_can_leave_the_transformed_window
  | printedFieldPowerNotLengthCovariance =>
      exact FieldPowerScaling.printed_field_profile_is_inhabited_but_not_scale_covariant
  | lengthCovarianceNotPrintedFieldPower =>
      exact FieldPowerScaling.reciprocal_field_profile_is_covariant_but_not_the_printed_power
  | connectedFiniteLengthNotRawFiniteLength =>
      exact ConnectedCorrelationLength.the_connected_profile_has_finite_length_but_the_raw_profile_does_not
  | absoluteTailAgreementNotEqualDecayLength =>
      exact ConnectedCorrelationLength.absolute_tail_agreement_does_not_identify_the_decay_length
  | rawRelativeAgreementNotConnectedLength =>
      obtain ⟨agreement, first, second, rejected⟩ :=
        ConnectedCorrelationLength.one_percent_raw_agreement_does_not_identify_connected_decay_length
      exact ⟨⟨agreement, first, second⟩, rejected⟩

theorem fidelity_certificate
    {T : KadanoffTypes}
    (context : SemanticContext T)
    (cell : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cellConstruction)
    (scaling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scalingTransformation)
    (homogeneity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .freeEnergyHomogeneity)
    (logarithmic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .logarithmicSpecificHeat)
    (correlations : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationAndExponents)
    (tentative : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tentativeRegularity) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | cellConstruction => exact cell
  | scalingTransformation => exact scaling
  | freeEnergyHomogeneity => exact homogeneity
  | logarithmicSpecificHeat => exact logarithmic
  | correlationAndExponents => exact correlations
  | tentativeRegularity => exact tentative

end Fidelity

end PhysicsLogic.Papers.Kadanoff1966
