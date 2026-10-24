import PhysicsLogic.Papers.Thomas1935.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Thomas1935

All original source claims preserve calibrated deuteron pairwise interactions, the distinct singular-range three-body variational collapse, printed finite-range equation (36), underdetermined physical remedies, and the additional spatial-support condition in the Majorana exchange note.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Thomas1935

open PhysicsLogic.Logic

namespace Fidelity

open ThomasFramework.Countermodels

def equationThirtySixFamilyDependencySteps : List StepId :=
  [.retainPrintedEquationThirtySix, .stateFiniteRangeSetup, .supplyFiniteRangeCalculation]

def finiteCollapseDependencySteps : List StepId :=
  [.deriveFiniteRangeCollapse, .stateFiniteRangeSetup, .supplyFiniteRangeCalculation,
   .retainPrintedEquationThirtySix]

def observedConstraintDependencySteps : List StepId :=
  [.assembleObservedConstraint, .stateFiniteRangeSetup, .deriveFiniteRangeCollapse,
   .supplyFiniteRangeCalculation, .retainPrintedEquationThirtySix, .stateObservedBinding,
   .supplyObservedConstraintCalculation]

def rangeConstraintDependencySteps : List StepId :=
  [.deriveRangeConstraint, .assembleObservedConstraint, .stateFiniteRangeSetup,
   .deriveFiniteRangeCollapse, .supplyFiniteRangeCalculation, .retainPrintedEquationThirtySix,
   .stateObservedBinding, .supplyObservedConstraintCalculation]

def alternativesDependencySteps : List StepId :=
  [.derivePhysicalAlternatives, .assembleObservedConstraint, .stateFiniteRangeSetup,
   .deriveFiniteRangeCollapse, .supplyFiniteRangeCalculation, .retainPrintedEquationThirtySix,
   .stateObservedBinding, .supplyObservedConstraintCalculation, .supplyAlternativeExhaustion]

def singularCollapseDependencySteps : List StepId :=
  [.deriveSingularCollapse, .stateSingularSetup, .supplySingularCalculation]

def sharedInsufficiencyDependencySteps : List StepId :=
  [.realizeSharedPairwiseInsufficiency, .stateSingularSetup, .deriveSingularCollapse,
   .supplySingularCalculation]

def qualifiedRangeConstraintDependencySteps : List StepId :=
  [.deriveQualifiedRangeConstraint, .deriveRangeConstraint, .assembleObservedConstraint,
   .stateFiniteRangeSetup, .deriveFiniteRangeCollapse, .supplyFiniteRangeCalculation,
   .retainPrintedEquationThirtySix, .stateObservedBinding,
   .supplyObservedConstraintCalculation, .stateNumericalQualification]

def majoranaNoteDependencySteps : List StepId :=
  [.deriveMajoranaNote, .stateFiniteRangeSetup, .deriveFiniteRangeCollapse,
   .supplyFiniteRangeCalculation, .retainPrintedEquationThirtySix, .stateMajoranaSetup,
   .supplyMajoranaCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .finiteSetup, expectedSteps := [.stateFiniteRangeSetup] },
   { claim := .finiteCalculation, expectedSteps := [.supplyFiniteRangeCalculation] },
   { claim := .equationThirtySixFamily, expectedSteps := equationThirtySixFamilyDependencySteps },
   { claim := .finiteCollapse, expectedSteps := finiteCollapseDependencySteps },
   { claim := .observedBinding, expectedSteps := [.stateObservedBinding] },
   { claim := .constraintCalculation, expectedSteps := [.supplyObservedConstraintCalculation] },
   { claim := .observedConstraint, expectedSteps := observedConstraintDependencySteps },
   { claim := .rangeConstraint, expectedSteps := rangeConstraintDependencySteps },
   { claim := .exhaustionCalculation, expectedSteps := [.supplyAlternativeExhaustion] },
   { claim := .alternatives, expectedSteps := alternativesDependencySteps },
   { claim := .singularSetup, expectedSteps := [.stateSingularSetup] },
   { claim := .singularCalculation, expectedSteps := [.supplySingularCalculation] },
   { claim := .singularCollapse, expectedSteps := singularCollapseDependencySteps },
   { claim := .sharedInsufficiency, expectedSteps := sharedInsufficiencyDependencySteps },
   { claim := .numericalQualification, expectedSteps := [.stateNumericalQualification] },
   { claim := .qualifiedRangeConstraint, expectedSteps := qualifiedRangeConstraintDependencySteps },
   { claim := .majoranaSetup, expectedSteps := [.stateMajoranaSetup] },
   { claim := .majoranaCalculation, expectedSteps := [.supplyMajoranaCalculation] },
   { claim := .majoranaNote, expectedSteps := majoranaNoteDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .finiteSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .finiteCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .equationThirtySixFamily,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .finiteCollapse,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .observedBinding,
     expectedStatuses := [.importedResult] },
   { claim := .constraintCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .observedConstraint,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .rangeConstraint,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .exhaustionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .alternatives,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .singularSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .singularCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .singularCollapse,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .sharedInsufficiency,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .numericalQualification,
     expectedStatuses := [.interpretiveInference] },
   { claim := .qualifiedRangeConstraint,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .majoranaSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .majoranaCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .majoranaNote,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple, .paperDerivation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .finiteRangeCollapse, expectedRoutes := [] },
   { route := .observedMassConstraint, expectedRoutes := [.finiteRangeCollapse] },
   { route := .singularLimitCollapse, expectedRoutes := [] },
   { route := .scopeQualifications, expectedRoutes := [.observedMassConstraint, .finiteRangeCollapse] }]

inductive BoundaryId where
  | deuteronCalibrationNotThreeBodyCollapse
  | finiteRangePotentialNotExteriorAttraction
  | deuteronExteriorWaveNotMissingInverseRadius
  | positiveContactDataNotPrintedDeuteronNormalization
  | zeroRangeDeuteronBoundaryNotShiftedInverseLength
  | firstNeutronProtonContactNotSecondContact
  | pairwiseContactConditionsNotIndependentTripleDatum
  | calibratedPairwiseDataNotUniqueDoubleContactAmplitude
  | calibratedPairwiseDataNotUniqueThreeBodyEnergy
  | originalThreeBodyEquationNotMissingMixedDerivative
  | correctedSingularFormNotConvergentNaiveQuadraticForm
  | correctedSingularFormNotMissingAllContactSurfaces
  | oneContactSurfaceNotBothContactSurfaces
  | namedFiniteRangeCollapseNotPrintedEquationThirtySix
  | noLeastEigenenergyNotUnboundedTrialFamily
  | unboundedTrialsAndLeastEigenstateNotVariationalComparison
  | observedConstraintNotUniqueThomasAlternative
  | candidateRemediesNotUniqueSelectedRemedy
  | majoranaExchangeNotSupportSymmetry
  | finiteCollapseAndMajoranaTypeNotUnchangedArgument
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .deuteronCalibrationNotThreeBodyCollapse =>
      PaperFidelity.Separates
        calibrationWithoutThreeBodyControl.FiniteRangePairwiseSetup
        calibrationWithoutThreeBodyControl.ArbitrarilyDeepThreeBodyBinding
  | .finiteRangePotentialNotExteriorAttraction =>
      PaperFidelity.Separates
        originalFiniteRangeWitness.FiniteRangePairwiseEquationsAt
        exteriorAttractionViolatesFiniteSupport.FiniteRangePairwiseEquationsAt
  | .deuteronExteriorWaveNotMissingInverseRadius =>
      PaperFidelity.Separates
        originalFiniteRangeWitness.FiniteRangePairwiseEquationsAt
        exteriorWaveWithoutRadialDecayFactor.FiniteRangePairwiseEquationsAt
  | .positiveContactDataNotPrintedDeuteronNormalization =>
      PaperFidelity.Separates
        (HasPositiveDeuteronContactDataAt
          wrongDeuteronContactNormalizationWitness)
        (HasPrintedDeuteronNormalizationAt
          wrongDeuteronContactNormalizationWitness)
  | .zeroRangeDeuteronBoundaryNotShiftedInverseLength =>
      PaperFidelity.Separates
        firstSelectedSingularContactWitness.SingularPairwiseContactEquationsAt
        (ShiftedInverseLengthContactBoundaryAt
          firstSelectedSingularContactWitness)
  | .firstNeutronProtonContactNotSecondContact =>
      PaperFidelity.Separates
        (FirstSelectedNeutronProtonContactAt
          missingSecondNeutronProtonContactWitness)
        (SecondSelectedNeutronProtonContactAt
          missingSecondNeutronProtonContactWitness)
  | .pairwiseContactConditionsNotIndependentTripleDatum =>
      PaperFidelity.Separates
        firstSelectedSingularContactWitness.SingularPairwiseContactEquationsAt
        (HasIndependentTripleContactConditionAt
          firstSelectedSingularContactWitness)
  | .calibratedPairwiseDataNotUniqueDoubleContactAmplitude =>
      PaperFidelity.Separates
        (firstSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
          secondSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
          SameDeuteronContactCalibrationAt
            firstSelectedSingularContactWitness
              secondSelectedSingularContactWitness)
        (SameDoubleContactAmplitudeAt
          firstSelectedSingularContactWitness
            secondSelectedSingularContactWitness)
  | .calibratedPairwiseDataNotUniqueThreeBodyEnergy =>
      PaperFidelity.Separates
        (firstSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
          secondSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
          SameDeuteronContactCalibrationAt
            firstSelectedSingularContactWitness
              secondSelectedSingularContactWitness)
        (SameThreeBodyEnergyPredictionAt
          firstSelectedSingularContactWitness
            secondSelectedSingularContactWitness)
  | .originalThreeBodyEquationNotMissingMixedDerivative =>
      PaperFidelity.Separates
        firstSelectedSingularContactWitness.SingularPairwiseContactEquationsAt
        (OmitsMixedThreeBodyKineticDerivativeAt
          firstSelectedSingularContactWitness)
  | .correctedSingularFormNotConvergentNaiveQuadraticForm =>
      PaperFidelity.Separates
        originalSingularSurfaceWitness.SurfaceCorrectedSingularVariationalFormAt
        (UsesConvergentUncorrectedGradientQuadraticFormAt
          originalSingularSurfaceWitness)
  | .correctedSingularFormNotMissingAllContactSurfaces =>
      PaperFidelity.Separates
        originalSingularSurfaceWitness.SurfaceCorrectedSingularVariationalFormAt
        (OmitsEveryContactSurfaceContributionAt originalSingularSurfaceWitness)
  | .oneContactSurfaceNotBothContactSurfaces =>
      PaperFidelity.Separates
        originalSingularSurfaceWitness.SurfaceCorrectedSingularVariationalFormAt
        (OmitsSecondContactSurfaceContributionAt originalSingularSurfaceWitness)
  | .namedFiniteRangeCollapseNotPrintedEquationThirtySix =>
      PaperFidelity.Separates
        (hasNamedFiniteRangeCollapse wrongPrintedEquationThirtySixModel)
        (realizesPrintedEquationThirtySix wrongPrintedEquationThirtySixModel)
  | .noLeastEigenenergyNotUnboundedTrialFamily =>
      PaperFidelity.Separates
        (¬positiveSpectrumWithoutLowestEnergy.HasAlgebraicallyLeastEigenenergy)
        (positiveSpectrumWithoutLowestEnergy.HasUnboundedBelowTrialEnergies)
  | .unboundedTrialsAndLeastEigenstateNotVariationalComparison =>
      PaperFidelity.Separates
        (ReducedSingularEnergyFamily.HasUnboundedBelowTrialEnergies
              unboundedTrialFamilyWithUncoupledGroundState ∧
          ReducedSingularEnergyFamily.HasAlgebraicallyLeastEigenenergy
            unboundedTrialFamilyWithUncoupledGroundState)
        (ReducedSingularEnergyFamily.HasVariationalGroundStateComparison
          unboundedTrialFamilyWithUncoupledGroundState)
  | .observedConstraintNotUniqueThomasAlternative =>
      PaperFidelity.Separates
        calibrationWithoutThreeBodyControl.ObservedTritonConstraintSetup
        calibrationWithoutThreeBodyControl.ThomasPhysicalAlternatives
  | .candidateRemediesNotUniqueSelectedRemedy =>
      PaperFidelity.Separates
        (thomasAlternativesWithoutSelectionReadout.HasCalibratedPairwiseObstructionAt ∧ thomasAlternativesWithoutSelectionReadout.HasCandidateRemediesAt)
        thomasAlternativesWithoutSelectionReadout.HasUniqueSelectedRemedyAt
  | .majoranaExchangeNotSupportSymmetry =>
      PaperFidelity.Separates
        (calibrationWithoutThreeBodyControl.majoranaExchangeInteractionAt calibrationWithoutThreeBodyControl.finiteRangeInteraction calibrationWithoutThreeBodyControl.nuclearRegime)
        calibrationWithoutThreeBodyControl.MajoranaNoteAddedSetup
  | .finiteCollapseAndMajoranaTypeNotUnchangedArgument =>
      PaperFidelity.Separates
        (majoranaWithoutSupportSymmetry.EstablishedFiniteRangeCollapse ∧ majoranaWithoutSupportSymmetry.majoranaExchangeInteractionAt majoranaWithoutSupportSymmetry.finiteRangeInteraction majoranaWithoutSupportSymmetry.nuclearRegime)
        (majoranaWithoutSupportSymmetry.majoranaExchangeLeavesCollapseArgumentUnchangedAt majoranaWithoutSupportSymmetry.finiteRangeInteraction majoranaWithoutSupportSymmetry.nuclearRegime)

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | deuteronCalibrationNotThreeBodyCollapse =>
      exact deuteron_calibration_does_not_supply_three_body_collapse
  | finiteRangePotentialNotExteriorAttraction =>
      exact finite_range_source_equation_excludes_attraction_outside_its_range
  | deuteronExteriorWaveNotMissingInverseRadius =>
      exact finite_range_exterior_wave_requires_the_inverse_radius_factor
  | positiveContactDataNotPrintedDeuteronNormalization =>
      exact positive_deuteron_contact_data_do_not_supply_printed_normalization
  | zeroRangeDeuteronBoundaryNotShiftedInverseLength =>
      exact zero_range_deuteron_boundary_fixes_its_inverse_length
  | firstNeutronProtonContactNotSecondContact =>
      exact one_neutron_proton_contact_does_not_supply_the_second_contact
  | pairwiseContactConditionsNotIndependentTripleDatum =>
      exact two_original_pair_contacts_do_not_supply_a_triple_contact_condition
  | calibratedPairwiseDataNotUniqueDoubleContactAmplitude =>
      exact calibrated_pair_contacts_do_not_determine_double_contact_amplitude
  | calibratedPairwiseDataNotUniqueThreeBodyEnergy =>
      exact calibrated_pair_contacts_do_not_determine_three_body_energy
  | originalThreeBodyEquationNotMissingMixedDerivative =>
      exact singular_three_body_equation_requires_the_mixed_kinetic_derivative
  | correctedSingularFormNotConvergentNaiveQuadraticForm =>
      exact
        singular_surface_correction_does_not_make_naive_gradient_form_converge
  | correctedSingularFormNotMissingAllContactSurfaces =>
      exact singular_surface_correction_cannot_be_omitted
  | oneContactSurfaceNotBothContactSurfaces =>
      exact one_contact_surface_does_not_replace_both_contact_surfaces
  | namedFiniteRangeCollapseNotPrintedEquationThirtySix =>
      exact named_finite_range_collapse_does_not_supply_printed_equation_thirty_six
  | noLeastEigenenergyNotUnboundedTrialFamily =>
      exact no_lowest_eigenenergy_does_not_imply_unbounded_trial_family
  | unboundedTrialsAndLeastEigenstateNotVariationalComparison =>
      obtain ⟨unbounded, least, noComparison⟩ :=
        unbounded_trial_family_does_not_supply_variational_ground_state_comparison
      exact ⟨⟨unbounded, least⟩, noComparison⟩
  | observedConstraintNotUniqueThomasAlternative =>
      exact observed_constraint_does_not_select_one_thomas_alternative
  | candidateRemediesNotUniqueSelectedRemedy =>
      have witness := thomas_realizes_shared_three_body_remedy_boundary
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2.1⟩
  | majoranaExchangeNotSupportSymmetry =>
      have witness := majorana_exchange_type_without_support_symmetry_does_not_preserve_argument
      exact ⟨witness.1, witness.2.1⟩
  | finiteCollapseAndMajoranaTypeNotUnchangedArgument =>
      have witness := finite_collapse_and_majorana_type_do_not_supply_unchanged_argument_without_support_symmetry
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2⟩

theorem fidelity_certificate
    {T : ThomasTypes}
    (context : SemanticContext T)
    (finiteRangeCollapse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteRangeCollapse)
    (observedMassConstraint : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observedMassConstraint)
    (singularLimitCollapse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singularLimitCollapse)
    (scopeQualifications : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualifications)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | finiteRangeCollapse => exact finiteRangeCollapse
  | observedMassConstraint => exact observedMassConstraint
  | singularLimitCollapse => exact singularLimitCollapse
  | scopeQualifications => exact scopeQualifications

end Fidelity

end PhysicsLogic.Papers.Thomas1935
