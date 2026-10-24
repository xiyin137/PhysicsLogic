import PhysicsLogic.Papers.Bell1966.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Bell's 1966 Hidden-Variables Analysis

The independently reviewed ledgers retain the explicit spin-one-half model,
von Neumann and Jauch-Piron premise critiques, the imported Gleason projector
obstruction, deterministic apparatus contextuality, the printed two-spin
Bohm guidance equations, and the explicitly qualified nonlocality claim.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bell1966

open PhysicsLogic.Logic

namespace Fidelity

universe uState uObservable uContext uHidden

def printedSpinHalfFormulaDependencySteps : List StepId :=
  [.retainSpinFormula, .supplySpinCalculation]

def spinHalfHiddenVariableDecompositionDependencySteps : List StepId :=
  [.deriveSpinDecomposition, .supplySpinCalculation]

def vonNeumannExtraPremiseCritiqueDependencySteps : List StepId :=
  [.compareSpinConstructionWithVonNeumann, .supplySpinCalculation,
    .deriveVonNeumannConditional, .supplyVonNeumannCalculation]

def compatibleObservableAdditivityDependencySteps : List StepId :=
  [.stateCompatibleAdditivity]

def jauchPironMeetRuleCritiqueDependencySteps : List StepId :=
  [.rejectArrangementIndependentMeetRule, .supplySpinCalculation,
    .stateCompatibleAdditivity, .supplyJauchPironCalculation]

def importedGleasonNoncontextualObstructionDependencySteps : List StepId :=
  [.excludeContextIndependentProjectorState,
    .stateReferenceAvailability, .stateConstraintExtensionality,
    .supplyGleasonCalculation]

def deterministicContextualEscapeDependencySteps : List StepId :=
  [.deriveContextualEscape, .stateConstraintExtensionality,
    .supplyGleasonCalculation, .supplyContextualConstruction]

def apparatusDependenceInterpretationDependencySteps : List StepId :=
  [.inferApparatusDependence, .supplyContextualConstruction]

def printedBohmGuidanceFormulaDependencySteps : List StepId :=
  [.retainBohmFormula, .supplyBohmTrajectoryCalculation]

def selectedBohmNonlocalityDependencySteps : List StepId :=
  [.deriveBohmNonlocality, .stateBohmCompletion,
    .stateBohmNonfactorableSetup, .supplyBohmTrajectoryCalculation]

def universalNonlocalityQualificationDependencySteps : List StepId :=
  [.stateUniversalQualification]

def qualifiedLocalityConclusionDependencySteps : List StepId :=
  [.retainQualifiedLocalityConclusion, .deriveBohmNonlocality,
    .stateBohmCompletion, .stateBohmNonfactorableSetup,
    .supplyBohmTrajectoryCalculation, .stateUniversalQualification]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .spinFormula,
     expectedSteps := printedSpinHalfFormulaDependencySteps },
   { claim := .spinDecomposition,
     expectedSteps := spinHalfHiddenVariableDecompositionDependencySteps },
   { claim := .vonNeumannEscape,
     expectedSteps := vonNeumannExtraPremiseCritiqueDependencySteps },
   { claim := .compatibleAdditivity,
     expectedSteps := compatibleObservableAdditivityDependencySteps },
   { claim := .meetRuleRejected,
     expectedSteps := jauchPironMeetRuleCritiqueDependencySteps },
   { claim := .noncontextualStateExcluded,
     expectedSteps := importedGleasonNoncontextualObstructionDependencySteps },
   { claim := .contextualEscape,
     expectedSteps := deterministicContextualEscapeDependencySteps },
   { claim := .apparatusDependence,
     expectedSteps := apparatusDependenceInterpretationDependencySteps },
   { claim := .bohmFormula,
     expectedSteps := printedBohmGuidanceFormulaDependencySteps },
   { claim := .bohmNonlocality,
     expectedSteps := selectedBohmNonlocalityDependencySteps },
   { claim := .universalQualification,
     expectedSteps := universalNonlocalityQualificationDependencySteps },
   { claim := .localityConclusion,
     expectedSteps := qualifiedLocalityConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .spinFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .spinDecomposition,
     expectedStatuses := [.paperDerivation] },
   { claim := .vonNeumannEscape,
     expectedStatuses := [.paperDerivation] },
   { claim := .compatibleAdditivity,
     expectedStatuses := [.paperDerivation] },
   { claim := .meetRuleRejected,
     expectedStatuses := [.paperDerivation] },
   { claim := .noncontextualStateExcluded,
     expectedStatuses :=
       [.importedResult, .physicalPrinciple, .logicalRule] },
   { claim := .contextualEscape,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .importedResult] },
   { claim := .apparatusDependence,
     expectedStatuses := [.interpretiveInference, .paperDerivation] },
   { claim := .bohmFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .bohmNonlocality,
     expectedStatuses :=
       [.paperDerivation, .importedResult, .physicalPrinciple] },
   { claim := .universalQualification,
     expectedStatuses := [.openObligation] },
   { claim := .localityConclusion,
     expectedStatuses :=
       [.openObligation, .paperDerivation, .importedResult,
         .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .spinHalfConstruction, expectedRoutes := [] },
   { route := .vonNeumannCritique,
     expectedRoutes := [.spinHalfConstruction] },
   { route := .jauchPironCritique,
     expectedRoutes := [.spinHalfConstruction] },
   { route := .gleasonObstruction, expectedRoutes := [] },
   { route := .contextualEscape,
     expectedRoutes := [.gleasonObstruction] },
   { route := .bohmLocality, expectedRoutes := [] }]

inductive BoundaryId where
  | commutingAdditivityNotUnrestrictedAdditivity
  | apparatusContextualityNotIndeterminism
  | entangledRemoteFieldsNotDynamicalApparatusInfluence
  | namedBohmTrajectoryNotPrintedGuidanceEquations
  | namedSpinHalfConstructionNotPrintedPauliFormulas
  | ternaryThresholdNotBinarySpinEigenvalue
  | recoveredQuantumAverageNotIndividualHiddenValue
  | incompatibleSpinOutcomesNotAdditive
  | twoDimensionalSpinNotGleasonDomain
  | threeDimensionalDomainNotTwoDimensionalExclusion
  | noncommutingCertaintyNotCertainMeet
  | noncollinearProjectorsNotCommuting
  | equalBornProbabilityNotContextIndependent
  | normalizedBornWeightsNotCumulativeAssignment
  | contextualBinaryValuesNotIndeterminism
  | distinctRemoteFieldsNotCurrentCoupling
  | positiveConfigurationDensityNotRemoteInfluence
  | selectedNonlocalMechanismNotUniversalNonlocality
  | contextualProjectorPartitionNotRemoteGuidanceInfluence
  | binaryThresholdNotTernaryZeroValuation
deriving DecidableEq, Repr

open Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .commutingAdditivityNotUnrestrictedAdditivity =>
      PaperFidelity.Separates CompatibleAdditive UnrestrictedAdditive
  | .apparatusContextualityNotIndeterminism =>
      PaperFidelity.Separates
        (deterministicContextualScenario.ContextualAt () .selected)
        (¬OutcomeDeterminateInEveryContext)
  | .entangledRemoteFieldsNotDynamicalApparatusInfluence =>
      PaperFidelity.Separates
        (¬HasFactorizableTwoSpinWave
              entangledWaveWithoutRemoteCurrentCoupling ∧
          HasDistinctRemoteAnalyzingFields
            entangledWaveWithoutRemoteCurrentCoupling ∧
            HasLocalGuidanceEquation
              entangledWaveWithoutRemoteCurrentCoupling)
        (HasDistantApparatusTrajectoryInfluence
          entangledWaveWithoutRemoteCurrentCoupling)
  | .namedBohmTrajectoryNotPrintedGuidanceEquations =>
      PaperFidelity.Separates
        (NamedBohmTrajectoryCalculationAt wrongNamedBohmEquationReadout)
        wrongNamedBohmEquationReadout.EquationsEightAndNineFormulaAt
  | .namedSpinHalfConstructionNotPrintedPauliFormulas =>
      PaperFidelity.Separates
        (NamedSpinHalfConstructionAt wrongNamedSpinHalfFormula)
        wrongNamedSpinHalfFormula.EquationsOneThroughThreeAndUniformAverageFormulaAt
  | .ternaryThresholdNotBinarySpinEigenvalue =>
      PaperFidelity.Separates
        (Real.sign (0 : Real) = 0)
        (IsAllowedSpinEigenvalueSign (Real.sign (0 : Real)))
  | .recoveredQuantumAverageNotIndividualHiddenValue =>
      PaperFidelity.Separates
        oppositeDispersionFreeSpinOutcomes.RecoversQuantumExpectation
        oppositeDispersionFreeSpinOutcomes.EveryIndividualValueEqualsQuantumAverage
  | .incompatibleSpinOutcomesNotAdditive =>
      PaperFidelity.Separates
        (physicalIncompatibleSternGerlachReadout
          |>.RetainsPrintedSternGerlachArrangements)
        (physicalIncompatibleSternGerlachReadout.summedOutcomeValue =
          physicalIncompatibleSternGerlachReadout.firstOutcomeValue +
            physicalIncompatibleSternGerlachReadout.secondOutcomeValue)
  | .twoDimensionalSpinNotGleasonDomain =>
      PaperFidelity.Separates
        (SpinHalfFormulaReadout.alignedPhysicalSpinHalfReadout
          |>.EquationsOneThroughThreeAndUniformAverageFormulaAt)
        (GleasonDimensionApplicable 2)
  | .threeDimensionalDomainNotTwoDimensionalExclusion =>
      PaperFidelity.Separates
        (GleasonDimensionApplicable 3)
        (GleasonDimensionApplicable 2)
  | .noncommutingCertaintyNotCertainMeet =>
      PaperFidelity.Separates
        (IndividuallyCertainProjectors physicalNoncommutingProjectorMeetReadout)
        (CertainProjectorMeet physicalNoncommutingProjectorMeetReadout)
  | .noncollinearProjectorsNotCommuting =>
      PaperFidelity.Separates
        (physicalNoncommutingProjectorMeetReadout
          |>.RetainsPrintedNoncollinearProjectors)
        physicalNoncommutingProjectorMeetReadout.ProjectorsCommute
  | .equalBornProbabilityNotContextIndependent =>
      PaperFidelity.Separates
        physicalContextualProjectorPartition.SameSelectedBornProbability
        physicalContextualProjectorPartition.ContextIndependentSelectedValue
  | .normalizedBornWeightsNotCumulativeAssignment =>
      PaperFidelity.Separates
        wrongContextualProjectorIntervalAssignment.SameSelectedBornProbability
        wrongContextualProjectorIntervalAssignment.RetainsPrintedCumulativeIntervals
  | .contextualBinaryValuesNotIndeterminism =>
      PaperFidelity.Separates
        ((physicalContextualProjectorPartition
            |>.RetainsPrintedCumulativeIntervals) ∧
          ¬physicalContextualProjectorPartition.ContextIndependentSelectedValue)
        (¬BinaryContextualProjectorValues physicalContextualProjectorPartition)
  | .distinctRemoteFieldsNotCurrentCoupling =>
      PaperFidelity.Separates
        (HasDistinctRemoteAnalyzingFields entangledWaveWithoutRemoteCurrentCoupling)
        (HasRemoteFieldCurrentCoupling entangledWaveWithoutRemoteCurrentCoupling)
  | .positiveConfigurationDensityNotRemoteInfluence =>
      PaperFidelity.Separates
        (HasConfigurationDensityFormula entangledWaveWithoutRemoteCurrentCoupling)
        (HasDistantApparatusTrajectoryInfluence
          entangledWaveWithoutRemoteCurrentCoupling)
  | .selectedNonlocalMechanismNotUniversalNonlocality =>
      PaperFidelity.Separates
        (HasDistantApparatusTrajectoryInfluence
          entangledWaveWithRemoteCurrentCoupling)
        BothComparedTwoSpinScenariosAreNonlocal
  | .contextualProjectorPartitionNotRemoteGuidanceInfluence =>
      PaperFidelity.Separates
        (physicalContextualProjectorPartition
          |>.RetainsPrintedCumulativeIntervals)
        (HasDistantApparatusTrajectoryInfluence
          entangledWaveWithoutRemoteCurrentCoupling)
  | .binaryThresholdNotTernaryZeroValuation =>
      PaperFidelity.Separates
        (SpinHalfFormulaReadout.binaryThresholdSignValue 0 = 1)
        (Real.sign (0 : Real) = 1)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 30000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | commutingAdditivityNotUnrestrictedAdditivity =>
      exact commuting_additivity_does_not_imply_incompatible_additivity
  | apparatusContextualityNotIndeterminism =>
      obtain ⟨determinate, contextual⟩ :=
        contextuality_does_not_imply_indeterminism
      exact ⟨contextual, fun indeterminate => indeterminate determinate⟩
  | entangledRemoteFieldsNotDynamicalApparatusInfluence =>
      obtain ⟨entangled, _density, remoteFields, guidance,
        _noCoupling, notInfluence⟩ :=
          nonfactorable_wavefunction_without_dynamical_bridge_has_no_influence
      exact ⟨⟨entangled, remoteFields, guidance⟩, notInfluence⟩
  | namedBohmTrajectoryNotPrintedGuidanceEquations =>
      exact named_bohm_trajectory_calculation_does_not_supply_equations_eight_and_nine
  | namedSpinHalfConstructionNotPrintedPauliFormulas =>
      exact named_spin_half_construction_does_not_supply_equations_one_through_three
  | ternaryThresholdNotBinarySpinEigenvalue =>
      exact ordinary_ternary_sign_at_threshold_is_not_a_spin_eigenvalue
  | recoveredQuantumAverageNotIndividualHiddenValue =>
      exact recovered_quantum_average_does_not_equal_each_hidden_spin_value
  | incompatibleSpinOutcomesNotAdditive =>
      exact individual_spin_outcomes_do_not_add_for_a_distinct_sum_apparatus
  | twoDimensionalSpinNotGleasonDomain =>
      exact physical_spin_half_dimension_does_not_satisfy_gleason_hypothesis
  | threeDimensionalDomainNotTwoDimensionalExclusion =>
      exact three_dimensional_gleason_domain_does_not_include_spin_half_system
  | noncommutingCertaintyNotCertainMeet =>
      have witness :=
        individually_certain_noncommuting_projectors_do_not_have_certain_meet
      exact ⟨witness.2.1, witness.2.2.2⟩
  | noncollinearProjectorsNotCommuting =>
      have witness :=
        individually_certain_noncommuting_projectors_do_not_have_certain_meet
      exact ⟨witness.1, witness.2.2.1⟩
  | equalBornProbabilityNotContextIndependent =>
      exact equal_quantum_projector_probabilities_do_not_fix_hidden_values
  | normalizedBornWeightsNotCumulativeAssignment =>
      exact normalized_born_weights_do_not_supply_cumulative_interval_assignment
  | contextualBinaryValuesNotIndeterminism =>
      have witness :=
        contextual_cumulative_intervals_still_have_determinate_binary_values
      exact ⟨⟨witness.1, witness.2.2⟩,
        fun indeterminate => indeterminate witness.2.1⟩
  | distinctRemoteFieldsNotCurrentCoupling =>
      exact
        distinct_remote_analyzing_fields_do_not_supply_guidance_current_coupling
  | positiveConfigurationDensityNotRemoteInfluence =>
      exact
        positive_configuration_density_does_not_supply_remote_apparatus_influence
  | selectedNonlocalMechanismNotUniversalNonlocality =>
      exact one_nonlocal_two_spin_mechanism_does_not_prove_universal_nonlocality
  | contextualProjectorPartitionNotRemoteGuidanceInfluence =>
      exact
        ⟨original_cumulative_projector_intervals_realize_contextual_values.1,
          positive_configuration_density_does_not_supply_remote_apparatus_influence.2⟩
  | binaryThresholdNotTernaryZeroValuation =>
      change
        SpinHalfFormulaReadout.binaryThresholdSignValue 0 = 1 ∧
          ¬Real.sign (0 : Real) = 1
      norm_num [SpinHalfFormulaReadout.binaryThresholdSignValue]

theorem fidelity_certificate
    {State : Type uState}
    {Observable : Type uObservable}
    {Context : Type uContext}
    {HiddenState : Type uHidden}
    (context : SemanticContext State Observable Context HiddenState)
    (spin : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinHalfConstruction)
    (vonNeumann : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vonNeumannCritique)
    (jauchPiron : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .jauchPironCritique)
    (gleason : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gleasonObstruction)
    (contextual : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .contextualEscape)
    (bohm : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bohmLocality) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | spinHalfConstruction => exact spin
  | vonNeumannCritique => exact vonNeumann
  | jauchPironCritique => exact jauchPiron
  | gleasonObstruction => exact gleason
  | contextualEscape => exact contextual
  | bohmLocality => exact bohm

end Fidelity

end PhysicsLogic.Papers.Bell1966
