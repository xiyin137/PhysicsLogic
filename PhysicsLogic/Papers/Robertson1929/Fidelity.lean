import PhysicsLogic.Papers.Robertson1929.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Robertson's 1929 State-Dispersion Argument

Prepared-state rms dispersions, the Schwarz-commutator derivation, canonical
and angular specializations, angular saturation, and the tentative polynomial
extension remain separate from operational measurement error and disturbance.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Robertson1929

open PhysicsLogic.Logic

namespace Fidelity

def meanRmsFormulaDependencySteps : List StepId :=
  [.retainMeanRmsFormulaPackage, .stateMeanRms]

def generalCommutatorDependencySteps : List StepId :=
  [.deriveGeneralResult, .stateMeanRms, .stateProofSetup,
    .supplySchwarzCalculation]

def generalFormulaDependencySteps : List StepId :=
  [.retainGeneralFormulaPackage] ++ generalCommutatorDependencySteps

def conjugateSpecializationDependencySteps : List StepId :=
  [.deriveConjugateResult] ++ generalCommutatorDependencySteps ++
    [.stateConjugateSetup, .supplyConjugateCalculation]

def conjugateFormulaDependencySteps : List StepId :=
  [.retainHeisenbergFormula] ++ conjugateSpecializationDependencySteps

def angularMomentumDependencySteps : List StepId :=
  [.deriveAngularResult] ++ generalCommutatorDependencySteps ++
    [.stateAngularSetup, .supplyAngularCalculation]

def angularFormulaDependencySteps : List StepId :=
  [.retainAngularFormulaPackage] ++ angularMomentumDependencySteps

def angularSaturationDependencySteps : List StepId :=
  [.deriveSaturationResult] ++ angularMomentumDependencySteps ++
    [.stateExtremalState, .supplySaturationCalculation]

def polynomialScopeDependencySteps : List StepId :=
  [.derivePolynomialResult, .statePolynomialExpansion,
    .statePolynomialAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .meanRms, expectedSteps := [.stateMeanRms] },
   { claim := .meanRmsFormula, expectedSteps := meanRmsFormulaDependencySteps },
   { claim := .proofSetup, expectedSteps := [.stateProofSetup] },
   { claim := .schwarzCalculation,
     expectedSteps := [.supplySchwarzCalculation] },
   { claim := .generalResult,
     expectedSteps := generalCommutatorDependencySteps },
   { claim := .generalFormula, expectedSteps := generalFormulaDependencySteps },
   { claim := .sharedResult,
     expectedSteps := [.realizeSharedResult] ++
       generalCommutatorDependencySteps },
   { claim := .conjugateSetup, expectedSteps := [.stateConjugateSetup] },
   { claim := .conjugateCalculation,
     expectedSteps := [.supplyConjugateCalculation] },
   { claim := .conjugateResult,
     expectedSteps := conjugateSpecializationDependencySteps },
   { claim := .heisenbergFormula,
     expectedSteps := conjugateFormulaDependencySteps },
   { claim := .angularSetup, expectedSteps := [.stateAngularSetup] },
   { claim := .angularCalculation,
     expectedSteps := [.supplyAngularCalculation] },
   { claim := .angularResult, expectedSteps := angularMomentumDependencySteps },
   { claim := .angularFormula, expectedSteps := angularFormulaDependencySteps },
   { claim := .extremalState, expectedSteps := [.stateExtremalState] },
   { claim := .saturationCalculation,
     expectedSteps := [.supplySaturationCalculation] },
   { claim := .saturationResult,
     expectedSteps := angularSaturationDependencySteps },
   { claim := .polynomialExpansion,
     expectedSteps := [.statePolynomialExpansion] },
   { claim := .polynomialAssessment,
     expectedSteps := [.statePolynomialAssessment] },
   { claim := .polynomialResult,
     expectedSteps := polynomialScopeDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .meanRms, expectedStatuses := [.definition] },
   { claim := .meanRmsFormula,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .proofSetup, expectedStatuses := [.importedResult] },
   { claim := .schwarzCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .generalResult,
     expectedStatuses := [.paperDerivation, .definition, .importedResult] },
   { claim := .generalFormula,
     expectedStatuses := [.paperDerivation, .definition, .importedResult] },
   { claim := .sharedResult,
     expectedStatuses := [.paperDerivation, .definition, .importedResult] },
   { claim := .conjugateSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .conjugateCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .conjugateResult,
     expectedStatuses := [.paperDerivation, .definition, .importedResult,
       .physicalPrinciple] },
   { claim := .heisenbergFormula,
     expectedStatuses := [.paperDerivation, .definition, .importedResult,
       .physicalPrinciple] },
   { claim := .angularSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .angularCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .angularResult,
     expectedStatuses := [.paperDerivation, .definition, .importedResult,
       .physicalPrinciple] },
   { claim := .angularFormula,
     expectedStatuses := [.paperDerivation, .definition, .importedResult,
       .physicalPrinciple] },
   { claim := .extremalState, expectedStatuses := [.physicalPrinciple] },
   { claim := .saturationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .saturationResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .definition, .importedResult, .physicalPrinciple] },
   { claim := .polynomialExpansion,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .polynomialAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .polynomialResult,
     expectedStatuses := [.authorExpectation, .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .meanRmsDefinitions, expectedRoutes := [] },
   { route := .generalCommutatorProof,
     expectedRoutes := [.meanRmsDefinitions] },
   { route := .conjugateSpecialization,
     expectedRoutes := [.generalCommutatorProof] },
   { route := .angularMomentumApplication,
     expectedRoutes := [.generalCommutatorProof] },
   { route := .angularSaturation,
     expectedRoutes := [.angularMomentumApplication] },
   { route := .polynomialOperatorScope,
     expectedRoutes := [.generalCommutatorProof] }]

inductive BoundaryId where
  | namedGeneralBoundNotPrintedCommutatorFormulas
  | namedAngularBoundNotPrintedAngularFormulas
  | vacuousSchwarzCalculationNotPreparedProof
  | vacuousSchwarzCalculationNotEstablishedBound
  | meanAndRmsDefinitionsNotCommutatorBound
  | calculatedCommutatorNotStrictlyPositiveBound
  | angularUncertaintyNotSaturation
  | linearOperatorProofNotPolynomialExtension
  | expandableOperatorNotProvedPolynomialExtension
  | conjugateNormalizationNotUnconjugatedNormalization
  | unnormalizedWavefunctionNotPreparedSourceState
  | imaginaryMeanNotHermitianObservable
  | rawSecondMomentNotCenteredVariance
  | reversedCommutatorNotSourceOrder
  | signedCommutatorNotAbsoluteLowerBound
  | negativeCommutatorNotNegativeLowerBound
  | nonzeroOperatorCommutatorNotNonzeroStateExpectation
  | nonzeroOperatorCommutatorNotPositiveStateBound
  | positiveDispersionsNotPositiveStateBound
  | zeroStateBoundNotVanishingStateDispersions
  | sameObservablesNotStateIndependentBound
  | validStateUncertaintyNotSaturation
  | preparedDispersionNotApparatusDisturbance
  | zeroMagneticSpinOneNotPositiveAngularBound
  | zeroMagneticSpinOneNotAngularSaturation
  | extremalSpinOneNotZeroMagneticState
  | zeroMagneticSpinOneNotExtremalVariance
  | hermitianObservablesNotCommutingObservables
  | zeroCommutatorExpectationNotCommutingObservables
  | centeredEigenstateNotPositiveStateDispersions
  | doubledSchwarzNormNotSingleVariance
  | antisymmetricPairingNotSymmetricPairing
  | zeroDoubledOverlapNotZeroCovariance
  | singleSchwarzSaturationNotDoubledSaturation
deriving DecidableEq, Repr

open RobertsonFramework.Countermodels
open FiniteRobertsonOperatorReadout
open FiniteRobertsonAngularReadout

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedGeneralBoundNotPrintedCommutatorFormulas =>
      PaperFidelity.Separates
        boundedProductWithWrongCommutator.HasDispersionProductBound
        boundedProductWithWrongCommutator.RetainsPrintedCommutatorFormulas
  | .namedAngularBoundNotPrintedAngularFormulas =>
      PaperFidelity.Separates angularBoundWithWrongMean.HasAngularProductBound
        angularBoundWithWrongMean.RetainsPrintedAngularFormulas
  | .vacuousSchwarzCalculationNotPreparedProof =>
      PaperFidelity.Separates unavailableSchwarzPair.HasSchwarzCalculation
        unavailableSchwarzPair.HasProofSetup
  | .vacuousSchwarzCalculationNotEstablishedBound =>
      PaperFidelity.Separates unavailableSchwarzPair.HasSchwarzCalculation
        unavailableSchwarzPair.HasUncertaintyResult
  | .meanAndRmsDefinitionsNotCommutatorBound =>
      PaperFidelity.Separates
        definedMeansWithoutProductBound.HasMeanAndRmsDefinitions
        definedMeansWithoutProductBound.HasCommutatorInequality
  | .calculatedCommutatorNotStrictlyPositiveBound =>
      PaperFidelity.Separates
        vanishingCommutatorExpectation.HasCalculatedCommutator
        vanishingCommutatorExpectation.HasPositiveStateBound
  | .angularUncertaintyNotSaturation =>
      PaperFidelity.Separates strictAngularBound.SatisfiesAngularUncertainty
        strictAngularBound.SaturatesAngularUncertainty
  | .linearOperatorProofNotPolynomialExtension =>
      PaperFidelity.Separates
        linearProofWithUnanalyzedQuadraticTerms.HasLinearMomentumProof
        linearProofWithUnanalyzedQuadraticTerms.HasPolynomialExtension
  | .expandableOperatorNotProvedPolynomialExtension =>
      PaperFidelity.Separates
        linearProofWithUnanalyzedQuadraticTerms.IsExpandableInMomentumPowers
        linearProofWithUnanalyzedQuadraticTerms.HasPolynomialExtension
  | .conjugateNormalizationNotUnconjugatedNormalization =>
      PaperFidelity.Separates
        (finiteRobertsonNormSquared equatorialComplexState = 1)
        (unconjugatedRobertsonNormSquared equatorialComplexState = 1)
  | .unnormalizedWavefunctionNotPreparedSourceState =>
      PaperFidelity.Separates
        (finiteRobertsonNormSquared
          unnormalizedPreparedStateReadout.preparedState = 4)
        unnormalizedPreparedStateReadout.SourceNormalizedHermitianSetupAt
  | .imaginaryMeanNotHermitianObservable =>
      PaperFidelity.Separates
        (finiteRobertsonExpectation
          imaginaryMeanObservableReadout.preparedState
            imaginaryMeanObservableReadout.leftObservable = Complex.I)
        imaginaryMeanObservableReadout.SourceNormalizedHermitianSetupAt
  | .rawSecondMomentNotCenteredVariance =>
      PaperFidelity.Separates
        ((finiteRobertsonExpectation
          centeredEigenstateReadout.preparedState
            (centeredEigenstateReadout.leftObservable *
              centeredEigenstateReadout.leftObservable)).re = 1)
        (finiteRobertsonVariance
          centeredEigenstateReadout.preparedState
            centeredEigenstateReadout.leftObservable = 1)
  | .reversedCommutatorNotSourceOrder =>
      PaperFidelity.Separates
        (finiteRobertsonExpectation spinUpState
          (finiteRobertsonCommutator pauliObservableX pauliObservableY) =
            2 * Complex.I)
        reversedSourceCommutatorReadout.SourceCommutatorExpectationAt
  | .signedCommutatorNotAbsoluteLowerBound =>
      PaperFidelity.Separates
        signedInsteadOfAbsoluteBoundReadout.SourceCommutatorExpectationAt
        signedInsteadOfAbsoluteBoundReadout.SourceHalfAbsoluteCommutatorBoundAt
  | .negativeCommutatorNotNegativeLowerBound =>
      PaperFidelity.Separates
        (negativeCommutatorPositiveBoundReadout.SourceRobertsonUncertaintyAt ∧
          negativeCommutatorPositiveBoundReadout.commutatorExpectation.im < 0)
        (negativeCommutatorPositiveBoundReadout.lowerBound < 0)
  | .nonzeroOperatorCommutatorNotNonzeroStateExpectation =>
      PaperFidelity.Separates
        noncommutingZeroBoundReadout.HasNonzeroOperatorCommutatorAt
        noncommutingZeroBoundReadout.HasNonzeroCommutatorExpectationAt
  | .nonzeroOperatorCommutatorNotPositiveStateBound =>
      PaperFidelity.Separates
        noncommutingZeroBoundReadout.HasNonzeroOperatorCommutatorAt
        noncommutingZeroBoundReadout.HasStrictlyPositiveBoundAt
  | .positiveDispersionsNotPositiveStateBound =>
      PaperFidelity.Separates
        noncommutingZeroBoundReadout.HasStrictlyPositiveDispersionsAt
        noncommutingZeroBoundReadout.HasStrictlyPositiveBoundAt
  | .zeroStateBoundNotVanishingStateDispersions =>
      PaperFidelity.Separates
        (noncommutingZeroBoundReadout.lowerBound = 0)
        (noncommutingZeroBoundReadout.leftDispersion = 0 ∨
          noncommutingZeroBoundReadout.rightDispersion = 0)
  | .sameObservablesNotStateIndependentBound =>
      PaperFidelity.Separates
        (saturatedPositiveBoundReadout.leftObservable =
            noncommutingZeroBoundReadout.leftObservable ∧
          saturatedPositiveBoundReadout.rightObservable =
            noncommutingZeroBoundReadout.rightObservable)
        (saturatedPositiveBoundReadout.lowerBound =
          noncommutingZeroBoundReadout.lowerBound)
  | .validStateUncertaintyNotSaturation =>
      PaperFidelity.Separates
        noncommutingZeroBoundReadout.SourceRobertsonUncertaintyAt
        noncommutingZeroBoundReadout.SaturatesRobertsonBoundAt
  | .preparedDispersionNotApparatusDisturbance =>
      PaperFidelity.Separates
        positiveDispersionWithoutApparatusTradeoff.SourceStateDispersionAt
        positiveDispersionWithoutApparatusTradeoff.ApparatusProductTradeoffAt
  | .zeroMagneticSpinOneNotPositiveAngularBound =>
      PaperFidelity.Separates
        (finiteRobertsonAngularNormSquared spinOneZeroMagneticState = 1 ∧
          finiteRobertsonAngularExpectation
            spinOneZeroMagneticState spinOneTotalAngularSquare = 2)
        (SourceAngularStrictlyPositiveBoundAt spinOneZeroMagneticState)
  | .zeroMagneticSpinOneNotAngularSaturation =>
      PaperFidelity.Separates
        (finiteRobertsonAngularVariance
            spinOneZeroMagneticState spinOneAngularX = 1 ∧
          finiteRobertsonAngularVariance
            spinOneZeroMagneticState spinOneAngularY = 1)
        (SourceAngularVarianceSaturationAt spinOneZeroMagneticState)
  | .extremalSpinOneNotZeroMagneticState =>
      PaperFidelity.Separates
        (SourceAngularVarianceSaturationAt spinOneExtremalMagneticState)
        (finiteRobertsonAngularExpectation
          spinOneExtremalMagneticState spinOneAngularZ = 0)
  | .zeroMagneticSpinOneNotExtremalVariance =>
      PaperFidelity.Separates
        (finiteRobertsonAngularVariance
          spinOneZeroMagneticState spinOneAngularX = 1)
        (finiteRobertsonAngularVariance
          spinOneZeroMagneticState spinOneAngularX = 1 / 2)
  | .hermitianObservablesNotCommutingObservables =>
      PaperFidelity.Separates
        saturatedPositiveBoundReadout.SourceNormalizedHermitianSetupAt
        (finiteRobertsonCommutator
          saturatedPositiveBoundReadout.leftObservable
            saturatedPositiveBoundReadout.rightObservable = 0)
  | .zeroCommutatorExpectationNotCommutingObservables =>
      PaperFidelity.Separates
        (finiteRobertsonExpectation equatorialComplexState
          (finiteRobertsonCommutator pauliObservableX pauliObservableY) = 0)
        (finiteRobertsonCommutator pauliObservableX pauliObservableY = 0)
  | .centeredEigenstateNotPositiveStateDispersions =>
      PaperFidelity.Separates
        centeredEigenstateReadout.SourceRobertsonUncertaintyAt
        centeredEigenstateReadout.HasStrictlyPositiveDispersionsAt
  | .doubledSchwarzNormNotSingleVariance =>
      PaperFidelity.Separates
        saturatedPositiveBoundReadout.SourceRobertsonUncertaintyAt
        (finiteRobertsonDoubledNormSquare spinUpState pauliObservableX =
          finiteRobertsonVariance spinUpState pauliObservableX)
  | .antisymmetricPairingNotSymmetricPairing =>
      PaperFidelity.Separates
        (finiteRobertsonDoubledOverlap spinUpState pauliObservableX pauliObservableY =
          2 * Complex.I)
        (finiteRobertsonSymmetricDoubledOverlap
          spinUpState pauliObservableX pauliObservableY = 2 * Complex.I)
  | .zeroDoubledOverlapNotZeroCovariance =>
      PaperFidelity.Separates
        (finiteRobertsonDoubledOverlap
          equatorialComplexState pauliObservableX pauliObservableY = 0)
        (finiteRobertsonSingleOverlap
          equatorialComplexState pauliObservableX pauliObservableY = 0)
  | .singleSchwarzSaturationNotDoubledSaturation =>
      PaperFidelity.Separates
        (Complex.normSq (finiteRobertsonSingleOverlap
          equatorialComplexState pauliObservableX pauliObservableY) =
          finiteRobertsonVariance equatorialComplexState pauliObservableX *
            finiteRobertsonVariance equatorialComplexState pauliObservableY)
        (Complex.normSq (finiteRobertsonDoubledOverlap
          equatorialComplexState pauliObservableX pauliObservableY) =
          finiteRobertsonDoubledNormSquare equatorialComplexState pauliObservableX *
            finiteRobertsonDoubledNormSquare equatorialComplexState pauliObservableY)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedGeneralBoundNotPrintedCommutatorFormulas =>
      exact named_general_uncertainty_relations_do_not_supply_printed_formulas
  | namedAngularBoundNotPrintedAngularFormulas =>
      exact named_angular_relations_do_not_supply_printed_formulas
  | vacuousSchwarzCalculationNotPreparedProof =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ReducedSchwarzProofReadout.HasSchwarzCalculation,
        ReducedSchwarzProofReadout.HasProofSetup,
        ReducedSchwarzProofReadout.HasUncertaintyResult,
        unavailableSchwarzPair]
  | vacuousSchwarzCalculationNotEstablishedBound =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ReducedSchwarzProofReadout.HasSchwarzCalculation,
        ReducedSchwarzProofReadout.HasProofSetup,
        ReducedSchwarzProofReadout.HasUncertaintyResult,
        unavailableSchwarzPair]
  | meanAndRmsDefinitionsNotCommutatorBound =>
      exact mean_and_rms_definitions_do_not_supply_commutator_inequality
  | calculatedCommutatorNotStrictlyPositiveBound =>
      exact a_calculated_commutator_need_not_give_a_positive_state_bound
  | angularUncertaintyNotSaturation =>
      exact angular_uncertainty_does_not_imply_saturation
  | linearOperatorProofNotPolynomialExtension =>
      exact
        ⟨linear_operator_proof_does_not_establish_polynomial_extension.1,
          linear_operator_proof_does_not_establish_polynomial_extension.2.2⟩
  | expandableOperatorNotProvedPolynomialExtension =>
      exact
        ⟨linear_operator_proof_does_not_establish_polynomial_extension.2.1,
          linear_operator_proof_does_not_establish_polynomial_extension.2.2⟩
  | conjugateNormalizationNotUnconjugatedNormalization =>
      exact removing_conjugation_destroys_complex_state_normalization
  | unnormalizedWavefunctionNotPreparedSourceState =>
      exact an_unnormalized_wavefunction_is_not_a_source_prepared_state
  | imaginaryMeanNotHermitianObservable =>
      exact a_nonhermitian_observable_can_have_an_imaginary_state_mean
  | rawSecondMomentNotCenteredVariance =>
      refine ⟨raw_second_moment_is_not_centered_eigenstate_variance.1, ?_⟩
      rw [raw_second_moment_is_not_centered_eigenstate_variance.2]
      norm_num
  | reversedCommutatorNotSourceOrder =>
      exact ⟨spin_up_has_positive_imaginary_commutator_expectation,
        reversing_commutator_order_changes_the_source_expectation⟩
  | signedCommutatorNotAbsoluteLowerBound =>
      exact a_signed_commutator_is_not_robertsons_absolute_lower_bound
  | negativeCommutatorNotNegativeLowerBound =>
      refine ⟨⟨negative_commutator_still_has_positive_absolute_bound, ?_⟩, ?_⟩
      · norm_num [negativeCommutatorPositiveBoundReadout]
      · norm_num [negativeCommutatorPositiveBoundReadout,
          saturatedPositiveBoundReadout]
  | nonzeroOperatorCommutatorNotNonzeroStateExpectation =>
      exact noncommuting_observables_need_not_have_nonzero_state_commutator
  | nonzeroOperatorCommutatorNotPositiveStateBound =>
      exact nonzero_operator_commutator_need_not_give_a_positive_bound
  | positiveDispersionsNotPositiveStateBound =>
      exact strictly_positive_state_dispersions_need_not_give_a_positive_bound
  | zeroStateBoundNotVanishingStateDispersions =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        noncommutingZeroBoundReadout]
  | sameObservablesNotStateIndependentBound =>
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      norm_num [saturatedPositiveBoundReadout, noncommutingZeroBoundReadout]
  | validStateUncertaintyNotSaturation =>
      exact valid_state_uncertainty_does_not_imply_saturation
  | preparedDispersionNotApparatusDisturbance =>
      exact state_dispersion_uncertainty_does_not_imply_apparatus_disturbance
  | zeroMagneticSpinOneNotPositiveAngularBound =>
      exact ⟨⟨zero_magnetic_angular_state_is_normalized,
        zero_magnetic_angular_state_has_l_one_total_square⟩,
          zero_magnetic_angular_state_has_no_strictly_positive_bound⟩
  | zeroMagneticSpinOneNotAngularSaturation =>
      exact ⟨⟨zero_magnetic_angular_state_has_source_component_variances.1,
        zero_magnetic_angular_state_has_source_component_variances.2.1⟩,
          zero_magnetic_angular_state_does_not_saturate_source_bound⟩
  | extremalSpinOneNotZeroMagneticState =>
      refine ⟨extremal_magnetic_angular_state_saturates_source_bound, ?_⟩
      rw [extremal_magnetic_angular_state_has_source_component_means.2.2]
      norm_num
  | zeroMagneticSpinOneNotExtremalVariance =>
      refine ⟨zero_magnetic_angular_state_has_source_component_variances.1, ?_⟩
      rw [zero_magnetic_angular_state_has_source_component_variances.1]
      norm_num
  | hermitianObservablesNotCommutingObservables =>
      exact ⟨spin_up_realizes_source_state_dependent_uncertainty.1.1,
        pauli_observable_commutator_is_nonzero⟩
  | zeroCommutatorExpectationNotCommutingObservables =>
      exact ⟨equatorial_state_has_zero_commutator_expectation,
        pauli_observable_commutator_is_nonzero⟩
  | centeredEigenstateNotPositiveStateDispersions =>
      refine ⟨centered_eigenstate_realizes_zero_dispersion_uncertainty, ?_⟩
      norm_num [HasStrictlyPositiveDispersionsAt, centeredEigenstateReadout]
  | doubledSchwarzNormNotSingleVariance =>
      exact doubled_schwarz_norm_is_not_the_single_variance
  | antisymmetricPairingNotSymmetricPairing =>
      exact symmetric_pairing_loses_the_source_commutator
  | zeroDoubledOverlapNotZeroCovariance =>
      exact zero_doubled_overlap_does_not_erase_centered_covariance
  | singleSchwarzSaturationNotDoubledSaturation =>
      exact single_vector_schwarz_saturation_does_not_saturate_source_pairing

theorem fidelity_certificate
    {T : RobertsonTypes}
    (context : SemanticContext T)
    (meanRms : context.framework.MeanRmsSetup)
    (proofSetup : context.framework.OneParticleLinearOperatorProofLocalSetup)
    (schwarzCalculation : context.framework.SchwarzCommutatorCalculation)
    (conjugateSetup : context.framework.ConjugateSpecializationSetup)
    (conjugateCalculation :
      context.framework.ConjugateSpecializationCalculation)
    (angularSetup : context.framework.AngularMomentumSetup)
    (angularCalculation : context.framework.AngularMomentumCalculation)
    (extremal : context.framework.ExtremalMagneticStateSetup)
    (saturationCalculation : context.framework.AngularSaturationCalculation)
    (expandable :
      context.framework.operatorsExpandableInMomentumPowersAt
        context.framework.observableA context.framework.observableB
          context.framework.selectedRegime)
    (assessment : context.framework.PolynomialOperatorScopeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route routeMem
  have routeIdMem : route.id ∈ routedArgument.routeIds :=
    List.mem_map_of_mem routeMem
  exact context.route_semantic_realization_is_exhaustive meanRms proofSetup
    schwarzCalculation conjugateSetup conjugateCalculation angularSetup
      angularCalculation extremal saturationCalculation expandable assessment
      route.id routeIdMem

end Fidelity

end PhysicsLogic.Papers.Robertson1929
