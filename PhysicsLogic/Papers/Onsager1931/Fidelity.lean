import PhysicsLogic.Papers.Onsager1931.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Onsager's 1931 Reciprocity Paper

The independently reviewed ledgers distinguish thermodynamic positivity,
chemical detailed balance, the fluctuation-regression bridge, the printed
heat-fluctuation formulas, controlled macroscopic scope, least dissipation,
stationary flow, magnetic and rotating-frame exceptions, and the explicitly
deferred general transport theorem. Concrete countermodels prevent these
physically distinct premises and conclusions from being conflated.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Onsager1931

open PhysicsLogic.Logic

namespace Fidelity

def thermodynamicScopeDependencySteps : List StepId :=
  [.deriveTransportResult, .stateTransportSetup,
    .supplyPositivityCalculation, .stateThermodynamicAssessment]

def chemicalDetailedBalanceDependencySteps : List StepId :=
  [.deriveChemicalResult, .stateChemicalSetup, .stateChemicalReversibility,
    .stateChemicalNearEquilibrium, .supplyBalanceCalculation,
    .supplyLinearizationCalculation]

def heatFluctuationSourceFormulaDependencySteps : List StepId :=
  [.retainFluctuationSourceFormula, .stateFluctuationSetup,
    .stateRegressionAssumption, .supplyCorrelationCalculation,
    .stateCoefficientIdentification, .supplyReciprocityCalculation]

def fluctuationReciprocityDependencySteps : List StepId :=
  [.deriveFluctuationResult, .stateFluctuationSetup,
    .stateRegressionAssumption, .supplyCorrelationCalculation,
    .stateCoefficientIdentification, .supplyReciprocityCalculation,
    .retainFluctuationSourceFormula]

def crystalSpiralAssessmentDependencySteps : List StepId :=
  [.deriveCrystalSpiralResult, .deriveFluctuationResult,
    .stateFluctuationSetup, .stateRegressionAssumption,
    .supplyCorrelationCalculation, .stateCoefficientIdentification,
    .supplyReciprocityCalculation, .retainFluctuationSourceFormula,
    .stateCrystalSpiralSetup, .stateSpiralNullEvidence,
    .calculatePrincipalAxisConsequence]

def controlledRegressionDependencySteps : List StepId :=
  [.deriveApproximationResult, .stateApproximationSetup,
    .supplyApproximationCalculation]

def dissipationVariationalDependencySteps : List StepId :=
  [.deriveDissipationResult, .stateDissipationSetup,
    .deriveFluctuationResult, .stateFluctuationSetup,
    .stateRegressionAssumption, .supplyCorrelationCalculation,
    .stateCoefficientIdentification, .supplyReciprocityCalculation,
    .retainFluctuationSourceFormula, .stateDissipationLocalSetup,
    .supplyPotentialCalculation, .supplyVariationalCalculation,
    .stateIsolatedBoundarySetup, .stateIsolatedZeroExchange,
    .supplyIsolatedSpecialization]

def stationaryFlowDependencySteps : List StepId :=
  [.deriveStationaryResult, .stateStationarySetup,
    .deriveDissipationResult, .stateDissipationSetup,
    .deriveFluctuationResult, .stateFluctuationSetup,
    .stateRegressionAssumption, .supplyCorrelationCalculation,
    .stateCoefficientIdentification, .supplyReciprocityCalculation,
    .retainFluctuationSourceFormula, .stateDissipationLocalSetup,
    .supplyPotentialCalculation, .supplyVariationalCalculation,
    .stateIsolatedBoundarySetup, .stateIsolatedZeroExchange,
    .supplyIsolatedSpecialization, .stateStationaryLocalSetup,
    .supplyStationaryCalculation]

def magneticAndRotatingExceptionsDependencySteps : List StepId :=
  [.deriveNonreversibleResult, .deriveMagneticResult,
    .stateMagneticSetup, .deriveFluctuationResult,
    .stateFluctuationSetup, .stateRegressionAssumption,
    .supplyCorrelationCalculation, .stateCoefficientIdentification,
    .supplyReciprocityCalculation, .retainFluctuationSourceFormula,
    .deriveDissipationResult, .stateDissipationSetup,
    .stateDissipationLocalSetup, .supplyPotentialCalculation,
    .supplyVariationalCalculation, .stateIsolatedBoundarySetup,
    .stateIsolatedZeroExchange, .supplyIsolatedSpecialization,
    .stateMagneticLocalSetup, .supplyMagneticFailureCalculation,
    .supplyMagneticModifiedCalculation, .deriveCoriolisResult,
    .stateCoriolisSetup, .supplyCoriolisCalculation]

def qualifiedPartIConclusionDependencySteps : List StepId :=
  [.deriveQualifiedConclusion, .stateScopeSetup,
    .deriveFluctuationResult, .stateFluctuationSetup,
    .stateRegressionAssumption, .supplyCorrelationCalculation,
    .stateCoefficientIdentification, .supplyReciprocityCalculation,
    .retainFluctuationSourceFormula, .deriveCrystalSpiralResult,
    .stateCrystalSpiralSetup, .stateSpiralNullEvidence,
    .calculatePrincipalAxisConsequence, .stateScopeLocalSetup,
    .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .transportResult,
     expectedSteps := thermodynamicScopeDependencySteps },
   { claim := .chemicalResult,
     expectedSteps := chemicalDetailedBalanceDependencySteps },
   { claim := .fluctuationSourceFormula,
     expectedSteps := heatFluctuationSourceFormulaDependencySteps },
   { claim := .fluctuationResult,
     expectedSteps := fluctuationReciprocityDependencySteps },
   { claim := .crystalSpiralResult,
     expectedSteps := crystalSpiralAssessmentDependencySteps },
   { claim := .approximationResult,
     expectedSteps := controlledRegressionDependencySteps },
   { claim := .dissipationResult,
     expectedSteps := dissipationVariationalDependencySteps },
   { claim := .stationaryResult,
     expectedSteps := stationaryFlowDependencySteps },
   { claim := .nonreversibleResult,
     expectedSteps := magneticAndRotatingExceptionsDependencySteps },
   { claim := .qualifiedConclusion,
     expectedSteps := qualifiedPartIConclusionDependencySteps },
   { claim := .magneticResult,
     expectedSteps :=
       [.deriveMagneticResult, .stateMagneticSetup, .deriveFluctuationResult,
        .stateFluctuationSetup, .stateRegressionAssumption, .supplyCorrelationCalculation,
        .stateCoefficientIdentification, .supplyReciprocityCalculation,
        .retainFluctuationSourceFormula, .deriveDissipationResult, .stateDissipationSetup,
        .stateDissipationLocalSetup, .supplyPotentialCalculation,
        .supplyVariationalCalculation, .stateIsolatedBoundarySetup,
        .stateIsolatedZeroExchange, .supplyIsolatedSpecialization, .stateMagneticLocalSetup,
        .supplyMagneticFailureCalculation, .supplyMagneticModifiedCalculation] },
   { claim := .coriolisResult,
     expectedSteps :=
       [.deriveCoriolisResult, .stateCoriolisSetup, .supplyCoriolisCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .transportResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .chemicalResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .fluctuationSourceFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .fluctuationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .crystalSpiralResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .approximationResult,
     expectedStatuses := [.controlledApproximation] },
   { claim := .dissipationResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .physicalPrinciple] },
   { claim := .stationaryResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .physicalPrinciple] },
   { claim := .nonreversibleResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .physicalPrinciple] },
   { claim := .qualifiedConclusion,
     expectedStatuses :=
       [.deferredCalculation, .definition, .paperDerivation,
         .physicalPrinciple, .interpretiveInference] },
   { claim := .magneticResult,
     expectedStatuses :=
       [.paperDerivation, .definition, .physicalPrinciple] },
   { claim := .coriolisResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .thermodynamicScope, expectedRoutes := [] },
   { route := .chemicalDetailedBalanceAnalogy, expectedRoutes := [] },
   { route := .fluctuationReciprocity, expectedRoutes := [] },
   { route := .crystalSpiralAssessment,
     expectedRoutes := [.fluctuationReciprocity] },
   { route := .regressionApproximationScope, expectedRoutes := [] },
   { route := .dissipationVariationalPrinciple,
     expectedRoutes := [.fluctuationReciprocity] },
   { route := .stationaryFlow,
     expectedRoutes := [.dissipationVariationalPrinciple] },
   { route := .magneticAndRotatingExceptions,
     expectedRoutes :=
       [.fluctuationReciprocity, .dissipationVariationalPrinciple] },
   { route := .partIScope,
     expectedRoutes := [.fluctuationReciprocity, .crystalSpiralAssessment] }]

inductive BoundaryId where
  | positiveEntropyNotReciprocity
  | stationaryCycleNotDetailedBalance
  | ensembleRegressionNotPathwiseRegression
  | macroscopicWindowNotMicroscopicLag
  | namedChemicalRateLawNotPrintedSourceFormula
  | heatFluctuationFormulasNotReversalSymmetry
  | heatFluctuationFormulasNotVanishingSpiral
  | zeroFieldReciprocityNotSameFieldMagneticReciprocity
  | inertialDissipationNotRotatingFrameDissipation
  | anisotropicHeatReciprocityNotGeneralTransportTheorem
  | microscopicReversibilityNotRegressionBridge
  | microscopicReversibilityNotMacroscopicReciprocity
  | nullSpiralSearchNotEstablishedReciprocity
  | reversedFieldReciprocityNotSameFieldMicroscopicBalance
  | reversedFieldReciprocityNotSameFieldReciprocity
  | physicalEntropyIdentityNotIdentityInTrialFlow
  | actualMaximumNotMaximumOfSubstitutedDissipation
  | actualMaximumNotUnconstrainedEntropyMaximum
  | strictDissipationAndConstitutiveFlowNotReciprocity
  | strictDissipationAndConstitutiveFlowNotMaximum
  | nonnegativeDissipationNotStrictDissipation
  | positivePhysicalDissipationNotUniqueMaximum
  | identicalDissipationNotIdenticalResistiveForce
  | sameConstitutiveFlowNotTemperatureIndependentFunctionals
deriving DecidableEq, Repr

open HeatFluctuationFormulaReadout.Countermodels
open ReciprocalRelationsFramework.Countermodels
open DissipationFunctional.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .positiveEntropyNotReciprocity =>
      PaperFidelity.Separates
        (EntropyProductionNonnegative positiveEntropyWithoutReciprocity)
        (ReciprocalCrossCoefficients positiveEntropyWithoutReciprocity)
  | .stationaryCycleNotDetailedBalance =>
      PaperFidelity.Separates
        (StationaryChemicalCycle circulatingChemicalCycle)
        (DetailedBalance circulatingChemicalCycle)
  | .ensembleRegressionNotPathwiseRegression =>
      PaperFidelity.Separates
        ensembleAverageMatchesMacroscopicLaw
        everyRealizationMatchesMacroscopicLaw
  | .macroscopicWindowNotMicroscopicLag =>
      PaperFidelity.Separates
        (asymptoticValidity.validAt () 10)
        (asymptoticValidity.validAt () (1 / 2))
  | .namedChemicalRateLawNotPrintedSourceFormula =>
      PaperFidelity.Separates
        (PositiveChemicalRateLaw wrongChemicalTriangleFormula)
        wrongChemicalTriangleFormula.SourceFormulaAt
  | .heatFluctuationFormulasNotReversalSymmetry =>
      PaperFidelity.Separates
        asymmetricCorrelation.EquationFourNineAt
        asymmetricCorrelation.EquationFourTenAt
  | .heatFluctuationFormulasNotVanishingSpiral =>
      PaperFidelity.Separates
        asymmetricCorrelation.EquationFourNineAt
        asymmetricCorrelation.EquationFourElevenAt
  | .zeroFieldReciprocityNotSameFieldMagneticReciprocity =>
      PaperFidelity.Separates
        (SameFieldReciprocity zeroFieldTransport ∧
          ModifiedFieldReversal magneticTransport)
        (SameFieldReciprocity magneticTransport)
  | .inertialDissipationNotRotatingFrameDissipation =>
      PaperFidelity.Separates
        (OrdinaryLeastDissipationInFrame inertialTransport)
        (OrdinaryLeastDissipationInFrame rotatingTransport)
  | .anisotropicHeatReciprocityNotGeneralTransportTheorem =>
      PaperFidelity.Separates
        (AnisotropicHeatReciprocity heatOnlyReciprocity)
        (GeneralTransportReciprocity heatOnlyReciprocity)
  | .microscopicReversibilityNotRegressionBridge =>
      PaperFidelity.Separates
        (MicroscopicReversible reversibleWithoutRegression)
        (RegressionBridge reversibleWithoutRegression)
  | .microscopicReversibilityNotMacroscopicReciprocity =>
      PaperFidelity.Separates
        (MicroscopicReversible reversibleWithoutRegression)
        (MacroscopicReciprocity reversibleWithoutRegression)
  | .nullSpiralSearchNotEstablishedReciprocity =>
      PaperFidelity.Separates
        (SpiralSearchSensitive sensitiveNullSpiralSearch ∧
          ¬SpiralObserved sensitiveNullSpiralSearch)
        (ReciprocityEstablishedBySpiralSearch sensitiveNullSpiralSearch)
  | .reversedFieldReciprocityNotSameFieldMicroscopicBalance =>
      PaperFidelity.Separates
        onsagerMagneticReversalReadout.HasFieldReversedParityReciprocityAt
        onsagerMagneticReversalReadout.HasSameFieldMicroscopicBalanceAt
  | .reversedFieldReciprocityNotSameFieldReciprocity =>
      PaperFidelity.Separates
        onsagerMagneticReversalReadout.HasFieldReversedParityReciprocityAt
        onsagerMagneticReversalReadout.HasSameFieldParityReciprocityAt
  | .physicalEntropyIdentityNotIdentityInTrialFlow =>
      PaperFidelity.Separates
        (reciprocal.NonvacuousDissipationMaximumAt physical)
        (∀ flow, reciprocal.entropySupply flow = 2 * reciprocal.dissipation flow)
  | .actualMaximumNotMaximumOfSubstitutedDissipation =>
      PaperFidelity.Separates
        (reciprocal.NonvacuousDissipationMaximumAt physical)
        (∀ flow, reciprocal.dissipation flow ≤ reciprocal.dissipation physical)
  | .actualMaximumNotUnconstrainedEntropyMaximum =>
      PaperFidelity.Separates
        (reciprocal.NonvacuousDissipationMaximumAt physical)
        (∀ flow, reciprocal.entropySupply flow ≤ reciprocal.entropySupply physical)
  | .strictDissipationAndConstitutiveFlowNotReciprocity =>
      PaperFidelity.Separates
        (skew.StrictDissipationAt ∧ skew.ConstitutiveAt skewPhysical)
        skew.ReciprocalAt
  | .strictDissipationAndConstitutiveFlowNotMaximum =>
      PaperFidelity.Separates
        (skew.StrictDissipationAt ∧ skew.ConstitutiveAt skewPhysical)
        (skew.MaximumAt skewPhysical)
  | .nonnegativeDissipationNotStrictDissipation =>
      PaperFidelity.Separates
        (degenerate.NonnegativeDissipationAt ∧ 0 < degenerate.dissipation degeneratePhysical)
        degenerate.StrictDissipationAt
  | .positivePhysicalDissipationNotUniqueMaximum =>
      PaperFidelity.Separates
        (0 < degenerate.dissipation degeneratePhysical ∧ degenerate.MaximumAt degeneratePhysical)
        (degenerate.UniqueMaximumAt degeneratePhysical)
  | .identicalDissipationNotIdenticalResistiveForce =>
      PaperFidelity.Separates
        ((∀ flow, skew.dissipation flow = skewTransposed.dissipation flow) ∧
          skew.ConstitutiveAt skewPhysical ∧ skewTransposed.ConstitutiveAt skewPhysical)
        (∀ variation, skew.entropySupply variation = skewTransposed.entropySupply variation)
  | .sameConstitutiveFlowNotTemperatureIndependentFunctionals =>
      PaperFidelity.Separates
        (reciprocal.ConstitutiveAt physical ∧ higherTemperature.ConstitutiveAt physical ∧
          0 < reciprocal.dissipation physical ∧ 0 < higherTemperature.dissipation physical)
        (reciprocal.dissipation physical = higherTemperature.dissipation physical ∨
          reciprocal.entropySupply physical = higherTemperature.entropySupply physical)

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
  | positiveEntropyNotReciprocity =>
      exact positive_entropy_production_does_not_imply_reciprocity
  | stationaryCycleNotDetailedBalance =>
      obtain ⟨stationary, _firstPair, _secondPair, notBalanced⟩ :=
        equilibrium_and_stationary_cycle_do_not_imply_detailed_balance
      exact ⟨stationary, notBalanced⟩
  | ensembleRegressionNotPathwiseRegression =>
      exact ensemble_average_regression_does_not_imply_pathwise_regression
  | macroscopicWindowNotMicroscopicLag =>
      exact macroscopic_validity_does_not_extend_through_microscopic_lag
  | namedChemicalRateLawNotPrintedSourceFormula =>
      exact
        a_named_chemical_rate_law_does_not_supply_equations_three_seven_through_three_ten
  | heatFluctuationFormulasNotReversalSymmetry =>
      obtain ⟨_domain, _three, _four, _five, _six, _seven, _eight,
        nine, notTen, _notEleven⟩ :=
          equations_four_three_through_four_nine_do_not_supply_reversal_symmetry_or_zero
      exact ⟨nine, notTen⟩
  | heatFluctuationFormulasNotVanishingSpiral =>
      obtain ⟨_domain, _three, _four, _five, _six, _seven, _eight,
        nine, _notTen, notEleven⟩ :=
          equations_four_three_through_four_nine_do_not_supply_reversal_symmetry_or_zero
      exact ⟨nine, notEleven⟩
  | zeroFieldReciprocityNotSameFieldMagneticReciprocity =>
      obtain ⟨_zero, sameField, _positive, reversed, notSameField⟩ :=
        zero_field_reciprocity_does_not_imply_magnetic_same_field_reciprocity
      exact ⟨⟨sameField, reversed⟩, notSameField⟩
  | inertialDissipationNotRotatingFrameDissipation =>
      obtain ⟨_inertial, dissipation, _notInertial, notRotating⟩ :=
        inertial_stokes_principle_does_not_extend_to_rotating_frame
      exact ⟨dissipation, notRotating⟩
  | anisotropicHeatReciprocityNotGeneralTransportTheorem =>
      exact anisotropic_heat_result_does_not_prove_general_transport_theorem
  | microscopicReversibilityNotRegressionBridge =>
      obtain ⟨reversible, notRegression, _notMacroscopic⟩ :=
        microscopic_reversibility_without_regression_bridge_does_not_yield_reciprocity
      exact ⟨reversible, notRegression⟩
  | microscopicReversibilityNotMacroscopicReciprocity =>
      obtain ⟨reversible, _notRegression, notMacroscopic⟩ :=
        microscopic_reversibility_without_regression_bridge_does_not_yield_reciprocity
      exact ⟨reversible, notMacroscopic⟩
  | nullSpiralSearchNotEstablishedReciprocity =>
      obtain ⟨sensitive, notObserved, notEstablished⟩ :=
        sensitive_null_spiral_search_does_not_establish_reciprocity
      exact ⟨⟨sensitive, notObserved⟩, notEstablished⟩
  | reversedFieldReciprocityNotSameFieldMicroscopicBalance =>
      obtain ⟨_matches, reversed, notSameBalance, _notSameReciprocity⟩ :=
        onsager_realizes_shared_field_reversal_boundary
      exact ⟨reversed, notSameBalance⟩
  | reversedFieldReciprocityNotSameFieldReciprocity =>
      obtain ⟨_matches, reversed, _notSameBalance, notSameReciprocity⟩ :=
        onsager_realizes_shared_field_reversal_boundary
      exact ⟨reversed, notSameReciprocity⟩
  | physicalEntropyIdentityNotIdentityInTrialFlow =>
      exact ⟨the_computed_coupled_flow_has_a_nonvacuous_unique_maximum,
        a_constitutive_entropy_identity_does_not_hold_for_all_trials.2⟩
  | actualMaximumNotMaximumOfSubstitutedDissipation =>
      exact ⟨the_computed_coupled_flow_has_a_nonvacuous_unique_maximum,
        replacing_the_linear_entropy_supply_by_twice_dissipation_changes_the_extremum.2⟩
  | actualMaximumNotUnconstrainedEntropyMaximum =>
      exact ⟨the_computed_coupled_flow_has_a_nonvacuous_unique_maximum,
        the_variational_maximum_is_not_an_unconstrained_entropy_maximum.2⟩
  | strictDissipationAndConstitutiveFlowNotReciprocity =>
      obtain ⟨strict, constitutive, notReciprocal⟩ :=
        positive_dissipation_and_a_constitutive_flow_do_not_supply_reciprocity
      exact ⟨⟨strict, constitutive⟩, notReciprocal⟩
  | strictDissipationAndConstitutiveFlowNotMaximum =>
      obtain ⟨strict, constitutive, notMaximum⟩ :=
        positive_dissipation_and_a_constitutive_flow_do_not_supply_a_variational_maximum
      exact ⟨⟨strict, constitutive⟩, notMaximum⟩
  | nonnegativeDissipationNotStrictDissipation =>
      exact ⟨⟨nonnegative_dissipation_does_not_supply_strict_dissipation.1,
        a_positive_dissipating_physical_flow_need_not_have_a_unique_maximum.1⟩,
        nonnegative_dissipation_does_not_supply_strict_dissipation.2⟩
  | positivePhysicalDissipationNotUniqueMaximum =>
      obtain ⟨positive, maximum, notUnique⟩ :=
        a_positive_dissipating_physical_flow_need_not_have_a_unique_maximum
      exact ⟨⟨positive, maximum⟩, notUnique⟩
  | identicalDissipationNotIdenticalResistiveForce =>
      obtain ⟨dissipation, constitutive, transposed, notSameForce⟩ :=
        transposing_the_resistance_preserves_dissipation_but_changes_the_force
      exact ⟨⟨dissipation, constitutive, transposed⟩, notSameForce⟩
  | sameConstitutiveFlowNotTemperatureIndependentFunctionals =>
      obtain ⟨constitutive, hotter, dissipation, hotterDissipation, entropy, hotterEntropy⟩ :=
        the_temperature_weight_in_both_physical_functionals_is_not_optional
      refine ⟨⟨constitutive, hotter, ?_, ?_⟩, ?_⟩
      · rw [dissipation]
        norm_num
      · rw [hotterDissipation]
        norm_num
      · rw [dissipation, hotterDissipation, entropy, hotterEntropy]
        norm_num

theorem fidelity_certificate
    {T : OnsagerTypes}
    (context : SemanticContext T)
    (thermodynamic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicScope)
    (chemical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chemicalDetailedBalanceAnalogy)
    (fluctuation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fluctuationReciprocity)
    (crystal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .crystalSpiralAssessment)
    (approximation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regressionApproximationScope)
    (dissipation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dissipationVariationalPrinciple)
    (stationary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryFlow)
    (exceptions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticAndRotatingExceptions)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .partIScope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | thermodynamicScope => exact thermodynamic
  | chemicalDetailedBalanceAnalogy => exact chemical
  | fluctuationReciprocity => exact fluctuation
  | crystalSpiralAssessment => exact crystal
  | regressionApproximationScope => exact approximation
  | dissipationVariationalPrinciple => exact dissipation
  | stationaryFlow => exact stationary
  | magneticAndRotatingExceptions => exact exceptions
  | partIScope => exact scope

end Fidelity

end PhysicsLogic.Papers.Onsager1931
