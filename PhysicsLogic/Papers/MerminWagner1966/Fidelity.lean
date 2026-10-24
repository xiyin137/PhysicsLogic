import PhysicsLogic.Papers.MerminWagner1966.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Mermin-Wagner 1966

The source proves absence of selected magnetic order under specific
thermodynamic, isotropy, and infrared hypotheses. It does not eliminate every
kind of order, assert finite susceptibility, or infer the thermodynamic
conclusion from finite-volume zero-field magnetization alone.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.MerminWagner1966

open PhysicsLogic.Logic
open Filter Topology

namespace Fidelity

def magneticNoOrderDependencySteps : List StepId :=
  [.deriveBothMagneticOrdersAbsent, .deriveFerromagneticAbsence,
    .deriveMagneticOrderSuppression, .stateSourceScope, .deriveDimensionSpecificBounds,
    .deriveInfiniteVolumeEquation, .deriveFiniteBogoliubovPackage,
    .selectOrderingChannels, .deriveBogoliubovInequality,
    .stateOperatorAverages, .supplyBogoliubovCalculation,
    .supplyFiniteModeInputs, .supplyFiniteEstimateCalculation,
    .supplyThermodynamicTransfer, .supplyInfraredCalculation,
    .stateSpontaneousLimit, .deriveAntiferromagneticAbsence]

def axialNoOrderDependencySteps : List StepId :=
  [.deriveAxialMagneticOrderAbsence, .stateAxialAnisotropicScope,
    .supplyAxialAnisotropicCalculation]

def qualifiedScopeDependencySteps : List StepId :=
  [.retainQualifiedScopeConclusion, .stateSecondMomentQualification,
    .deriveAxialMagneticOrderAbsence, .stateAxialAnisotropicScope,
    .supplyAxialAnisotropicCalculation,
    .stateOtherOrderAndSusceptibilityCaveat,
    .supplyCrystallineComparisonCalculation,
    .supplyClassicalSpinComparisonCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .bothMagneticOrdersAbsent,
     expectedSteps := magneticNoOrderDependencySteps },
   { claim := .axialMagneticOrderAbsent,
     expectedSteps := axialNoOrderDependencySteps },
   { claim := .qualifiedScopeConclusion,
     expectedSteps := qualifiedScopeDependencySteps },
   { claim := .ferromagneticAbsence,
     expectedSteps :=
       [.deriveFerromagneticAbsence, .deriveMagneticOrderSuppression, .stateSourceScope,
        .deriveDimensionSpecificBounds,
        .deriveInfiniteVolumeEquation, .deriveFiniteBogoliubovPackage,
        .selectOrderingChannels, .deriveBogoliubovInequality, .stateOperatorAverages,
        .supplyBogoliubovCalculation, .supplyFiniteModeInputs,
        .supplyFiniteEstimateCalculation, .supplyThermodynamicTransfer,
        .supplyInfraredCalculation, .stateSpontaneousLimit] },
   { claim := .dimensionSpecificBounds,
     expectedSteps :=
       [.deriveDimensionSpecificBounds, .stateSourceScope, .deriveInfiniteVolumeEquation,
        .deriveFiniteBogoliubovPackage, .selectOrderingChannels,
        .deriveBogoliubovInequality, .stateOperatorAverages, .supplyBogoliubovCalculation,
        .supplyFiniteModeInputs, .supplyFiniteEstimateCalculation,
        .supplyThermodynamicTransfer, .supplyInfraredCalculation] },
   { claim := .antiferromagneticAbsence,
     expectedSteps :=
       [.deriveAntiferromagneticAbsence, .deriveMagneticOrderSuppression, .stateSourceScope,
        .deriveDimensionSpecificBounds,
        .deriveInfiniteVolumeEquation, .deriveFiniteBogoliubovPackage,
        .selectOrderingChannels, .deriveBogoliubovInequality, .stateOperatorAverages,
        .supplyBogoliubovCalculation, .supplyFiniteModeInputs,
        .supplyFiniteEstimateCalculation, .supplyThermodynamicTransfer,
        .supplyInfraredCalculation, .stateSpontaneousLimit] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .bothMagneticOrdersAbsent,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .axialMagneticOrderAbsent,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .qualifiedScopeConclusion,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation,
         .openObligation] },
   { claim := .ferromagneticAbsence,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .dimensionSpecificBounds,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .antiferromagneticAbsence,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .magneticNoOrder, expectedRoutes := [] },
   { route := .scopeQualifications, expectedRoutes := [] }]

inductive BoundaryId where
  | finiteZeroMagnetizationNotThermodynamicNoOrder
  | sourceSelectedOrderNotReversedOrder
  | assignedFiniteAndInfiniteValuesNotThermodynamicLimit
  | magneticNoOrderNotNoCrystallineOrder
  | magneticNoOrderNotNoOtherOrder
  | magneticNoOrderNotFiniteSusceptibility
  | finiteSecondMomentNotIsotropicNoOrder
  | positiveRangeLabelNotFiniteExchangeSupport
  | nonnegativeReportedMomentNotActualExchangeSum
  | axialExceptionNotIsotropicExchange
  | outsideIsotropicArgumentNotRefutedConclusion
  | emptyListOriginNotPhysicalOnSiteExchange
  | finiteBoxNotNoncommutativeSpinAlgebra
  | finiteReciprocalBoxNotSpinFourierTransform
  | periodicSpinBoxNotHeisenbergHamiltonian
  | positivePartitionNotGibbsWeights
  | gibbsEnsembleNotDegeneratePairExclusion
  | reciprocalModeNotSelectedLadderOperators
  | selectedOperatorsNotThermalScalarReadouts
  | zeroTemperatureBoundsNotZeroOrder
  | fieldDependentCoefficientNotUniformBound
  | uncorrectedFieldFactorNotZeroOrder
  | zeroExchangeNotZeroFieldResponse
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .outsideIsotropicArgumentNotRefutedConclusion =>
      PaperFidelity.Separates
        (AxialAnisotropicException axialAnisotropicReadout /\
          Not ((ArgumentScope.isotropicNoOrderArgument .ferromagnetic).premisesHold axialAnisotropicReadout))
        (Not ((ArgumentScope.isotropicNoOrderArgument .ferromagnetic).conclusionHolds axialAnisotropicReadout))
  | .finiteZeroMagnetizationNotThermodynamicNoOrder =>
      PaperFidelity.Separates
        ((∀ spinCount, MagneticLimitControls.twoPhaseFamily.valueAt spinCount 0 = 0) ∧
          MagneticLimitControls.twoPhaseFamily.HasFirstThenSecondLimitAt 1)
        (MagneticLimitControls.twoPhaseFamily.HasFirstThenSecondLimitAt 0)
  | .sourceSelectedOrderNotReversedOrder =>
      PaperFidelity.Separates
        ((toOrderedMagnetizationLimitContext noninteractingMagneticLimitControl
            |>.EstablishedOrderedValueAt
              .ferromagnetic .infiniteVolume .zeroField .ferromagnetic 0 .sourceScope) ∧
          (magneticObservableFamily noninteractingMagneticLimitControl .ferromagnetic).CommutingLimitsAt)
        (∃ value,
          toOrderedMagnetizationLimitContext noninteractingMagneticLimitControl
            |>.EstablishedOrderedValueAt
              .ferromagnetic .zeroField .infiniteVolume
                .ferromagnetic value .sourceScope)
  | .assignedFiniteAndInfiniteValuesNotThermodynamicLimit =>
      PaperFidelity.Separates
        ((∀ spinCount field, assignedFiniteAndThermodynamicMagnetization.magnetization (.finite spinCount) .ferromagnetic field = 0) ∧
          (∀ field, assignedFiniteAndThermodynamicMagnetization.magnetization .thermodynamic .ferromagnetic field = 1))
        (ThermodynamicMagnetizationLimitAt assignedFiniteAndThermodynamicMagnetization .ferromagnetic)
  | .magneticNoOrderNotNoCrystallineOrder =>
      PaperFidelity.Separates
        (NoMagneticOrderAt magneticZeroWithOtherOrderModel .ferromagnetic)
        (NoCrystallineOrder magneticZeroWithOtherOrderModel)
  | .magneticNoOrderNotNoOtherOrder =>
      PaperFidelity.Separates
        (NoMagneticOrderAt magneticZeroWithOtherOrderModel .ferromagnetic)
        (NoOtherOrder magneticZeroWithOtherOrderModel)
  | .magneticNoOrderNotFiniteSusceptibility =>
      PaperFidelity.Separates
        (NoMagneticOrderAt magneticZeroWithOtherOrderModel .ferromagnetic ∧
          FieldResponse.OneDimensionalBound FieldResponse.Countermodels.criticalResponse 1 ∧
          FieldResponse.TwoDimensionalBound FieldResponse.Countermodels.criticalResponse 1 ∧
          Filter.Tendsto FieldResponse.Countermodels.criticalResponse
            FieldResponse.positiveFieldApproach (nhds 0))
        (FieldResponse.FiniteSusceptibilityAt
          (fun field => magneticZeroWithOtherOrderModel.magnetization .thermodynamic .ferromagnetic field))
  | .finiteSecondMomentNotIsotropicNoOrder =>
      PaperFidelity.Separates
        (LowDimension anisotropicOrderedModel ∧
          PositiveTemperature anisotropicOrderedModel ∧
            FiniteSecondMomentExchange anisotropicOrderedModel)
        (NoMagneticOrderAt anisotropicOrderedModel .ferromagnetic)
  | .positiveRangeLabelNotFiniteExchangeSupport =>
      PaperFidelity.Separates
        (0 < positiveRangeWithLongExchangeTail.interactionRange)
        (FiniteRangeExchange positiveRangeWithLongExchangeTail)
  | .nonnegativeReportedMomentNotActualExchangeSum =>
      PaperFidelity.Separates
        (0 ≤ wrongReportedExchangeSecondMoment.exchangeSecondMoment ∧
          FiniteRangeExchange wrongReportedExchangeSecondMoment)
        (AdmissibleExchange wrongReportedExchangeSecondMoment)
  | .axialExceptionNotIsotropicExchange =>
      PaperFidelity.Separates
        (AxialAnisotropicException axialAnisotropicReadout)
        (IsotropicExchange axialAnisotropicReadout)
  | .emptyListOriginNotPhysicalOnSiteExchange =>
      PaperFidelity.Separates
        (emptyListZeroWithNonzeroOnSiteExchange.exchangeAt [] = 0)
        (BravaisPeriodicExchangeSetupAt
          emptyListZeroWithNonzeroOnSiteExchange)
  | .finiteBoxNotNoncommutativeSpinAlgebra =>
      PaperFidelity.Separates
        (SourceFiniteBravaisBoxAt oneSiteSourceOperatorModel 1)
        (SourceFiniteSpinAlgebraAt oneSiteSourceOperatorModel 1)
  | .finiteReciprocalBoxNotSpinFourierTransform =>
      PaperFidelity.Separates
        (SourceFiniteBravaisBoxAt incorrectSpinFourierModel 1)
        (SourceSpinAndExchangeFourierAt incorrectSpinFourierModel 1)
  | .periodicSpinBoxNotHeisenbergHamiltonian =>
      PaperFidelity.Separates
        (SourceFiniteBravaisBoxAt incorrectHeisenbergHamiltonianModel 1)
        (SourceHeisenbergHamiltonianAt incorrectHeisenbergHamiltonianModel 1
          .ferromagnetic 0)
  | .positivePartitionNotGibbsWeights =>
      PaperFidelity.Separates
        (0 < (incorrectGibbsWeightModel.sourceOperatorsAt 1).partitionFunctionAt
          .ferromagnetic 0)
        (SourceGibbsThermalStateAt incorrectGibbsWeightModel 1
          .ferromagnetic 0)
  | .gibbsEnsembleNotDegeneratePairExclusion =>
      PaperFidelity.Separates
        (SourceGibbsThermalStateAt
          incorrectDegenerateSpectralInnerProductModel 1 .ferromagnetic 0)
        (SourceBogoliubovSpectralInnerProductAt
          incorrectDegenerateSpectralInnerProductModel 1 .ferromagnetic 0)
  | .reciprocalModeNotSelectedLadderOperators =>
      PaperFidelity.Separates
        ([(0 : Real), 0] ∈
          (incorrectSelectedBogoliubovOperatorModel.sourceOperatorsAt 1).reciprocalWaveVectors)
        (SourceSelectedBogoliubovOperatorsAt
          incorrectSelectedBogoliubovOperatorModel 1 .ferromagnetic
            [(0 : Real), 0])
  | .selectedOperatorsNotThermalScalarReadouts =>
      PaperFidelity.Separates
        (SourceSelectedBogoliubovOperatorsAt oneSiteSourceOperatorModel 1
          .ferromagnetic [(0 : Real), 0])
        (SourceSelectedBogoliubovReadoutAt oneSiteSourceOperatorModel 1
          .ferromagnetic 0 [(0 : Real), 0])

  | .zeroTemperatureBoundsNotZeroOrder =>
      PaperFidelity.Separates
        (FieldResponse.OneDimensionalBound FieldResponse.Countermodels.orderedResponse 0 ∧
          FieldResponse.TwoDimensionalBound FieldResponse.Countermodels.orderedResponse 0)
        (Filter.Tendsto FieldResponse.Countermodels.orderedResponse
          FieldResponse.positiveFieldApproach (nhds 0))
  | .fieldDependentCoefficientNotUniformBound =>
      PaperFidelity.Separates
        (∀ field : Real, 0 < |field| -> |field| < 1 ->
          ∃ coefficient : Real, 0 < coefficient ∧
            |FieldResponse.Countermodels.orderedResponse field| * Real.sqrt (1 : Real) *
              Real.sqrt (abs (Real.log (abs field))) < coefficient)
        (FieldResponse.TwoDimensionalBound FieldResponse.Countermodels.orderedResponse 1)
  | .uncorrectedFieldFactorNotZeroOrder =>
      PaperFidelity.Separates
        (FieldResponse.PrintedExtraFieldOneDimensionalBound
          FieldResponse.Countermodels.orderedResponse 1)
        (Filter.Tendsto FieldResponse.Countermodels.orderedResponse
          FieldResponse.positiveFieldApproach (nhds 0))
  | .zeroExchangeNotZeroFieldResponse =>
      PaperFidelity.Separates
        (InfraredScale noninteractingMagneticLimitControl = 0 ∧
          SmallNonzeroField (1 / 2) ∧
          EquationThirteenAt noninteractingMagneticLimitControl .ferromagnetic (1 / 2) ∧
          EquationFourteenAt noninteractingMagneticLimitControl .ferromagnetic (1 / 2) ∧
          Filter.Tendsto (fun field => noninteractingMagneticLimitControl.magnetization
            .thermodynamic .ferromagnetic field) FieldResponse.positiveFieldApproach (nhds 0))
        (noninteractingMagneticLimitControl.magnetization .thermodynamic .ferromagnetic (1 / 2) = 0)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | outsideIsotropicArgumentNotRefutedConclusion =>
      obtain ⟨axial, conclusion, outside⟩ :=
        an_axial_zero_order_readout_is_outside_the_isotropic_argument .ferromagnetic
      exact ⟨⟨axial, outside⟩, fun refuted => refuted conclusion⟩
  | finiteZeroMagnetizationNotThermodynamicNoOrder =>
      obtain ⟨finiteZero, thermodynamicOrder, notNoOrder⟩ :=
        finite_zero_magnetization_does_not_imply_thermodynamic_no_order
      exact ⟨⟨finiteZero, thermodynamicOrder⟩, notNoOrder⟩
  | sourceSelectedOrderNotReversedOrder =>
      exact source_selected_magnetic_limit_does_not_certify_reversed_order
  | assignedFiniteAndInfiniteValuesNotThermodynamicLimit =>
      have actual := independently_assigned_finite_and_infinite_values_do_not_realize_a_thermodynamic_limit
      exact ⟨⟨actual.1, actual.2.1⟩, actual.2.2⟩
  | magneticNoOrderNotNoCrystallineOrder =>
      obtain ⟨magnetic, notCrystalline, _notOther, _susceptibility⟩ :=
        no_magnetic_order_does_not_exclude_other_order_or_susceptibility
      exact ⟨magnetic, notCrystalline⟩
  | magneticNoOrderNotNoOtherOrder =>
      obtain ⟨magnetic, _notCrystalline, notOther, _susceptibility⟩ :=
        no_magnetic_order_does_not_exclude_other_order_or_susceptibility
      exact ⟨magnetic, notOther⟩
  | magneticNoOrderNotFiniteSusceptibility =>
      have actual := FieldResponse.Countermodels.both_corrected_bounds_allow_an_actual_infinite_susceptibility
      exact ⟨⟨no_magnetic_order_does_not_exclude_other_order_or_susceptibility.1,
        actual.1, actual.2.1, actual.2.2.1⟩, actual.2.2.2⟩
  | finiteSecondMomentNotIsotropicNoOrder =>
      obtain ⟨dimension, temperature, secondMoment, _notFiniteRange,
        _notIsotropic, notNoOrder⟩ :=
          finite_second_moment_without_isotropy_does_not_forbid_magnetic_order
      exact ⟨⟨dimension, temperature, secondMoment⟩, notNoOrder⟩
  | positiveRangeLabelNotFiniteExchangeSupport =>
      exact positive_range_label_does_not_bound_exchange_couplings
  | nonnegativeReportedMomentNotActualExchangeSum =>
      exact ⟨⟨nonnegative_reported_moment_does_not_supply_actual_exchange_sum.1,
        finite_exchange_support_does_not_repair_a_wrong_reported_moment.1⟩,
        finite_exchange_support_does_not_repair_a_wrong_reported_moment.2⟩
  | axialExceptionNotIsotropicExchange =>
      obtain ⟨axial, notIsotropic, _notGenericAxial⟩ :=
        axial_exception_is_distinct_from_isotropic_and_generic_anisotropy
      exact ⟨axial, notIsotropic⟩
  | emptyListOriginNotPhysicalOnSiteExchange =>
      obtain ⟨emptyZero, _physicalOriginNonzero, notOnSiteZero⟩ :=
        empty_list_origin_does_not_exclude_physical_on_site_exchange
      exact ⟨emptyZero, notOnSiteZero⟩
  | finiteBoxNotNoncommutativeSpinAlgebra =>
      exact finite_bravais_box_does_not_supply_noncommutative_spin_algebra
  | finiteReciprocalBoxNotSpinFourierTransform =>
      exact finite_reciprocal_box_does_not_supply_spin_fourier_transform
  | periodicSpinBoxNotHeisenbergHamiltonian =>
      exact periodic_spin_box_does_not_supply_heisenberg_hamiltonian
  | positivePartitionNotGibbsWeights =>
      exact positive_partition_function_does_not_supply_gibbs_weights
  | gibbsEnsembleNotDegeneratePairExclusion =>
      exact gibbs_ensemble_does_not_supply_degenerate_pair_exclusion
  | reciprocalModeNotSelectedLadderOperators =>
      exact reciprocal_mode_does_not_supply_selected_ladder_operators
  | selectedOperatorsNotThermalScalarReadouts =>
      exact selected_ladder_operators_do_not_supply_thermal_scalar_readouts
  | zeroTemperatureBoundsNotZeroOrder =>
      have actual := FieldResponse.Countermodels.zero_temperature_bounds_do_not_suppress_the_ordered_response
      exact ⟨⟨actual.1, actual.2.1⟩, actual.2.2⟩
  | fieldDependentCoefficientNotUniformBound =>
      exact FieldResponse.Countermodels.field_dependent_coefficients_do_not_supply_the_source_bound
  | uncorrectedFieldFactorNotZeroOrder =>
      exact FieldResponse.Countermodels.the_printed_extra_field_allows_a_nonzero_ordered_response
  | zeroExchangeNotZeroFieldResponse =>
      have actual := zero_exchange_does_not_force_zero_magnetization_at_nonzero_field
      have field := actual.2 (1 / 2) (by norm_num)
      exact ⟨⟨actual.1, by norm_num [SmallNonzeroField], field.2.1, field.2.2,
        the_noninteracting_control_has_actual_zero_field_suppression .ferromagnetic⟩, field.1.ne'⟩

theorem fidelity_certificate
    (context : SemanticContext)
    (magnetic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticNoOrder)
    (qualifications : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualifications) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact
    context.route_semantic_realization_is_exhaustive
      magnetic qualifications route.id

end Fidelity

end PhysicsLogic.Papers.MerminWagner1966
