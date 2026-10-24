import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PhysicsLogic.Framework.CoarseGrainedScaling
import PhysicsLogic.Paradigm.RenormalizationGroup

/-!
# Formal Logic of Kadanoff 1966

This module parses the cell construction in *Scaling Laws for Ising Models
Near Tc*. The cell representation and nearest-neighbor closure are explicit
model assumptions. The comparison of singular free energies and long-distance
correlations is an imported calculation whose logical output is consumed by
checked Lean theorems.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kadanoff1966

open PhysicsLogic.Framework

universe u

structure KadanoffTypes where
  Description : Type u
  Scale : Type u
  Regime : Type u
  Observable : Type u
  Value : Type u
  Parameter : Type u
  CellVariable : Type u

/-- Numerical inputs delimiting a near-critical cell-scaling window. No
tolerance is claimed to follow from the original paper or to bound its error. -/
structure CorrelationRegimeWindow where
  cellScale : Real
  scaleTolerance : Real
  parameterTolerance : Real
  coherenceLengthAt : Real -> Real -> Real

namespace CorrelationRegimeWindow

def ParameterDomainAt (window : CorrelationRegimeWindow)
    (epsilon field : Real) : Prop :=
  0 < window.parameterTolerance ∧ window.parameterTolerance < 1 ∧
    |epsilon| ≤ window.parameterTolerance ∧ |field| ≤ window.parameterTolerance

def CellScaleDomain (window : CorrelationRegimeWindow) : Prop :=
  0 < window.scaleTolerance ∧ window.scaleTolerance < 1 ∧
    0 < window.cellScale ∧ 1 / window.cellScale ≤ window.scaleTolerance

def CoherenceDomainAt (window : CorrelationRegimeWindow)
    (epsilon field : Real) : Prop :=
  0 < window.coherenceLengthAt epsilon field ∧
    window.cellScale / window.coherenceLengthAt epsilon field ≤ window.scaleTolerance

def LongDistanceDomainAt (window : CorrelationRegimeWindow) (distance : Real) : Prop :=
  window.CellScaleDomain ∧ 0 < distance ∧
    window.cellScale / distance ≤ window.scaleTolerance

def TransportDomainAt (window : CorrelationRegimeWindow)
    (epsilon field transformedEpsilon transformedField distance : Real) : Prop :=
  window.LongDistanceDomainAt distance ∧
    window.CoherenceDomainAt epsilon field ∧
      window.ParameterDomainAt epsilon field ∧
        window.ParameterDomainAt transformedEpsilon transformedField

def FieldTransportDomainAt (window : CorrelationRegimeWindow)
    (fieldExponent field : Real) : Prop :=
  field ≠ 0 ∧ window.CellScaleDomain ∧
    window.CoherenceDomainAt 0 field ∧
      window.ParameterDomainAt 0 field ∧
        window.ParameterDomainAt 0 (field * Real.rpow window.cellScale fieldExponent)

theorem cell_scale_domain_has_a_nontrivial_block_length
    (window : CorrelationRegimeWindow) (domain : window.CellScaleDomain) :
    1 < window.cellScale :=
  (div_lt_one domain.2.2.1).mp (lt_of_le_of_lt domain.2.2.2 domain.2.1)

theorem transport_domain_retains_the_actual_length_hierarchy
    (window : CorrelationRegimeWindow)
    (epsilon field transformedEpsilon transformedField distance : Real)
    (domain : window.TransportDomainAt
      epsilon field transformedEpsilon transformedField distance) :
    1 < window.cellScale ∧
      window.cellScale < window.coherenceLengthAt epsilon field ∧
        window.cellScale < distance := by
  exact ⟨window.cell_scale_domain_has_a_nontrivial_block_length domain.1.1,
    (div_lt_one domain.2.1.1).mp
      (lt_of_le_of_lt domain.2.1.2 domain.1.1.2.1),
    (div_lt_one domain.1.2.1).mp
      (lt_of_le_of_lt domain.1.2.2 domain.1.1.2.1)⟩

end CorrelationRegimeWindow

namespace FieldPowerScaling

noncomputable section

theorem a_nonzero_power_law_and_one_length_rescaling_fix_the_field_exponent
    (amplitude field scale fieldExponent lengthExponent : Real)
    (amplitudeNonzero : amplitude ≠ 0) (fieldPositive : 0 < field)
    (scaleLarge : 1 < scale)
    (covariance : amplitude * Real.rpow field lengthExponent =
      scale * (amplitude * Real.rpow (field * Real.rpow scale fieldExponent) lengthExponent)) :
    fieldExponent * lengthExponent = -1 := by
  have scalePositive : 0 < scale := lt_trans (by norm_num) scaleLarge
  have fieldPowerNonzero : Real.rpow field lengthExponent ≠ 0 :=
    (Real.rpow_pos_of_pos fieldPositive _).ne'
  have expansion : scale * (amplitude *
      Real.rpow (field * Real.rpow scale fieldExponent) lengthExponent) =
      (amplitude * Real.rpow field lengthExponent) *
        Real.rpow scale (1 + fieldExponent * lengthExponent) := by
    simp only [Real.rpow_eq_pow]
    rw [Real.mul_rpow fieldPositive.le (Real.rpow_nonneg scalePositive.le _),
      ← Real.rpow_mul scalePositive.le,
      Real.rpow_add scalePositive, Real.rpow_one]
    ring
  rw [expansion] at covariance
  have powerOne : Real.rpow scale (1 + fieldExponent * lengthExponent) = 1 := by
    apply (mul_left_cancel₀ (mul_ne_zero amplitudeNonzero fieldPowerNonzero))
    simpa only [mul_one] using covariance.symm
  have exponentZero : 1 + fieldExponent * lengthExponent = 0 := by
    apply (Real.rpow_right_inj scalePositive (ne_of_gt scaleLarge)).mp
    simpa using powerOne
  linarith

theorem a_relevant_field_requires_the_reciprocal_length_power
    (amplitude field scale fieldExponent lengthExponent : Real)
    (amplitudeNonzero : amplitude ≠ 0) (fieldPositive : 0 < field)
    (scaleLarge : 1 < scale) (relevant : 0 < fieldExponent)
    (covariance : amplitude * Real.rpow field lengthExponent =
      scale * (amplitude * Real.rpow (field * Real.rpow scale fieldExponent) lengthExponent)) :
    lengthExponent = -1 / fieldExponent := by
  apply (eq_div_iff relevant.ne').mpr
  have exponent := a_nonzero_power_law_and_one_length_rescaling_fix_the_field_exponent
    _ _ _ _ _ amplitudeNonzero fieldPositive scaleLarge covariance
  nlinarith

theorem the_printed_field_power_conflicts_with_length_rescaling
    (amplitude field scale fieldExponent : Real)
    (amplitudeNonzero : amplitude ≠ 0) (fieldPositive : 0 < field)
    (scaleLarge : 1 < scale) (relevant : 0 < fieldExponent)
    (nonunit : fieldExponent ≠ 1) :
    amplitude * Real.rpow field (-fieldExponent) ≠
      scale * (amplitude * Real.rpow
        (field * Real.rpow scale fieldExponent) (-fieldExponent)) := by
  intro covariance
  have exponent := a_nonzero_power_law_and_one_length_rescaling_fix_the_field_exponent
    _ _ _ _ _ amplitudeNonzero fieldPositive scaleLarge covariance
  apply nonunit
  nlinarith

def PrintedFieldPower (window : CorrelationRegimeWindow) (fieldExponent : Real) : Prop :=
  ∀ field, field ≠ 0 → window.ParameterDomainAt 0 field →
    window.coherenceLengthAt 0 field = Real.rpow (abs field) (-fieldExponent)

def LengthCovariance (window : CorrelationRegimeWindow) (fieldExponent : Real) : Prop :=
  (∃ field, window.FieldTransportDomainAt fieldExponent field) ∧
    ∀ field, window.FieldTransportDomainAt fieldExponent field →
      window.coherenceLengthAt 0 field =
        window.cellScale * window.coherenceLengthAt 0
          (field * Real.rpow window.cellScale fieldExponent)

theorem inhabited_length_covariance_excludes_the_printed_field_power
    (window : CorrelationRegimeWindow) (fieldExponent : Real)
    (relevant : 0 < fieldExponent) (nonunit : fieldExponent ≠ 1)
    (covariance : LengthCovariance window fieldExponent) :
    ¬PrintedFieldPower window fieldExponent := by
  intro printed
  obtain ⟨field, domain⟩ := covariance.1
  have scalePositive : 0 < window.cellScale := domain.2.1.2.2.1
  have rescalingPositive : 0 < Real.rpow window.cellScale fieldExponent :=
    Real.rpow_pos_of_pos scalePositive _
  have atOriginal := printed field domain.1 domain.2.2.2.1
  have atTransformed := printed (field * Real.rpow window.cellScale fieldExponent)
    (mul_ne_zero domain.1 rescalingPositive.ne') domain.2.2.2.2
  have comparison := covariance.2 field domain
  rw [atOriginal, atTransformed] at comparison
  simp only [abs_mul, abs_of_pos rescalingPositive] at comparison
  apply the_printed_field_power_conflicts_with_length_rescaling
    1 (abs field) window.cellScale fieldExponent (by norm_num) (abs_pos.mpr domain.1)
    (window.cell_scale_domain_has_a_nontrivial_block_length domain.2.1) relevant nonunit
  simpa only [one_mul] using comparison

/-- A function-valued diagnostic of the printed field law, not a constructed
microscopic Ising measure. The singular zero-field point is outside the window. -/
def printedPowerWindow : CorrelationRegimeWindow where
  cellScale := 2
  scaleTolerance := 1 / 2
  parameterTolerance := 1 / 4
  coherenceLengthAt := fun _ field => Real.rpow (abs field) (-2)

set_option backward.isDefEq.respectTransparency false in
theorem printed_power_window_has_an_actual_admissible_nonzero_field :
    printedPowerWindow.FieldTransportDomainAt 2 (1 / 16) := by
  norm_num [printedPowerWindow, CorrelationRegimeWindow.FieldTransportDomainAt,
    CorrelationRegimeWindow.CellScaleDomain, CorrelationRegimeWindow.CoherenceDomainAt,
    CorrelationRegimeWindow.ParameterDomainAt, Real.rpow_eq_pow]

theorem printed_field_profile_is_inhabited_but_not_scale_covariant :
    ((∃ field, printedPowerWindow.FieldTransportDomainAt 2 field) ∧
      PrintedFieldPower printedPowerWindow 2) ∧
        ¬LengthCovariance printedPowerWindow 2 := by
  have printed : PrintedFieldPower printedPowerWindow 2 := by
    intro field _nonzero _domain
    rfl
  refine ⟨⟨⟨1 / 16, printed_power_window_has_an_actual_admissible_nonzero_field⟩,
    printed⟩, ?_⟩
  intro covariance
  exact inhabited_length_covariance_excludes_the_printed_field_power
    printedPowerWindow 2 (by norm_num) (by norm_num) covariance printed

def OriginalFieldWindowAt (window : CorrelationRegimeWindow) (field : Real) : Prop :=
  field ≠ 0 ∧ window.CellScaleDomain ∧
    window.CoherenceDomainAt 0 field ∧ window.ParameterDomainAt 0 field

set_option backward.isDefEq.respectTransparency false in
theorem an_original_critical_field_can_leave_the_transformed_window :
    OriginalFieldWindowAt printedPowerWindow (1 / 8) ∧
      ¬printedPowerWindow.FieldTransportDomainAt 2 (1 / 8) := by
  norm_num [OriginalFieldWindowAt, printedPowerWindow,
    CorrelationRegimeWindow.FieldTransportDomainAt,
    CorrelationRegimeWindow.CellScaleDomain, CorrelationRegimeWindow.CoherenceDomainAt,
    CorrelationRegimeWindow.ParameterDomainAt, Real.rpow_eq_pow]

/-- A covariant positive length profile with field weight two. This tests the
conditional scaling logic; it does not claim a microscopic realization. -/
def reciprocalPowerWindow : CorrelationRegimeWindow where
  cellScale := 2
  scaleTolerance := 1 / 2
  parameterTolerance := 1 / 4
  coherenceLengthAt := fun _ field => (Real.sqrt (abs field))⁻¹

set_option backward.isDefEq.respectTransparency false in
theorem reciprocal_power_window_has_an_actual_admissible_nonzero_field :
    reciprocalPowerWindow.FieldTransportDomainAt 2 (1 / 16) := by
  norm_num [reciprocalPowerWindow, CorrelationRegimeWindow.FieldTransportDomainAt,
    CorrelationRegimeWindow.CellScaleDomain, CorrelationRegimeWindow.CoherenceDomainAt,
    CorrelationRegimeWindow.ParameterDomainAt, Real.rpow_eq_pow, Real.sqrt_div]

theorem reciprocal_field_profile_is_covariant_but_not_the_printed_power :
    LengthCovariance reciprocalPowerWindow 2 ∧
      ¬PrintedFieldPower reciprocalPowerWindow 2 := by
  have covariance : LengthCovariance reciprocalPowerWindow 2 := by
    refine ⟨⟨1 / 16, reciprocal_power_window_has_an_actual_admissible_nonzero_field⟩, ?_⟩
    intro field _domain
    change (Real.sqrt (abs field))⁻¹ =
      2 * (Real.sqrt (abs (field * Real.rpow 2 2)))⁻¹
    norm_num [Real.rpow_eq_pow, abs_mul, Real.sqrt_mul (abs_nonneg field)]
    ring
  exact ⟨covariance, inhabited_length_covariance_excludes_the_printed_field_power
    reciprocalPowerWindow 2 (by norm_num) (by norm_num) covariance⟩

end

end FieldPowerScaling

inductive KadanoffScalingTheory where
  | criticalCellConstruction

inductive KadanoffScalingWorld where
  | selectedCriticalIsingSystem

/--
Typed source route for Kadanoff's cell-variable reexpression of the singular
free energy and long-distance correlation. This is not a generic RG step.
-/
inductive KadanoffScaleMatchingDerivation where
  | cellFreeEnergyAndCorrelationReexpression

structure CellScalingFramework (T : KadanoffTypes) where
  originalIsingModel : T.Description
  selectedCellScale : T.Scale
  criticalRegime : T.Regime
  singularFreeEnergy : T.Observable
  longDistanceCorrelation : T.Observable
  reducedTemperature : T.Parameter
  externalMagneticField : T.Parameter
  effectiveReducedTemperature : T.Parameter
  effectiveMagneticField : T.Parameter
  cellSpinVariable : T.CellVariable
  cellAverageSpin : T.Value
  cellSiteCount : T.Value

  /-
  Value-level symbols for journal pp. 264-265, equations (4)-(11).
  The cell and neighbor sum evaluators are imported mathematical operations;
  the paper-local propositions below retain the displayed substitutions and
  scale factors without proving the sums.
  -/
  spatialDimensionValue : Real
  cellScaleValueAt : T.Scale -> Real
  correlationScaleTolerance : Real
  criticalParameterTolerance : Real
  parameterValueAt : T.Parameter -> Real
  cellSiteCountValueAt : T.Value -> Real
  cellAverageSpinValueAt : T.Value -> Real
  cellSpinValueAt : T.CellVariable -> Real
  cellSpinSumValueAt : T.CellVariable -> Real
  withinCellPairCorrelationSumValueAt : T.Scale -> Real
  cellSumValueAt : (T.CellVariable -> Real) -> Real
  neighborPairSumValueAt :
    (T.CellVariable -> T.CellVariable -> Real) -> Real
  cellMagneticExponentValue : Real
  neighborInteractionExponentValue : Real
  cellFreeEnergyContributionValue : Real
  effectiveCouplingValueAt : T.Parameter -> T.Scale -> Real
  interactionFreeEnergyValueAt : T.Parameter -> T.Scale -> Real
  finiteCellFreeEnergyValueAt : T.Parameter -> T.Scale -> Real
  freeEnergyValueAt : T.Description -> T.Parameter -> T.Parameter -> Real
  correlationValueAt :
    T.Description -> T.Parameter -> T.Parameter -> Real -> Real
  selectedLongDistanceValue : Real

  /-
  Value-level symbols for journal pp. 266-267, equations (12a), (13),
  (14a)-(14b), and (16)-(18). The logarithmic alternatives (12b)-(12c)
  remain separate from this power-law branch.
  -/
  singularFreeEnergyValueAt : Real -> Real -> Real
  effectiveReducedTemperatureValueAt : Real -> Real
  effectiveMagneticFieldValueAt : Real -> Real
  abovePowerLawAmplitudeValue : Real
  belowPowerLawAmplitudeValue : Real
  aboveSpecificHeatExponentValue : Real
  belowSpecificHeatExponentValue : Real
  aboveCorrelationLengthExponentValue : Real
  belowCorrelationLengthExponentValue : Real
  fieldScalingExponentValue : Real
  aboveSingularScalingFunctionValueAt : Real -> Real
  belowSingularScalingFunctionValueAt : Real -> Real

  /-
  Value-level symbols for journal pp. 266-267, equations (12b)-(12c) and
  (19)-(21). These belong to the logarithmic alternative, not to the
  equation-(12a) power-law bundle.
  -/
  aboveLogBackgroundValue : Real
  belowLogBackgroundValue : Real
  aboveLogAmplitudeValue : Real
  belowLogAmplitudeValue : Real
  secondOrderFiniteCellFreeEnergyValueAt : T.Scale -> Real
  regularSecondOrderCellContributionValueAt : T.Scale -> Real

  /-
  Value-level symbols for journal pp. 268-269, equations (22)-(32).
  Equations (22)-(23) retain fixed, nonzero physical normalization constants
  rather than silently strengthening proportionality to equality.
  -/
  magnetizationToAverageSpinNormalizationValue : Real
  averageSpinToFreeEnergyDerivativeNormalizationValue : Real
  susceptibilityToMagnetizationDerivativeNormalizationValue : Real
  averageMagnetizationValueAt : Real -> Real -> Real
  magnetizationValueAt : Real -> Real -> Real
  susceptibilityValueAt : Real -> Real -> Real
  freeEnergyFieldDerivativeValueAt : Real -> Real -> Real
  magnetizationFieldDerivativeValueAt : Real -> Real -> Real
  coherenceLengthValueAt : Real -> Real -> Real
  correlationFunctionValueAt : Real -> Real -> Real -> Real
  aboveCorrelationScalingFunctionValueAt : Real -> Real -> Real
  belowCorrelationScalingFunctionValueAt : Real -> Real -> Real
  magnetizationExponentValue : Real
  aboveSusceptibilityExponentValue : Real
  belowSusceptibilityExponentValue : Real
  criticalFieldExponentValue : Real
  anomalousDimensionValue : Real

  blockDescription : T.Scale → T.Description → T.Description
  restoreComparisonScale : T.Scale → T.Description → T.Description
  rescaleObservable : T.Scale → T.Observable → T.Observable
  rescaleValue : T.Scale → T.Value → T.Value
  predicts : T.Description → T.Observable → T.Value → Prop

  regimeSelected : T.Regime → Prop
  observableIn : T.Observable → T.Regime → Prop
  blockTransformationControlledAt :
    T.Description → T.Scale → T.Regime → Prop
  scaleRestorationControlledAt :
    T.Description → T.Scale → T.Regime → Prop

  cellMicroscopicallyLarge : T.Scale → Prop
  cellSmallerThanCoherenceLength : T.Scale → T.Regime → Prop
  reducedTemperatureMeasuresCriticalDeviationAt :
    T.Parameter → T.Description → T.Regime → Prop
  weakMagneticFieldAt :
    T.Parameter → T.Description → T.Regime → Prop
  cellHasSiteCountAt :
    T.Scale → T.Value → T.Description → Prop
  cellMagnetizationIsTwoValued : T.Description → T.Scale → Prop
  spinsPredominantlyAlignWithinCell : T.Description → T.Scale → Prop
  neighboringCellClosureSuffices : T.Description → T.Scale → Prop
  noAdditionalLongRangeCellInteractionNeeded :
    T.Description → T.Scale → Prop
  finiteCellFreeEnergyRegularInTemperature :
    T.Description → T.Scale → Prop
  transformedParametersRemainCritical :
    T.Description → T.Scale → T.Regime → Prop
  transformedProblemRetainsLongRangeCorrelations :
    T.Description → T.Scale → T.Regime → Prop
  cellSpinSumRepresentedByTwoValuedVariableAt :
    T.CellVariable → T.Value → T.Value → T.Description → T.Scale → Prop
  effectiveMagneticFieldCalculatedAt :
    T.Parameter → T.Parameter → T.Value → T.Scale → T.Description → Prop
  effectiveCellIsingDescriptionAt :
    T.Description → T.Description → T.Parameter → T.Parameter →
      T.Scale → T.Regime → Prop
  cellFreeEnergyDecompositionCalculatedAt :
    T.Description → T.Description → T.Parameter → T.Parameter →
      T.Parameter → T.Parameter → T.Scale → T.Regime → Prop
  longDistanceCorrelationCellReplacementCalculatedAt :
    T.Description → T.Description → T.Parameter → T.Parameter →
      T.Parameter → T.Parameter → T.Scale → T.Regime → Prop

  singularFreeEnergyHomogeneous : T.Description → T.Regime → Prop
  correlationFunctionHomogeneous : T.Description → T.Regime → Prop
  coherenceLengthScales : T.Description → T.Regime → Prop
  directCriticalExponentRelations : T.Description → T.Regime → Prop
  aboveCriticalSpecificHeatLogarithmicAt :
    T.Description → T.Regime → Prop
  belowCriticalSpecificHeatExponentPositiveAt :
    T.Description → T.Regime → Prop
  belowCriticalSpecificHeatLogarithmicAt :
    T.Description → T.Regime → Prop
  logarithmicScaleTermCancelledByRegularCellContributionAt :
    T.Description → T.Scale → T.Regime → Prop
  logarithmicCorrectionPreservesModifiedHomogeneityAt :
    T.Description → T.Regime → Prop
  aboveBelowLogarithmicSpecificHeatAmplitudesEqualAt :
    T.Description → T.Regime → Prop

  theoryUsesCellScalingModelAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  cellScalingModelRepresentsCriticalSystemAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  cellTheorySelectedControlledScalingSetupAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  criticalSystemSelectedControlledScalingSetupAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  cellTheorySelectedRegimeAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  criticalSystemSelectedRegimeAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  cellTheoryBlockTransformationControlledAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  criticalSystemBlockTransformationControlledAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  cellTheoryScaleRestorationControlledAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  criticalSystemScaleRestorationControlledAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  cellTheoryScalingBridgeAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  criticalSystemScalingBridgeAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  cellTheoryPredictionScalingAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → T.Observable → Prop
  criticalSystemPredictionScalingAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → T.Observable → Prop
  cellTheoryNonvacuousControlledSectorScalingAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  criticalSystemNonvacuousControlledSectorScalingAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  cellTheoryEstablishedSectorScalingAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop
  criticalSystemEstablishedSectorScalingAt :
    T.Description → T.Description → T.Description →
      T.Scale → T.Regime → Prop

  effectiveCouplingRegularInTemperature :
    T.Description → T.Scale → Prop
  aboveBelowCorrelationLengthExponentsEqual :
    T.Description → T.Regime → Prop
  aboveBelowSpecificHeatExponentsEqual :
    T.Description → T.Regime → Prop

namespace CellScalingFramework

variable {T : KadanoffTypes}

def toCoarseGrainedScalingContext
    (framework : CellScalingFramework T) :
    CoarseGrainedScalingContext
      T.Description T.Description T.Description
        T.Scale T.Regime T.Observable T.Value where
  selectedMicroscopicDescription := framework.originalIsingModel
  selectedScale := framework.selectedCellScale
  selectedRegime := framework.criticalRegime
  selectedSector := fun observable =>
    observable = framework.singularFreeEnergy ∨
      observable = framework.longDistanceCorrelation
  coarseGrain := framework.blockDescription
  rescaleDescription := framework.restoreComparisonScale
  rescaleObservable := framework.rescaleObservable
  rescaleValue := framework.rescaleValue
  microscopicPredicts := framework.predicts
  effectivePredicts := framework.predicts
  regimeSelected := framework.regimeSelected
  observableIn := framework.observableIn
  coarseGrainingControlledAt :=
    framework.blockTransformationControlledAt
  rescalingControlledAt :=
    framework.scaleRestorationControlledAt

def toReexpressedScaleMatchingContext
    (framework : CellScalingFramework T) :
    PhysicsLogic.Paradigm.RenormalizationGroup.ReexpressedScaleMatchingContext
      T.Description T.Description T.Scale T.Regime T.Observable T.Value :=
  framework.toCoarseGrainedScalingContext.toReexpressedScaleMatchingContext

def toCoarseGrainedScalingInterpretation
    (framework : CellScalingFramework T) :
    CoarseGrainedScalingInterpretation
      KadanoffScalingTheory KadanoffScalingWorld
      T.Description T.Description T.Description
        T.Scale T.Regime T.Observable T.Value where
  theoryUsesScalingModel := fun theory model =>
    theory = .criticalCellConstruction ∧
      framework.theoryUsesCellScalingModelAt
        model.microscopicDescription model.reducedDescription
          model.effectiveDescription model.scale model.regime
  scalingModelRepresentsWorld := fun model world =>
    world = .selectedCriticalIsingSystem ∧
      framework.cellScalingModelRepresentsCriticalSystemAt
        model.microscopicDescription model.reducedDescription
          model.effectiveDescription model.scale model.regime
  theoryClaim := fun _ model claim =>
    match claim with
    | .selectedCoarseGrainedScalingSemantics =>
        framework.toCoarseGrainedScalingContext
          |>.SelectedCoarseGrainedScalingSemanticsAt model
    | .selectedControlledScalingSetup =>
        framework.cellTheorySelectedControlledScalingSetupAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .selectedRegime =>
        framework.cellTheorySelectedRegimeAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .coarseGrainingControlled =>
        framework.cellTheoryBlockTransformationControlledAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .rescalingControlled =>
        framework.cellTheoryScaleRestorationControlledAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .scalingBridge =>
        framework.cellTheoryScalingBridgeAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .selectedSectorPredictionScaling =>
        ∀ observable,
          model.sector observable →
            framework.cellTheoryPredictionScalingAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime observable
    | .nonvacuousControlledSectorScaling =>
        framework.cellTheoryNonvacuousControlledSectorScalingAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .establishedSectorScaling =>
        framework.cellTheoryEstablishedSectorScalingAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
  physicalClaim := fun _ model claim =>
    match claim with
    | .selectedCoarseGrainedScalingSemantics =>
        framework.toCoarseGrainedScalingContext
          |>.SelectedCoarseGrainedScalingSemanticsAt model
    | .selectedControlledScalingSetup =>
        framework.criticalSystemSelectedControlledScalingSetupAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .selectedRegime =>
        framework.criticalSystemSelectedRegimeAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .coarseGrainingControlled =>
        framework.criticalSystemBlockTransformationControlledAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .rescalingControlled =>
        framework.criticalSystemScaleRestorationControlledAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .scalingBridge =>
        framework.criticalSystemScalingBridgeAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .selectedSectorPredictionScaling =>
        ∀ observable,
          model.sector observable →
            framework.criticalSystemPredictionScalingAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime observable
    | .nonvacuousControlledSectorScaling =>
        framework.criticalSystemNonvacuousControlledSectorScalingAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .establishedSectorScaling =>
        framework.criticalSystemEstablishedSectorScalingAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime

def CellModelSetup (framework : CellScalingFramework T) : Prop :=
  framework.regimeSelected framework.criticalRegime ∧
    framework.cellMicroscopicallyLarge framework.selectedCellScale ∧
      framework.cellSmallerThanCoherenceLength
        framework.selectedCellScale framework.criticalRegime ∧
        framework.cellMagnetizationIsTwoValued
          framework.originalIsingModel framework.selectedCellScale ∧
          framework.spinsPredominantlyAlignWithinCell
            framework.originalIsingModel framework.selectedCellScale ∧
            framework.neighboringCellClosureSuffices
              framework.originalIsingModel framework.selectedCellScale ∧
              framework.noAdditionalLongRangeCellInteractionNeeded
                framework.originalIsingModel framework.selectedCellScale ∧
                framework.finiteCellFreeEnergyRegularInTemperature
                  framework.originalIsingModel framework.selectedCellScale ∧
                  framework.transformedParametersRemainCritical
                    framework.originalIsingModel framework.selectedCellScale
                      framework.criticalRegime ∧
                    framework.transformedProblemRetainsLongRangeCorrelations
                      framework.originalIsingModel framework.selectedCellScale
                        framework.criticalRegime ∧
                      framework.blockTransformationControlledAt
                        framework.originalIsingModel framework.selectedCellScale
                          framework.criticalRegime ∧
                        framework.scaleRestorationControlledAt
                          (framework.blockDescription framework.selectedCellScale
                            framework.originalIsingModel)
                          framework.selectedCellScale framework.criticalRegime

/--
Journal pp. 264-265, equations (1)-(9): Kadanoff first chooses the reduced
temperature and weak field, divides the Ising model into cells with a fixed
site count, represents each aligned cell by a two-valued variable, and
calculates the effective magnetic field and nearest-neighbor cell model.
These are paper-local physical commitments, not generic coarse-graining data.
-/
def CellVariableConstructionSetup
    (framework : CellScalingFramework T) : Prop :=
  framework.CellModelSetup ∧
    framework.reducedTemperatureMeasuresCriticalDeviationAt
        framework.reducedTemperature framework.originalIsingModel
        framework.criticalRegime ∧
      framework.weakMagneticFieldAt framework.externalMagneticField
        framework.originalIsingModel framework.criticalRegime ∧
        framework.cellHasSiteCountAt framework.selectedCellScale
          framework.cellSiteCount framework.originalIsingModel

/--
Journal p. 264, equation (4): the selected cell spin is two-valued and the
microscopic spin sum is the cell variable times the average spin times the
number of sites, with that site count fixed to L^s.
-/
def EquationFourCellSpinSumFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  let s := framework.spatialDimensionValue
  let sites := framework.cellSiteCountValueAt framework.cellSiteCount
  let mu := framework.cellSpinValueAt framework.cellSpinVariable
  let average := framework.cellAverageSpinValueAt framework.cellAverageSpin
  0 < L ∧
    0 < s ∧
      sites = Real.rpow L s ∧
        (mu = 1 ∨ mu = -1) ∧
          framework.cellSpinSumValueAt framework.cellSpinVariable =
            mu * average * sites

/--
Journal p. 264, equation (5): the squared selected cell-average spin is the
within-cell pair-correlation sum divided by L^(2s), written through the
already selected site count.
-/
def EquationFiveCellAverageFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let sites := framework.cellSiteCountValueAt framework.cellSiteCount
  let average := framework.cellAverageSpinValueAt framework.cellAverageSpin
  0 < sites ∧
    average ^ 2 =
      framework.withinCellPairCorrelationSumValueAt
          framework.selectedCellScale /
        sites ^ 2

/--
Journal p. 264, equation (6): summing the selected cell magnetic terms gives
the displayed exponent with h, the two-valued cell variable, L^s, and the
cell-average spin.
-/
def EquationSixCellMagneticExponentFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let h := framework.parameterValueAt framework.externalMagneticField
  let sites := framework.cellSiteCountValueAt framework.cellSiteCount
  let average := framework.cellAverageSpinValueAt framework.cellAverageSpin
  framework.cellMagneticExponentValue =
    framework.cellSumValueAt
      (fun cell =>
        h * framework.cellSpinValueAt cell * sites * average)

/--
Journal p. 265, equation (7): the nearest-neighbor cell interaction exponent
is the imported pair sum of mu_alpha mu_beta K-tilde plus the regular
interaction free-energy contribution.
-/
def EquationSevenNeighborInteractionFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let epsilon := framework.reducedTemperature
  let L := framework.selectedCellScale
  let coupling := framework.effectiveCouplingValueAt epsilon L
  let interaction := framework.interactionFreeEnergyValueAt epsilon L
  framework.neighborInteractionExponentValue =
    framework.neighborPairSumValueAt
      (fun alpha beta =>
        framework.cellSpinValueAt alpha *
          framework.cellSpinValueAt beta * coupling + interaction)

/--
Journal p. 265, equation (8): after summing the cell variables, the total
cell free-energy contribution is the cell sum of s f_int plus the effective
Ising free energy at the transformed temperature and field.
-/
def EquationEightCellFreeEnergyContributionFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let s := framework.spatialDimensionValue
  let epsilon := framework.reducedTemperature
  let L := framework.selectedCellScale
  let interaction := framework.interactionFreeEnergyValueAt epsilon L
  let blocked :=
    framework.blockDescription framework.selectedCellScale
      framework.originalIsingModel
  framework.cellFreeEnergyContributionValue =
    framework.cellSumValueAt
      (fun _cell =>
        s * interaction +
          framework.freeEnergyValueAt blocked
            framework.effectiveReducedTemperature
              framework.effectiveMagneticField)

/--
Journal p. 265, equation (9): the effective magnetic field is h times the
selected cell-average spin and L^s.
-/
def EquationNineEffectiveFieldFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let h := framework.parameterValueAt framework.externalMagneticField
  let sites := framework.cellSiteCountValueAt framework.cellSiteCount
  let average := framework.cellAverageSpinValueAt framework.cellAverageSpin
  framework.parameterValueAt framework.effectiveMagneticField =
    h * average * sites

/--
Journal p. 265, equation (10): the original per-site free energy is the
regular finite-cell term plus the L^(-s)-weighted interaction and effective
cell-model free energies.
-/
def EquationTenFreeEnergyDecompositionFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  let s := framework.spatialDimensionValue
  let epsilon := framework.reducedTemperature
  let h := framework.externalMagneticField
  let blocked :=
    framework.blockDescription framework.selectedCellScale
      framework.originalIsingModel
  0 < L ∧
    framework.freeEnergyValueAt framework.originalIsingModel epsilon h =
      framework.finiteCellFreeEnergyValueAt epsilon
          framework.selectedCellScale +
        s * Real.rpow L (-s) *
          framework.interactionFreeEnergyValueAt epsilon
            framework.selectedCellScale +
          Real.rpow L (-s) *
            framework.freeEnergyValueAt blocked
              framework.effectiveReducedTemperature
                framework.effectiveMagneticField

/-- The window keeps original and transformed parameters distinct; a valid
original point alone does not authorize its scale-transformed point. -/
def correlationWindow (framework : CellScalingFramework T) : CorrelationRegimeWindow where
  cellScale := framework.cellScaleValueAt framework.selectedCellScale
  scaleTolerance := framework.correlationScaleTolerance
  parameterTolerance := framework.criticalParameterTolerance
  coherenceLengthAt := framework.coherenceLengthValueAt

def CriticalParameterWindowAt
    (framework : CellScalingFramework T) (epsilon field : Real) : Prop :=
  framework.correlationWindow.ParameterDomainAt epsilon field

def CriticalCorrelationDomainAt
    (framework : CellScalingFramework T) (distance : Real) : Prop :=
  framework.correlationWindow.LongDistanceDomainAt distance

def CellCorrelationWindowAt
    (framework : CellScalingFramework T)
    (epsilon field transformedEpsilon transformedField distance : Real) : Prop :=
  framework.correlationWindow.TransportDomainAt
    epsilon field transformedEpsilon transformedField distance

theorem correlation_window_retains_the_actual_length_hierarchy
    (framework : CellScalingFramework T)
    (epsilon field transformedEpsilon transformedField distance : Real)
    (window : framework.CellCorrelationWindowAt
      epsilon field transformedEpsilon transformedField distance) :
    1 < framework.cellScaleValueAt framework.selectedCellScale ∧
      framework.cellScaleValueAt framework.selectedCellScale <
        framework.coherenceLengthValueAt epsilon field ∧
      framework.cellScaleValueAt framework.selectedCellScale < distance :=
  framework.correlationWindow.transport_domain_retains_the_actual_length_hierarchy
    epsilon field transformedEpsilon transformedField distance window

/--
Journal p. 265, equation (11): at a selected separation larger than the
cell, the original spin correlation is the squared cell-average spin times
the effective-cell correlation evaluated at distance divided by L.
-/
def EquationElevenCorrelationReplacementFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  let distance := framework.selectedLongDistanceValue
  let average := framework.cellAverageSpinValueAt framework.cellAverageSpin
  let blocked :=
    framework.blockDescription framework.selectedCellScale
      framework.originalIsingModel
  0 < L ∧
    L < distance ∧
      framework.CellCorrelationWindowAt
        (framework.parameterValueAt framework.reducedTemperature)
        (framework.parameterValueAt framework.externalMagneticField)
        (framework.parameterValueAt framework.effectiveReducedTemperature)
        (framework.parameterValueAt framework.effectiveMagneticField) distance ∧
      framework.correlationValueAt framework.originalIsingModel
          framework.reducedTemperature framework.externalMagneticField
            distance =
        average ^ 2 *
          framework.correlationValueAt blocked
            framework.effectiveReducedTemperature
              framework.effectiveMagneticField (distance / L)

def EquationFourThroughElevenFormulaBundle
    (framework : CellScalingFramework T) : Prop :=
  framework.EquationFourCellSpinSumFormulaAt ∧
    framework.EquationFiveCellAverageFormulaAt ∧
      framework.EquationSixCellMagneticExponentFormulaAt ∧
        framework.EquationSevenNeighborInteractionFormulaAt ∧
          framework.EquationEightCellFreeEnergyContributionFormulaAt ∧
            framework.EquationNineEffectiveFieldFormulaAt ∧
              framework.EquationTenFreeEnergyDecompositionFormulaAt ∧
                framework.EquationElevenCorrelationReplacementFormulaAt

/--
Journal p. 266, equation (12a): in the nonlogarithmic branch, the singular
free-energy term is a power of reduced temperature above and below the
critical point. The regular terms displayed in the paper are not used in the
singular-term comparison and are not silently identified with this term.
-/
def EquationTwelveAPowerLawSingularFreeEnergyFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  framework.aboveSpecificHeatExponentValue ≠ 0 ∧
    framework.belowSpecificHeatExponentValue ≠ 0 ∧
      (∀ epsilon : Real, 0 < epsilon →
        framework.singularFreeEnergyValueAt epsilon 0 =
          framework.abovePowerLawAmplitudeValue *
            Real.rpow epsilon
              (2 - framework.aboveSpecificHeatExponentValue)) ∧
        (∀ epsilon : Real, epsilon < 0 →
          framework.singularFreeEnergyValueAt epsilon 0 =
            framework.belowPowerLawAmplitudeValue *
              Real.rpow (-epsilon)
                (2 - framework.belowSpecificHeatExponentValue))

/--
Journal p. 266, equation (13): equating the singular terms in equation (10)
fixes the transformed reduced temperature separately above and below the
critical point.
-/
def EquationThirteenReducedTemperatureScalingFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  0 < L ∧
    framework.aboveCorrelationLengthExponentValue ≠ 0 ∧
      framework.belowCorrelationLengthExponentValue ≠ 0 ∧
        (∀ epsilon : Real, 0 < epsilon →
          framework.effectiveReducedTemperatureValueAt epsilon =
            epsilon *
              Real.rpow L
                (1 / framework.aboveCorrelationLengthExponentValue)) ∧
          (∀ epsilon : Real, epsilon < 0 →
            framework.effectiveReducedTemperatureValueAt epsilon =
              epsilon *
                Real.rpow L
                  (1 / framework.belowCorrelationLengthExponentValue))

/--
Journal p. 266, equations (14a)-(14b): the spatial dimension, specific-heat
exponents, and correlation-length exponents obey separate above- and
below-critical relations.
-/
def EquationFourteenSpecificHeatCorrelationLengthRelationsAt
    (framework : CellScalingFramework T) : Prop :=
  framework.spatialDimensionValue *
      framework.aboveCorrelationLengthExponentValue =
        2 - framework.aboveSpecificHeatExponentValue ∧
    framework.spatialDimensionValue *
        framework.belowCorrelationLengthExponentValue =
          2 - framework.belowSpecificHeatExponentValue

/--
Journal p. 267, equation (16): after the cell transformation, the singular
free energy is reexpressed with the displayed inverse cell-volume factor.
-/
def EquationSixteenSingularFreeEnergyScalingFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  0 < L ∧
    ∀ epsilon field : Real,
      framework.singularFreeEnergyValueAt epsilon field =
        Real.rpow L (-framework.spatialDimensionValue) *
          framework.singularFreeEnergyValueAt
            (framework.effectiveReducedTemperatureValueAt epsilon)
              (framework.effectiveMagneticFieldValueAt field)

/--
Journal p. 267, equation (17): the cell-average spin carries the field
scaling exponent psi.
-/
def EquationSeventeenCellAverageScalingFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  0 < L ∧
    framework.cellAverageSpinValueAt framework.cellAverageSpin =
      Real.rpow L (-framework.fieldScalingExponentValue)

/--
Journal p. 267, equation (18): the power-law singular free energy has the
two displayed homogeneous forms, with distinct above- and below-critical
scaling functions and exponents.
-/
def EquationEighteenWidomHomogeneityFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  (∀ epsilon field : Real,
      0 < epsilon →
        field ≠ 0 →
          framework.singularFreeEnergyValueAt epsilon field =
            Real.rpow epsilon
                (2 - framework.aboveSpecificHeatExponentValue) *
              framework.aboveSingularScalingFunctionValueAt
                (Real.rpow epsilon
                    ((framework.spatialDimensionValue -
                        framework.fieldScalingExponentValue) *
                      framework.aboveCorrelationLengthExponentValue) /
                  field)) ∧
    (∀ epsilon field : Real,
      epsilon < 0 →
        field ≠ 0 →
          framework.singularFreeEnergyValueAt epsilon field =
            Real.rpow (abs epsilon)
                (2 - framework.belowSpecificHeatExponentValue) *
              framework.belowSingularScalingFunctionValueAt
                (Real.rpow (abs epsilon)
                    ((framework.spatialDimensionValue -
                        framework.fieldScalingExponentValue) *
                      framework.belowCorrelationLengthExponentValue) /
                  field))

def EquationTwelveAThroughEighteenPowerLawFormulaBundle
    (framework : CellScalingFramework T) : Prop :=
  framework.EquationTwelveAPowerLawSingularFreeEnergyFormulaAt ∧
    framework.EquationThirteenReducedTemperatureScalingFormulaAt ∧
      framework.EquationFourteenSpecificHeatCorrelationLengthRelationsAt ∧
        framework.EquationSixteenSingularFreeEnergyScalingFormulaAt ∧
          framework.EquationSeventeenCellAverageScalingFormulaAt ∧
            framework.EquationEighteenWidomHomogeneityFormulaAt

def CellVariableConstructionCalculation
    (framework : CellScalingFramework T) : Prop :=
  framework.CellVariableConstructionSetup →
    framework.cellSpinSumRepresentedByTwoValuedVariableAt
        framework.cellSpinVariable framework.cellAverageSpin
        framework.cellSiteCount framework.originalIsingModel
        framework.selectedCellScale ∧
      framework.effectiveMagneticFieldCalculatedAt
          framework.externalMagneticField framework.effectiveMagneticField
          framework.cellAverageSpin framework.selectedCellScale
          framework.originalIsingModel ∧
        framework.effectiveCellIsingDescriptionAt
            framework.originalIsingModel
            (framework.blockDescription framework.selectedCellScale
              framework.originalIsingModel)
            framework.effectiveReducedTemperature
            framework.effectiveMagneticField framework.selectedCellScale
            framework.criticalRegime ∧
          framework.cellFreeEnergyDecompositionCalculatedAt
              framework.originalIsingModel
              (framework.blockDescription framework.selectedCellScale
                framework.originalIsingModel)
              framework.reducedTemperature framework.externalMagneticField
              framework.effectiveReducedTemperature
              framework.effectiveMagneticField framework.selectedCellScale
              framework.criticalRegime ∧
            framework.longDistanceCorrelationCellReplacementCalculatedAt
                framework.originalIsingModel
                (framework.blockDescription framework.selectedCellScale
                  framework.originalIsingModel)
                framework.reducedTemperature framework.externalMagneticField
                framework.effectiveReducedTemperature
                framework.effectiveMagneticField framework.selectedCellScale
                framework.criticalRegime ∧
              framework.EquationFourThroughElevenFormulaBundle

def EstablishedCellVariableConstruction
    (framework : CellScalingFramework T) : Prop :=
  framework.CellVariableConstructionSetup ∧
    framework.CellVariableConstructionCalculation ∧
      framework.cellSpinSumRepresentedByTwoValuedVariableAt
          framework.cellSpinVariable framework.cellAverageSpin
          framework.cellSiteCount framework.originalIsingModel
          framework.selectedCellScale ∧
        framework.effectiveMagneticFieldCalculatedAt
            framework.externalMagneticField framework.effectiveMagneticField
            framework.cellAverageSpin framework.selectedCellScale
            framework.originalIsingModel ∧
          framework.effectiveCellIsingDescriptionAt
              framework.originalIsingModel
              (framework.blockDescription framework.selectedCellScale
                framework.originalIsingModel)
              framework.effectiveReducedTemperature
              framework.effectiveMagneticField framework.selectedCellScale
              framework.criticalRegime ∧
            framework.cellFreeEnergyDecompositionCalculatedAt
                framework.originalIsingModel
                (framework.blockDescription framework.selectedCellScale
                  framework.originalIsingModel)
                framework.reducedTemperature framework.externalMagneticField
                framework.effectiveReducedTemperature
                framework.effectiveMagneticField framework.selectedCellScale
                framework.criticalRegime ∧
              framework.longDistanceCorrelationCellReplacementCalculatedAt
                  framework.originalIsingModel
                  (framework.blockDescription framework.selectedCellScale
                    framework.originalIsingModel)
                  framework.reducedTemperature framework.externalMagneticField
                  framework.effectiveReducedTemperature
                  framework.effectiveMagneticField framework.selectedCellScale
                  framework.criticalRegime ∧
                framework.EquationFourThroughElevenFormulaBundle

theorem cell_spin_construction_retains_effective_ising_data
    (framework : CellScalingFramework T)
    (setup : framework.CellVariableConstructionSetup)
    (calculation : framework.CellVariableConstructionCalculation) :
    framework.EstablishedCellVariableConstruction := by
  rcases calculation setup with
    ⟨cellSpin, effectiveField, effectiveModel, freeEnergy, correlation,
      formulae⟩
  exact
    ⟨setup, calculation, cellSpin, effectiveField, effectiveModel,
      freeEnergy, correlation, formulae⟩

theorem established_cell_construction_retains_free_energy_and_correlation_equations
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction) :
    framework.cellFreeEnergyDecompositionCalculatedAt
        framework.originalIsingModel
        (framework.blockDescription framework.selectedCellScale
          framework.originalIsingModel)
        framework.reducedTemperature framework.externalMagneticField
        framework.effectiveReducedTemperature framework.effectiveMagneticField
        framework.selectedCellScale framework.criticalRegime ∧
      framework.longDistanceCorrelationCellReplacementCalculatedAt
        framework.originalIsingModel
        (framework.blockDescription framework.selectedCellScale
          framework.originalIsingModel)
        framework.reducedTemperature framework.externalMagneticField
        framework.effectiveReducedTemperature framework.effectiveMagneticField
        framework.selectedCellScale framework.criticalRegime := by
  rcases construction with
    ⟨_setup, _calculation, _cellSpin, _effectiveField, _effectiveModel,
      freeEnergy, correlation, _formulae⟩
  exact ⟨freeEnergy, correlation⟩

theorem established_cell_construction_retains_equations_four_through_eleven
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction) :
    framework.EquationFourThroughElevenFormulaBundle := by
  rcases construction with
    ⟨_setup, _calculation, _cellSpin, _effectiveField, _effectiveModel,
      _freeEnergy, _correlation, formulae⟩
  exact formulae

def ScalingSector
    (framework : CellScalingFramework T) (observable : T.Observable) : Prop :=
  observable = framework.singularFreeEnergy ∨
    observable = framework.longDistanceCorrelation

def cellScalingModel
    (framework : CellScalingFramework T) :
    CoarseGrainedScalingModel
      T.Description T.Description T.Description
        T.Scale T.Regime T.Observable T.Value :=
  framework.toCoarseGrainedScalingContext.selectedModel

theorem cell_scaling_model_retains_paper_semantics
    (framework : CellScalingFramework T) :
    framework.toCoarseGrainedScalingContext
      |>.SelectedCoarseGrainedScalingSemanticsAt
        framework.cellScalingModel :=
  rfl

def CellTransformationCalculation
    (framework : CellScalingFramework T) : Prop :=
  framework.EstablishedCellVariableConstruction →
    framework.toCoarseGrainedScalingContext.SectorScalingAt
      framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector

/--
The paper-local source relation requires both the established cell-variable
construction and the calculation reexpressing its two selected observables.
-/
def KadanoffScaleMatchingDerivationObtains
    (framework : CellScalingFramework T) :
    KadanoffScaleMatchingDerivation → Prop
  | .cellFreeEnergyAndCorrelationReexpression =>
      framework.EstablishedCellVariableConstruction ∧
        framework.CellTransformationCalculation

def CellTheoryModelUse
    (framework : CellScalingFramework T) : Prop :=
  let reduced :=
    framework.blockDescription framework.selectedCellScale
      framework.originalIsingModel
  let effective :=
    framework.restoreComparisonScale framework.selectedCellScale reduced
  framework.theoryUsesCellScalingModelAt
    framework.originalIsingModel reduced effective
      framework.selectedCellScale framework.criticalRegime

def CellWorldRepresentation
    (framework : CellScalingFramework T) : Prop :=
  let reduced :=
    framework.blockDescription framework.selectedCellScale
      framework.originalIsingModel
  let effective :=
    framework.restoreComparisonScale framework.selectedCellScale reduced
  framework.cellScalingModelRepresentsCriticalSystemAt
    framework.originalIsingModel reduced effective
      framework.selectedCellScale framework.criticalRegime

def CellScalingClaimInterpretation
    (framework : CellScalingFramework T) : Prop :=
  let model := framework.cellScalingModel
  ∀ claim,
    framework.toCoarseGrainedScalingContext.ScalingClaimHoldsAt
        model claim →
      match claim with
      | .selectedCoarseGrainedScalingSemantics =>
          (framework.toCoarseGrainedScalingContext
              |>.SelectedCoarseGrainedScalingSemanticsAt model) ∧
            (framework.toCoarseGrainedScalingContext
              |>.SelectedCoarseGrainedScalingSemanticsAt model)
      | .selectedControlledScalingSetup =>
          framework.cellTheorySelectedControlledScalingSetupAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime ∧
            framework.criticalSystemSelectedControlledScalingSetupAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime
      | .selectedRegime =>
          framework.cellTheorySelectedRegimeAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime ∧
            framework.criticalSystemSelectedRegimeAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime
      | .coarseGrainingControlled =>
          framework.cellTheoryBlockTransformationControlledAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime ∧
            framework.criticalSystemBlockTransformationControlledAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime
      | .rescalingControlled =>
          framework.cellTheoryScaleRestorationControlledAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime ∧
            framework.criticalSystemScaleRestorationControlledAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime
      | .scalingBridge =>
          framework.cellTheoryScalingBridgeAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime ∧
            framework.criticalSystemScalingBridgeAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime
      | .selectedSectorPredictionScaling =>
          (∀ observable,
              model.sector observable →
                framework.cellTheoryPredictionScalingAt
                  model.microscopicDescription model.reducedDescription
                    model.effectiveDescription model.scale model.regime
                      observable) ∧
            (∀ observable,
              model.sector observable →
                framework.criticalSystemPredictionScalingAt
                  model.microscopicDescription model.reducedDescription
                    model.effectiveDescription model.scale model.regime
                      observable)
      | .nonvacuousControlledSectorScaling =>
          framework.cellTheoryNonvacuousControlledSectorScalingAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime ∧
            framework.criticalSystemNonvacuousControlledSectorScalingAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime
      | .establishedSectorScaling =>
          framework.cellTheoryEstablishedSectorScalingAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime ∧
            framework.criticalSystemEstablishedSectorScalingAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime

theorem cell_model_setup_makes_scaling_step_applicable
    (framework : CellScalingFramework T)
    (setup : framework.CellModelSetup) :
    framework.toCoarseGrainedScalingContext.ScalingStepApplicableAt
      framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime := by
  exact
    ⟨setup.1, setup.2.2.2.2.2.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.2.2.2.2.2⟩

theorem cell_model_setup_realizes_selected_scaling_setup
    (framework : CellScalingFramework T)
    (setup : framework.CellModelSetup) :
    framework.toCoarseGrainedScalingContext
      |>.SelectedCoarseGrainedScalingSetupAt framework.cellScalingModel := by
  have step := framework.cell_model_setup_makes_scaling_step_applicable setup
  exact
    ⟨rfl, ⟨rfl, rfl, step.1, step.2.1, step.2.2⟩,
      ⟨framework.singularFreeEnergy, Or.inl rfl⟩⟩

theorem cell_transformation_realizes_shared_scaling_bridge
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (calculation : framework.CellTransformationCalculation) :
    framework.toCoarseGrainedScalingContext.ScalingBridgeAt
      framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector := by
  intro _applicable
  exact calculation construction

theorem cell_model_and_calculation_make_shared_scaling_route_applicable
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (calculation : framework.CellTransformationCalculation) :
    framework.toCoarseGrainedScalingContext.ScalingRouteApplicableAt
      framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector :=
  PhysicsLogic.Framework.CoarseGrainedScalingContext.controlled_step_and_bridge_make_scaling_route_applicable
      framework.toCoarseGrainedScalingContext
      framework.originalIsingModel framework.selectedCellScale
      framework.criticalRegime framework.ScalingSector
      ⟨rfl, rfl, rfl, rfl⟩
      (framework.cell_model_setup_makes_scaling_step_applicable
        construction.1.1)
      ⟨framework.singularFreeEnergy, Or.inl rfl⟩
      (framework.cell_transformation_realizes_shared_scaling_bridge
        construction calculation)

/--
Kadanoff's actual cell construction and equations (10)-(11), rather than an
already established scaling endpoint, structurally explain the selected
free-energy and correlation matching at the ordinary shared level.
-/
theorem cell_source_inputs_realize_structural_scale_matching
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (calculation : framework.CellTransformationCalculation) :
    framework.toCoarseGrainedScalingContext
      |>.DirectStructuralSelectedSectorScaleMatchingExplanationAt
        framework.cellScalingModel := by
  exact
    PhysicsLogic.Framework.CoarseGrainedScalingContext.applicable_route_realizes_structural_sector_scale_matching
        framework.toCoarseGrainedScalingContext
        framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector
        (framework.cell_model_and_calculation_make_shared_scaling_route_applicable
          construction calculation)

/-- Kadanoff's typed cell derivation reconstructs the shared scaling route. -/
theorem
    kadanoff_scale_matching_source_derivation_makes_shared_route_applicable
    (framework : CellScalingFramework T)
    (source :
      framework.KadanoffScaleMatchingDerivationObtains
        .cellFreeEnergyAndCorrelationReexpression) :
    framework.toCoarseGrainedScalingContext.ScalingRouteApplicableAt
      framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector := by
  rcases source with ⟨construction, calculation⟩
  exact
    framework.cell_model_and_calculation_make_shared_scaling_route_applicable
      construction calculation

/--
Kadanoff's typed cell-variable/free-energy/correlation derivation realizes the
stronger source-sensitive explanation without consuming the completed scaling
endpoint or ordinary explanation.
-/
theorem
    cell_free_energy_and_correlation_reexpression_realizes_source_structural_scale_matching
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (calculation : framework.CellTransformationCalculation) :
    framework.toCoarseGrainedScalingContext
      |>.DirectSourceStructuralSelectedSectorScaleMatchingExplanationAt
        framework.cellScalingModel
        .cellFreeEnergyAndCorrelationReexpression
        framework.KadanoffScaleMatchingDerivationObtains := by
  have source :
      framework.KadanoffScaleMatchingDerivationObtains
        .cellFreeEnergyAndCorrelationReexpression :=
    ⟨construction, calculation⟩
  exact
    PhysicsLogic.Framework.CoarseGrainedScalingContext.source_derivation_and_applicable_route_realize_source_structural_sector_scale_matching
        framework.toCoarseGrainedScalingContext
        framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector
        KadanoffScaleMatchingDerivation.cellFreeEnergyAndCorrelationReexpression
        framework.KadanoffScaleMatchingDerivationObtains
        source
        (framework
          |>.kadanoff_scale_matching_source_derivation_makes_shared_route_applicable
            source)

theorem cell_model_establishes_free_energy_and_correlation_scaling
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (calculation : framework.CellTransformationCalculation) :
    framework.toCoarseGrainedScalingContext.EstablishedSectorScalingAt
      framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector := by
  exact
    PhysicsLogic.Framework.CoarseGrainedScalingContext.applicable_route_establishes_sector_scaling
        framework.toCoarseGrainedScalingContext
        framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector
        (framework.cell_model_and_calculation_make_shared_scaling_route_applicable
          construction calculation)

/--
Journal p. 265, equations (10)-(11): the selected cell transformation relates
the original and cell-scale free energy and correlation functions. The
singular free energy witnesses that this controlled scaling sector is
inhabited rather than merely universally quantified.
-/
theorem cell_scaling_exhibits_nonvacuous_controlled_sector_matching
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (calculation : framework.CellTransformationCalculation) :
    framework.cellScalingModel.NonvacuousControlledSectorScalingAt := by
  exact
    framework.toCoarseGrainedScalingContext
      |>.established_sector_scaling_exhibits_nonvacuous_controlled_matching
        framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector
        (framework.cell_model_establishes_free_energy_and_correlation_scaling
          construction calculation)

theorem established_cell_scaling_realizes_reexpressed_scale_matching
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (calculation : framework.CellTransformationCalculation) :
    framework.toReexpressedScaleMatchingContext.MatchedAt
      framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector :=
  PhysicsLogic.Framework.CoarseGrainedScalingContext.established_sector_scaling_establishes_reexpressed_scale_matching
      framework.toCoarseGrainedScalingContext
      framework.originalIsingModel framework.selectedCellScale
      framework.criticalRegime framework.ScalingSector
      (framework.cell_model_establishes_free_energy_and_correlation_scaling
        construction calculation)

theorem cell_scaling_model_inputs_establish_theory_model_grounding
    (framework : CellScalingFramework T)
    (setup : framework.CellModelSetup)
    (theoryUse : framework.CellTheoryModelUse)
    (representation : framework.CellWorldRepresentation)
    (interpretationBridge :
      framework.CellScalingClaimInterpretation) :
    framework.toCoarseGrainedScalingContext.TheoryModelGroundingAt
      framework.toCoarseGrainedScalingInterpretation
      .criticalCellConstruction .selectedCriticalIsingSystem
      framework.originalIsingModel framework.selectedCellScale
      framework.criticalRegime framework.ScalingSector := by
  apply
    framework.toCoarseGrainedScalingContext
      |>.theory_model_inputs_establish_grounding
        framework.toCoarseGrainedScalingInterpretation
  · exact framework.cell_model_setup_realizes_selected_scaling_setup setup
  · exact ⟨rfl, theoryUse⟩
  · exact ⟨rfl, representation⟩
  · intro claim modelConclusion
    cases claim <;>
      exact (interpretationBridge _ modelConclusion).1
  · intro claim modelConclusion
    cases claim <;>
      exact (interpretationBridge _ modelConclusion).2

theorem cell_model_establishes_theory_model_grounded_scaling
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (calculation : framework.CellTransformationCalculation)
    (theoryUse : framework.CellTheoryModelUse)
    (representation : framework.CellWorldRepresentation)
    (interpretationBridge :
      framework.CellScalingClaimInterpretation) :
    framework.toCoarseGrainedScalingContext
      |>.TheoryModelGroundedSectorScalingAt
        framework.toCoarseGrainedScalingInterpretation
        .criticalCellConstruction .selectedCriticalIsingSystem
        framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.ScalingSector := by
  have established :=
    framework.cell_model_establishes_free_energy_and_correlation_scaling
      construction calculation
  exact
    framework.toCoarseGrainedScalingContext
      |>.established_scaling_and_grounding_establish_theory_model_grounded_scaling
        framework.toCoarseGrainedScalingInterpretation established
        (framework
          |>.cell_scaling_model_inputs_establish_theory_model_grounding
            construction.1.1 theoryUse representation interpretationBridge)

theorem grounded_cell_scaling_transfers_every_shared_claim
    (framework : CellScalingFramework T)
    (grounded :
      framework.toCoarseGrainedScalingContext
        |>.TheoryModelGroundedSectorScalingAt
          framework.toCoarseGrainedScalingInterpretation
          .criticalCellConstruction .selectedCriticalIsingSystem
          framework.originalIsingModel framework.selectedCellScale
          framework.criticalRegime framework.ScalingSector) :
    ∀ claim,
      (framework.toCoarseGrainedScalingContext
        |>.toTheoryModelContext framework.toCoarseGrainedScalingInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.CoarseGrainedScalingContext.scalingTheoryAt
            .criticalCellConstruction
            (framework.toCoarseGrainedScalingContext.scalingModelAt
              framework.originalIsingModel framework.selectedCellScale
                framework.criticalRegime framework.ScalingSector))
          claim framework.criticalRegime) ∧
        (framework.toCoarseGrainedScalingContext
          |>.toTheoryModelContext
            framework.toCoarseGrainedScalingInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.CoarseGrainedScalingContext.scalingWorldAt
              .selectedCriticalIsingSystem
              (framework.toCoarseGrainedScalingContext.scalingModelAt
                framework.originalIsingModel framework.selectedCellScale
                  framework.criticalRegime framework.ScalingSector))
            claim framework.criticalRegime) :=
  framework.toCoarseGrainedScalingContext
    |>.grounded_scaling_transfers_every_shared_claim grounded

def HomogeneityCalculation
    (framework : CellScalingFramework T) : Prop :=
  framework.toCoarseGrainedScalingContext.PredictionScalingAt
      framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.singularFreeEnergy →
    framework.singularFreeEnergyHomogeneous
        framework.originalIsingModel framework.criticalRegime ∧
      framework.EquationTwelveAThroughEighteenPowerLawFormulaBundle

/--
Journal p. 266, equation (12b): in the above-critical logarithmic branch, the
singular free-energy term has the displayed epsilon-squared logarithm.
-/
def EquationTwelveBAboveLogarithmicSingularFreeEnergyFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  ∀ epsilon : Real, 0 < epsilon →
    framework.singularFreeEnergyValueAt epsilon 0 =
      (1 / 2 : Real) * epsilon ^ 2 *
        (framework.aboveLogBackgroundValue -
          framework.aboveLogAmplitudeValue * Real.log epsilon)

/--
Journal p. 266, equation (12c): the below-critical logarithmic alternative
uses its own background and logarithmic amplitude.
-/
def EquationTwelveCBelowLogarithmicSingularFreeEnergyFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  ∀ epsilon : Real, epsilon < 0 →
    framework.singularFreeEnergyValueAt epsilon 0 =
      (1 / 2 : Real) * epsilon ^ 2 *
        (framework.belowLogBackgroundValue -
          framework.belowLogAmplitudeValue * Real.log (abs epsilon))

/--
Journal p. 267, equation (19): substituting equation (13) into the
above-critical logarithmic singular term exposes the extra log-L factor.
-/
def EquationNineteenAboveLogarithmicScaleTermFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  0 < L ∧
    framework.aboveCorrelationLengthExponentValue ≠ 0 ∧
      ∀ epsilon : Real, 0 < epsilon →
        framework.effectiveReducedTemperatureValueAt epsilon ^ 2 /
              Real.rpow L framework.spatialDimensionValue *
            (framework.aboveLogBackgroundValue -
              framework.aboveLogAmplitudeValue *
                Real.log
                  (framework.effectiveReducedTemperatureValueAt epsilon)) =
          epsilon ^ 2 *
            (framework.aboveLogBackgroundValue -
              framework.aboveLogAmplitudeValue * Real.log epsilon -
                framework.aboveLogAmplitudeValue *
                  Real.log
                    (Real.rpow L
                      (1 / framework.aboveCorrelationLengthExponentValue)))

/--
Journal p. 267, equation (20): the regular finite-cell contribution can carry
the compensating logarithm required by equation (19).
-/
def EquationTwentyRegularCellCompensationFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  0 < L ∧
    framework.aboveCorrelationLengthExponentValue ≠ 0 ∧
      framework.secondOrderFiniteCellFreeEnergyValueAt
          framework.selectedCellScale =
        framework.aboveLogAmplitudeValue *
            Real.log
              (Real.rpow L
                (1 / framework.aboveCorrelationLengthExponentValue)) +
          framework.regularSecondOrderCellContributionValueAt
            framework.selectedCellScale

/--
Journal p. 267, equation (21): only when both sides are logarithmic does the
regular compensation force equality of the two logarithmic amplitudes.
-/
def EquationTwentyOneLogarithmicAmplitudeEqualityAt
    (framework : CellScalingFramework T) : Prop :=
  framework.aboveLogAmplitudeValue = framework.belowLogAmplitudeValue

def AboveLogarithmicSpecificHeatFormulaBundle
    (framework : CellScalingFramework T) : Prop :=
  framework.EquationTwelveBAboveLogarithmicSingularFreeEnergyFormulaAt ∧
    framework.EquationNineteenAboveLogarithmicScaleTermFormulaAt ∧
      framework.EquationTwentyRegularCellCompensationFormulaAt

def TwoSidedLogarithmicSpecificHeatFormulaBundle
    (framework : CellScalingFramework T) : Prop :=
  framework.EquationTwelveCBelowLogarithmicSingularFreeEnergyFormulaAt ∧
    framework.EquationTwentyOneLogarithmicAmplitudeEqualityAt

/--
Journal pp. 267-268, equations (19)-(21): if the above-critical specific heat
is logarithmic, equation (10) produces an extra log-L term that must be
cancelled by a regular cell contribution. Kadanoff then keeps two branches
separate: positive below-critical exponent preserves a modified homogeneity
analysis, while a second logarithmic branch gives equality of the two
logarithmic amplitudes.
-/
def LogarithmicSpecificHeatCalculation
    (framework : CellScalingFramework T) : Prop :=
  framework.EstablishedCellVariableConstruction →
    framework.aboveCriticalSpecificHeatLogarithmicAt
        framework.originalIsingModel framework.criticalRegime →
      framework.AboveLogarithmicSpecificHeatFormulaBundle ∧
        framework.logarithmicScaleTermCancelledByRegularCellContributionAt
            framework.originalIsingModel framework.selectedCellScale
              framework.criticalRegime ∧
          (framework.belowCriticalSpecificHeatExponentPositiveAt
              framework.originalIsingModel framework.criticalRegime →
            framework.logarithmicCorrectionPreservesModifiedHomogeneityAt
              framework.originalIsingModel framework.criticalRegime) ∧
          (framework.belowCriticalSpecificHeatLogarithmicAt
              framework.originalIsingModel framework.criticalRegime →
            framework.TwoSidedLogarithmicSpecificHeatFormulaBundle ∧
              framework.aboveBelowLogarithmicSpecificHeatAmplitudesEqualAt
                framework.originalIsingModel framework.criticalRegime)

theorem logarithmic_specific_heat_branch_retains_regular_compensation_and_conditional_outputs
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (aboveLog :
      framework.aboveCriticalSpecificHeatLogarithmicAt
        framework.originalIsingModel framework.criticalRegime)
    (calculation : framework.LogarithmicSpecificHeatCalculation) :
    framework.logarithmicScaleTermCancelledByRegularCellContributionAt
        framework.originalIsingModel framework.selectedCellScale
          framework.criticalRegime ∧
      (framework.belowCriticalSpecificHeatExponentPositiveAt
          framework.originalIsingModel framework.criticalRegime →
        framework.logarithmicCorrectionPreservesModifiedHomogeneityAt
          framework.originalIsingModel framework.criticalRegime) ∧
      (framework.belowCriticalSpecificHeatLogarithmicAt
          framework.originalIsingModel framework.criticalRegime →
        framework.aboveBelowLogarithmicSpecificHeatAmplitudesEqualAt
          framework.originalIsingModel framework.criticalRegime) :=
  let result := calculation construction aboveLog
  ⟨result.2.1, result.2.2.1, fun belowLog => (result.2.2.2 belowLog).2⟩

theorem logarithmic_specific_heat_branch_retains_above_formula_bundle
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (aboveLog :
      framework.aboveCriticalSpecificHeatLogarithmicAt
        framework.originalIsingModel framework.criticalRegime)
    (calculation : framework.LogarithmicSpecificHeatCalculation) :
    framework.AboveLogarithmicSpecificHeatFormulaBundle :=
  (calculation construction aboveLog).1

theorem two_sided_logarithmic_specific_heat_branch_yields_equal_amplitudes
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (aboveLog :
      framework.aboveCriticalSpecificHeatLogarithmicAt
        framework.originalIsingModel framework.criticalRegime)
    (belowLog :
      framework.belowCriticalSpecificHeatLogarithmicAt
        framework.originalIsingModel framework.criticalRegime)
    (calculation : framework.LogarithmicSpecificHeatCalculation) :
    framework.aboveBelowLogarithmicSpecificHeatAmplitudesEqualAt
      framework.originalIsingModel framework.criticalRegime :=
  (framework
    |>.logarithmic_specific_heat_branch_retains_regular_compensation_and_conditional_outputs
      construction aboveLog calculation).2.2 belowLog

theorem two_sided_logarithmic_specific_heat_branch_retains_formula_bundle
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (aboveLog :
      framework.aboveCriticalSpecificHeatLogarithmicAt
        framework.originalIsingModel framework.criticalRegime)
    (belowLog :
      framework.belowCriticalSpecificHeatLogarithmicAt
        framework.originalIsingModel framework.criticalRegime)
    (calculation : framework.LogarithmicSpecificHeatCalculation) :
    framework.TwoSidedLogarithmicSpecificHeatFormulaBundle :=
  ((calculation construction aboveLog).2.2.2 belowLog).1

/--
Journal p. 268, equation (22): magnetization, average spin, and the field
derivative of free energy have fixed nonzero normalization factors. The
factors need not equal one and cannot vary with temperature or field.
-/
def EquationTwentyTwoMagnetizationDerivativeRelationsAt
    (framework : CellScalingFramework T) : Prop :=
  framework.magnetizationToAverageSpinNormalizationValue ≠ 0 ∧
    framework.averageSpinToFreeEnergyDerivativeNormalizationValue ≠ 0 ∧
      ∀ epsilon field : Real,
        framework.magnetizationValueAt epsilon field =
            framework.magnetizationToAverageSpinNormalizationValue *
              framework.averageMagnetizationValueAt epsilon field ∧
          framework.averageMagnetizationValueAt epsilon field =
            framework.averageSpinToFreeEnergyDerivativeNormalizationValue *
              framework.freeEnergyFieldDerivativeValueAt epsilon field

/--
Journal p. 268, equation (23): a fixed nonzero factor makes spin
susceptibility proportional to the field derivative of average magnetization.
-/
def EquationTwentyThreeSusceptibilityDerivativeRelationAt
    (framework : CellScalingFramework T) : Prop :=
  framework.susceptibilityToMagnetizationDerivativeNormalizationValue ≠ 0 ∧
    ∀ epsilon field : Real,
      framework.susceptibilityValueAt epsilon field =
        framework.susceptibilityToMagnetizationDerivativeNormalizationValue *
          framework.magnetizationFieldDerivativeValueAt epsilon field

theorem equation_twenty_two_magnetization_vanishes_iff_average_spin_vanishes
    (framework : CellScalingFramework T)
    (relations : framework.EquationTwentyTwoMagnetizationDerivativeRelationsAt)
    (epsilon field : Real) :
    framework.magnetizationValueAt epsilon field = 0 ↔
      framework.averageMagnetizationValueAt epsilon field = 0 := by
  rw [(relations.2.2 epsilon field).1]
  simp [relations.1]

theorem equation_twenty_two_average_spin_vanishes_iff_free_energy_derivative_vanishes
    (framework : CellScalingFramework T)
    (relations : framework.EquationTwentyTwoMagnetizationDerivativeRelationsAt)
    (epsilon field : Real) :
    framework.averageMagnetizationValueAt epsilon field = 0 ↔
      framework.freeEnergyFieldDerivativeValueAt epsilon field = 0 := by
  rw [(relations.2.2 epsilon field).2]
  simp [relations.2.1]

theorem equation_twenty_three_susceptibility_vanishes_iff_derivative_vanishes
    (framework : CellScalingFramework T)
    (relation : framework.EquationTwentyThreeSusceptibilityDerivativeRelationAt)
    (epsilon field : Real) :
    framework.susceptibilityValueAt epsilon field = 0 ↔
      framework.magnetizationFieldDerivativeValueAt epsilon field = 0 := by
  rw [relation.2 epsilon field]
  simp [relation.1]

/--
Journal p. 268, equation (24): beta, gamma, gamma-prime, and delta are defined
by the displayed zero-field and critical-isotherm power laws.
-/
def EquationTwentyFourExperimentalExponentDefinitionsAt
    (framework : CellScalingFramework T) : Prop :=
  framework.criticalFieldExponentValue ≠ 0 ∧
    (∀ epsilon : Real, epsilon < 0 →
      framework.averageMagnetizationValueAt epsilon 0 =
        Real.rpow (abs epsilon) framework.magnetizationExponentValue) ∧
      (∀ epsilon : Real, 0 < epsilon →
        framework.susceptibilityValueAt epsilon 0 =
          Real.rpow epsilon
            (-framework.aboveSusceptibilityExponentValue)) ∧
        (∀ epsilon : Real, epsilon < 0 →
          framework.susceptibilityValueAt epsilon 0 =
            Real.rpow (abs epsilon)
              (-framework.belowSusceptibilityExponentValue)) ∧
          (∀ field : Real, field ≠ 0 →
            framework.averageMagnetizationValueAt 0 field =
              Real.rpow (abs field)
                (1 / framework.criticalFieldExponentValue))

/--
Journal p. 268, equations (25a)-(25c): differentiating the homogeneous
singular free energy gives the three displayed experimental exponent
relations.
-/
def EquationTwentyFiveDirectFreeEnergyExponentRelationsAt
    (framework : CellScalingFramework T) : Prop :=
  framework.belowSpecificHeatExponentValue +
      framework.magnetizationExponentValue *
        (1 + framework.criticalFieldExponentValue) = 2 ∧
    framework.belowSusceptibilityExponentValue +
        2 * framework.magnetizationExponentValue +
          framework.belowSpecificHeatExponentValue = 2 ∧
      framework.aboveSusceptibilityExponentValue ≠ 0 ∧
        2 - framework.aboveSpecificHeatExponentValue ≠ 0 ∧
          framework.belowSusceptibilityExponentValue /
              framework.aboveSusceptibilityExponentValue =
            (2 - framework.belowSpecificHeatExponentValue) /
              (2 - framework.aboveSpecificHeatExponentValue)

/--
Journal p. 268, equation (26): the cell-average scaling exponent psi is
rewritten in terms of the above-critical susceptibility and coherence
exponents.
-/
def EquationTwentySixFieldScalingExponentRelationAt
    (framework : CellScalingFramework T) : Prop :=
  framework.aboveCorrelationLengthExponentValue ≠ 0 ∧
    2 * framework.fieldScalingExponentValue =
      framework.spatialDimensionValue -
        framework.aboveSusceptibilityExponentValue /
          framework.aboveCorrelationLengthExponentValue

/-- Above-critical points for which both sides of the correlation
reexpression stay in the declared cell-scaling window. -/
def CorrelationScalingDomainAt
    (framework : CellScalingFramework T) (epsilon field distance : Real) : Prop :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  0 < epsilon ∧
    framework.CellCorrelationWindowAt epsilon field
      (epsilon * Real.rpow L (1 / framework.aboveCorrelationLengthExponentValue))
      (field * Real.rpow L (framework.spatialDimensionValue - framework.fieldScalingExponentValue))
      distance

/--
Journal p. 268, equation (27): equation (11) becomes a value-level
correlation scaling law with the displayed L powers and rescaled arguments.
-/
def EquationTwentySevenCorrelationScalingFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  0 < L ∧
    framework.aboveCorrelationLengthExponentValue ≠ 0 ∧
      (∃ epsilon field distance, framework.CorrelationScalingDomainAt epsilon field distance) ∧
        ∀ epsilon field distance : Real,
          framework.CorrelationScalingDomainAt epsilon field distance →
            framework.correlationFunctionValueAt epsilon field distance =
              Real.rpow L (-2 * framework.fieldScalingExponentValue) *
                framework.correlationFunctionValueAt
                  (epsilon *
                    Real.rpow L
                      (1 /
                        framework.aboveCorrelationLengthExponentValue))
                  (field *
                    Real.rpow L
                      (framework.spatialDimensionValue -
                        framework.fieldScalingExponentValue))
                  (distance / L)

theorem equation_twenty_seven_contains_an_admissible_correlation_comparison
    (framework : CellScalingFramework T)
    (law : framework.EquationTwentySevenCorrelationScalingFormulaAt) :
    ∃ epsilon field distance,
      framework.CorrelationScalingDomainAt epsilon field distance ∧
        framework.correlationFunctionValueAt epsilon field distance =
          Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
            (-2 * framework.fieldScalingExponentValue) *
          framework.correlationFunctionValueAt
            (epsilon * Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
              (1 / framework.aboveCorrelationLengthExponentValue))
            (field * Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
              (framework.spatialDimensionValue - framework.fieldScalingExponentValue))
            (distance / framework.cellScaleValueAt framework.selectedCellScale) := by
  obtain ⟨epsilon, field, distance, domain⟩ := law.2.2.1
  exact ⟨epsilon, field, distance, domain, law.2.2.2 epsilon field distance domain⟩

/-- Explicit coordinate agreement for the selected original and effective
correlation readouts. Model-form closure and parameter identification are not
inferred merely because both readouts return real numbers. -/
def SelectedCorrelationCoordinateAgreementAt (framework : CellScalingFramework T) : Prop :=
  framework.parameterValueAt framework.effectiveReducedTemperature =
      framework.effectiveReducedTemperatureValueAt
        (framework.parameterValueAt framework.reducedTemperature) ∧
    framework.correlationValueAt framework.originalIsingModel
        framework.reducedTemperature framework.externalMagneticField
        framework.selectedLongDistanceValue =
      framework.correlationFunctionValueAt
        (framework.parameterValueAt framework.reducedTemperature)
        (framework.parameterValueAt framework.externalMagneticField)
        framework.selectedLongDistanceValue ∧
    framework.correlationValueAt
        (framework.blockDescription framework.selectedCellScale framework.originalIsingModel)
        framework.effectiveReducedTemperature framework.effectiveMagneticField
        (framework.selectedLongDistanceValue /
          framework.cellScaleValueAt framework.selectedCellScale) =
      framework.correlationFunctionValueAt
        (framework.parameterValueAt framework.effectiveReducedTemperature)
        (framework.parameterValueAt framework.effectiveMagneticField)
        (framework.selectedLongDistanceValue /
          framework.cellScaleValueAt framework.selectedCellScale)

/-- Equations (4), (9), (11), (13), and (17) give (27) at the selected point,
provided the actual parameter and correlation coordinates agree. One such
point is not a universal scaling law or an exact microscopic identity. -/
theorem selected_cell_equations_give_the_scoped_correlation_reexpression
    (framework : CellScalingFramework T)
    (construction : framework.EstablishedCellVariableConstruction)
    (temperatureScaling : framework.EquationThirteenReducedTemperatureScalingFormulaAt)
    (averageScaling : framework.EquationSeventeenCellAverageScalingFormulaAt)
    (coordinates : framework.SelectedCorrelationCoordinateAgreementAt)
    (above : 0 < framework.parameterValueAt framework.reducedTemperature) :
    framework.CorrelationScalingDomainAt
        (framework.parameterValueAt framework.reducedTemperature)
        (framework.parameterValueAt framework.externalMagneticField)
        framework.selectedLongDistanceValue ∧
      framework.correlationFunctionValueAt
          (framework.parameterValueAt framework.reducedTemperature)
          (framework.parameterValueAt framework.externalMagneticField)
          framework.selectedLongDistanceValue =
        Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
            (-2 * framework.fieldScalingExponentValue) *
          framework.correlationFunctionValueAt
            (framework.parameterValueAt framework.reducedTemperature *
              Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
                (1 / framework.aboveCorrelationLengthExponentValue))
            (framework.parameterValueAt framework.externalMagneticField *
              Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
                (framework.spatialDimensionValue - framework.fieldScalingExponentValue))
            (framework.selectedLongDistanceValue /
              framework.cellScaleValueAt framework.selectedCellScale) := by
  obtain ⟨four, _five, _six, _seven, _eight, nine, _ten, eleven⟩ :=
    framework.established_cell_construction_retains_equations_four_through_eleven construction
  have temperatureValue :
      framework.parameterValueAt framework.effectiveReducedTemperature =
        framework.parameterValueAt framework.reducedTemperature *
          Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
            (1 / framework.aboveCorrelationLengthExponentValue) :=
    coordinates.1.trans (temperatureScaling.2.2.2.1 _ above)
  have fieldValue :
      framework.parameterValueAt framework.effectiveMagneticField =
        framework.parameterValueAt framework.externalMagneticField *
          Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
            (framework.spatialDimensionValue - framework.fieldScalingExponentValue) := by
    calc
      _ = framework.parameterValueAt framework.externalMagneticField *
            framework.cellAverageSpinValueAt framework.cellAverageSpin *
            framework.cellSiteCountValueAt framework.cellSiteCount := nine
      _ = framework.parameterValueAt framework.externalMagneticField *
            Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
              (-framework.fieldScalingExponentValue) *
            Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
              framework.spatialDimensionValue := by
        rw [averageScaling.2, four.2.2.1]
      _ = _ := by
        simp only [Real.rpow_eq_pow]
        rw [mul_assoc, ← Real.rpow_add four.1]
        congr 2
        ring
  have prefactor :
      framework.cellAverageSpinValueAt framework.cellAverageSpin ^ 2 =
        Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
          (-2 * framework.fieldScalingExponentValue) := by
    rw [averageScaling.2]
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul_natCast four.1.le]
    congr 1
    ring
  have domain := eleven.2.2.1
  rw [temperatureValue, fieldValue] at domain
  have correlation := eleven.2.2.2
  rw [coordinates.2.1, coordinates.2.2, prefactor, temperatureValue, fieldValue] at correlation
  exact ⟨⟨above, domain⟩, correlation⟩

/--
Journal pp. 268-269, equation (28): L-independence of equation (27) gives
separate above- and below-critical homogeneous correlation forms.
-/
def EquationTwentyEightCorrelationHomogeneityFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  (∀ epsilon field distance : Real,
      0 < epsilon →
        field ≠ 0 →
          framework.CellCorrelationWindowAt epsilon field epsilon field distance →
            framework.correlationFunctionValueAt epsilon field distance =
              Real.rpow distance
                  (-2 * framework.fieldScalingExponentValue) *
                framework.aboveCorrelationScalingFunctionValueAt
                  (Real.rpow epsilon
                      (framework.aboveCorrelationLengthExponentValue *
                        (framework.spatialDimensionValue -
                          framework.fieldScalingExponentValue)) /
                    field)
                  (distance *
                    Real.rpow epsilon
                      framework.aboveCorrelationLengthExponentValue)) ∧
    (∀ epsilon field distance : Real,
      epsilon < 0 →
        field ≠ 0 →
          framework.CellCorrelationWindowAt epsilon field epsilon field distance →
            framework.correlationFunctionValueAt epsilon field distance =
              Real.rpow distance
                  (-2 * framework.fieldScalingExponentValue) *
                framework.belowCorrelationScalingFunctionValueAt
                  (Real.rpow (abs epsilon)
                      (framework.belowCorrelationLengthExponentValue *
                        (framework.spatialDimensionValue -
                          framework.fieldScalingExponentValue)) /
                    field)
                  (distance *
                    Real.rpow (abs epsilon)
                      framework.belowCorrelationLengthExponentValue))

/--
Journal p. 269, equation (29): at zero field, the coherence length has
separate above- and below-critical power laws.
-/
def EquationTwentyNineCoherenceLengthTemperatureFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  (∀ epsilon : Real, 0 < epsilon → framework.CriticalParameterWindowAt epsilon 0 →
      framework.coherenceLengthValueAt epsilon 0 =
        Real.rpow epsilon
          (-framework.aboveCorrelationLengthExponentValue)) ∧
    (∀ epsilon : Real, epsilon < 0 → framework.CriticalParameterWindowAt epsilon 0 →
      framework.coherenceLengthValueAt epsilon 0 =
        Real.rpow (abs epsilon)
          (-framework.belowCorrelationLengthExponentValue))

/--
Journal p. 269, equation (30), retained literally as printed. The exponent
is -(s-psi), not its reciprocal. This assertion is kept separate from the
derived scaling bundle and is tested against explicit length covariance.
-/
def EquationThirtyCoherenceLengthFieldFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  FieldPowerScaling.PrintedFieldPower framework.correlationWindow
    (framework.spatialDimensionValue - framework.fieldScalingExponentValue)

/--
Journal p. 269, equation (31): at the critical point the spin correlation is
the conventional anomalous-dimension power law.
-/
def EquationThirtyOneCriticalCorrelationFormulaAt
    (framework : CellScalingFramework T) : Prop :=
  ∀ distance : Real, framework.CriticalCorrelationDomainAt distance →
    framework.correlationFunctionValueAt 0 0 distance =
      1 /
        Real.rpow distance
          (framework.spatialDimensionValue - 2 +
            framework.anomalousDimensionValue)

/--
Journal p. 269, equation (32): comparing equations (26) and (31) gives the
final experimental relation.
-/
def EquationThirtyTwoSusceptibilityAnomalousDimensionRelationAt
    (framework : CellScalingFramework T) : Prop :=
  framework.aboveSusceptibilityExponentValue =
    (2 - framework.anomalousDimensionValue) *
      framework.aboveCorrelationLengthExponentValue

/-- The literal printed collection. Equation (30) is recorded, not promoted
to a consequence of the scaling route. -/
def EquationTwentySevenThroughThirtyOneCorrelationFormulaBundle
    (framework : CellScalingFramework T) : Prop :=
  framework.EquationTwentySevenCorrelationScalingFormulaAt ∧
    framework.EquationTwentyEightCorrelationHomogeneityFormulaAt ∧
      framework.EquationTwentyNineCoherenceLengthTemperatureFormulaAt ∧
        framework.EquationThirtyCoherenceLengthFieldFormulaAt ∧
          framework.EquationThirtyOneCriticalCorrelationFormulaAt

/-- Conditional length covariance under the field transformation in (27).
This is an explicit physical calculation output, not the literal power printed
in (30), nor a consequence of changing coordinate names alone. -/
def FieldCoherenceLengthCovarianceAt (framework : CellScalingFramework T) : Prop :=
  FieldPowerScaling.LengthCovariance framework.correlationWindow
    (framework.spatialDimensionValue - framework.fieldScalingExponentValue)

/-- Scoped correlation outputs, separated from the printed field power.
The independent length-covariance premise used to audit (30) is not needed
by the exponent route and is not silently substituted for that equation. -/
def DerivedCorrelationScalingFormulaBundle
    (framework : CellScalingFramework T) : Prop :=
  framework.EquationTwentySevenCorrelationScalingFormulaAt ∧
    framework.EquationTwentyEightCorrelationHomogeneityFormulaAt ∧
      framework.EquationTwentyNineCoherenceLengthTemperatureFormulaAt ∧
        framework.EquationThirtyOneCriticalCorrelationFormulaAt

theorem field_covariance_rejects_the_printed_equation_thirty
    (framework : CellScalingFramework T)
    (relevant : 0 < framework.spatialDimensionValue - framework.fieldScalingExponentValue)
    (nonunit : framework.spatialDimensionValue - framework.fieldScalingExponentValue ≠ 1)
    (covariance : framework.FieldCoherenceLengthCovarianceAt) :
    ¬framework.EquationThirtyCoherenceLengthFieldFormulaAt :=
  FieldPowerScaling.inhabited_length_covariance_excludes_the_printed_field_power
    framework.correlationWindow
    (framework.spatialDimensionValue - framework.fieldScalingExponentValue)
    relevant nonunit covariance

def EquationTwentyTwoThroughTwentySixAndThirtyTwoExponentFormulaBundle
    (framework : CellScalingFramework T) : Prop :=
  framework.EquationTwentyTwoMagnetizationDerivativeRelationsAt ∧
    framework.EquationTwentyThreeSusceptibilityDerivativeRelationAt ∧
      framework.EquationTwentyFourExperimentalExponentDefinitionsAt ∧
        framework.EquationTwentyFiveDirectFreeEnergyExponentRelationsAt ∧
          framework.EquationTwentySixFieldScalingExponentRelationAt ∧
            framework.EquationThirtyTwoSusceptibilityAnomalousDimensionRelationAt

theorem exponent_formula_bundle_retains_fixed_nonzero_observable_normalizations
    (framework : CellScalingFramework T)
    (bundle :
      framework.EquationTwentyTwoThroughTwentySixAndThirtyTwoExponentFormulaBundle) :
    framework.magnetizationToAverageSpinNormalizationValue ≠ 0 ∧
      framework.averageSpinToFreeEnergyDerivativeNormalizationValue ≠ 0 ∧
        framework.susceptibilityToMagnetizationDerivativeNormalizationValue ≠ 0 :=
  ⟨bundle.1.1, bundle.1.2.1, bundle.2.1.1⟩

def ScopedCorrelationHomogeneityAt (framework : CellScalingFramework T) : Prop :=
  framework.correlationFunctionHomogeneous
      framework.originalIsingModel framework.criticalRegime ∧
    framework.EquationTwentyEightCorrelationHomogeneityFormulaAt ∧
      framework.EquationThirtyOneCriticalCorrelationFormulaAt

def ScopedCoherenceScalingAt (framework : CellScalingFramework T) : Prop :=
  framework.coherenceLengthScales framework.originalIsingModel framework.criticalRegime ∧
    framework.EquationTwentyNineCoherenceLengthTemperatureFormulaAt

def CorrelationCalculation
    (framework : CellScalingFramework T) : Prop :=
  framework.toCoarseGrainedScalingContext.PredictionScalingAt
      framework.originalIsingModel framework.selectedCellScale
        framework.criticalRegime framework.longDistanceCorrelation →
    framework.correlationFunctionHomogeneous
        framework.originalIsingModel framework.criticalRegime ∧
      framework.coherenceLengthScales
          framework.originalIsingModel framework.criticalRegime ∧
        framework.DerivedCorrelationScalingFormulaBundle

theorem correlation_calculation_retains_scoped_main_outputs
    (framework : CellScalingFramework T)
    (calculation : framework.CorrelationCalculation)
    (comparison : framework.toCoarseGrainedScalingContext.PredictionScalingAt
      framework.originalIsingModel framework.selectedCellScale
      framework.criticalRegime framework.longDistanceCorrelation) :
    framework.ScopedCorrelationHomogeneityAt ∧ framework.ScopedCoherenceScalingAt := by
  have result := calculation comparison
  have formulas := result.2.2
  exact ⟨⟨result.1, formulas.2.1, formulas.2.2.2⟩,
    ⟨result.2.1, formulas.2.2.1⟩⟩

def ExponentCalculation
    (framework : CellScalingFramework T) : Prop :=
  framework.singularFreeEnergyHomogeneous
      framework.originalIsingModel framework.criticalRegime →
    framework.ScopedCorrelationHomogeneityAt →
      framework.ScopedCoherenceScalingAt →
        framework.directCriticalExponentRelations
            framework.originalIsingModel framework.criticalRegime ∧
          framework.EquationTwentyTwoThroughTwentySixAndThirtyTwoExponentFormulaBundle

theorem scaling_comparisons_yield_homogeneity_and_direct_exponent_relations
    (framework : CellScalingFramework T)
    (established :
      framework.toCoarseGrainedScalingContext.EstablishedSectorScalingAt
        framework.originalIsingModel framework.selectedCellScale
          framework.criticalRegime framework.ScalingSector)
    (freeEnergyCalculation : framework.HomogeneityCalculation)
    (correlationCalculation : framework.CorrelationCalculation)
    (exponentCalculation : framework.ExponentCalculation) :
    framework.singularFreeEnergyHomogeneous
        framework.originalIsingModel framework.criticalRegime ∧
      framework.ScopedCorrelationHomogeneityAt ∧
        framework.ScopedCoherenceScalingAt ∧
          framework.directCriticalExponentRelations
            framework.originalIsingModel framework.criticalRegime := by
  have sectorScaling :=
    PhysicsLogic.Framework.CoarseGrainedScalingContext.established_sector_scaling_exposes_sector_predictions
      framework.toCoarseGrainedScalingContext
      framework.originalIsingModel framework.selectedCellScale
      framework.criticalRegime framework.ScalingSector established
  have freeScaling :=
    sectorScaling framework.singularFreeEnergy (Or.inl rfl)
  have correlationScaling :=
    sectorScaling framework.longDistanceCorrelation (Or.inr rfl)
  have homogeneityResult := freeEnergyCalculation freeScaling
  have homogeneous := homogeneityResult.1
  have scopedOutputs := framework.correlation_calculation_retains_scoped_main_outputs
    correlationCalculation correlationScaling
  have correlationHomogeneous := scopedOutputs.1
  have coherenceScaling := scopedOutputs.2
  have exponentResult :=
    exponentCalculation homogeneous correlationHomogeneous coherenceScaling
  exact
    ⟨homogeneous, correlationHomogeneous, coherenceScaling, exponentResult.1⟩

/--
The correlation and exponent routes retain scoped value-level outputs.
Equation (30)'s literal printed power is not a derived conclusion.
-/
theorem scaling_comparisons_retain_scoped_correlation_and_exponent_formulas
    (framework : CellScalingFramework T)
    (established :
      framework.toCoarseGrainedScalingContext.EstablishedSectorScalingAt
        framework.originalIsingModel framework.selectedCellScale
          framework.criticalRegime framework.ScalingSector)
    (freeEnergyCalculation : framework.HomogeneityCalculation)
    (correlationCalculation : framework.CorrelationCalculation)
    (exponentCalculation : framework.ExponentCalculation) :
    framework.DerivedCorrelationScalingFormulaBundle ∧
      framework.EquationTwentyTwoThroughTwentySixAndThirtyTwoExponentFormulaBundle := by
  have sectorScaling :=
    PhysicsLogic.Framework.CoarseGrainedScalingContext.established_sector_scaling_exposes_sector_predictions
      framework.toCoarseGrainedScalingContext
      framework.originalIsingModel framework.selectedCellScale
      framework.criticalRegime framework.ScalingSector established
  have freeScaling :=
    sectorScaling framework.singularFreeEnergy (Or.inl rfl)
  have correlationScaling :=
    sectorScaling framework.longDistanceCorrelation (Or.inr rfl)
  have homogeneous := (freeEnergyCalculation freeScaling).1
  have correlationResult := correlationCalculation correlationScaling
  have scopedOutputs := framework.correlation_calculation_retains_scoped_main_outputs
    correlationCalculation correlationScaling
  have exponentResult :=
    exponentCalculation homogeneous scopedOutputs.1 scopedOutputs.2
  exact ⟨correlationResult.2.2, exponentResult.2⟩

theorem scaling_comparisons_retain_fixed_nonzero_observable_normalizations
    (framework : CellScalingFramework T)
    (established :
      framework.toCoarseGrainedScalingContext.EstablishedSectorScalingAt
        framework.originalIsingModel framework.selectedCellScale
          framework.criticalRegime framework.ScalingSector)
    (freeEnergyCalculation : framework.HomogeneityCalculation)
    (correlationCalculation : framework.CorrelationCalculation)
    (exponentCalculation : framework.ExponentCalculation) :
    framework.magnetizationToAverageSpinNormalizationValue ≠ 0 ∧
      framework.averageSpinToFreeEnergyDerivativeNormalizationValue ≠ 0 ∧
        framework.susceptibilityToMagnetizationDerivativeNormalizationValue ≠ 0 :=
  framework.exponent_formula_bundle_retains_fixed_nonzero_observable_normalizations
    (framework.scaling_comparisons_retain_scoped_correlation_and_exponent_formulas
      established freeEnergyCalculation correlationCalculation
      exponentCalculation).2

/--
The singular-term comparison retains the numerical formulas that make the
named homogeneity output physically informative; it does not merely return a
label for Widom homogeneity.
-/
theorem scaling_comparisons_retain_equations_twelve_a_through_eighteen
    (framework : CellScalingFramework T)
    (established :
      framework.toCoarseGrainedScalingContext.EstablishedSectorScalingAt
        framework.originalIsingModel framework.selectedCellScale
          framework.criticalRegime framework.ScalingSector)
    (freeEnergyCalculation : framework.HomogeneityCalculation) :
    framework.EquationTwelveAThroughEighteenPowerLawFormulaBundle := by
  have sectorScaling :=
    PhysicsLogic.Framework.CoarseGrainedScalingContext.established_sector_scaling_exposes_sector_predictions
      framework.toCoarseGrainedScalingContext
      framework.originalIsingModel framework.selectedCellScale
      framework.criticalRegime framework.ScalingSector established
  have freeScaling :=
    sectorScaling framework.singularFreeEnergy (Or.inl rfl)
  exact (freeEnergyCalculation freeScaling).2

/--
Journal p. 267, equation (15): regularity of the effective coupling is used
only to infer equality of the two correlation-length exponents. Kadanoff
explicitly sets this more dubious inference aside.
-/
def EquationFifteenTentativeCorrelationLengthExponentEqualityAt
    (framework : CellScalingFramework T) : Prop :=
  framework.aboveCorrelationLengthExponentValue =
    framework.belowCorrelationLengthExponentValue

def TentativeRegularityCalculation
    (framework : CellScalingFramework T) : Prop :=
  framework.effectiveCouplingRegularInTemperature
      framework.originalIsingModel framework.selectedCellScale →
    (framework.aboveBelowCorrelationLengthExponentsEqual
          framework.originalIsingModel framework.criticalRegime ∧
        framework.aboveBelowSpecificHeatExponentsEqual
          framework.originalIsingModel framework.criticalRegime) ∧
      framework.EquationFifteenTentativeCorrelationLengthExponentEqualityAt

theorem doubtful_effective_coupling_regularity_yields_only_conditional_equalities
    (framework : CellScalingFramework T)
    (regularity :
      framework.effectiveCouplingRegularInTemperature
        framework.originalIsingModel framework.selectedCellScale)
    (calculation : framework.TentativeRegularityCalculation) :
    framework.aboveBelowCorrelationLengthExponentsEqual
        framework.originalIsingModel framework.criticalRegime ∧
      framework.aboveBelowSpecificHeatExponentsEqual
        framework.originalIsingModel framework.criticalRegime :=
  (calculation regularity).1

theorem doubtful_effective_coupling_regularity_retains_equation_fifteen
    (framework : CellScalingFramework T)
    (regularity :
      framework.effectiveCouplingRegularInTemperature
        framework.originalIsingModel framework.selectedCellScale)
    (calculation : framework.TentativeRegularityCalculation) :
    framework.EquationFifteenTentativeCorrelationLengthExponentEqualityAt :=
  (calculation regularity).2

namespace Countermodels

structure ReducedObservableNormalizationReadout where
  firstObservableValue : Real
  firstReferenceValue : Real
  secondObservableValue : Real
  secondReferenceValue : Real

def ReducedObservableNormalizationReadout.HasPointwiseNonzeroProportionalityAt
    (readout : ReducedObservableNormalizationReadout) : Prop :=
  (∃ normalization : Real, normalization ≠ 0 ∧
    readout.firstObservableValue =
      normalization * readout.firstReferenceValue) ∧
    ∃ normalization : Real, normalization ≠ 0 ∧
      readout.secondObservableValue =
        normalization * readout.secondReferenceValue

def ReducedObservableNormalizationReadout.HasFixedNonzeroNormalizationAt
    (readout : ReducedObservableNormalizationReadout) : Prop :=
  ∃ normalization : Real, normalization ≠ 0 ∧
    readout.firstObservableValue =
        normalization * readout.firstReferenceValue ∧
      readout.secondObservableValue =
        normalization * readout.secondReferenceValue

def ReducedObservableNormalizationReadout.HasLiteralObservableEqualityAt
    (readout : ReducedObservableNormalizationReadout) : Prop :=
  readout.firstObservableValue = readout.firstReferenceValue ∧
    readout.secondObservableValue = readout.secondReferenceValue

def pointwiseProportionalityWithoutFixedNormalization :
    ReducedObservableNormalizationReadout where
  firstObservableValue := 2
  firstReferenceValue := 1
  secondObservableValue := 3
  secondReferenceValue := 1

def fixedNonunitObservableNormalization :
    ReducedObservableNormalizationReadout where
  firstObservableValue := 2
  firstReferenceValue := 1
  secondObservableValue := 4
  secondReferenceValue := 2

theorem pointwise_proportionality_does_not_supply_fixed_observable_normalization :
    ReducedObservableNormalizationReadout.HasPointwiseNonzeroProportionalityAt
        pointwiseProportionalityWithoutFixedNormalization ∧
      ¬ReducedObservableNormalizationReadout.HasFixedNonzeroNormalizationAt
        pointwiseProportionalityWithoutFixedNormalization := by
  constructor
  · constructor
    · exact ⟨2, by norm_num, by
        norm_num [pointwiseProportionalityWithoutFixedNormalization]⟩
    · exact ⟨3, by norm_num, by
        norm_num [pointwiseProportionalityWithoutFixedNormalization]⟩
  · rintro ⟨normalization, _nonzero, first, second⟩
    norm_num [pointwiseProportionalityWithoutFixedNormalization] at first second
    linarith

theorem fixed_nonzero_observable_normalization_does_not_imply_literal_equality :
    ReducedObservableNormalizationReadout.HasFixedNonzeroNormalizationAt
        fixedNonunitObservableNormalization ∧
      ¬ReducedObservableNormalizationReadout.HasLiteralObservableEqualityAt
        fixedNonunitObservableNormalization := by
  constructor
  · refine ⟨2, by norm_num, ?_, ?_⟩ <;>
      norm_num [fixedNonunitObservableNormalization]
  · norm_num [ReducedObservableNormalizationReadout.HasLiteralObservableEqualityAt,
      fixedNonunitObservableNormalization]

/--
A two-valued cell spin is only one ingredient of Kadanoff's construction. This
finite model blocks the shortcut from that local representation directly to
the effective field or to equations (10)-(11).
-/
structure ReducedCellScalingReadout where
  cellSpinValue : Real
  averageSpinValue : Real
  siteCountValue : Real
  externalFieldValue : Real
  effectiveFieldValue : Real
  freeEnergyComparisonResidualValue : Real
  correlationReplacementResidualValue : Real

def ReducedCellScalingReadout.TwoValuedCellSpin
    (readout : ReducedCellScalingReadout) : Prop :=
  0 < readout.siteCountValue /\
    (readout.cellSpinValue = 1 ∨ readout.cellSpinValue = -1)

def ReducedCellScalingReadout.EffectiveScalingEquations
    (readout : ReducedCellScalingReadout) : Prop :=
  readout.effectiveFieldValue =
      readout.externalFieldValue * readout.averageSpinValue *
        readout.siteCountValue /\
    readout.freeEnergyComparisonResidualValue = 0 /\
      readout.correlationReplacementResidualValue = 0

def bareCellSpinWithoutEffectiveScaling : ReducedCellScalingReadout where
  cellSpinValue := 1
  averageSpinValue := 1
  siteCountValue := 1
  externalFieldValue := 1
  effectiveFieldValue := 0
  freeEnergyComparisonResidualValue := 1
  correlationReplacementResidualValue := 1

theorem two_valued_cell_spin_does_not_supply_effective_scaling_equations :
    bareCellSpinWithoutEffectiveScaling.TwoValuedCellSpin /\
      bareCellSpinWithoutEffectiveScaling.effectiveFieldValue ≠
        bareCellSpinWithoutEffectiveScaling.externalFieldValue *
          bareCellSpinWithoutEffectiveScaling.averageSpinValue *
            bareCellSpinWithoutEffectiveScaling.siteCountValue /\
        bareCellSpinWithoutEffectiveScaling.freeEnergyComparisonResidualValue ≠ 0 /\
          bareCellSpinWithoutEffectiveScaling.correlationReplacementResidualValue ≠ 0 /\
            ¬bareCellSpinWithoutEffectiveScaling.EffectiveScalingEquations := by
  norm_num [ReducedCellScalingReadout.TwoValuedCellSpin,
    ReducedCellScalingReadout.EffectiveScalingEquations,
    bareCellSpinWithoutEffectiveScaling]

structure ReducedEquationFourModel where
  cellSpin : Real
  averageSpin : Real
  siteCount : Real
  spinSum : Real

def hasTwoValuedSpin
    (model : ReducedEquationFourModel) : Prop :=
  0 < model.siteCount ∧
    (model.cellSpin = 1 ∨ model.cellSpin = -1)

def retainsEquationFourSpinSum
    (model : ReducedEquationFourModel) : Prop :=
  model.spinSum =
    model.cellSpin * model.averageSpin * model.siteCount

def wrongEquationFourSpinSumModel : ReducedEquationFourModel :=
  { cellSpin := 1
    averageSpin := 1
    siteCount := 1
    spinSum := 0 }

theorem two_valued_spin_does_not_supply_equation_four_spin_sum :
    hasTwoValuedSpin wrongEquationFourSpinSumModel ∧
      ¬retainsEquationFourSpinSum wrongEquationFourSpinSumModel := by
  norm_num [hasTwoValuedSpin, retainsEquationFourSpinSum,
    wrongEquationFourSpinSumModel]

/--
The two direct relations (14a)-(14b) permit different above- and
below-critical correlation-length exponents. Equation (15) therefore really
uses Kadanoff's additional regularity premise.
-/
structure ReducedEquationFourteenModel where
  spatialDimension : Real
  aboveSpecificHeatExponent : Real
  belowSpecificHeatExponent : Real
  aboveCorrelationLengthExponent : Real
  belowCorrelationLengthExponent : Real

def retainsEquationsFourteen
    (model : ReducedEquationFourteenModel) : Prop :=
  0 < model.spatialDimension ∧
    0 < model.aboveCorrelationLengthExponent ∧
      0 < model.belowCorrelationLengthExponent ∧
        model.spatialDimension * model.aboveCorrelationLengthExponent =
            2 - model.aboveSpecificHeatExponent ∧
          model.spatialDimension * model.belowCorrelationLengthExponent =
            2 - model.belowSpecificHeatExponent

def retainsEquationFifteen
    (model : ReducedEquationFourteenModel) : Prop :=
  model.aboveCorrelationLengthExponent =
    model.belowCorrelationLengthExponent

def unequalAboveBelowExponentModel : ReducedEquationFourteenModel :=
  { spatialDimension := 1
    aboveSpecificHeatExponent := 1
    belowSpecificHeatExponent := 0
    aboveCorrelationLengthExponent := 1
    belowCorrelationLengthExponent := 2 }

theorem equations_fourteen_do_not_supply_tentative_equation_fifteen :
    retainsEquationsFourteen unequalAboveBelowExponentModel ∧
      ¬retainsEquationFifteen unequalAboveBelowExponentModel := by
  norm_num [retainsEquationsFourteen, retainsEquationFifteen,
    unequalAboveBelowExponentModel]
  all_goals rfl

/--
An above-critical logarithmic formula can be numerically satisfied while the
below-critical logarithmic amplitude differs. Equation (21) therefore needs
the two-sided logarithmic branch.
-/
structure ReducedLogarithmicBranchModel where
  reducedTemperatureMagnitude : Real
  singularValueAtSelectedTemperature : Real
  aboveBackground : Real
  aboveAmplitude : Real
  belowAmplitude : Real

def retainsEquationTwelveBAtSelectedTemperature
    (model : ReducedLogarithmicBranchModel) : Prop :=
  0 < model.reducedTemperatureMagnitude /\
    model.singularValueAtSelectedTemperature =
      (1 / 2 : Real) * model.reducedTemperatureMagnitude ^ 2 *
        (model.aboveBackground -
          model.aboveAmplitude *
            Real.log model.reducedTemperatureMagnitude)

def retainsEquationTwentyOneAmplitudeEquality
    (model : ReducedLogarithmicBranchModel) : Prop :=
  model.aboveAmplitude = model.belowAmplitude

noncomputable def unequalLogarithmicAmplitudeModel :
    ReducedLogarithmicBranchModel :=
  { reducedTemperatureMagnitude := Real.exp 1
    singularValueAtSelectedTemperature :=
      (1 / 2 : Real) * Real.exp 1 ^ 2
    aboveBackground := 2
    aboveAmplitude := 1
    belowAmplitude := 2 }

theorem above_logarithmic_formula_does_not_supply_equation_twenty_one :
    retainsEquationTwelveBAtSelectedTemperature
        unequalLogarithmicAmplitudeModel ∧
      ¬retainsEquationTwentyOneAmplitudeEquality
        unequalLogarithmicAmplitudeModel := by
  norm_num [retainsEquationTwelveBAtSelectedTemperature,
    retainsEquationTwentyOneAmplitudeEquality,
    unequalLogarithmicAmplitudeModel, Real.log_exp, Real.exp_pos]
  all_goals rfl

/--
The correlation relation (32) does not by itself supply the thermodynamic
relation (25a). The two calculations remain distinct inputs in the paper.
-/
structure ReducedCorrelationExponentModel where
  aboveSusceptibilityExponent : Real
  anomalousDimension : Real
  aboveCorrelationLengthExponent : Real
  belowSpecificHeatExponent : Real
  magnetizationExponent : Real
  criticalFieldExponent : Real

def retainsEquationThirtyTwo
    (model : ReducedCorrelationExponentModel) : Prop :=
  0 < model.aboveCorrelationLengthExponent /\
    model.aboveSusceptibilityExponent =
      (2 - model.anomalousDimension) *
        model.aboveCorrelationLengthExponent

def retainsEquationTwentyFiveA
    (model : ReducedCorrelationExponentModel) : Prop :=
  model.belowSpecificHeatExponent +
      model.magnetizationExponent *
        (1 + model.criticalFieldExponent) = 2

def correlationOnlyExponentModel : ReducedCorrelationExponentModel :=
  { aboveSusceptibilityExponent := 2
    anomalousDimension := 0
    aboveCorrelationLengthExponent := 1
    belowSpecificHeatExponent := 0
    magnetizationExponent := 0
    criticalFieldExponent := 1 }

theorem equation_thirty_two_does_not_supply_equation_twenty_five_a :
    retainsEquationThirtyTwo correlationOnlyExponentModel ∧
      ¬retainsEquationTwentyFiveA correlationOnlyExponentModel := by
  norm_num [retainsEquationThirtyTwo, retainsEquationTwentyFiveA,
    correlationOnlyExponentModel]

structure ReducedLogarithmicCompensationReadout where
  cellScaleValue : Real
  aboveCorrelationLengthExponentValue : Real
  aboveAmplitudeValue : Real
  belowAmplitudeValue : Real
  cellLogScaleTermValue : Real
  secondOrderCellFreeEnergyValue : Real
  regularCellContributionValue : Real

def ReducedLogarithmicCompensationReadout.RegularCompensationAvailable
    (readout : ReducedLogarithmicCompensationReadout) : Prop :=
  0 < readout.cellScaleValue /\
    0 < readout.aboveCorrelationLengthExponentValue /\
      readout.cellLogScaleTermValue =
          Real.log
            (Real.rpow readout.cellScaleValue
              (1 / readout.aboveCorrelationLengthExponentValue)) /\
        readout.secondOrderCellFreeEnergyValue =
          readout.aboveAmplitudeValue * readout.cellLogScaleTermValue +
            readout.regularCellContributionValue

def ReducedLogarithmicCompensationReadout.LogarithmicAmplitudeEqualityAvailable
    (readout : ReducedLogarithmicCompensationReadout) : Prop :=
  readout.aboveAmplitudeValue = readout.belowAmplitudeValue

noncomputable def oneSidedLogarithmicCompensation :
    ReducedLogarithmicCompensationReadout where
  cellScaleValue := Real.exp 1
  aboveCorrelationLengthExponentValue := 1
  aboveAmplitudeValue := 1
  belowAmplitudeValue := 2
  cellLogScaleTermValue := 1
  secondOrderCellFreeEnergyValue := 1
  regularCellContributionValue := 0

/--
Cancelling the one-sided logarithmic scale term does not itself establish
Kadanoff's equation (21); the below-critical logarithmic branch is still
needed.
-/
theorem one_sided_logarithmic_branch_does_not_supply_amplitude_equality :
    oneSidedLogarithmicCompensation.RegularCompensationAvailable /\
      ¬oneSidedLogarithmicCompensation.LogarithmicAmplitudeEqualityAvailable := by
  norm_num [ReducedLogarithmicCompensationReadout.RegularCompensationAvailable,
    ReducedLogarithmicCompensationReadout.LogarithmicAmplitudeEqualityAvailable,
    oneSidedLogarithmicCompensation, Real.log_exp, Real.exp_pos]

end Countermodels

end CellScalingFramework

/-!
## Actual Cell-Configuration Laws

Journal pp. 264-265 distinguish the two-valued cell variable from the
nearest-neighbor closure assumption. Given a normalized microscopic law
and a measurable map to actual two-valued cell configurations, the shared
projection API derives the cell-pair law and its integrable mean. This is a
kinematic refinement, not a derivation of equation (11) for original
microscopic spins: their long-distance replacement, the cell magnitude,
nearest-neighbor closure, and the critical scaling calculation remain
separate source inputs.
-/

namespace StatisticalCellProjection

open MeasureTheory PhysicsLogic.Framework.StatisticalCoarseGraining

universe uMicro uCell

variable {Micro : Type uMicro} {Cell : Type uCell} [MeasurableSpace Micro]

def cellReduction (law : Measure Micro) (cellConfiguration : Micro -> Cell -> Bool) :
    Data Micro (Cell -> Bool) where
  microscopicLaw := law
  retain := cellConfiguration

def cellSpin (configuration : Cell -> Bool) (cell : Cell) : Real :=
  if configuration cell then 1 else -1

def cellPair (left right : Cell) (configuration : Cell -> Bool) : Real :=
  cellSpin configuration left * cellSpin configuration right

theorem actual_cell_projection_retains_the_cell_pair_probability_law
    (law : Measure Micro) (cellConfiguration : Micro -> Cell -> Bool)
    (normalized : IsProbabilityMeasure law)
    (projectionMeasurable : Measurable cellConfiguration) (left right : Cell) :
    (cellReduction law cellConfiguration).NonvacuousRetainedPredictionAt (cellPair left right) := by
  apply Data.actual_probability_projection_realizes_nonvacuous_retained_predictions
    _ _ normalized projectionMeasurable
  have spinMeasurable (cell : Cell) : Measurable (fun configuration : Cell -> Bool =>
      cellSpin configuration cell) :=
    (measurable_of_finite (fun value : Bool => if value then (1 : Real) else -1)).comp
      (measurable_pi_apply cell)
  exact (spinMeasurable left).mul (spinMeasurable right)

theorem actual_cell_pair_mean_is_the_projected_microscopic_mean
    (law : Measure Micro) (cellConfiguration : Micro -> Cell -> Bool)
    (normalized : IsProbabilityMeasure law)
    (projectionMeasurable : Measurable cellConfiguration) (left right : Cell)
    (integrable : Integrable (cellPair left right) (cellReduction law cellConfiguration).retainedLaw) :
    (∫ configuration, cellPair left right configuration
      ∂(cellReduction law cellConfiguration).retainedLaw) =
        ∫ microscopic, cellPair left right (cellConfiguration microscopic) ∂law :=
  Data.a_nonvacuous_integrable_retained_observable_has_the_microscopic_mean
    _ _ (actual_cell_projection_retains_the_cell_pair_probability_law
      law cellConfiguration normalized projectionMeasurable left right) integrable

end StatisticalCellProjection

/-!
## Connected Correlations and Finite Length

Journal pp. 264 and 268-269 describe the coherence length as a correlation
range and infer its scaling. The following conditional refinement chooses
an exponential-decay convention explicitly; it is not attributed verbatim
to the paper. At nonzero magnetization the relevant channel is the connected
correlation, not the raw spin product. Exact tail reexpression, consistent
mean-square scaling, and the finite-length interpretation are separate
inputs. Neither a uniform absolute error nor the above-critical equation
alone supplies critical-isotherm length covariance.
-/

open Filter Topology

namespace ConnectedCorrelationLength

noncomputable section

/-- A finite exponential length is a positive inverse logarithmic decay rate
of a nonzero tail. This optional convention is stronger than the source's
qualitative description of a correlation range; an upper envelope alone does
not establish it. -/
def FiniteExponentialLength (correlation : Real -> Real) (length : Real) : Prop :=
  0 < length ∧
    (∀ᶠ distance in atTop, correlation distance ≠ 0) ∧
      Tendsto (fun distance => -Real.log |correlation distance| / distance)
        atTop (𝓝 (1 / length))

theorem finite_exponential_length_is_unique
    (correlation : Real -> Real) (first second : Real)
    (firstLength : FiniteExponentialLength correlation first)
    (secondLength : FiniteExponentialLength correlation second) :
    first = second := by
  have equal := tendsto_nhds_unique firstLength.2.2 secondLength.2.2
  simpa only [one_div, inv_inj] using equal

theorem nonzero_prefactor_and_distance_rescaling_transport_finite_length
    (source target : Real -> Real) (prefactor scale length : Real)
    (prefactorNonzero : prefactor ≠ 0) (scalePositive : 0 < scale)
    (targetLength : FiniteExponentialLength target length)
    (reexpression : ∀ᶠ distance in atTop,
      source distance = prefactor * target (distance / scale)) :
    FiniteExponentialLength source (scale * length) := by
  have scaledAtTop : Tendsto (fun distance : Real => distance / scale) atTop atTop :=
    (tendsto_div_const_atTop_of_pos scalePositive).2 tendsto_id
  have targetNonzero := scaledAtTop.eventually targetLength.2.1
  refine ⟨mul_pos scalePositive targetLength.1, ?_, ?_⟩
  · filter_upwards [reexpression, targetNonzero] with distance equality nonzero
    rw [equality]
    exact mul_ne_zero prefactorNonzero nonzero
  have constantTerm : Tendsto
      (fun distance : Real => -Real.log |prefactor| / distance) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have tailTerm := (targetLength.2.2.comp scaledAtTop).div_const scale
  have limit := constantTerm.add tailTerm
  have limitValue : (0 : Real) + (1 / length) / scale = 1 / (scale * length) := by
    ring
  rw [limitValue] at limit
  apply limit.congr'
  filter_upwards [reexpression, targetNonzero, eventually_gt_atTop (0 : Real)]
    with distance equality nonzero distancePositive
  dsimp only [Function.comp_apply]
  rw [equality, abs_mul, Real.log_mul (abs_ne_zero.mpr prefactorNonzero)
    (abs_ne_zero.mpr nonzero)]
  field_simp [scalePositive.ne', distancePositive.ne']
  ring

theorem rescaled_correlations_fix_the_ratio_of_finite_lengths
    (source target : Real -> Real) (prefactor scale sourceLength targetLength : Real)
    (prefactorNonzero : prefactor ≠ 0) (scalePositive : 0 < scale)
    (sourceMeaning : FiniteExponentialLength source sourceLength)
    (targetMeaning : FiniteExponentialLength target targetLength)
    (reexpression : ∀ᶠ distance in atTop,
      source distance = prefactor * target (distance / scale)) :
    sourceLength = scale * targetLength :=
  finite_exponential_length_is_unique source sourceLength (scale * targetLength)
    sourceMeaning
    (nonzero_prefactor_and_distance_rescaling_transport_finite_length
      source target prefactor scale targetLength prefactorNonzero scalePositive
      targetMeaning reexpression)

theorem an_exponential_profile_has_its_declared_length
    (amplitude length : Real) (amplitudeNonzero : amplitude ≠ 0)
    (lengthPositive : 0 < length) :
    FiniteExponentialLength
      (fun distance => amplitude * Real.exp (-distance / length)) length := by
  refine ⟨lengthPositive, .of_forall fun distance =>
    mul_ne_zero amplitudeNonzero (Real.exp_ne_zero _), ?_⟩
  have constantTerm : Tendsto
      (fun distance : Real => -Real.log |amplitude| / distance) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have limit := constantTerm.add (tendsto_const_nhds (x := 1 / length))
  simp only [zero_add] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with distance distancePositive
  rw [abs_mul, abs_of_pos (Real.exp_pos _),
    Real.log_mul (abs_ne_zero.mpr amplitudeNonzero) (Real.exp_ne_zero _), Real.log_exp]
  field_simp
  ring

theorem a_nonzero_large_distance_plateau_excludes_every_finite_length
    (correlation : Real -> Real) (plateau : Real)
    (plateauNonzero : plateau ≠ 0)
    (plateauLimit : Tendsto correlation atTop (𝓝 plateau)) :
    ¬∃ length, FiniteExponentialLength correlation length := by
  rintro ⟨length, meaning⟩
  have zeroRate : Tendsto
      (fun distance => -Real.log |correlation distance| / distance) atTop (𝓝 0) :=
    ((plateauLimit.abs.log (abs_ne_zero.mpr plateauNonzero)).neg).div_atTop tendsto_id
  have rateZero := tendsto_nhds_unique meaning.2.2 zeroRate
  exact (one_div_ne_zero meaning.1.ne') rateZero

def slowProfile (distance : Real) : Real := Real.exp (-distance / 2)

def fastProfile (distance : Real) : Real := Real.exp (-distance)

/-- Normalized scalar spin-correlation profiles used only to distinguish
raw and connected readouts; no microscopic Ising measure is constructed. -/
def magnetizedRawProfile (distance : Real) : Real :=
  1 / 4 + (3 / 4) * slowProfile distance

def magnetizedConnectedProfile (distance : Real) : Real :=
  magnetizedRawProfile distance - (1 / 2) ^ 2

theorem the_connected_profile_has_finite_length_but_the_raw_profile_does_not :
    FiniteExponentialLength magnetizedConnectedProfile 2 ∧
      ¬∃ length, FiniteExponentialLength magnetizedRawProfile length := by
  have connected : magnetizedConnectedProfile =
      fun distance => (3 / 4) * Real.exp (-distance / 2) := by
    funext distance
    simp only [magnetizedConnectedProfile, magnetizedRawProfile, slowProfile]
    ring
  have slowLimit : Tendsto slowProfile atTop (𝓝 0) := by
    change Tendsto (fun distance : Real => Real.exp (-distance / 2)) atTop (𝓝 0)
    simpa only [Function.comp_def, id_eq, neg_div] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_div_const_atTop_of_pos (by norm_num : (0 : Real) < 2)).2 tendsto_id)
  constructor
  · rw [connected]
    exact an_exponential_profile_has_its_declared_length (3 / 4) 2
      (by norm_num) (by norm_num)
  · apply a_nonzero_large_distance_plateau_excludes_every_finite_length
      magnetizedRawProfile (1 / 4) (by norm_num)
    simpa only [magnetizedRawProfile, mul_zero, add_zero] using
      (slowLimit.const_mul (3 / 4)).const_add (1 / 4)

def AbsoluteTailAgreementWithDifferentLengths : Prop :=
  FiniteExponentialLength fastProfile 1 ∧
    FiniteExponentialLength slowProfile 2 ∧
      Tendsto (fun distance => |fastProfile distance - slowProfile distance|)
        atTop (𝓝 0)

theorem absolute_tail_agreement_does_not_identify_the_decay_length :
    AbsoluteTailAgreementWithDifferentLengths ∧
      ¬FiniteExponentialLength slowProfile 1 := by
  have fastLength : FiniteExponentialLength fastProfile 1 := by
    simpa [fastProfile] using
      an_exponential_profile_has_its_declared_length 1 1 (by norm_num) (by norm_num)
  have slowLength : FiniteExponentialLength slowProfile 2 := by
    simpa [slowProfile] using
      an_exponential_profile_has_its_declared_length 1 2 (by norm_num) (by norm_num)
  have slowLimit : Tendsto slowProfile atTop (𝓝 0) := by
    change Tendsto (fun distance : Real => Real.exp (-distance / 2)) atTop (𝓝 0)
    simpa only [Function.comp_def, id_eq, neg_div] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_div_const_atTop_of_pos (by norm_num : (0 : Real) < 2)).2 tendsto_id)
  refine ⟨⟨fastLength, slowLength, ?_⟩, ?_⟩
  · simpa [fastProfile] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.sub slowLimit).abs
  · intro sameLength
    have := finite_exponential_length_is_unique slowProfile 2 1 slowLength sameLength
    norm_num at this

end

end ConnectedCorrelationLength

theorem CorrelationRegimeWindow.transport_window_contains_an_eventual_distance_tail
    (window : CorrelationRegimeWindow)
    (epsilon field transformedEpsilon transformedField minimumDistance : Real)
    (domain : window.TransportDomainAt
      epsilon field transformedEpsilon transformedField minimumDistance) :
    ∀ᶠ distance in atTop, window.TransportDomainAt
      epsilon field transformedEpsilon transformedField distance := by
  filter_upwards [eventually_ge_atTop minimumDistance] with distance larger
  refine ⟨⟨domain.1.1, lt_of_lt_of_le domain.1.2.1 larger, ?_⟩, domain.2⟩
  exact (div_le_div_of_nonneg_left domain.1.1.2.2.1.le domain.1.2.1 larger).trans
    domain.1.2.2

namespace CellScalingFramework

variable {T : KadanoffTypes.{u}}

noncomputable section

def connectedCorrelationValueAt (framework : CellScalingFramework T)
    (epsilon field distance : Real) : Real :=
  framework.correlationFunctionValueAt epsilon field distance -
    framework.averageMagnetizationValueAt epsilon field ^ 2

def FiniteExponentialCoherenceMeaningAt (framework : CellScalingFramework T)
    (epsilon field : Real) : Prop :=
  ConnectedCorrelationLength.FiniteExponentialLength
    (framework.connectedCorrelationValueAt epsilon field)
    (framework.coherenceLengthValueAt epsilon field)

def RawCorrelationTailReexpressionAt (framework : CellScalingFramework T)
    (epsilon field transformedEpsilon transformedField : Real) : Prop :=
  ∀ᶠ distance in atTop,
    framework.correlationFunctionValueAt epsilon field distance =
      Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
        (-2 * framework.fieldScalingExponentValue) *
      framework.correlationFunctionValueAt transformedEpsilon transformedField
        (distance / framework.cellScaleValueAt framework.selectedCellScale)

def MeanSquareReexpressionAt (framework : CellScalingFramework T)
    (epsilon field transformedEpsilon transformedField : Real) : Prop :=
  framework.averageMagnetizationValueAt epsilon field ^ 2 =
    Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
      (-2 * framework.fieldScalingExponentValue) *
    framework.averageMagnetizationValueAt transformedEpsilon transformedField ^ 2

theorem raw_and_mean_square_scaling_give_connected_correlation_scaling
    (framework : CellScalingFramework T)
    (epsilon field transformedEpsilon transformedField : Real)
    (raw : framework.RawCorrelationTailReexpressionAt
      epsilon field transformedEpsilon transformedField)
    (meanSquare : framework.MeanSquareReexpressionAt
      epsilon field transformedEpsilon transformedField) :
    ∀ᶠ distance in atTop,
      framework.connectedCorrelationValueAt epsilon field distance =
        Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
          (-2 * framework.fieldScalingExponentValue) *
        framework.connectedCorrelationValueAt transformedEpsilon transformedField
          (distance / framework.cellScaleValueAt framework.selectedCellScale) := by
  filter_upwards [raw] with distance scaling
  simp only [connectedCorrelationValueAt]
  rw [scaling, meanSquare]
  ring

theorem correlation_tails_and_finite_length_meaning_give_length_covariance
    (framework : CellScalingFramework T)
    (epsilon field transformedEpsilon transformedField : Real)
    (scalePositive : 0 < framework.cellScaleValueAt framework.selectedCellScale)
    (raw : framework.RawCorrelationTailReexpressionAt
      epsilon field transformedEpsilon transformedField)
    (meanSquare : framework.MeanSquareReexpressionAt
      epsilon field transformedEpsilon transformedField)
    (sourceMeaning : framework.FiniteExponentialCoherenceMeaningAt epsilon field)
    (targetMeaning : framework.FiniteExponentialCoherenceMeaningAt
      transformedEpsilon transformedField) :
    framework.coherenceLengthValueAt epsilon field =
      framework.cellScaleValueAt framework.selectedCellScale *
        framework.coherenceLengthValueAt transformedEpsilon transformedField :=
  ConnectedCorrelationLength.rescaled_correlations_fix_the_ratio_of_finite_lengths
    _ _ _ _ _ _ (Real.rpow_pos_of_pos scalePositive _).ne' scalePositive
    sourceMeaning targetMeaning
    (framework.raw_and_mean_square_scaling_give_connected_correlation_scaling
      epsilon field transformedEpsilon transformedField raw meanSquare)

theorem equation_twenty_seven_gives_an_above_critical_correlation_tail
    (framework : CellScalingFramework T) (epsilon field minimumDistance : Real)
    (equation : framework.EquationTwentySevenCorrelationScalingFormulaAt)
    (domain : framework.CorrelationScalingDomainAt epsilon field minimumDistance) :
    framework.RawCorrelationTailReexpressionAt epsilon field
      (epsilon * Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
        (1 / framework.aboveCorrelationLengthExponentValue))
      (field * Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
        (framework.spatialDimensionValue - framework.fieldScalingExponentValue)) := by
  have tail := framework.correlationWindow.transport_window_contains_an_eventual_distance_tail
    _ _ _ _ minimumDistance domain.2
  filter_upwards [tail] with distance longDistance
  exact equation.2.2.2 epsilon field distance ⟨domain.1, longDistance⟩

/-- Additional critical-isotherm inputs, not consequences of the above-critical
equation (27). A justified continuation must supply the raw and mean-square
relations, and both finite-length interpretations remain explicit. -/
def CriticalIsothermCorrelationInputsAt (framework : CellScalingFramework T) : Prop :=
  ∀ field, framework.correlationWindow.FieldTransportDomainAt
      (framework.spatialDimensionValue - framework.fieldScalingExponentValue) field →
    let transformedField := field *
      Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
        (framework.spatialDimensionValue - framework.fieldScalingExponentValue)
    framework.RawCorrelationTailReexpressionAt 0 field 0 transformedField ∧
      framework.MeanSquareReexpressionAt 0 field 0 transformedField ∧
        framework.FiniteExponentialCoherenceMeaningAt 0 field ∧
          framework.FiniteExponentialCoherenceMeaningAt 0 transformedField

theorem critical_isotherm_correlations_with_finite_length_meaning_give_field_covariance
    (framework : CellScalingFramework T)
    (inhabited : ∃ field, framework.correlationWindow.FieldTransportDomainAt
      (framework.spatialDimensionValue - framework.fieldScalingExponentValue) field)
    (isothermInputs : framework.CriticalIsothermCorrelationInputsAt) :
    framework.FieldCoherenceLengthCovarianceAt := by
  refine ⟨inhabited, ?_⟩
  intro field domain
  obtain ⟨raw, meanSquare, sourceMeaning, targetMeaning⟩ := isothermInputs field domain
  exact framework.correlation_tails_and_finite_length_meaning_give_length_covariance
    _ _ _ _ domain.2.1.2.2.1 raw meanSquare sourceMeaning targetMeaning

end
end CellScalingFramework

namespace CellScalingFramework

open PhysicsLogic.Framework.ObservableScaleTransport

variable {T : KadanoffTypes.{u}}

noncomputable section

def correlationScaleParametersAt (framework : CellScalingFramework T)
    (epsilon field : Real) : Real × Real :=
  let L := framework.cellScaleValueAt framework.selectedCellScale
  (epsilon * Real.rpow L (1 / framework.aboveCorrelationLengthExponentValue),
    field * Real.rpow L (framework.spatialDimensionValue - framework.fieldScalingExponentValue))

/-- The distance map and prefactor of (27), with both parameter windows
retained in the source-specific domain. -/
def correlationTransport (framework : CellScalingFramework T)
    (epsilon field : Real) : Data Real where
  domain := framework.CorrelationScalingDomainAt epsilon field
  argument := fun distance => distance / framework.cellScaleValueAt framework.selectedCellScale
  prefactor := Real.rpow (framework.cellScaleValueAt framework.selectedCellScale)
    (-2 * framework.fieldScalingExponentValue)

def transformedCorrelationAt (framework : CellScalingFramework T)
    (epsilon field distance : Real) : Real :=
  let parameters := framework.correlationScaleParametersAt epsilon field
  framework.correlationFunctionValueAt parameters.1 parameters.2 distance

theorem equation_twenty_seven_establishes_nonvacuous_observable_transport
    (framework : CellScalingFramework T) (epsilon field distance : Real)
    (equation : framework.EquationTwentySevenCorrelationScalingFormulaAt)
    (domain : framework.CorrelationScalingDomainAt epsilon field distance) :
    (framework.correlationTransport epsilon field).NonvacuousExactAgreementAt
      (framework.correlationFunctionValueAt epsilon field)
      (framework.transformedCorrelationAt epsilon field) :=
  ⟨⟨distance, domain⟩, equation.2.2.2 epsilon field⟩

theorem two_cell_scalings_compose_through_the_actual_transformed_window
    (first second : CellScalingFramework T) (epsilon field distance : Real)
    (firstEquation : first.EquationTwentySevenCorrelationScalingFormulaAt)
    (secondEquation : second.EquationTwentySevenCorrelationScalingFormulaAt)
    (sameCorrelations : second.correlationFunctionValueAt = first.correlationFunctionValueAt)
    (firstDomain : first.CorrelationScalingDomainAt epsilon field distance)
    (secondDomain : second.CorrelationScalingDomainAt
      (first.correlationScaleParametersAt epsilon field).1
      (first.correlationScaleParametersAt epsilon field).2
      (distance / first.cellScaleValueAt first.selectedCellScale)) :
    ((first.correlationTransport epsilon field).followedBy
      (second.correlationTransport (first.correlationScaleParametersAt epsilon field).1
        (first.correlationScaleParametersAt epsilon field).2)).NonvacuousExactAgreementAt
      (first.correlationFunctionValueAt epsilon field)
      (second.transformedCorrelationAt (first.correlationScaleParametersAt epsilon field).1
        (first.correlationScaleParametersAt epsilon field).2) := by
  have firstAgreement := first.equation_twenty_seven_establishes_nonvacuous_observable_transport
    epsilon field distance firstEquation firstDomain
  have secondAgreement := second.equation_twenty_seven_establishes_nonvacuous_observable_transport
    _ _ _ secondEquation secondDomain
  have middle : first.transformedCorrelationAt epsilon field =
      second.correlationFunctionValueAt (first.correlationScaleParametersAt epsilon field).1
        (first.correlationScaleParametersAt epsilon field).2 := by
    rw [sameCorrelations]
    rfl
  rw [middle] at firstAgreement
  exact Data.exact_agreements_compose_on_an_inhabited_transformed_domain
    _ _ _ _ _ firstAgreement secondAgreement ⟨distance, firstDomain, secondDomain⟩

/-- Conditional propagation of supplied residuals. The original paper does
not provide the numerical budgets assumed by this theorem. -/
theorem supplied_cell_residuals_compose_with_the_correlation_prefactor
    (first second : CellScalingFramework T) (epsilon field firstError secondError : Real)
    (sameCorrelations : second.correlationFunctionValueAt = first.correlationFunctionValueAt)
    (firstBound : (first.correlationTransport epsilon field).NonvacuousResidualBoundAt
      (first.correlationFunctionValueAt epsilon field)
      (first.transformedCorrelationAt epsilon field) firstError)
    (secondBound : (second.correlationTransport (first.correlationScaleParametersAt epsilon field).1
        (first.correlationScaleParametersAt epsilon field).2).NonvacuousResidualBoundAt
      (second.correlationFunctionValueAt (first.correlationScaleParametersAt epsilon field).1
        (first.correlationScaleParametersAt epsilon field).2)
      (second.transformedCorrelationAt (first.correlationScaleParametersAt epsilon field).1
        (first.correlationScaleParametersAt epsilon field).2) secondError)
    (active : ∃ distance, first.CorrelationScalingDomainAt epsilon field distance ∧
      second.CorrelationScalingDomainAt (first.correlationScaleParametersAt epsilon field).1
        (first.correlationScaleParametersAt epsilon field).2
        (distance / first.cellScaleValueAt first.selectedCellScale)) :
    ((first.correlationTransport epsilon field).followedBy
      (second.correlationTransport (first.correlationScaleParametersAt epsilon field).1
        (first.correlationScaleParametersAt epsilon field).2)).NonvacuousResidualBoundAt
      (first.correlationFunctionValueAt epsilon field)
      (second.transformedCorrelationAt (first.correlationScaleParametersAt epsilon field).1
        (first.correlationScaleParametersAt epsilon field).2)
      (firstError + |Real.rpow (first.cellScaleValueAt first.selectedCellScale)
        (-2 * first.fieldScalingExponentValue)| * secondError) := by
  have middle : first.transformedCorrelationAt epsilon field =
      second.correlationFunctionValueAt (first.correlationScaleParametersAt epsilon field).1
        (first.correlationScaleParametersAt epsilon field).2 := by
    rw [sameCorrelations]
    rfl
  rw [middle] at firstBound
  exact Data.residual_bounds_compose_with_the_first_readout_amplification
    _ _ _ _ _ firstError secondError firstBound secondBound active

end
end CellScalingFramework

/-!
This optional finite-exponential convention is strengthened by explicit
multiplicative tail control. Kadanoff's critical-isotherm continuation and
quantitative approximation bounds are not inferred from these implications.
-/

namespace ConnectedCorrelationLength

open Filter Topology

noncomputable section

def SubexponentialTailCorrection (correction : Real -> Real) : Prop :=
  (∀ᶠ distance in atTop, correction distance ≠ 0) ∧
    Tendsto (fun distance => Real.log |correction distance| / distance) atTop (𝓝 0)

theorem a_subexponential_multiplicative_correction_preserves_finite_length
    (source target correction : Real -> Real) (length : Real)
    (targetMeaning : FiniteExponentialLength target length)
    (correctionControl : SubexponentialTailCorrection correction)
    (reexpression : ∀ᶠ distance in atTop, source distance = correction distance * target distance) :
    FiniteExponentialLength source length := by
  refine ⟨targetMeaning.1, ?_, ?_⟩
  · filter_upwards [reexpression, correctionControl.1, targetMeaning.2.1]
      with distance equality correctionNonzero targetNonzero
    rw [equality]
    exact mul_ne_zero correctionNonzero targetNonzero
  have limit := correctionControl.2.neg.add targetMeaning.2.2
  simp only [neg_zero, zero_add] at limit
  apply limit.congr'
  filter_upwards [reexpression, correctionControl.1, targetMeaning.2.1]
    with distance equality correctionNonzero targetNonzero
  rw [equality, abs_mul, Real.log_mul (abs_ne_zero.mpr correctionNonzero)
    (abs_ne_zero.mpr targetNonzero)]
  ring

theorem distance_rescaling_with_subexponential_error_transports_finite_length
    (source target correction : Real -> Real) (prefactor scale length : Real)
    (prefactorNonzero : prefactor ≠ 0) (scalePositive : 0 < scale)
    (targetMeaning : FiniteExponentialLength target length)
    (correctionControl : SubexponentialTailCorrection correction)
    (reexpression : ∀ᶠ distance in atTop,
      source distance = prefactor * correction distance * target (distance / scale)) :
    FiniteExponentialLength source (scale * length) := by
  have exactScaling := nonzero_prefactor_and_distance_rescaling_transport_finite_length
    (fun distance => prefactor * target (distance / scale)) target prefactor scale length
    prefactorNonzero scalePositive targetMeaning (Eventually.of_forall fun _ => rfl)
  apply a_subexponential_multiplicative_correction_preserves_finite_length
    source (fun distance => prefactor * target (distance / scale)) correction (scale * length)
    exactScaling correctionControl
  filter_upwards [reexpression] with distance equality
  rw [equality]
  ring

theorem two_sided_uniform_tail_bounds_give_subexponential_control
    (correction : Real -> Real) (lower upper : Real) (lowerPositive : 0 < lower)
    (bounds : ∀ᶠ distance in atTop, lower ≤ |correction distance| ∧ |correction distance| ≤ upper) :
    SubexponentialTailCorrection correction := by
  have nonzero : ∀ᶠ distance in atTop, correction distance ≠ 0 := by
    filter_upwards [bounds] with distance bound
    exact abs_pos.mp (lt_of_lt_of_le lowerPositive bound.1)
  refine ⟨nonzero, ?_⟩
  have lowerLimit : Tendsto (fun distance : Real => Real.log lower / distance) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have upperLimit : Tendsto (fun distance : Real => Real.log upper / distance) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lowerLimit upperLimit
  · filter_upwards [bounds, eventually_gt_atTop (0 : Real)] with distance bound distancePositive
    exact div_le_div_of_nonneg_right (Real.log_le_log lowerPositive bound.1) distancePositive.le
  · filter_upwards [bounds, eventually_gt_atTop (0 : Real)] with distance bound distancePositive
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le lowerPositive bound.1) bound.2) distancePositive.le

def RelativeTailAgreement (relativeError : Real) (source target : Real -> Real) : Prop :=
  0 ≤ relativeError ∧ relativeError < 1 ∧
    (∀ᶠ distance in atTop,
      |source distance - target distance| ≤ relativeError * |target distance|)

theorem relative_error_below_one_bounds_the_actual_tail_ratio
    (source target : Real -> Real) (relativeError : Real)
    (agreement : RelativeTailAgreement relativeError source target)
    (targetNonzero : ∀ᶠ distance in atTop, target distance ≠ 0) :
    ∀ᶠ distance in atTop,
      1 - relativeError ≤ |source distance / target distance| ∧
        |source distance / target distance| ≤ 1 + relativeError := by
  filter_upwards [agreement.2.2, targetNonzero] with distance bound nonzero
  have targetPositive : 0 < |target distance| := abs_pos.mpr nonzero
  have upper := abs_add_le (source distance - target distance) (target distance)
  have lower := abs_sub_abs_le_abs_sub (target distance) (source distance)
  rw [abs_sub_comm (target distance) (source distance)] at lower
  simp only [sub_add_cancel] at upper
  rw [abs_div]
  constructor
  · apply (le_div_iff₀ targetPositive).mpr
    nlinarith
  · apply (div_le_iff₀ targetPositive).mpr
    nlinarith

theorem relative_connected_tail_control_preserves_finite_length
    (source target : Real -> Real) (relativeError length : Real)
    (targetMeaning : FiniteExponentialLength target length)
    (agreement : RelativeTailAgreement relativeError source target) :
    FiniteExponentialLength source length := by
  have correction := two_sided_uniform_tail_bounds_give_subexponential_control
    (fun distance => source distance / target distance) (1 - relativeError) (1 + relativeError)
    (by linarith [agreement.2.1])
    (relative_error_below_one_bounds_the_actual_tail_ratio source target relativeError
      agreement targetMeaning.2.1)
  apply a_subexponential_multiplicative_correction_preserves_finite_length
    source target (fun distance => source distance / target distance) length targetMeaning correction
  filter_upwards [targetMeaning.2.1] with distance nonzero
  exact (div_mul_cancel₀ (source distance) nonzero).symm

theorem algebraic_prefactors_are_subexponential (power : Real) :
    SubexponentialTailCorrection (fun distance : Real => distance ^ power) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : Real)] with distance positive
    exact (Real.rpow_pos_of_pos positive power).ne'
  have limit := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul power
  simp only [mul_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with distance positive
  rw [abs_of_pos (Real.rpow_pos_of_pos positive power), Real.log_rpow positive]
  simp only [id_eq]
  ring

theorem algebraically_modified_exponential_profiles_retain_their_length
    (power amplitude length : Real) (amplitudeNonzero : amplitude ≠ 0) (lengthPositive : 0 < length) :
    FiniteExponentialLength
      (fun distance : Real => distance ^ power * (amplitude * Real.exp (-distance / length))) length :=
  a_subexponential_multiplicative_correction_preserves_finite_length _ _ _ length
    (an_exponential_profile_has_its_declared_length amplitude length amplitudeNonzero lengthPositive)
    (algebraic_prefactors_are_subexponential power) (Eventually.of_forall fun _ => rfl)

/-- Scalar ordered-state correlation controls with mean 1/2 and tunable
variance. They are not normalized unit-spin two-point functions. -/
def rawProfileWithTail (relativeError length distance : Real) : Real :=
  1 / 4 + (relativeError / 4) * Real.exp (-distance / length)

def connectedProfileWithTail (relativeError length distance : Real) : Real :=
  rawProfileWithTail relativeError length distance - (1 / 2) ^ 2

theorem arbitrarily_small_raw_relative_error_can_hide_different_connected_lengths
    (relativeError : Real) (errorPositive : 0 < relativeError) (errorSmall : relativeError < 1) :
    RelativeTailAgreement relativeError (rawProfileWithTail relativeError 1)
      (rawProfileWithTail relativeError 2) ∧
      FiniteExponentialLength (connectedProfileWithTail relativeError 1) 1 ∧
      FiniteExponentialLength (connectedProfileWithTail relativeError 2) 2 := by
  have amplitudeNonzero : relativeError / 4 ≠ 0 := by positivity
  have connected (length : Real) : connectedProfileWithTail relativeError length =
      fun distance => (relativeError / 4) * Real.exp (-distance / length) := by
    funext distance
    unfold connectedProfileWithTail rawProfileWithTail
    ring
  refine ⟨⟨errorPositive.le, errorSmall, ?_⟩, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : Real)] with distance nonnegative
    have fastPositive := Real.exp_pos (-distance)
    have slowPositive := Real.exp_pos (-distance / 2)
    have fastBound : Real.exp (-distance) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have slowBound : Real.exp (-distance / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have differenceBound : |Real.exp (-distance) - Real.exp (-distance / 2)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have difference : rawProfileWithTail relativeError 1 distance -
        rawProfileWithTail relativeError 2 distance =
        (relativeError / 4) * (Real.exp (-distance) - Real.exp (-distance / 2)) := by
      simp only [rawProfileWithTail, div_one]
      ring
    have targetPositive : 0 < rawProfileWithTail relativeError 2 distance := by
      unfold rawProfileWithTail
      positivity
    rw [difference, abs_mul, abs_of_pos (by positivity : 0 < relativeError / 4),
      abs_of_pos targetPositive]
    have smallDifference := mul_le_mul_of_nonneg_left differenceBound (by positivity : 0 ≤ relativeError / 4)
    unfold rawProfileWithTail
    nlinarith [mul_pos errorPositive slowPositive]
  · rw [connected]
    exact an_exponential_profile_has_its_declared_length _ 1 amplitudeNonzero (by norm_num)
  · rw [connected]
    exact an_exponential_profile_has_its_declared_length _ 2 amplitudeNonzero (by norm_num)

theorem one_percent_raw_agreement_does_not_identify_connected_decay_length :
    RelativeTailAgreement (1 / 100) (rawProfileWithTail (1 / 100) 1) (rawProfileWithTail (1 / 100) 2) ∧
      FiniteExponentialLength (connectedProfileWithTail (1 / 100) 1) 1 ∧
      FiniteExponentialLength (connectedProfileWithTail (1 / 100) 2) 2 ∧
      ¬ FiniteExponentialLength (connectedProfileWithTail (1 / 100) 1) 2 := by
  obtain ⟨agreement, first, second⟩ :=
    arbitrarily_small_raw_relative_error_can_hide_different_connected_lengths
      (1 / 100) (by norm_num) (by norm_num)
  refine ⟨agreement, first, second, ?_⟩
  intro wrong
  have impossible := finite_exponential_length_is_unique _ 1 2 first wrong
  norm_num at impossible

end
end ConnectedCorrelationLength

end PhysicsLogic.Papers.Kadanoff1966
