import PhysicsLogic.Framework.BubbleTransitionCompletion
import PhysicsLogic.Framework.InflationaryPatch
import PhysicsLogic.Philosophy.Explanation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Formal Logic of Albrecht and Steinhardt's 1982 New-Inflation Paper

This module parses the logic of the original four-page Physical Review
Letters article. It distinguishes the finite-temperature phase structure,
the failure of the standard steepest-descent bubble picture, the fluctuation
regime that replaces it, the approximate region-size calculation, the
cosmological interpretation, and the calculations explicitly deferred by the
authors.

The printed finite-temperature effective potential, vacuum-dominated
Friedmann expansion, steepest-descent rate, Hubble drag, e-fold count, and
fluctuation-region radius are retained as value-level formulas. Their
underlying approximation, field-evolution, and interpretation calculations
remain explicitly supplied paper-level hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AlbrechtSteinhardt1982

open PhysicsLogic.Philosophy
open PhysicsLogic.Framework

namespace SourcePhysics

open PhysicsLogic.Framework.BubbleTransitionCompletionContext.Countermodels

/-- A finite evaluation of the radiative finite-temperature potential on p. 1220. -/
structure RadiativePotentialReadout where
  coefficientA : Real
  coefficientB : Real
  symmetryBreakingScale : Real
  temperature : Real
  fieldMagnitude : Real
  thermalIntegral : Real

/-- The Coleman-Weinberg quadratic coefficient is explicitly tunable. -/
def radiativeQuadraticCoefficient
    (readout : RadiativePotentialReadout) : Real :=
  2 * readout.coefficientA - readout.coefficientB

/-- Equation (1), with the thermal integral retained as independently supplied data. -/
noncomputable def sourceRadiativePotential
    (readout : RadiativePotentialReadout) : Real :=
  radiativeQuadraticCoefficient readout *
      readout.symmetryBreakingScale ^ 2 * readout.fieldMagnitude ^ 2 -
    readout.coefficientA * readout.fieldMagnitude ^ 4 +
      readout.coefficientB * readout.fieldMagnitude ^ 4 *
        Real.log
          (readout.fieldMagnitude ^ 2 /
            readout.symmetryBreakingScale ^ 2) +
        18 * (readout.temperature ^ 4 / Real.pi ^ 2) *
          readout.thermalIntegral

noncomputable def sourceRadiativePotentialWithoutLogarithm
    (readout : RadiativePotentialReadout) : Real :=
  radiativeQuadraticCoefficient readout *
      readout.symmetryBreakingScale ^ 2 * readout.fieldMagnitude ^ 2 -
    readout.coefficientA * readout.fieldMagnitude ^ 4 +
      18 * (readout.temperature ^ 4 / Real.pi ^ 2) *
        readout.thermalIntegral

noncomputable def sourceRadiativePotentialWithoutThermalContribution
    (readout : RadiativePotentialReadout) : Real :=
  radiativeQuadraticCoefficient readout *
      readout.symmetryBreakingScale ^ 2 * readout.fieldMagnitude ^ 2 -
    readout.coefficientA * readout.fieldMagnitude ^ 4 +
      readout.coefficientB * readout.fieldMagnitude ^ 4 *
        Real.log
          (readout.fieldMagnitude ^ 2 /
            readout.symmetryBreakingScale ^ 2)

noncomputable def sourceRadiativePotentialReadout :
    RadiativePotentialReadout where
  coefficientA := 2
  coefficientB := 1
  symmetryBreakingScale := 1
  temperature := 1
  fieldMagnitude := 2
  thermalIntegral := Real.pi ^ 2 / 18

theorem radiative_source_model_retains_logarithm_and_thermal_integral :
    sourceRadiativePotential sourceRadiativePotentialReadout =
      -19 + 16 * Real.log 4 := by
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  dsimp [sourceRadiativePotential, radiativeQuadraticCoefficient,
    sourceRadiativePotentialReadout]
  field_simp
  ring

theorem erasing_radiative_logarithm_changes_source_potential :
    sourceRadiativePotentialWithoutLogarithm
        sourceRadiativePotentialReadout = -19 ∧
      sourceRadiativePotentialWithoutLogarithm
          sourceRadiativePotentialReadout ≠
        sourceRadiativePotential sourceRadiativePotentialReadout := by
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have positiveLogarithm : 0 < Real.log (4 : Real) :=
    Real.log_pos (by norm_num)
  constructor
  · dsimp [sourceRadiativePotentialWithoutLogarithm,
      radiativeQuadraticCoefficient, sourceRadiativePotentialReadout]
    field_simp
    ring
  · rw [radiative_source_model_retains_logarithm_and_thermal_integral]
    dsimp [sourceRadiativePotentialWithoutLogarithm,
      radiativeQuadraticCoefficient, sourceRadiativePotentialReadout]
    field_simp
    nlinarith

theorem erasing_thermal_integral_changes_source_potential :
    sourceRadiativePotentialWithoutThermalContribution
        sourceRadiativePotentialReadout = -20 + 16 * Real.log 4 ∧
      sourceRadiativePotentialWithoutThermalContribution
          sourceRadiativePotentialReadout ≠
        sourceRadiativePotential sourceRadiativePotentialReadout := by
  constructor
  · dsimp [sourceRadiativePotentialWithoutThermalContribution,
      radiativeQuadraticCoefficient, sourceRadiativePotentialReadout]
    ring_nf
  · rw [radiative_source_model_retains_logarithm_and_thermal_integral]
    dsimp [sourceRadiativePotentialWithoutThermalContribution,
      radiativeQuadraticCoefficient, sourceRadiativePotentialReadout]
    ring_nf
    norm_num

noncomputable def exactColemanWeinbergReadout : RadiativePotentialReadout :=
  { sourceRadiativePotentialReadout with
    coefficientA := 1
    coefficientB := 2 }

noncomputable def nearColemanWeinbergReadout : RadiativePotentialReadout :=
  { sourceRadiativePotentialReadout with
    coefficientA := 1
    coefficientB := 199 / 100 }

theorem exact_and_near_coleman_weinberg_models_retain_distinct_tuning :
    radiativeQuadraticCoefficient exactColemanWeinbergReadout = 0 ∧
      radiativeQuadraticCoefficient nearColemanWeinbergReadout = 1 / 100 ∧
      radiativeQuadraticCoefficient nearColemanWeinbergReadout ≠ 0 := by
  norm_num [radiativeQuadraticCoefficient, exactColemanWeinbergReadout,
    nearColemanWeinbergReadout, sourceRadiativePotentialReadout]

theorem exact_coleman_weinberg_cancellation_is_not_nonzero_nearby_tuning :
    radiativeQuadraticCoefficient exactColemanWeinbergReadout = 0 ∧
      ¬radiativeQuadraticCoefficient exactColemanWeinbergReadout = 1 / 100 := by
  norm_num [radiativeQuadraticCoefficient, exactColemanWeinbergReadout,
    sourceRadiativePotentialReadout]

theorem nearby_coleman_weinberg_tuning_does_not_cancel_quadratic_term :
    radiativeQuadraticCoefficient nearColemanWeinbergReadout = 1 / 100 ∧
      ¬radiativeQuadraticCoefficient nearColemanWeinbergReadout = 0 := by
  norm_num [radiativeQuadraticCoefficient, nearColemanWeinbergReadout,
    sourceRadiativePotentialReadout]

/-- The p. 1221 steepest-descent expression, without asserting its validity. -/
noncomputable def steepestDescentNucleationRate
    (temperature freeEnergyOverTemperature : Real) : Real :=
  temperature ^ 4 * Real.exp (-freeEnergyOverTemperature)

theorem positive_temperature_gives_positive_formal_nucleation_rate
    (temperature freeEnergyOverTemperature : Real)
    (temperaturePositive : 0 < temperature) :
    0 < steepestDescentNucleationRate temperature
      freeEnergyOverTemperature := by
  unfold steepestDescentNucleationRate
  positivity

theorem vanishing_barrier_gives_temperature_fourth_power
    (temperature : Real) :
    steepestDescentNucleationRate temperature 0 = temperature ^ 4 := by
  simp [steepestDescentNucleationRate]

theorem larger_barrier_suppresses_formal_nucleation_rate
    (temperature lowerBarrier higherBarrier : Real)
    (temperaturePositive : 0 < temperature)
    (barrierOrdered : lowerBarrier < higherBarrier) :
    steepestDescentNucleationRate temperature higherBarrier <
      steepestDescentNucleationRate temperature lowerBarrier := by
  unfold steepestDescentNucleationRate
  have positiveTemperaturePower : 0 < temperature ^ 4 :=
    pow_pos temperaturePositive 4
  have exponentialSuppression :
      Real.exp (-higherBarrier) < Real.exp (-lowerBarrier) :=
    Real.exp_lt_exp.mpr (by linarith)
  nlinarith

/-- A source-scale bubble calculation; its percolation threshold is imported. -/
structure FalseVacuumBubbleReadout where
  hubble : Real
  duration : Real
  initialScaleFactor : Real
  expandedScaleFactor : Real
  bubbleNucleationRate : Real
  importedCriticalPercolationRatio : Real
  convertedVolumeFraction : Real
  thresholdIndependentlySupplied : Bool
  connectedBubbleNetworkForms : Bool
  sufficientCosmologicalExpansionRetained : Bool
  homogeneousWallThermalizationEstablished : Bool

noncomputable def FalseVacuumBubbleReadout.SourceExponentialExpansionAt
    (readout : FalseVacuumBubbleReadout) : Prop :=
  0 < readout.hubble ∧
    0 < readout.duration ∧
      0 < readout.initialScaleFactor ∧
        readout.expandedScaleFactor =
          readout.initialScaleFactor *
            Real.exp (readout.hubble * readout.duration)

def FalseVacuumBubbleReadout.SourcePositiveNucleationAt
    (readout : FalseVacuumBubbleReadout) : Prop :=
  0 < readout.bubbleNucleationRate

def FalseVacuumBubbleReadout.SourceSubcriticalPercolationAt
    (readout : FalseVacuumBubbleReadout) : Prop :=
  0 < readout.hubble ∧
    0 < readout.importedCriticalPercolationRatio ∧
      readout.thresholdIndependentlySupplied = true ∧
        readout.bubbleNucleationRate / readout.hubble ^ 4 <
          readout.importedCriticalPercolationRatio

def FalseVacuumBubbleReadout.SourceLargeConvertedFractionAt
    (readout : FalseVacuumBubbleReadout) : Prop :=
  (1 / 2 : Real) < readout.convertedVolumeFraction ∧
    readout.convertedVolumeFraction < 1

def FalseVacuumBubbleReadout.SourceConnectedPercolationAt
    (readout : FalseVacuumBubbleReadout) : Prop :=
  readout.connectedBubbleNetworkForms = true

def FalseVacuumBubbleReadout.SourceSufficientInflationAt
    (readout : FalseVacuumBubbleReadout) : Prop :=
  readout.sufficientCosmologicalExpansionRetained = true

def FalseVacuumBubbleReadout.SourceWallThermalizationAt
    (readout : FalseVacuumBubbleReadout) : Prop :=
  readout.homogeneousWallThermalizationEstablished = true

noncomputable def sourceSubcriticalBubbleReadout :
    FalseVacuumBubbleReadout where
  hubble := 1
  duration := 1
  initialScaleFactor := 1
  expandedScaleFactor := Real.exp 1
  bubbleNucleationRate := 1 / 100
  importedCriticalPercolationRatio := 1 / 10
  convertedVolumeFraction := 9 / 10
  thresholdIndependentlySupplied := true
  connectedBubbleNetworkForms := false
  sufficientCosmologicalExpansionRetained := true
  homogeneousWallThermalizationEstablished := false

noncomputable def sourceRapidPercolationReadout :
    FalseVacuumBubbleReadout :=
  { sourceSubcriticalBubbleReadout with
    bubbleNucleationRate := 1
    connectedBubbleNetworkForms := true
    sufficientCosmologicalExpansionRetained := false }

noncomputable def sourceMissingPercolationCriterionReadout :
    FalseVacuumBubbleReadout :=
  { sourceSubcriticalBubbleReadout with
    thresholdIndependentlySupplied := false }

theorem source_old_inflation_retains_exponential_expansion_and_subcritical_rate :
    sourceSubcriticalBubbleReadout.SourceExponentialExpansionAt ∧
      sourceSubcriticalBubbleReadout.SourcePositiveNucleationAt ∧
      sourceSubcriticalBubbleReadout.SourceSubcriticalPercolationAt ∧
      sourceSubcriticalBubbleReadout.SourceSufficientInflationAt := by
  norm_num [FalseVacuumBubbleReadout.SourceExponentialExpansionAt,
    FalseVacuumBubbleReadout.SourcePositiveNucleationAt,
    FalseVacuumBubbleReadout.SourceSubcriticalPercolationAt,
    FalseVacuumBubbleReadout.SourceSufficientInflationAt,
    sourceSubcriticalBubbleReadout]

theorem positive_bubble_nucleation_does_not_imply_connected_percolation :
    sourceSubcriticalBubbleReadout.SourcePositiveNucleationAt ∧
      ¬sourceSubcriticalBubbleReadout.SourceConnectedPercolationAt := by
  norm_num [FalseVacuumBubbleReadout.SourcePositiveNucleationAt,
    FalseVacuumBubbleReadout.SourceConnectedPercolationAt,
    sourceSubcriticalBubbleReadout]

theorem large_new_phase_fraction_does_not_imply_connected_bubbles :
    sourceSubcriticalBubbleReadout.SourceLargeConvertedFractionAt ∧
      ¬sourceSubcriticalBubbleReadout.SourceConnectedPercolationAt := by
  norm_num [FalseVacuumBubbleReadout.SourceLargeConvertedFractionAt,
    FalseVacuumBubbleReadout.SourceConnectedPercolationAt,
    sourceSubcriticalBubbleReadout]

theorem exact_exponential_inflation_does_not_imply_connected_bubbles :
    sourceSubcriticalBubbleReadout.SourceExponentialExpansionAt ∧
      ¬sourceSubcriticalBubbleReadout.SourceConnectedPercolationAt := by
  norm_num [FalseVacuumBubbleReadout.SourceExponentialExpansionAt,
    FalseVacuumBubbleReadout.SourceConnectedPercolationAt,
    sourceSubcriticalBubbleReadout]

theorem connected_rapid_percolation_can_sacrifice_sufficient_inflation :
    sourceRapidPercolationReadout.SourceConnectedPercolationAt ∧
      ¬sourceRapidPercolationReadout.SourceSufficientInflationAt := by
  norm_num [FalseVacuumBubbleReadout.SourceConnectedPercolationAt,
    FalseVacuumBubbleReadout.SourceSufficientInflationAt,
    sourceRapidPercolationReadout, sourceSubcriticalBubbleReadout]

theorem percolation_failure_requires_an_independently_supplied_threshold :
    sourceSubcriticalBubbleReadout.SourceSubcriticalPercolationAt ∧
      ¬sourceMissingPercolationCriterionReadout.SourceSubcriticalPercolationAt := by
  norm_num [FalseVacuumBubbleReadout.SourceSubcriticalPercolationAt,
    sourceSubcriticalBubbleReadout,
    sourceMissingPercolationCriterionReadout]

theorem positive_bubble_rate_does_not_supply_independent_percolation_threshold :
    sourceMissingPercolationCriterionReadout.SourcePositiveNucleationAt ∧
      ¬sourceMissingPercolationCriterionReadout.SourceSubcriticalPercolationAt := by
  norm_num [FalseVacuumBubbleReadout.SourcePositiveNucleationAt,
    FalseVacuumBubbleReadout.SourceSubcriticalPercolationAt,
    sourceMissingPercolationCriterionReadout,
    sourceSubcriticalBubbleReadout]

theorem sufficient_false_vacuum_inflation_does_not_thermalize_bubble_walls :
    sourceSubcriticalBubbleReadout.SourceSufficientInflationAt ∧
      ¬sourceSubcriticalBubbleReadout.SourceWallThermalizationAt := by
  norm_num [FalseVacuumBubbleReadout.SourceSufficientInflationAt,
    FalseVacuumBubbleReadout.SourceWallThermalizationAt,
    sourceSubcriticalBubbleReadout]

/-- Source p. 1222 fluctuation dynamics and the p. 1223 scope distinctions. -/
structure FluctuationPatchReadout where
  temperature : Real
  initialFieldMagnitude : Real
  initialRadius : Real
  hubble : Real
  fieldEvolutionDuration : Real
  efoldingCount : Real
  expandedRadius : Real
  observedRadius : Real
  potentialSlope : Real
  fieldAcceleration : Real
  fieldVelocity : Real
  barrierFreeEnergyOverTemperature : Real
  steepestDescentTrustThreshold : Real
  independentFluctuationPathCount : Nat
  tuningParameter : Real
  requiredTuningUpperBound : Real
  homogeneousObservedPatch : Bool
  flatnessTargetObtains : Bool
  nonthermalMonopoleCount : Nat
  thermalMonopoleCount : Nat
  globalDomainWallCount : Nat
  observedDomainWallCount : Nat
  thermalEquilibriumEvolutionAnalyzed : Bool
  baryogenesisAnalyzed : Bool
  curvatureEffectsAnalyzed : Bool
  completePrimordialPerturbationSpectrumCalculated : Bool

/-- One normalized representative of the paper's order-of-temperature estimates. -/
def FluctuationPatchReadout.SourceNormalizedThermalScalingAt
    (readout : FluctuationPatchReadout) : Prop :=
  0 < readout.temperature ∧
    readout.initialRadius = 1 / readout.temperature ∧
      readout.initialFieldMagnitude = readout.temperature

def FluctuationPatchReadout.SourceSteepestDescentBreakdownAt
    (readout : FluctuationPatchReadout) : Prop :=
  0 ≤ readout.barrierFreeEnergyOverTemperature ∧
    0 < readout.steepestDescentTrustThreshold ∧
      readout.barrierFreeEnergyOverTemperature ≤
        readout.steepestDescentTrustThreshold

def FluctuationPatchReadout.SourceTrustedSingleSaddleAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.steepestDescentTrustThreshold <
      readout.barrierFreeEnergyOverTemperature ∧
    readout.independentFluctuationPathCount = 1

def FluctuationPatchReadout.SourceMultipleFluctuationPathsAt
    (readout : FluctuationPatchReadout) : Prop :=
  1 < readout.independentFluctuationPathCount

def FluctuationPatchReadout.SourceNearFlatPotentialAt
    (readout : FluctuationPatchReadout) : Prop :=
  0 < readout.potentialSlope ∧ readout.potentialSlope < 1 / 10

/-- The drag-controlled slow-field approximation, not a consequence of saddle failure. -/
def FluctuationPatchReadout.SourceHubbleDragSlowEvolutionAt
    (readout : FluctuationPatchReadout) : Prop :=
  0 < readout.hubble ∧
    readout.SourceNearFlatPotentialAt ∧
      readout.fieldAcceleration +
          3 * readout.hubble * readout.fieldVelocity +
        readout.potentialSlope = 0 ∧
        |readout.fieldVelocity| < readout.potentialSlope

/-- The paper's actual `N = H tau` and `R_final = R_initial exp N` relations. -/
noncomputable def FluctuationPatchReadout.SourceEFoldingRadiusFormulaAt
    (readout : FluctuationPatchReadout) : Prop :=
  0 < readout.initialRadius ∧
    0 < readout.hubble ∧
      0 < readout.fieldEvolutionDuration ∧
        readout.efoldingCount =
            readout.hubble * readout.fieldEvolutionDuration ∧
          readout.expandedRadius =
            readout.initialRadius * Real.exp readout.efoldingCount

noncomputable def FluctuationPatchReadout.SourceManyActualEFoldingsAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.SourceEFoldingRadiusFormulaAt ∧ 60 ≤ readout.efoldingCount

def FluctuationPatchReadout.SourceObservedContainmentAt
    (readout : FluctuationPatchReadout) : Prop :=
  0 < readout.observedRadius ∧
    readout.observedRadius ≤ readout.expandedRadius

def FluctuationPatchReadout.SourceRequiredTuningAt
    (readout : FluctuationPatchReadout) : Prop :=
  0 ≤ readout.tuningParameter ∧
    readout.tuningParameter < readout.requiredTuningUpperBound

def FluctuationPatchReadout.SourceHomogeneityAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.homogeneousObservedPatch = true

def FluctuationPatchReadout.SourceFlatnessAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.flatnessTargetObtains = true

def FluctuationPatchReadout.SourceNoNonthermalMonopolesAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.nonthermalMonopoleCount = 0

def FluctuationPatchReadout.SourceNoMonopolesAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.nonthermalMonopoleCount = 0 ∧
    readout.thermalMonopoleCount = 0

def FluctuationPatchReadout.SourceNoObservedDomainWallsAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.observedDomainWallCount = 0

def FluctuationPatchReadout.SourceNoGlobalDomainWallsAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.globalDomainWallCount = 0

def FluctuationPatchReadout.SourceThermalizationAnalyzedAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.thermalEquilibriumEvolutionAnalyzed = true

def FluctuationPatchReadout.SourceBaryogenesisAnalyzedAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.baryogenesisAnalyzed = true

def FluctuationPatchReadout.SourceCurvatureAnalyzedAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.curvatureEffectsAnalyzed = true

def FluctuationPatchReadout.SourcePerturbationSpectrumCalculatedAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.completePrimordialPerturbationSpectrumCalculated = true

def FluctuationPatchReadout.SourceSelectedCosmologicalTargetsAt
    (readout : FluctuationPatchReadout) : Prop :=
  readout.SourceObservedContainmentAt ∧
    readout.SourceHomogeneityAt ∧
      readout.SourceFlatnessAt ∧
        readout.SourceNoNonthermalMonopolesAt

noncomputable def sourceSuccessfulFluctuationPatch :
    FluctuationPatchReadout where
  temperature := 1
  initialFieldMagnitude := 1
  initialRadius := 1
  hubble := 1
  fieldEvolutionDuration := Real.log 4
  efoldingCount := Real.log 4
  expandedRadius := 4
  observedRadius := 2
  potentialSlope := 3 / 100
  fieldAcceleration := 0
  fieldVelocity := -1 / 100
  barrierFreeEnergyOverTemperature := 1
  steepestDescentTrustThreshold := 1
  independentFluctuationPathCount := 3
  tuningParameter := 1 / 10 ^ 12
  requiredTuningUpperBound := 36 / 10 ^ 12
  homogeneousObservedPatch := true
  flatnessTargetObtains := true
  nonthermalMonopoleCount := 0
  thermalMonopoleCount := 1
  globalDomainWallCount := 1
  observedDomainWallCount := 0
  thermalEquilibriumEvolutionAnalyzed := false
  baryogenesisAnalyzed := false
  curvatureEffectsAnalyzed := false
  completePrimordialPerturbationSpectrumCalculated := false

noncomputable def sourceSixtyEFoldingsWithoutContainment :
    FluctuationPatchReadout :=
  { sourceSuccessfulFluctuationPatch with
    fieldEvolutionDuration := 60
    efoldingCount := 60
    expandedRadius := Real.exp 60
    observedRadius := Real.exp 61 }

noncomputable def sourceSlowEvolutionWithoutLongDuration :
    FluctuationPatchReadout :=
  { sourceSuccessfulFluctuationPatch with
    fieldEvolutionDuration := 1 / 100
    efoldingCount := 1 / 100
    expandedRadius := Real.exp (1 / 100) }

noncomputable def sourceSaddleBreakdownWithoutSlowEvolution :
    FluctuationPatchReadout :=
  { sourceSuccessfulFluctuationPatch with
    fieldVelocity := -1 }

noncomputable def sourceNearFlatPotentialWithoutHubbleDrag :
    FluctuationPatchReadout :=
  { sourceSuccessfulFluctuationPatch with
    fieldVelocity := 0 }

noncomputable def sourceAcceleratingFluctuationPatch :
    FluctuationPatchReadout :=
  { sourceSuccessfulFluctuationPatch with
    fieldAcceleration := -3 / 100
    fieldVelocity := 0 }

noncomputable def sourceContainmentWithoutTuning :
    FluctuationPatchReadout :=
  { sourceSuccessfulFluctuationPatch with
    tuningParameter := 36 / 10 ^ 12 }

noncomputable def sourceContainedButCurvedFluctuationPatch :
    FluctuationPatchReadout :=
  { sourceSuccessfulFluctuationPatch with
    flatnessTargetObtains := false }

theorem source_fluctuation_patch_retains_temperature_scaling_and_many_paths :
    sourceSuccessfulFluctuationPatch.SourceNormalizedThermalScalingAt ∧
      sourceSuccessfulFluctuationPatch.SourceSteepestDescentBreakdownAt ∧
      sourceSuccessfulFluctuationPatch.SourceMultipleFluctuationPathsAt := by
  norm_num [FluctuationPatchReadout.SourceNormalizedThermalScalingAt,
    FluctuationPatchReadout.SourceSteepestDescentBreakdownAt,
    FluctuationPatchReadout.SourceMultipleFluctuationPathsAt,
    sourceSuccessfulFluctuationPatch]

theorem source_fluctuation_patch_retains_hubble_drag_equation :
    sourceSuccessfulFluctuationPatch.SourceHubbleDragSlowEvolutionAt := by
  norm_num [FluctuationPatchReadout.SourceHubbleDragSlowEvolutionAt,
    FluctuationPatchReadout.SourceNearFlatPotentialAt,
    sourceSuccessfulFluctuationPatch, abs_of_nonpos]

theorem source_fluctuation_patch_retains_exact_efolding_radius_formula :
    sourceSuccessfulFluctuationPatch.SourceEFoldingRadiusFormulaAt := by
  have logarithmPositive : 0 < Real.log (4 : Real) :=
    Real.log_pos (by norm_num)
  have exponentialLogarithm : Real.exp (Real.log (4 : Real)) = 4 :=
    Real.exp_log (by norm_num)
  norm_num [FluctuationPatchReadout.SourceEFoldingRadiusFormulaAt,
    sourceSuccessfulFluctuationPatch, logarithmPositive,
    exponentialLogarithm]

theorem source_fluctuation_patch_retains_observed_containment_and_tuning :
    sourceSuccessfulFluctuationPatch.SourceObservedContainmentAt ∧
      sourceSuccessfulFluctuationPatch.SourceRequiredTuningAt := by
  norm_num [FluctuationPatchReadout.SourceObservedContainmentAt,
    FluctuationPatchReadout.SourceRequiredTuningAt,
    sourceSuccessfulFluctuationPatch]

theorem steepest_descent_breakdown_does_not_imply_drag_controlled_slow_roll :
    sourceSaddleBreakdownWithoutSlowEvolution.SourceSteepestDescentBreakdownAt ∧
      ¬sourceSaddleBreakdownWithoutSlowEvolution.SourceHubbleDragSlowEvolutionAt := by
  norm_num [FluctuationPatchReadout.SourceSteepestDescentBreakdownAt,
    FluctuationPatchReadout.SourceHubbleDragSlowEvolutionAt,
    FluctuationPatchReadout.SourceNearFlatPotentialAt,
    sourceSaddleBreakdownWithoutSlowEvolution,
    sourceSuccessfulFluctuationPatch]

theorem multiple_fluctuation_paths_exclude_a_trusted_single_bubble_saddle :
    sourceSuccessfulFluctuationPatch.SourceMultipleFluctuationPathsAt ∧
      ¬sourceSuccessfulFluctuationPatch.SourceTrustedSingleSaddleAt := by
  norm_num [FluctuationPatchReadout.SourceMultipleFluctuationPathsAt,
    FluctuationPatchReadout.SourceTrustedSingleSaddleAt,
    sourceSuccessfulFluctuationPatch]

theorem evaluable_formal_saddle_rate_does_not_make_the_saddle_trustworthy :
    0 < steepestDescentNucleationRate
        sourceSuccessfulFluctuationPatch.temperature
        sourceSuccessfulFluctuationPatch.barrierFreeEnergyOverTemperature ∧
      ¬sourceSuccessfulFluctuationPatch.SourceTrustedSingleSaddleAt := by
  constructor
  · apply positive_temperature_gives_positive_formal_nucleation_rate
    norm_num [sourceSuccessfulFluctuationPatch]
  · norm_num [FluctuationPatchReadout.SourceTrustedSingleSaddleAt,
      sourceSuccessfulFluctuationPatch]

theorem near_flat_potential_does_not_supply_the_hubble_drag_equation :
    sourceNearFlatPotentialWithoutHubbleDrag.SourceNearFlatPotentialAt ∧
      ¬sourceNearFlatPotentialWithoutHubbleDrag.SourceHubbleDragSlowEvolutionAt := by
  norm_num [FluctuationPatchReadout.SourceNearFlatPotentialAt,
    FluctuationPatchReadout.SourceHubbleDragSlowEvolutionAt,
    sourceNearFlatPotentialWithoutHubbleDrag,
    sourceSuccessfulFluctuationPatch]

theorem full_klein_gordon_drag_does_not_imply_acceleration_free_slow_roll :
    sourceAcceleratingFluctuationPatch.SourceHubbleDragSlowEvolutionAt ∧
      ¬(3 * sourceAcceleratingFluctuationPatch.hubble *
          sourceAcceleratingFluctuationPatch.fieldVelocity +
        sourceAcceleratingFluctuationPatch.potentialSlope = 0) := by
  norm_num [FluctuationPatchReadout.SourceHubbleDragSlowEvolutionAt,
    FluctuationPatchReadout.SourceNearFlatPotentialAt,
    sourceAcceleratingFluctuationPatch,
    sourceSuccessfulFluctuationPatch]

theorem slow_field_motion_does_not_imply_a_long_inflationary_duration :
    sourceSlowEvolutionWithoutLongDuration.SourceHubbleDragSlowEvolutionAt ∧
      ¬sourceSlowEvolutionWithoutLongDuration.SourceManyActualEFoldingsAt := by
  constructor
  · norm_num [FluctuationPatchReadout.SourceHubbleDragSlowEvolutionAt,
      FluctuationPatchReadout.SourceNearFlatPotentialAt,
      sourceSlowEvolutionWithoutLongDuration,
      sourceSuccessfulFluctuationPatch, abs_of_nonpos]
  · intro longExpansion
    norm_num [FluctuationPatchReadout.SourceManyActualEFoldingsAt,
      sourceSlowEvolutionWithoutLongDuration,
      sourceSuccessfulFluctuationPatch] at longExpansion

theorem sixty_actual_exponential_efoldings_need_not_contain_observed_region :
    sourceSixtyEFoldingsWithoutContainment.SourceManyActualEFoldingsAt ∧
      ¬sourceSixtyEFoldingsWithoutContainment.SourceObservedContainmentAt := by
  constructor
  · norm_num [FluctuationPatchReadout.SourceManyActualEFoldingsAt,
      FluctuationPatchReadout.SourceEFoldingRadiusFormulaAt,
      sourceSixtyEFoldingsWithoutContainment,
      sourceSuccessfulFluctuationPatch]
  · intro containment
    have impossible := containment.2
    change Real.exp (61 : Real) ≤ Real.exp 60 at impossible
    have strictlyLarger : Real.exp (60 : Real) < Real.exp 61 :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith

theorem observed_region_containment_does_not_supply_model_parameter_tuning :
    sourceContainmentWithoutTuning.SourceObservedContainmentAt ∧
      ¬sourceContainmentWithoutTuning.SourceRequiredTuningAt := by
  norm_num [FluctuationPatchReadout.SourceObservedContainmentAt,
    FluctuationPatchReadout.SourceRequiredTuningAt,
    sourceContainmentWithoutTuning, sourceSuccessfulFluctuationPatch]

theorem actual_observed_containment_does_not_imply_flatness :
    sourceContainedButCurvedFluctuationPatch.SourceObservedContainmentAt ∧
      ¬sourceContainedButCurvedFluctuationPatch.SourceFlatnessAt := by
  norm_num [FluctuationPatchReadout.SourceObservedContainmentAt,
    FluctuationPatchReadout.SourceFlatnessAt,
    sourceContainedButCurvedFluctuationPatch,
    sourceSuccessfulFluctuationPatch]

theorem eliminating_nonthermal_monopoles_allows_thermal_monopoles :
    sourceSuccessfulFluctuationPatch.SourceNoNonthermalMonopolesAt ∧
      ¬sourceSuccessfulFluctuationPatch.SourceNoMonopolesAt := by
  norm_num [FluctuationPatchReadout.SourceNoNonthermalMonopolesAt,
    FluctuationPatchReadout.SourceNoMonopolesAt,
    sourceSuccessfulFluctuationPatch]

theorem no_observed_domain_wall_does_not_mean_no_global_domain_walls :
    sourceSuccessfulFluctuationPatch.SourceNoObservedDomainWallsAt ∧
      ¬sourceSuccessfulFluctuationPatch.SourceNoGlobalDomainWallsAt := by
  norm_num [FluctuationPatchReadout.SourceNoObservedDomainWallsAt,
    FluctuationPatchReadout.SourceNoGlobalDomainWallsAt,
    sourceSuccessfulFluctuationPatch]

theorem successful_source_targets_leave_thermalization_and_baryogenesis_open :
    sourceSuccessfulFluctuationPatch.SourceSelectedCosmologicalTargetsAt ∧
      ¬sourceSuccessfulFluctuationPatch.SourceThermalizationAnalyzedAt ∧
      ¬sourceSuccessfulFluctuationPatch.SourceBaryogenesisAnalyzedAt := by
  norm_num [FluctuationPatchReadout.SourceSelectedCosmologicalTargetsAt,
    FluctuationPatchReadout.SourceObservedContainmentAt,
    FluctuationPatchReadout.SourceHomogeneityAt,
    FluctuationPatchReadout.SourceFlatnessAt,
    FluctuationPatchReadout.SourceNoNonthermalMonopolesAt,
    FluctuationPatchReadout.SourceThermalizationAnalyzedAt,
    FluctuationPatchReadout.SourceBaryogenesisAnalyzedAt,
    sourceSuccessfulFluctuationPatch]

theorem successful_source_targets_leave_curvature_and_perturbations_open :
    sourceSuccessfulFluctuationPatch.SourceSelectedCosmologicalTargetsAt ∧
      ¬sourceSuccessfulFluctuationPatch.SourceCurvatureAnalyzedAt ∧
      ¬sourceSuccessfulFluctuationPatch.SourcePerturbationSpectrumCalculatedAt := by
  norm_num [FluctuationPatchReadout.SourceSelectedCosmologicalTargetsAt,
    FluctuationPatchReadout.SourceObservedContainmentAt,
    FluctuationPatchReadout.SourceHomogeneityAt,
    FluctuationPatchReadout.SourceFlatnessAt,
    FluctuationPatchReadout.SourceNoNonthermalMonopolesAt,
    FluctuationPatchReadout.SourceCurvatureAnalyzedAt,
    FluctuationPatchReadout.SourcePerturbationSpectrumCalculatedAt,
    sourceSuccessfulFluctuationPatch]

theorem source_radiative_potential_agrees_with_shared_bubble_framework :
    sourceRadiativePotential sourceRadiativePotentialReadout =
      physicalAlbrechtSteinhardtRadiativePotentialReadout.radiativePotentialValue := by
  rw [radiative_source_model_retains_logarithm_and_thermal_integral]
  rfl

theorem source_patch_dynamics_agree_with_shared_bubble_framework :
    sourceSuccessfulFluctuationPatch.hubble =
        physicalAlbrechtSteinhardtFluctuationReplacementReadout.falseVacuumHubbleValue ∧
      sourceSuccessfulFluctuationPatch.potentialSlope =
        physicalAlbrechtSteinhardtFluctuationReplacementReadout.nearFlatPotentialSlopeValue ∧
      sourceSuccessfulFluctuationPatch.fieldVelocity =
        physicalAlbrechtSteinhardtFluctuationReplacementReadout.fieldVelocityValue ∧
      sourceSuccessfulFluctuationPatch.initialRadius =
        physicalAlbrechtSteinhardtFluctuationReplacementReadout.selectedPatchInitialRadiusValue ∧
      sourceSuccessfulFluctuationPatch.expandedRadius =
        physicalAlbrechtSteinhardtFluctuationReplacementReadout.selectedPatchExpandedRadiusValue ∧
      sourceSuccessfulFluctuationPatch.observedRadius =
        physicalAlbrechtSteinhardtFluctuationReplacementReadout.observedRegionRadiusValue := by
  norm_num [sourceSuccessfulFluctuationPatch,
    physicalAlbrechtSteinhardtFluctuationReplacementReadout,
    physicalAlbrechtSteinhardtRadiativePotentialReadout,
    physicalGuthSlowFalseVacuumBubbleReadout]

end SourcePhysics

universe u

structure CosmologyTypes where
  Model : Type u
  InitialCondition : Type u
  Target : Type u
  Mechanism : Type u
  Consequence : Type u
  Region : Type u
  Phase : Type u
  Temperature : Type u
  FieldValue : Type u
  Potential : Type u
  Approximation : Type u
  Rate : Type u
  Defect : Type u

inductive AlbrechtSteinhardtBubbleTheory where
  | standardBubbleFailureTheory

inductive AlbrechtSteinhardtBubbleWorld where
  | selectedOldInflationCosmology

inductive AlbrechtSteinhardtInflationaryTheory where
  | fluctuationRegionInflationTheory

inductive AlbrechtSteinhardtInflationaryWorld where
  | selectedExpandedFluctuationRegion

/--
Typed source token for the homogeneous fluctuation-region argument. It is
separate from the paper's standard-bubble failure and deferred calculations.
-/
inductive AlbrechtSteinhardtInflationaryPatchDerivation where
  | homogeneousFluctuationRegionExpansionAndProblemTransfer
deriving DecidableEq, Repr

/--
Typed source token for the paper's standard-bubble old-inflation failure.
It is separate from the homogeneous fluctuation-region replacement route.
-/
inductive AlbrechtSteinhardtBubbleCompletionDerivation where
  | standardBubbleFailureUnderSufficientExpansion
deriving DecidableEq, Repr

/-- The separate comparison identifies a genuinely different replacement mechanism. -/
inductive AlbrechtSteinhardtInflationBubbleHandoffDerivation where
  | homogeneousFluctuationReplacesFailedStandardBubble
deriving DecidableEq, Repr

structure NewInflationFramework (T : CosmologyTypes) where
  selectedModel : T.Model
  fluctuationExpansionMechanism : T.Mechanism
  standardBubbleMechanism : T.Mechanism
  homogeneityTarget : T.Target
  flatnessTarget : T.Target
  monopoleTarget : T.Target
  entropyTarget : T.Target
  incompleteTransitionConsequence : T.Consequence

  symmetricPhase : T.Phase
  brokenPhase : T.Phase
  criticalTemperature : T.Temperature
  steepestDescentBreakdownTemperature : T.Temperature
  strongCouplingTemperature : T.Temperature
  thermalPotential : T.Potential
  steepestDescentApproximation : T.Approximation
  flatSpaceApproximation : T.Approximation
  selectedRate : T.Rate
  selectedRegion : T.Region
  selectedFieldValue : T.FieldValue
  selectedMonopole : T.Defect
  selectedDomainWall : T.Defect

  gaugeCouplingValue : Real
  symmetryBreakingScaleValue : Real
  potentialCoefficientAValue : Real
  potentialCoefficientBValue : Real
  temperatureValueAt : T.Temperature → Real
  thermalPotentialValueAt : T.Potential → T.Temperature → Real → Real
  planckMassValue : Real
  gutTemperatureValue : Real
  falseVacuumEnergyDensityValue : Real
  expansionTimescaleValue : Real
  referenceScaleFactorValue : Real
  scaleFactorValueAt : Real → Real
  vacuumDominatedSupercoolingTime : Real → Prop
  approximatelyEqualReal : Real → Real → Prop
  nucleationRateValueAt : T.Rate → Real
  bubbleFreeEnergyOverTemperatureAt : T.Temperature → Real
  steepestDescentTrustThresholdValue : Real
  independentFluctuationPathCountAt : T.Temperature → Nat
  orderOneFluctuationCoefficient : Real → Prop
  fluctuationFieldMagnitudeValueAt : T.FieldValue → Real
  fluctuationInitialRadiusValueAt : T.Region → Real
  fluctuationExpandedRadiusValueAt : T.Region → Real
  observedRegionRadiusValueAt : T.Region → Real
  fluctuationHubbleValueAt : T.Region → Real
  fieldEvolutionDurationValueAt : T.Region → Real
  fluctuationEFoldingCountValueAt : T.Region → Real
  potentialSlopeValueAt : T.Region → Real
  fieldAccelerationValueAt : T.Region → Real
  fieldVelocityValueAt : T.Region → Real
  nearColemanWeinbergDeviationValue : Real
  observedContainmentTuningUpperBoundValue : Real

  admissibleInitial : T.Model → T.InitialCondition → Prop
  naturalInitial : T.Model → T.InitialCondition → Prop
  targetObtains : T.Model → T.InitialCondition → T.Target → Prop
  mechanismApplies :
    T.Mechanism → T.Model → T.InitialCondition → Prop
  mechanismProduces :
    T.Mechanism → T.Model → T.InitialCondition → T.Target → Prop
  sideEffect :
    T.Mechanism → T.Model → T.InitialCondition →
      T.Consequence → Prop
  unacceptable : T.Model → T.Consequence → Prop

  hotBigBangDescription : T.Model → Prop
  observedUniverseHighlyHomogeneous : T.Model → Prop
  observedMassDensityNearlyCritical : T.Model → Prop
  specialInitialHomogeneityRequired : T.Model → Prop
  specialInitialFlatnessRequired : T.Model → Prop
  typicalGUTTransitionProducesExcessMonopoles : T.Model → Prop

  radiativelyInducedSymmetryBreaking : T.Model → Prop
  nearColemanWeinbergModel : T.Model → Prop
  finiteTemperatureEffectivePotentialFor :
    T.Potential → T.Model → Prop
  oneLoopPotentialReliableAbove :
    T.Potential → T.Temperature → Prop
  symmetricPhaseGlobalMinimumAbove :
    T.Potential → T.Phase → T.Temperature → Prop
  phasesDegenerateAt :
    T.Potential → T.Phase → T.Phase → T.Temperature → Prop
  symmetricPhaseMetastableBelow :
    T.Potential → T.Phase → T.Temperature → Prop
  brokenPhaseStableBelow :
    T.Potential → T.Phase → T.Temperature → Prop
  potentialBarrierSeparates :
    T.Potential → T.Phase → T.Phase → T.Temperature → Prop

  firstOrderTransition : T.Phase → T.Phase → Prop
  approximationValidAt :
    T.Approximation → T.Temperature → Prop
  dominantBubblePathAt :
    T.Approximation → T.Temperature → Prop
  nucleationRateComputedAt :
    T.Approximation → T.Rate → T.Temperature → Prop
  stablePhaseFractionOrderOneAt : T.Temperature → Prop
  sufficientExpansionForCosmologicalPuzzles :
    T.InitialCondition → Prop
  expansionDominatesBubbleProductionAndGrowth :
    T.InitialCondition → Prop
  bubblesCoalesceToCompleteTransition :
    T.InitialCondition → Prop
  observedUniverseMustLieInSingleRareBubble :
    T.InitialCondition → Prop
  highEntropyGenerationUnderstood :
    T.InitialCondition → Prop

  breakdownOccursBeforeTransitionCompletion :
    T.Temperature → Prop
  manyFluctuationPathsRelevantAt : T.Temperature → Prop
  potentialBarrierNegligibleAt : T.Temperature → Prop
  unstableEquilibriumNearSymmetricPhaseAt :
    T.Temperature → Prop
  thermalFluctuationCreatesRegionAt :
    T.Region → T.Temperature → Prop
  fieldApproximatelyConstantIn :
    T.FieldValue → T.Region → Prop
  fieldMagnitudeOfTemperatureOrder :
    T.FieldValue → T.Temperature → Prop
  regionSizeOfInverseTemperatureOrder :
    T.Region → T.Temperature → Prop
  fieldMovesTowardBrokenMinimum :
    T.FieldValue → T.Phase → Prop
  effectivePotentialExtremelyFlatAlongMotion :
    T.Potential → T.FieldValue → T.Phase → Prop
  fieldEvolutionSlowIn : T.Region → Prop
  energyDensityApproximatelyConstantIn : T.Region → Prop
  exponentialExpansionContinuesIn :
    T.Region → T.InitialCondition → Prop
  manyEFoldingsBeforeFieldChanges :
    T.Region → T.InitialCondition → Prop

  classicalFieldEvolutionUsedIn : T.Region → Prop
  scaleFactorDragIncludedIn : T.Region → Prop
  approximationUsedForRegion :
    T.Approximation → T.Region → Prop
  finalRegionRadiusCalculated : T.Region → Prop
  parameterTunedForObservedContainment : T.Model → Prop
  curvatureCouplingBoundRequired : T.Model → Prop
  regionContainsObservedUniverse :
    T.Region → T.InitialCondition → Prop

  fluctuationRegionHomogeneous :
    T.Region → T.InitialCondition → Prop
  fieldConstantAcrossObservedRegion :
    T.FieldValue → T.Region → T.InitialCondition → Prop
  nonthermalMonopolesExpectedInObservedRegion :
    T.Defect → T.Region → Prop
  thermalMonopolesPossibleInObservedRegion :
    T.Defect → T.Region → Prop
  domainWallSeparationExceedsObservedRegion :
    T.Defect → T.Region → Prop
  scalarPotentialEnergyConvertedToThermalEnergy :
    T.Region → Prop
  sizableEntropyDensityProducedIn : T.Region → Prop

  curvatureEffectsIncludedInCalculation : T.Region → Prop
  thermalEquilibriumEvolutionAnalyzed : T.Region → Prop
  baryonAsymmetryProductionAnalyzed : T.Region → Prop
  fullerAnalysisDeferred : T.Region → Prop

namespace NewInflationFramework

variable {T : CosmologyTypes}

def selectedFineTuningContext
    (framework : NewInflationFramework T) :
    Explanation.FineTuningContext
      T.Model T.InitialCondition T.Target where
  admissible := framework.admissibleInitial
  natural := framework.naturalInitial
  targetObtains := framework.targetObtains

def selectedMechanismScopeContext
    (framework : NewInflationFramework T) :
    Explanation.MechanismScopeContext
      T.Model T.InitialCondition T.Mechanism where
  admissible := framework.admissibleInitial
  mechanismApplies := framework.mechanismApplies

def selectedSolutionContext
    (framework : NewInflationFramework T) :
    Explanation.MechanismSolutionContext
      T.Model T.InitialCondition T.Target T.Mechanism where
  toMechanismScopeContext := framework.selectedMechanismScopeContext
  mechanismProduces := framework.mechanismProduces

def selectedViabilityContext
    (framework : NewInflationFramework T) :
    Explanation.MechanismViabilityContext
      T.Model T.InitialCondition T.Mechanism T.Consequence where
  toMechanismScopeContext := framework.selectedMechanismScopeContext
  sideEffect := framework.sideEffect
  unacceptable := framework.unacceptable

def toInflationaryPatchContext
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region) :
    InflationaryPatchContext
      T.Model T.InitialCondition T.Target T.Mechanism T.Region where
  solution := framework.selectedSolutionContext
  selectedModel := framework.selectedModel
  selectedInitial := initial
  selectedRegion := region
  selectedMechanism := framework.fluctuationExpansionMechanism
  homogeneityTarget := framework.homogeneityTarget
  flatnessTarget := framework.flatnessTarget
  patchInitiallyHomogeneous := framework.fluctuationRegionHomogeneous
  acceleratedExpansion := framework.exponentialExpansionContinuesIn
  patchCoversObservedRegion := framework.regionContainsObservedUniverse

def inflationaryPatchModel
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) :
    InflationaryPatchCalculationModel
      T.Model T.InitialCondition T.Target T.Mechanism T.Region :=
  (framework.toInflationaryPatchContext initial region).selectedCalculation

theorem inflationary_patch_model_retains_paper_selected_data
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) :
    framework.toInflationaryPatchContext initial region
      |>.SelectedInflationaryPatchDataAt
        (framework.inflationaryPatchModel initial region) :=
  rfl

/--
The fluctuation-region calculation is distinct from the containing
new-inflation theory and the represented expanded physical region. The
interpretation does not transfer the paper's deferred curvature,
thermalization, baryogenesis, or global-viability obligations.

Primary-source anchors: pp. 1221-1223 for the fluctuation region, slow
expansion, final radius, homogeneity, and flatness conclusions.
-/
def toInflationaryPatchInterpretation
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region) :
    InflationaryPatchInterpretation
      AlbrechtSteinhardtInflationaryTheory
        AlbrechtSteinhardtInflationaryWorld
        T.Model T.InitialCondition T.Target T.Mechanism T.Region where
  theoryUsesInflationaryPatchModel := fun theory calculation =>
    theory = .fluctuationRegionInflationTheory ∧
      calculation =
        framework.inflationaryPatchModel initial region
  inflationaryPatchModelRepresentsWorld := fun calculation world =>
    world = .selectedExpandedFluctuationRegion ∧
      calculation =
        framework.inflationaryPatchModel initial region
  theoryClaim := fun _ calculation claim =>
    framework.toInflationaryPatchContext initial region
      |>.InflationaryPatchClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toInflationaryPatchContext initial region
      |>.InflationaryPatchClaimHoldsAt calculation claim

/--
Realization of the shared bubble-completion vocabulary for the paper's
standard steepest-descent bubble scenario. The fluctuation-region replacement
route remains outside this context.
-/
def toBubbleTransitionCompletionContext
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) :
    BubbleTransitionCompletionContext
      T.Model T.InitialCondition T.Mechanism T.Consequence T.Phase T.Rate where
  viability := framework.selectedViabilityContext
  selectedModel := framework.selectedModel
  selectedInitial := initial
  selectedRegime := framework.selectedRate
  selectedPhase := framework.brokenPhase
  selectedMechanism := framework.standardBubbleMechanism
  incompleteTransitionConsequence :=
    framework.incompleteTransitionConsequence
  bubbleMediatedFirstOrderTransition :=
    fun phase =>
      framework.firstOrderTransition framework.symmetricPhase phase
  sufficientAcceleratedExpansion :=
    fun initial rate phase =>
      rate = framework.selectedRate ∧
        phase = framework.brokenPhase ∧
          framework.sufficientExpansionForCosmologicalPuzzles initial
  expansionOutpacesBubbleFormationAndGrowth :=
    fun initial rate phase =>
      rate = framework.selectedRate ∧
        phase = framework.brokenPhase ∧
          framework.expansionDominatesBubbleProductionAndGrowth initial
  connectedBubbleCompletion :=
    fun initial rate phase =>
      rate = framework.selectedRate ∧
        phase = framework.brokenPhase ∧
          framework.bubblesCoalesceToCompleteTransition initial

def bubbleTransitionModel
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) :
    BubbleTransitionCalculationModel
      T.Model T.InitialCondition T.Rate T.Phase T.Mechanism T.Consequence :=
  (framework.toBubbleTransitionCompletionContext initial)
    |>.selectedCalculation

theorem bubble_transition_model_retains_paper_selected_data
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) :
    framework.toBubbleTransitionCompletionContext initial
      |>.SelectedBubbleTransitionDataAt
        (framework.bubbleTransitionModel initial) :=
  rfl

/-- The selected standard-bubble inputs realize exact shared setup only. -/
theorem old_inflation_inputs_realize_shared_selected_bubble_setup
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (firstOrder :
      framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase)
    (enoughExpansion :
      framework.sufficientExpansionForCosmologicalPuzzles initial) :
    framework.toBubbleTransitionCompletionContext initial
      |>.SelectedBubbleTransitionSetupAt
        (framework.bubbleTransitionModel initial) :=
  ⟨framework.bubble_transition_model_retains_paper_selected_data initial,
    firstOrder, rfl, rfl, enoughExpansion⟩

/--
The shared model retains all six physical indices of the paper's selected
old-inflation route, including the nucleation rate whose competition with
expansion controls bubble completion.

Primary-source anchor: journal p. 1221.
-/
theorem bubble_transition_model_retains_all_physical_indices
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) :
    (framework.bubbleTransitionModel initial).model =
        framework.selectedModel ∧
      (framework.bubbleTransitionModel initial).initial = initial ∧
        (framework.bubbleTransitionModel initial).regime =
            framework.selectedRate ∧
          (framework.bubbleTransitionModel initial).phase =
              framework.brokenPhase ∧
            (framework.bubbleTransitionModel initial).mechanism =
                framework.standardBubbleMechanism ∧
              (framework.bubbleTransitionModel initial).consequence =
                  framework.incompleteTransitionConsequence := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
The paper-local interpretation separates the standard bubble calculation
from the old-inflation theory using it and from the represented cosmology in
which sufficient expansion prevents connected transition completion.
-/
def toBubbleTransitionInterpretation
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) :
    BubbleTransitionInterpretation
      AlbrechtSteinhardtBubbleTheory AlbrechtSteinhardtBubbleWorld
      T.Model T.InitialCondition T.Rate T.Phase T.Mechanism T.Consequence where
  theoryUsesBubbleTransitionModel :=
    fun theory calculation =>
      theory = .standardBubbleFailureTheory ∧
        calculation = framework.bubbleTransitionModel initial
  bubbleTransitionModelRepresentsWorld :=
    fun calculation world =>
      world = .selectedOldInflationCosmology ∧
        calculation = framework.bubbleTransitionModel initial
  theoryClaim := fun _ calculation claim =>
    framework.toBubbleTransitionCompletionContext initial
      |>.BubbleTransitionClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toBubbleTransitionCompletionContext initial
      |>.BubbleTransitionClaimHoldsAt calculation claim

def InflationTargets
    (framework : NewInflationFramework T) (target : T.Target) : Prop :=
  target = framework.homogeneityTarget ∨
    target = framework.flatnessTarget

def HotBigBangPuzzleSetup
    (framework : NewInflationFramework T) : Prop :=
  framework.hotBigBangDescription framework.selectedModel ∧
    framework.observedUniverseHighlyHomogeneous framework.selectedModel ∧
    framework.observedMassDensityNearlyCritical framework.selectedModel

def HotBigBangPuzzleCalculation
    (framework : NewInflationFramework T) : Prop :=
  framework.HotBigBangPuzzleSetup →
    framework.specialInitialHomogeneityRequired framework.selectedModel ∧
      framework.specialInitialFlatnessRequired framework.selectedModel ∧
      framework.typicalGUTTransitionProducesExcessMonopoles
        framework.selectedModel

/-!
## Printed finite-temperature potential, journal p. 1220

The positive-half-line integral and its integrability are explicit imported
mathematics. This records the source formula without claiming that Lean
evaluates the thermal integral or derives the one-loop approximation.
-/

/-- Lebesgue measure restricted to the positive thermal-momentum half-line. -/
noncomputable def positiveThermalMomentumMeasure :
    MeasureTheory.Measure Real :=
  MeasureTheory.Measure.restrict
    (MeasureTheory.volume : MeasureTheory.Measure Real) (Set.Ioi 0)

/-- The integrand in the thermal correction in equation (1). -/
noncomputable def equationOneThermalIntegrandValueAt
    (framework : NewInflationFramework T)
    (temperature fieldMagnitude integrationVariable : Real) : Real :=
  integrationVariable ^ 2 *
    Real.log
      (1 -
        Real.exp
          (-Real.sqrt
            (integrationVariable ^ 2 +
              25 * framework.gaugeCouplingValue ^ 2 * fieldMagnitude ^ 2 /
                (8 * temperature ^ 2))))

/-- The positive-half-line thermal integral printed in equation (1). -/
noncomputable def equationOneThermalIntegralValueAt
    (framework : NewInflationFramework T)
    (temperature fieldMagnitude : Real) : Real :=
  MeasureTheory.integral positiveThermalMomentumMeasure
    (fun integrationVariable =>
      framework.equationOneThermalIntegrandValueAt
        temperature fieldMagnitude integrationVariable)

/--
Journal p. 1220, equation (1), at one represented positive temperature. The
polynomial Coleman-Weinberg terms and the thermal integral stay visible.
-/
noncomputable def EquationOneFiniteTemperaturePotentialFormulaAt
    (framework : NewInflationFramework T)
    (temperatureLabel : T.Temperature) : Prop :=
  let sigma := framework.symmetryBreakingScaleValue
  let coefficientA := framework.potentialCoefficientAValue
  let coefficientB := framework.potentialCoefficientBValue
  let temperature := framework.temperatureValueAt temperatureLabel
  0 < framework.gaugeCouplingValue ∧
    0 < sigma ∧
      0 < temperature ∧
        ∀ fieldMagnitude : Real,
          MeasureTheory.Integrable
              (fun integrationVariable =>
                framework.equationOneThermalIntegrandValueAt
                  temperature fieldMagnitude integrationVariable)
              positiveThermalMomentumMeasure ∧
            framework.thermalPotentialValueAt framework.thermalPotential
                temperatureLabel fieldMagnitude =
              (2 * coefficientA - coefficientB) * sigma ^ 2 *
                  fieldMagnitude ^ 2 -
                coefficientA * fieldMagnitude ^ 4 +
                  coefficientB * fieldMagnitude ^ 4 *
                    Real.log (fieldMagnitude ^ 2 / sigma ^ 2) +
                    18 * (temperature ^ 4 / Real.pi ^ 2) *
                      framework.equationOneThermalIntegralValueAt
                        temperature fieldMagnitude

/--
Equation (1) is a temperature-dependent family, not only a formula at the
critical point. The selected critical temperature witnesses that the positive
temperature domain is nonempty.
-/
noncomputable def
    EquationOneFiniteTemperaturePotentialFormulaOnPositiveTemperatures
    (framework : NewInflationFramework T) : Prop :=
  0 < framework.temperatureValueAt framework.criticalTemperature ∧
    ∀ temperatureLabel : T.Temperature,
      0 < framework.temperatureValueAt temperatureLabel →
        framework.EquationOneFiniteTemperaturePotentialFormulaAt
          temperatureLabel

def ThermalPotentialSetup
    (framework : NewInflationFramework T) : Prop :=
  framework.radiativelyInducedSymmetryBreaking framework.selectedModel ∧
    framework.nearColemanWeinbergModel framework.selectedModel ∧
    framework.finiteTemperatureEffectivePotentialFor
      framework.thermalPotential framework.selectedModel ∧
    framework.oneLoopPotentialReliableAbove
      framework.thermalPotential framework.strongCouplingTemperature ∧
      framework.EquationOneFiniteTemperaturePotentialFormulaOnPositiveTemperatures

/-- The selected thermal-potential setup retains printed equation (1). -/
theorem thermal_potential_setup_retains_equation_one
    (framework : NewInflationFramework T)
    (setup : framework.ThermalPotentialSetup) :
    framework.EquationOneFiniteTemperaturePotentialFormulaOnPositiveTemperatures :=
  setup.2.2.2.2

def ThermalPhaseStructureCalculation
    (framework : NewInflationFramework T) : Prop :=
  framework.ThermalPotentialSetup →
    framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase ∧
      framework.symmetricPhaseGlobalMinimumAbove
        framework.thermalPotential framework.symmetricPhase
          framework.criticalTemperature ∧
      framework.phasesDegenerateAt
        framework.thermalPotential framework.symmetricPhase
          framework.brokenPhase framework.criticalTemperature ∧
      framework.symmetricPhaseMetastableBelow
        framework.thermalPotential framework.symmetricPhase
          framework.criticalTemperature ∧
      framework.brokenPhaseStableBelow
        framework.thermalPotential framework.brokenPhase
          framework.criticalTemperature ∧
      framework.potentialBarrierSeparates
        framework.thermalPotential framework.symmetricPhase
          framework.brokenPhase framework.criticalTemperature

/-- The saddle approximation requires an independently retained large barrier. -/
def SourceSteepestDescentTrustedRegimeAt
    (framework : NewInflationFramework T)
    (temperatureLabel : T.Temperature) : Prop :=
  0 < framework.temperatureValueAt temperatureLabel ∧
    0 < framework.steepestDescentTrustThresholdValue ∧
      framework.steepestDescentTrustThresholdValue <
        framework.bubbleFreeEnergyOverTemperatureAt temperatureLabel

/-- The Coleman-Linde source rate has the `T^4 exp(-F_bubble/(kT))` form. -/
noncomputable def SourceSteepestDescentRateFormulaAt
    (framework : NewInflationFramework T)
    (temperatureLabel : T.Temperature) : Prop :=
  framework.nucleationRateValueAt framework.selectedRate =
    SourcePhysics.steepestDescentNucleationRate
      (framework.temperatureValueAt temperatureLabel)
      (framework.bubbleFreeEnergyOverTemperatureAt temperatureLabel)

/-- Breakdown still occurs above the strong-coupling temperature on p. 1222. -/
def SourceSteepestDescentBreakdownFormulaAt
    (framework : NewInflationFramework T) : Prop :=
  0 < framework.temperatureValueAt framework.strongCouplingTemperature ∧
    framework.temperatureValueAt framework.strongCouplingTemperature <
        framework.temperatureValueAt
          framework.steepestDescentBreakdownTemperature ∧
      0 ≤ framework.bubbleFreeEnergyOverTemperatureAt
        framework.steepestDescentBreakdownTemperature ∧
      framework.bubbleFreeEnergyOverTemperatureAt
          framework.steepestDescentBreakdownTemperature ≤
        framework.steepestDescentTrustThresholdValue

/-- The source uses order-one coefficients, rather than asserting exact scaling. -/
def SourceThermalFluctuationScalingFormulaAt
    (framework : NewInflationFramework T)
    (region : T.Region) (field : T.FieldValue) : Prop :=
  let temperature :=
    framework.temperatureValueAt framework.steepestDescentBreakdownTemperature
  0 < temperature ∧
    1 < framework.independentFluctuationPathCountAt
      framework.steepestDescentBreakdownTemperature ∧
    ∃ radiusCoefficient fieldCoefficient : Real,
      0 < radiusCoefficient ∧
        framework.orderOneFluctuationCoefficient radiusCoefficient ∧
        0 < fieldCoefficient ∧
        framework.orderOneFluctuationCoefficient fieldCoefficient ∧
        framework.fluctuationInitialRadiusValueAt region =
          radiusCoefficient / temperature ∧
        framework.fluctuationFieldMagnitudeValueAt field =
          fieldCoefficient * temperature

/-- The source evolves the full Klein-Gordon equation with Hubble drag. -/
def SourceHubbleDragSlowFieldFormulaAt
    (framework : NewInflationFramework T)
    (region : T.Region) : Prop :=
  0 < framework.fluctuationHubbleValueAt region ∧
    0 < framework.potentialSlopeValueAt region ∧
      framework.fieldAccelerationValueAt region +
          3 * framework.fluctuationHubbleValueAt region *
          framework.fieldVelocityValueAt region +
        framework.potentialSlopeValueAt region = 0

theorem acceleration_free_hubble_drag_requires_an_additional_assumption
    (framework : NewInflationFramework T)
    (region : T.Region)
    (dynamics : framework.SourceHubbleDragSlowFieldFormulaAt region)
    (negligibleAcceleration :
      framework.fieldAccelerationValueAt region = 0) :
    3 * framework.fluctuationHubbleValueAt region *
        framework.fieldVelocityValueAt region +
      framework.potentialSlopeValueAt region = 0 := by
  have equation := dynamics.2.2
  rw [negligibleAcceleration] at equation
  simpa using equation

/-- The evolution time, Hubble rate, and e-fold count are physically related. -/
def SourceInflationaryEFoldingFormulaAt
    (framework : NewInflationFramework T)
    (region : T.Region) : Prop :=
  0 < framework.fluctuationHubbleValueAt region ∧
    0 < framework.fieldEvolutionDurationValueAt region ∧
      framework.fluctuationEFoldingCountValueAt region =
        framework.fluctuationHubbleValueAt region *
          framework.fieldEvolutionDurationValueAt region

/-- Table I multiplies the initial fluctuation radius by the exponential scale factor. -/
noncomputable def SourceObservedRegionRadiusFormulaAt
    (framework : NewInflationFramework T)
    (region : T.Region) : Prop :=
  0 < framework.fluctuationInitialRadiusValueAt region ∧
    0 < framework.observedRegionRadiusValueAt region ∧
      framework.fluctuationExpandedRadiusValueAt region =
        framework.fluctuationInitialRadiusValueAt region *
          Real.exp (framework.fluctuationEFoldingCountValueAt region) ∧
      framework.observedRegionRadiusValueAt region ≤
        framework.fluctuationExpandedRadiusValueAt region ∧
      framework.observedContainmentTuningUpperBoundValue =
          36 / 10 ^ 12 ∧
        0 ≤ framework.nearColemanWeinbergDeviationValue ∧
          framework.nearColemanWeinbergDeviationValue <
            framework.observedContainmentTuningUpperBoundValue

def StandardNucleationSetup
    (framework : NewInflationFramework T) : Prop :=
  framework.approximationValidAt
      framework.steepestDescentApproximation
      framework.criticalTemperature ∧
    framework.SourceSteepestDescentTrustedRegimeAt
      framework.criticalTemperature

def StandardNucleationResult
    (framework : NewInflationFramework T) : Prop :=
  framework.dominantBubblePathAt
      framework.steepestDescentApproximation
      framework.criticalTemperature ∧
    framework.nucleationRateComputedAt
      framework.steepestDescentApproximation framework.selectedRate
        framework.criticalTemperature ∧
      framework.SourceSteepestDescentRateFormulaAt
        framework.criticalTemperature

def StandardNucleationCalculation
    (framework : NewInflationFramework T) : Prop :=
  framework.StandardNucleationSetup →
    framework.StandardNucleationResult

/-!
## Vacuum-dominated expansion, journal p. 1221

The paper's equation (2) contains both exact equalities and controlled
approximations. The latter remain explicit paper-local relations rather than
being replaced by equalities. The exponential scale-factor sentence that
immediately follows equation (2) is retained separately from the Friedmann
chain because integrating the differential equation is imported physics.
-/

/-- Time derivative of the paper-local Robertson-Walker scale factor. -/
noncomputable def scaleFactorTimeDerivativeValueAt
    (framework : NewInflationFramework T) (cosmicTime : Real) : Real :=
  deriv framework.scaleFactorValueAt cosmicTime

/-- The false-vacuum density term in equation (2). -/
noncomputable def equationTwoFalseVacuumDensityTermValue
    (framework : NewInflationFramework T) : Real :=
  8 * Real.pi / (3 * framework.planckMassValue ^ 2) *
    framework.falseVacuumEnergyDensityValue

/-- The GUT-temperature approximation term in equation (2). -/
noncomputable def equationTwoGUTTemperatureTermValue
    (framework : NewInflationFramework T) : Real :=
  8 * Real.pi / (3 * framework.planckMassValue ^ 2) *
    framework.gutTemperatureValue ^ 4

/--
Journal p. 1221, equation (2), at one vacuum-dominated supercooling time:
the squared Hubble rate equals the false-vacuum density term, the density is
approximately `T_GUT^4`, and the approximate term defines `t_exp⁻²`.
-/
noncomputable def EquationTwoVacuumDominatedFriedmannFormulaAt
    (framework : NewInflationFramework T) (cosmicTime : Real) : Prop :=
  let scaleFactor := framework.scaleFactorValueAt cosmicTime
  framework.vacuumDominatedSupercoolingTime cosmicTime ∧
    0 < framework.planckMassValue ∧
      0 < framework.gutTemperatureValue ∧
        0 < framework.falseVacuumEnergyDensityValue ∧
          0 < framework.expansionTimescaleValue ∧
            DifferentiableAt Real framework.scaleFactorValueAt cosmicTime ∧
              0 < scaleFactor ∧
                (framework.scaleFactorTimeDerivativeValueAt cosmicTime /
                    scaleFactor) ^ 2 =
                  framework.equationTwoFalseVacuumDensityTermValue ∧
                  framework.approximatelyEqualReal
                    framework.falseVacuumEnergyDensityValue
                    (framework.gutTemperatureValue ^ 4) ∧
                    framework.approximatelyEqualReal
                      framework.equationTwoFalseVacuumDensityTermValue
                      framework.equationTwoGUTTemperatureTermValue ∧
                      framework.equationTwoGUTTemperatureTermValue =
                        1 / framework.expansionTimescaleValue ^ 2

/--
The sentence immediately after equation (2): vacuum domination gives
approximately exponential scale-factor growth with time scale `t_exp`.
-/
noncomputable def VacuumDominatedExponentialScaleFactorFormulaAt
    (framework : NewInflationFramework T) (cosmicTime : Real) : Prop :=
  framework.vacuumDominatedSupercoolingTime cosmicTime ∧
    0 < framework.expansionTimescaleValue ∧
      0 < framework.referenceScaleFactorValue ∧
        framework.approximatelyEqualReal
          (framework.scaleFactorValueAt cosmicTime)
          (framework.referenceScaleFactorValue *
            Real.exp (cosmicTime / framework.expansionTimescaleValue))

/--
Equation (2) and its scale-factor consequence form a nonvacuous family over
the paper's vacuum-dominated supercooling regime.
-/
noncomputable def
    EquationTwoVacuumDominatedExpansionFormulaOnSupercoolingTimes
    (framework : NewInflationFramework T) : Prop :=
  (∃ cosmicTime : Real,
      framework.vacuumDominatedSupercoolingTime cosmicTime) ∧
    ∀ cosmicTime : Real,
      framework.vacuumDominatedSupercoolingTime cosmicTime →
        framework.EquationTwoVacuumDominatedFriedmannFormulaAt
            cosmicTime ∧
          framework.VacuumDominatedExponentialScaleFactorFormulaAt
            cosmicTime

def OldInflationExpansionSetup
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) : Prop :=
  framework.firstOrderTransition
      framework.symmetricPhase framework.brokenPhase ∧
    framework.sufficientExpansionForCosmologicalPuzzles initial ∧
      framework.expansionDominatesBubbleProductionAndGrowth initial ∧
        framework.EquationTwoVacuumDominatedExpansionFormulaOnSupercoolingTimes

/-- The old-inflation setup retains equation (2) and its exponential result. -/
theorem old_inflation_expansion_setup_retains_equation_two
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (setup : framework.OldInflationExpansionSetup initial) :
    framework.EquationTwoVacuumDominatedExpansionFormulaOnSupercoolingTimes :=
  setup.2.2.2

def OldInflationFailureCalculation
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) : Prop :=
  framework.firstOrderTransition
      framework.symmetricPhase framework.brokenPhase →
    framework.sufficientExpansionForCosmologicalPuzzles initial →
      framework.expansionDominatesBubbleProductionAndGrowth initial →
        ¬framework.bubblesCoalesceToCompleteTransition initial ∧
          framework.observedUniverseMustLieInSingleRareBubble initial ∧
          ¬framework.highEntropyGenerationUnderstood initial ∧
          framework.sideEffect framework.standardBubbleMechanism
            framework.selectedModel initial
              framework.incompleteTransitionConsequence

def FluctuationRegimeCalculation
    (framework : NewInflationFramework T)
    (region : T.Region) (field : T.FieldValue) : Prop :=
  framework.ThermalPotentialSetup →
    framework.breakdownOccursBeforeTransitionCompletion
        framework.steepestDescentBreakdownTemperature →
      framework.manyFluctuationPathsRelevantAt
          framework.steepestDescentBreakdownTemperature ∧
        framework.potentialBarrierNegligibleAt
          framework.steepestDescentBreakdownTemperature ∧
        framework.unstableEquilibriumNearSymmetricPhaseAt
          framework.steepestDescentBreakdownTemperature ∧
        framework.thermalFluctuationCreatesRegionAt
          region framework.steepestDescentBreakdownTemperature ∧
        framework.fieldApproximatelyConstantIn field region ∧
        framework.fieldMagnitudeOfTemperatureOrder field
          framework.steepestDescentBreakdownTemperature ∧
        framework.regionSizeOfInverseTemperatureOrder region
          framework.steepestDescentBreakdownTemperature ∧
        framework.SourceSteepestDescentBreakdownFormulaAt ∧
        framework.SourceThermalFluctuationScalingFormulaAt region field

def SlowFieldExpansionCalculation
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) (field : T.FieldValue) : Prop :=
  framework.fieldApproximatelyConstantIn field region →
    framework.fieldMovesTowardBrokenMinimum field framework.brokenPhase →
      framework.effectivePotentialExtremelyFlatAlongMotion
          framework.thermalPotential field framework.brokenPhase →
        framework.fieldEvolutionSlowIn region ∧
          framework.energyDensityApproximatelyConstantIn region ∧
          framework.exponentialExpansionContinuesIn region initial ∧
          framework.manyEFoldingsBeforeFieldChanges region initial ∧
          framework.SourceHubbleDragSlowFieldFormulaAt region ∧
          framework.SourceInflationaryEFoldingFormulaAt region

def RegionSizeCalculation
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region) : Prop :=
  framework.regionSizeOfInverseTemperatureOrder region
      framework.steepestDescentBreakdownTemperature →
    framework.fieldEvolutionSlowIn region →
      framework.manyEFoldingsBeforeFieldChanges region initial →
        framework.classicalFieldEvolutionUsedIn region ∧
          framework.scaleFactorDragIncludedIn region ∧
          framework.approximationUsedForRegion
            framework.flatSpaceApproximation region ∧
          framework.finalRegionRadiusCalculated region ∧
          framework.parameterTunedForObservedContainment
            framework.selectedModel ∧
          framework.curvatureCouplingBoundRequired
            framework.selectedModel ∧
          framework.regionContainsObservedUniverse region initial ∧
          framework.SourceObservedRegionRadiusFormulaAt region

def HomogeneityInterpretationBridge
    (framework : NewInflationFramework T)
    (region : T.Region) (initial : T.InitialCondition) : Prop :=
  framework.admissibleInitial framework.selectedModel initial →
    framework.mechanismApplies framework.fluctuationExpansionMechanism
        framework.selectedModel initial →
      framework.fluctuationRegionHomogeneous region initial →
        framework.exponentialExpansionContinuesIn region initial →
          framework.regionContainsObservedUniverse region initial →
            framework.mechanismProduces
              framework.fluctuationExpansionMechanism
              framework.selectedModel initial framework.homogeneityTarget

def FlatnessInterpretationBridge
    (framework : NewInflationFramework T)
    (region : T.Region) (initial : T.InitialCondition) : Prop :=
  framework.admissibleInitial framework.selectedModel initial →
    framework.mechanismApplies framework.fluctuationExpansionMechanism
        framework.selectedModel initial →
      framework.exponentialExpansionContinuesIn region initial →
        framework.mechanismProduces
          framework.fluctuationExpansionMechanism
          framework.selectedModel initial framework.flatnessTarget

def CosmologicalConsequencesCalculation
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) (field : T.FieldValue) : Prop :=
  framework.fieldApproximatelyConstantIn field region →
    framework.regionContainsObservedUniverse region initial →
      framework.fluctuationRegionHomogeneous region initial ∧
        framework.fieldConstantAcrossObservedRegion field region initial ∧
        ¬framework.nonthermalMonopolesExpectedInObservedRegion
          framework.selectedMonopole region ∧
        framework.thermalMonopolesPossibleInObservedRegion
          framework.selectedMonopole region ∧
        framework.domainWallSeparationExceedsObservedRegion
          framework.selectedDomainWall region ∧
        framework.scalarPotentialEnergyConvertedToThermalEnergy region ∧
        framework.sizableEntropyDensityProducedIn region

def DeferredPhysicsAssessment
    (framework : NewInflationFramework T)
    (region : T.Region) : Prop :=
  framework.approximationUsedForRegion
      framework.flatSpaceApproximation region ∧
    ¬framework.curvatureEffectsIncludedInCalculation region ∧
    ¬framework.thermalEquilibriumEvolutionAnalyzed region ∧
    ¬framework.baryonAsymmetryProductionAnalyzed region ∧
    framework.fullerAnalysisDeferred region

theorem hot_big_bang_setup_exposes_three_cosmological_puzzles
    (framework : NewInflationFramework T)
    (setup : framework.HotBigBangPuzzleSetup)
    (calculation : framework.HotBigBangPuzzleCalculation) :
    framework.specialInitialHomogeneityRequired framework.selectedModel ∧
      framework.specialInitialFlatnessRequired framework.selectedModel ∧
      framework.typicalGUTTransitionProducesExcessMonopoles
        framework.selectedModel :=
  calculation setup

/--
Journal p. 1220 calls the required early-universe conditions special. This
bridge states the exact naturalness semantics of that claim without treating
the word `special` as definitionally equivalent to fine tuning.
-/
def SpecialInitialFlatnessNaturalnessBridge
    (framework : NewInflationFramework T) : Prop :=
  framework.specialInitialFlatnessRequired framework.selectedModel →
    (∃ special,
      framework.admissibleInitial framework.selectedModel special ∧
        framework.targetObtains
          framework.selectedModel special framework.flatnessTarget) ∧
    (∃ baseline,
      framework.admissibleInitial framework.selectedModel baseline ∧
        framework.naturalInitial framework.selectedModel baseline) ∧
      ∀ initial,
        framework.admissibleInitial framework.selectedModel initial →
          framework.naturalInitial framework.selectedModel initial →
            ¬framework.targetObtains
              framework.selectedModel initial framework.flatnessTarget

theorem hot_big_bang_flatness_diagnosis_realizes_shared_fine_tuning
    (framework : NewInflationFramework T)
    (setup : framework.HotBigBangPuzzleSetup)
    (calculation : framework.HotBigBangPuzzleCalculation)
    (naturalness : framework.SpecialInitialFlatnessNaturalnessBridge) :
    framework.selectedFineTuningContext
      |>.RequiresFineTunedInitialConditions
        framework.selectedModel framework.flatnessTarget := by
  have special := (calculation setup).2.1
  obtain ⟨realization, baseline, exclusion⟩ := naturalness special
  exact ⟨realization, baseline, exclusion⟩

theorem radiative_model_calculation_establishes_first_order_phase_structure
    (framework : NewInflationFramework T)
    (setup : framework.ThermalPotentialSetup)
    (calculation : framework.ThermalPhaseStructureCalculation) :
    framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase ∧
      framework.symmetricPhaseGlobalMinimumAbove
        framework.thermalPotential framework.symmetricPhase
          framework.criticalTemperature ∧
      framework.phasesDegenerateAt
        framework.thermalPotential framework.symmetricPhase
          framework.brokenPhase framework.criticalTemperature ∧
      framework.symmetricPhaseMetastableBelow
        framework.thermalPotential framework.symmetricPhase
          framework.criticalTemperature ∧
      framework.brokenPhaseStableBelow
        framework.thermalPotential framework.brokenPhase
          framework.criticalTemperature ∧
      framework.potentialBarrierSeparates
        framework.thermalPotential framework.symmetricPhase
          framework.brokenPhase framework.criticalTemperature :=
  calculation setup

theorem standard_nucleation_calculation_establishes_selected_rate
    (framework : NewInflationFramework T)
    (setup : framework.StandardNucleationSetup)
    (calculation : framework.StandardNucleationCalculation) :
    framework.StandardNucleationResult :=
  calculation setup

theorem established_nucleation_retains_temperature_fourth_saddle_rate
    (framework : NewInflationFramework T)
    (setup : framework.StandardNucleationSetup)
    (calculation : framework.StandardNucleationCalculation) :
    framework.SourceSteepestDescentTrustedRegimeAt
        framework.criticalTemperature ∧
      framework.SourceSteepestDescentRateFormulaAt
        framework.criticalTemperature := by
  exact ⟨setup.2, (calculation setup).2.2⟩

theorem sufficient_old_inflation_expansion_fails_to_complete_transition
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (firstOrder :
      framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase)
    (enoughExpansion :
      framework.sufficientExpansionForCosmologicalPuzzles initial)
    (outpaced :
      framework.expansionDominatesBubbleProductionAndGrowth initial)
    (calculation : framework.OldInflationFailureCalculation initial) :
    ¬framework.bubblesCoalesceToCompleteTransition initial ∧
      framework.observedUniverseMustLieInSingleRareBubble initial ∧
      ¬framework.highEntropyGenerationUnderstood initial ∧
      framework.sideEffect framework.standardBubbleMechanism
        framework.selectedModel initial
          framework.incompleteTransitionConsequence :=
  calculation firstOrder enoughExpansion outpaced

/--
Raw journal p. 1221 source premises for the standard-bubble failure. The
relation stores the first-order setup, cosmologically sufficient expansion,
expansion dominance, and paper-local failure calculation, not a shared
obstruction endpoint.
-/
def albrechtSteinhardtBubbleCompletionDerivationObtains
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) :
    AlbrechtSteinhardtBubbleCompletionDerivation -> Prop
  | .standardBubbleFailureUnderSufficientExpansion =>
      framework.firstOrderTransition
          framework.symmetricPhase framework.brokenPhase ∧
        framework.sufficientExpansionForCosmologicalPuzzles initial ∧
          framework.expansionDominatesBubbleProductionAndGrowth initial ∧
            framework.OldInflationFailureCalculation initial

theorem old_inflation_realizes_shared_bubble_competition_calculation
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (outpaced :
      framework.expansionDominatesBubbleProductionAndGrowth initial)
    (calculation : framework.OldInflationFailureCalculation initial) :
    framework.toBubbleTransitionCompletionContext initial
        |>.BubbleCompetitionCalculationAt
          initial framework.selectedRate framework.brokenPhase := by
  intro setup
  have result := calculation setup.1 setup.2.2.2 outpaced
  exact
    ⟨⟨rfl, rfl, outpaced⟩,
      fun completion => result.1 completion.2.2⟩

theorem old_inflation_realizes_shared_incomplete_transition_bridge
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (calculation : framework.OldInflationFailureCalculation initial) :
    framework.toBubbleTransitionCompletionContext initial
        |>.IncompleteTransitionBridgeAt
          initial framework.selectedRate framework.brokenPhase := by
  intro setup outpaced _
  exact (calculation setup.1 setup.2.2.2 outpaced.2.2).2.2.2

theorem old_inflation_inputs_make_shared_bubble_route_applicable
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (firstOrder :
      framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase)
    (enoughExpansion :
      framework.sufficientExpansionForCosmologicalPuzzles initial)
    (outpaced :
      framework.expansionDominatesBubbleProductionAndGrowth initial)
    (calculation : framework.OldInflationFailureCalculation initial) :
    framework.toBubbleTransitionCompletionContext initial
      |>.BubbleCompletionRouteApplicableAt
        initial framework.selectedRate framework.brokenPhase :=
  framework.toBubbleTransitionCompletionContext initial
    |>.setup_calculation_and_bridge_make_route_applicable
      (framework.old_inflation_inputs_realize_shared_selected_bubble_setup
        initial firstOrder enoughExpansion)
      (framework.old_inflation_realizes_shared_bubble_competition_calculation
        initial outpaced calculation)
      (framework.old_inflation_realizes_shared_incomplete_transition_bridge
        initial calculation)

/--
The typed journal source reconstructs the raw shared bubble route rather than
storing an established old-inflation obstruction.
-/
theorem
    albrecht_steinhardt_bubble_source_derivation_makes_shared_route_applicable
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (source :
      framework.albrechtSteinhardtBubbleCompletionDerivationObtains initial
        .standardBubbleFailureUnderSufficientExpansion) :
    framework.toBubbleTransitionCompletionContext initial
      |>.BubbleCompletionRouteApplicableAt
        initial framework.selectedRate framework.brokenPhase := by
  rcases source with
    ⟨firstOrder, enoughExpansion, outpaced, calculation⟩
  exact
    framework
      |>.old_inflation_inputs_make_shared_bubble_route_applicable
        initial firstOrder enoughExpansion outpaced calculation

/--
The raw old-inflation failure route realizes the ordinary shared structural
explanation before any established wrapper is consumed.
-/
theorem
    old_inflation_inputs_realize_structural_bubble_completion_obstruction_explanation
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (firstOrder :
      framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase)
    (enoughExpansion :
      framework.sufficientExpansionForCosmologicalPuzzles initial)
    (outpaced :
      framework.expansionDominatesBubbleProductionAndGrowth initial)
    (calculation : framework.OldInflationFailureCalculation initial) :
    framework.toBubbleTransitionCompletionContext initial
      |>.DirectStructuralBubbleCompletionObstructionExplanationAt
        initial framework.selectedRate framework.brokenPhase :=
  framework.toBubbleTransitionCompletionContext initial
    |>.applicable_route_realizes_structural_bubble_completion_obstruction_explanation
      (framework
        |>.old_inflation_inputs_make_shared_bubble_route_applicable
          initial firstOrder enoughExpansion outpaced calculation)

/--
The journal's standard-bubble failure realizes a source-sensitive shared
explanation without consuming an established obstruction.
-/
theorem
    old_inflation_source_inputs_realize_source_structural_bubble_completion_obstruction_explanation
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (source :
      framework.albrechtSteinhardtBubbleCompletionDerivationObtains initial
        .standardBubbleFailureUnderSufficientExpansion) :
    framework.toBubbleTransitionCompletionContext initial
      |>.DirectSourceStructuralBubbleCompletionObstructionExplanationAt
        initial framework.selectedRate framework.brokenPhase
          .standardBubbleFailureUnderSufficientExpansion
          (framework.albrechtSteinhardtBubbleCompletionDerivationObtains
            initial) :=
  framework.toBubbleTransitionCompletionContext initial
    |>.source_derivation_and_applicable_route_realize_source_structural_bubble_completion_obstruction_explanation
      .standardBubbleFailureUnderSufficientExpansion
      (framework.albrechtSteinhardtBubbleCompletionDerivationObtains initial)
      source
      (framework
        |>.albrecht_steinhardt_bubble_source_derivation_makes_shared_route_applicable
          initial source)

theorem old_inflation_realizes_shared_bubble_completion_obstruction
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (firstOrder :
      framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase)
    (enoughExpansion :
      framework.sufficientExpansionForCosmologicalPuzzles initial)
    (outpaced :
      framework.expansionDominatesBubbleProductionAndGrowth initial)
    (calculation : framework.OldInflationFailureCalculation initial) :
    framework.toBubbleTransitionCompletionContext initial
      |>.EstablishedBubbleCompletionObstructionAt
          initial framework.selectedRate framework.brokenPhase := by
  exact
    framework.toBubbleTransitionCompletionContext initial
      |>.applicable_route_establishes_bubble_completion_obstruction
        (framework
          |>.old_inflation_inputs_make_shared_bubble_route_applicable
            initial firstOrder enoughExpansion outpaced calculation)

/--
Journal p. 1221: the standard-bubble failure has a real first-order setup,
expansion dominance, failed coalescence, and the selected incomplete-
transition side effect on the same old-inflation calculation model.
-/
theorem
    old_inflation_exhibits_nonvacuous_shared_bubble_completion_obstruction
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (firstOrder :
      framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase)
    (enoughExpansion :
      framework.sufficientExpansionForCosmologicalPuzzles initial)
    (outpaced :
      framework.expansionDominatesBubbleProductionAndGrowth initial)
    (calculation : framework.OldInflationFailureCalculation initial) :
    (framework.bubbleTransitionModel initial)
      |>.NonvacuousBubbleCompletionObstructionAt :=
  framework.toBubbleTransitionCompletionContext initial
    |>.established_obstruction_exhibits_nonvacuous_bubble_completion_obstruction
      (framework
        |>.old_inflation_realizes_shared_bubble_completion_obstruction
          initial firstOrder enoughExpansion outpaced calculation)

theorem established_old_inflation_obstruction_realizes_every_shared_claim
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (established :
      framework.toBubbleTransitionCompletionContext initial
        |>.EstablishedBubbleCompletionObstructionAt
          initial framework.selectedRate framework.brokenPhase) :
    ∀ claim,
      framework.toBubbleTransitionCompletionContext initial
        |>.BubbleTransitionClaimHoldsAt
          (framework.bubbleTransitionModel initial) claim :=
  framework.toBubbleTransitionCompletionContext initial
    |>.established_obstruction_realizes_every_shared_claim established

/--
Journal p. 1221: the old-inflation calculation supplies noncompletion and its
side effect; unacceptability remains an explicit interpretation premise.
-/
theorem established_old_inflation_obstruction_and_unacceptability_realize_scoped_viability_failure
    (framework : NewInflationFramework T)
    {initial : T.InitialCondition}
    (established :
      framework.toBubbleTransitionCompletionContext initial
        |>.EstablishedBubbleCompletionObstructionAt
          initial framework.selectedRate framework.brokenPhase)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies framework.standardBubbleMechanism
        framework.selectedModel initial)
    (unacceptable :
      framework.unacceptable framework.selectedModel
        framework.incompleteTransitionConsequence) :
    framework.selectedViabilityContext.FailsViabilityAt
      framework.standardBubbleMechanism framework.selectedModel initial :=
  framework.toBubbleTransitionCompletionContext initial
    |>.established_obstruction_and_unacceptability_establish_scoped_viability_failure
      established admissible applies unacceptable

theorem bubble_transition_model_inputs_establish_theory_model_grounding
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (firstOrder :
      framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase)
    (enoughExpansion :
      framework.sufficientExpansionForCosmologicalPuzzles initial) :
    framework.toBubbleTransitionCompletionContext initial
      |>.TheoryModelGroundingAt
        (framework.toBubbleTransitionInterpretation initial)
        .standardBubbleFailureTheory .selectedOldInflationCosmology
        initial framework.selectedRate framework.brokenPhase := by
  apply
    framework.toBubbleTransitionCompletionContext initial
      |>.theory_model_inputs_establish_grounding
        (framework.toBubbleTransitionInterpretation initial)
  · exact
      framework.old_inflation_inputs_realize_shared_selected_bubble_setup
        initial firstOrder enoughExpansion
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim conclusion
    exact conclusion
  · intro _claim conclusion
    exact conclusion

theorem old_inflation_establishes_theory_model_grounded_bubble_obstruction
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (firstOrder :
      framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase)
    (enoughExpansion :
      framework.sufficientExpansionForCosmologicalPuzzles initial)
    (outpaced :
      framework.expansionDominatesBubbleProductionAndGrowth initial)
    (calculation : framework.OldInflationFailureCalculation initial) :
    framework.toBubbleTransitionCompletionContext initial
      |>.TheoryModelGroundedBubbleCompletionObstructionAt
        (framework.toBubbleTransitionInterpretation initial)
        .standardBubbleFailureTheory .selectedOldInflationCosmology
        initial framework.selectedRate framework.brokenPhase := by
  have established :=
    framework.old_inflation_realizes_shared_bubble_completion_obstruction
      initial firstOrder enoughExpansion outpaced calculation
  exact
    framework.toBubbleTransitionCompletionContext initial
      |>.established_obstruction_and_grounding_establish_grounded_obstruction
        (framework.toBubbleTransitionInterpretation initial)
        established
        (framework
          |>.bubble_transition_model_inputs_establish_theory_model_grounding
            initial firstOrder enoughExpansion)

theorem grounded_old_inflation_obstruction_transfers_every_shared_claim
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (grounded :
      framework.toBubbleTransitionCompletionContext initial
        |>.TheoryModelGroundedBubbleCompletionObstructionAt
          (framework.toBubbleTransitionInterpretation initial)
          .standardBubbleFailureTheory .selectedOldInflationCosmology
          initial framework.selectedRate framework.brokenPhase) :
    ∀ claim,
      (framework.toBubbleTransitionCompletionContext initial
        |>.toTheoryModelContext
          (framework.toBubbleTransitionInterpretation initial)
        |>.theoryEntails
          (bubbleTransitionTheoryAt
            AlbrechtSteinhardtBubbleTheory.standardBubbleFailureTheory
            (framework.bubbleTransitionModel initial))
          claim ()) ∧
        (framework.toBubbleTransitionCompletionContext initial
          |>.toTheoryModelContext
            (framework.toBubbleTransitionInterpretation initial)
          |>.trueIn
            (bubbleTransitionWorldAt
              AlbrechtSteinhardtBubbleWorld.selectedOldInflationCosmology
              (framework.bubbleTransitionModel initial))
            claim ()) :=
  framework.toBubbleTransitionCompletionContext initial
    |>.grounded_obstruction_transfers_all_claims_to_theory_and_world
      grounded

theorem steepest_descent_breakdown_opens_fluctuation_region_route
    (framework : NewInflationFramework T)
    (region : T.Region) (field : T.FieldValue)
    (setup : framework.ThermalPotentialSetup)
    (breakdown :
      framework.breakdownOccursBeforeTransitionCompletion
        framework.steepestDescentBreakdownTemperature)
    (calculation :
      framework.FluctuationRegimeCalculation region field) :
    framework.manyFluctuationPathsRelevantAt
        framework.steepestDescentBreakdownTemperature ∧
      framework.potentialBarrierNegligibleAt
        framework.steepestDescentBreakdownTemperature ∧
      framework.unstableEquilibriumNearSymmetricPhaseAt
        framework.steepestDescentBreakdownTemperature ∧
      framework.thermalFluctuationCreatesRegionAt
        region framework.steepestDescentBreakdownTemperature ∧
      framework.fieldApproximatelyConstantIn field region ∧
      framework.fieldMagnitudeOfTemperatureOrder field
        framework.steepestDescentBreakdownTemperature ∧
      framework.regionSizeOfInverseTemperatureOrder region
        framework.steepestDescentBreakdownTemperature ∧
      framework.SourceSteepestDescentBreakdownFormulaAt ∧
      framework.SourceThermalFluctuationScalingFormulaAt region field :=
  calculation setup breakdown

theorem established_fluctuation_region_retains_breakdown_and_thermal_scaling
    (framework : NewInflationFramework T)
    (region : T.Region) (field : T.FieldValue)
    (setup : framework.ThermalPotentialSetup)
    (breakdown :
      framework.breakdownOccursBeforeTransitionCompletion
        framework.steepestDescentBreakdownTemperature)
    (calculation : framework.FluctuationRegimeCalculation region field) :
    framework.SourceSteepestDescentBreakdownFormulaAt ∧
      framework.SourceThermalFluctuationScalingFormulaAt region field := by
  exact (calculation setup breakdown).2.2.2.2.2.2.2

theorem flat_potential_makes_fluctuation_region_expand_for_many_efoldings
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) (field : T.FieldValue)
    (constant : framework.fieldApproximatelyConstantIn field region)
    (motion :
      framework.fieldMovesTowardBrokenMinimum
        field framework.brokenPhase)
    (flat :
      framework.effectivePotentialExtremelyFlatAlongMotion
        framework.thermalPotential field framework.brokenPhase)
    (calculation :
      framework.SlowFieldExpansionCalculation initial region field) :
    framework.fieldEvolutionSlowIn region ∧
      framework.energyDensityApproximatelyConstantIn region ∧
      framework.exponentialExpansionContinuesIn region initial ∧
      framework.manyEFoldingsBeforeFieldChanges region initial ∧
      framework.SourceHubbleDragSlowFieldFormulaAt region ∧
      framework.SourceInflationaryEFoldingFormulaAt region :=
  calculation constant motion flat

theorem established_slow_expansion_retains_hubble_drag_and_efolding_formulas
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) (field : T.FieldValue)
    (constant : framework.fieldApproximatelyConstantIn field region)
    (motion :
      framework.fieldMovesTowardBrokenMinimum
        field framework.brokenPhase)
    (flat :
      framework.effectivePotentialExtremelyFlatAlongMotion
        framework.thermalPotential field framework.brokenPhase)
    (calculation :
      framework.SlowFieldExpansionCalculation initial region field) :
    framework.SourceHubbleDragSlowFieldFormulaAt region ∧
      framework.SourceInflationaryEFoldingFormulaAt region := by
  exact (calculation constant motion flat).2.2.2.2

theorem approximate_radius_calculation_places_observed_universe_in_one_region
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (initialSize :
      framework.regionSizeOfInverseTemperatureOrder region
        framework.steepestDescentBreakdownTemperature)
    (slow : framework.fieldEvolutionSlowIn region)
    (efoldings :
      framework.manyEFoldingsBeforeFieldChanges region initial)
    (calculation : framework.RegionSizeCalculation initial region) :
    framework.classicalFieldEvolutionUsedIn region ∧
      framework.scaleFactorDragIncludedIn region ∧
      framework.approximationUsedForRegion
        framework.flatSpaceApproximation region ∧
      framework.finalRegionRadiusCalculated region ∧
      framework.parameterTunedForObservedContainment
        framework.selectedModel ∧
      framework.curvatureCouplingBoundRequired framework.selectedModel ∧
      framework.regionContainsObservedUniverse region initial ∧
      framework.SourceObservedRegionRadiusFormulaAt region :=
  calculation initialSize slow efoldings

theorem established_observed_region_retains_exponential_radius_and_tuning
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (initialSize :
      framework.regionSizeOfInverseTemperatureOrder region
        framework.steepestDescentBreakdownTemperature)
    (slow : framework.fieldEvolutionSlowIn region)
    (efoldings :
      framework.manyEFoldingsBeforeFieldChanges region initial)
    (calculation : framework.RegionSizeCalculation initial region) :
    framework.regionContainsObservedUniverse region initial ∧
      framework.SourceObservedRegionRadiusFormulaAt region := by
  exact (calculation initialSize slow efoldings).2.2.2.2.2.2

/--
Raw source premises for journal pp. 1221-1223. The homogeneous fluctuation
region, slow exponential expansion, calculated observed-region containment,
and separate homogeneity/flatness interpretations remain explicit. The
relation stores no established shared patch, standard-bubble failure, or
deferred reheating/curvature conclusion.
-/
def albrechtSteinhardtInflationaryPatchDerivationObtains
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) :
    AlbrechtSteinhardtInflationaryPatchDerivation → Prop
  | .homogeneousFluctuationRegionExpansionAndProblemTransfer =>
      framework.admissibleInitial framework.selectedModel initial ∧
        framework.mechanismApplies
            framework.fluctuationExpansionMechanism
              framework.selectedModel initial ∧
          framework.fluctuationRegionHomogeneous region initial ∧
            framework.exponentialExpansionContinuesIn region initial ∧
              framework.regionContainsObservedUniverse region initial ∧
                framework.HomogeneityInterpretationBridge region initial ∧
                  framework.FlatnessInterpretationBridge region initial ∧
                    framework.homogeneityTarget ≠ framework.flatnessTarget

theorem paper_inputs_make_shared_inflationary_patch_route_applicable
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies
        framework.fluctuationExpansionMechanism
        framework.selectedModel initial)
    (homogeneous :
      framework.fluctuationRegionHomogeneous region initial)
    (expansion :
      framework.exponentialExpansionContinuesIn region initial)
    (coverage :
      framework.regionContainsObservedUniverse region initial)
    (homogeneityBridge :
      framework.HomogeneityInterpretationBridge region initial)
    (flatnessBridge :
      framework.FlatnessInterpretationBridge region initial) :
    framework.toInflationaryPatchContext initial region
      |>.PatchExpansionRouteApplicableAt
        (framework.inflationaryPatchModel initial region) := by
  let shared := framework.toInflationaryPatchContext initial region
  have sharedHomogeneity :
      (framework.inflationaryPatchModel initial region)
        |>.HomogeneityTransferBridge := by
    intro admissible' applies' homogeneous' expansion' coverage'
    exact
      homogeneityBridge admissible' applies' homogeneous'
        expansion' coverage'
  have sharedFlatness :
      (framework.inflationaryPatchModel initial region)
        |>.FlatnessTransferBridge := by
    intro admissible' applies' expansion'
    exact flatnessBridge admissible' applies' expansion'
  exact
    shared.setup_and_bridges_make_patch_route_applicable
      (framework
        |>.inflationary_patch_model_retains_paper_selected_data
          initial region)
      ⟨admissible, applies, homogeneous, expansion, coverage⟩
      sharedHomogeneity sharedFlatness

/--
The typed fluctuation-region source reconstructs the raw shared route rather
than storing an established patch endpoint.
-/
theorem
    albrecht_steinhardt_inflationary_patch_source_derivation_makes_shared_route_applicable
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region)
    (source :
      framework.albrechtSteinhardtInflationaryPatchDerivationObtains
        initial region
          .homogeneousFluctuationRegionExpansionAndProblemTransfer) :
    framework.toInflationaryPatchContext initial region
      |>.PatchExpansionRouteApplicableAt
        (framework.inflationaryPatchModel initial region) := by
  rcases source with
    ⟨admissible, applies, homogeneous, expansion, coverage,
      homogeneityBridge, flatnessBridge, _distinctTargets⟩
  exact
    framework
      |>.paper_inputs_make_shared_inflationary_patch_route_applicable
        initial region admissible applies homogeneous expansion coverage
          homogeneityBridge flatnessBridge

/--
The original homogeneous-fluctuation-region argument realizes the
source-sensitive shared explanation without consuming an established patch,
standard-bubble failure, or deferred calculation.
-/
theorem
    homogeneous_fluctuation_region_source_inputs_realize_source_structural_inflationary_patch_explanation
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region)
    (source :
      framework.albrechtSteinhardtInflationaryPatchDerivationObtains
        initial region
          .homogeneousFluctuationRegionExpansionAndProblemTransfer) :
    framework.toInflationaryPatchContext initial region
      |>.DirectSourceStructuralInflationaryPatchExplanationAt
        (framework.inflationaryPatchModel initial region)
        AlbrechtSteinhardtInflationaryPatchDerivation.homogeneousFluctuationRegionExpansionAndProblemTransfer
        (framework.albrechtSteinhardtInflationaryPatchDerivationObtains
          initial region) := by
  rcases source with
    ⟨admissible, applies, homogeneous, expansion, coverage,
      homogeneityBridge, flatnessBridge, distinctTargets⟩
  have sourceRealized :
      framework.albrechtSteinhardtInflationaryPatchDerivationObtains
        initial region
          .homogeneousFluctuationRegionExpansionAndProblemTransfer :=
    ⟨admissible, applies, homogeneous, expansion, coverage,
      homogeneityBridge, flatnessBridge, distinctTargets⟩
  have route :=
    framework
      |>.paper_inputs_make_shared_inflationary_patch_route_applicable
        initial region admissible applies homogeneous expansion coverage
          homogeneityBridge flatnessBridge
  have distinct :
      (framework.inflationaryPatchModel initial region).homogeneityTarget ≠
        (framework.inflationaryPatchModel initial region).flatnessTarget := by
    simpa [inflationaryPatchModel, toInflationaryPatchContext,
      InflationaryPatchContext.selectedCalculation,
      InflationaryPatchContext.calculationModelAt] using distinctTargets
  exact
    framework.toInflationaryPatchContext initial region
      |>.source_derivation_route_and_distinct_targets_realize_source_structural_inflationary_patch_explanation
        .homogeneousFluctuationRegionExpansionAndProblemTransfer
        (framework.albrechtSteinhardtInflationaryPatchDerivationObtains
          initial region)
        sourceRealized route distinct

theorem paper_bridges_realize_shared_inflationary_patch
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies
        framework.fluctuationExpansionMechanism
        framework.selectedModel initial)
    (homogeneous :
      framework.fluctuationRegionHomogeneous region initial)
    (expansion :
      framework.exponentialExpansionContinuesIn region initial)
    (coverage :
      framework.regionContainsObservedUniverse region initial)
    (homogeneityBridge :
      framework.HomogeneityInterpretationBridge region initial)
    (flatnessBridge :
      framework.FlatnessInterpretationBridge region initial)
    (distinctTargets :
      framework.homogeneityTarget ≠ framework.flatnessTarget) :
    framework.toInflationaryPatchContext initial region
      |>.EstablishedInflationaryPatchAt
        (framework.inflationaryPatchModel initial region) := by
  let shared := framework.toInflationaryPatchContext initial region
  have applicable :
      shared.PatchExpansionRouteApplicableAt
        (framework.inflationaryPatchModel initial region) :=
    framework
      |>.paper_inputs_make_shared_inflationary_patch_route_applicable
        initial region admissible applies homogeneous expansion coverage
          homogeneityBridge flatnessBridge
  apply shared.applicable_patch_route_establishes_both_targets applicable
  simpa [inflationaryPatchModel, toInflationaryPatchContext,
    InflationaryPatchContext.selectedCalculation,
    InflationaryPatchContext.calculationModelAt] using distinctTargets

/--
Journal pp. 1221-1223: the expanded homogeneous fluctuation region solves
homogeneity and flatness as two distinct cosmological targets.
-/
theorem
    paper_bridges_exhibit_nonvacuous_shared_inflationary_patch
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies
        framework.fluctuationExpansionMechanism
        framework.selectedModel initial)
    (homogeneous :
      framework.fluctuationRegionHomogeneous region initial)
    (expansion :
      framework.exponentialExpansionContinuesIn region initial)
    (coverage :
      framework.regionContainsObservedUniverse region initial)
    (homogeneityBridge :
      framework.HomogeneityInterpretationBridge region initial)
    (flatnessBridge :
      framework.FlatnessInterpretationBridge region initial)
    (distinctTargets :
      framework.homogeneityTarget ≠ framework.flatnessTarget) :
    (framework.inflationaryPatchModel initial region)
      |>.NonvacuousInflationaryPatchAt := by
  apply
    framework.toInflationaryPatchContext initial region
      |>.established_patch_exhibits_nonvacuous_inflationary_patch
        (framework
          |>.paper_bridges_realize_shared_inflationary_patch
            initial region admissible applies homogeneous expansion coverage
              homogeneityBridge flatnessBridge distinctTargets)

/--
The replacement comparison independently retains unequal mechanisms, the
failed standard first-order transition, the actual homogeneous fluctuation
region, and both cosmological target-interpretation bridges.
-/
def albrechtSteinhardtInflationBubbleHandoffDerivationObtains
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) :
    AlbrechtSteinhardtInflationBubbleHandoffDerivation -> Prop
  | .homogeneousFluctuationReplacesFailedStandardBubble =>
      framework.fluctuationExpansionMechanism ≠
          framework.standardBubbleMechanism ∧
        framework.firstOrderTransition
            framework.symmetricPhase framework.brokenPhase ∧
          framework.sufficientExpansionForCosmologicalPuzzles initial ∧
            framework.expansionDominatesBubbleProductionAndGrowth initial ∧
              framework.OldInflationFailureCalculation initial ∧
                framework.fluctuationRegionHomogeneous region initial ∧
                  framework.exponentialExpansionContinuesIn region initial ∧
                    framework.regionContainsObservedUniverse region initial ∧
                      framework.HomogeneityInterpretationBridge
                          region initial ∧
                        framework.FlatnessInterpretationBridge
                          region initial

/--
The successful fluctuation-region mechanism replaces the standard-bubble
mechanism whose first-order transition fails. Actual inequality between the
two mechanisms remains a separately supplied source interpretation.
-/
def selectedReplacementInflationBubbleHandoff
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region) :
    InflationaryPatchBubbleObstructionHandoff
      T.Model T.InitialCondition T.Target T.Mechanism T.Region
        T.Rate T.Phase T.Consequence where
  patchCalculation := framework.inflationaryPatchModel initial region
  bubbleCalculation := framework.bubbleTransitionModel initial
  mechanismRelation := .replacementMechanism
  paperLocalExpansionObstructionCalculationAt := fun patch bubble relation =>
    relation = .replacementMechanism /\
      patch.region = region /\
        bubble.regime = framework.selectedRate /\
          bubble.phase = framework.brokenPhase /\
            framework.firstOrderTransition
                framework.symmetricPhase framework.brokenPhase /\
              framework.sufficientExpansionForCosmologicalPuzzles initial /\
                framework.expansionDominatesBubbleProductionAndGrowth
                    initial /\
                  framework.OldInflationFailureCalculation initial /\
                    framework.fluctuationRegionHomogeneous region initial /\
                      framework.exponentialExpansionContinuesIn
                          region initial /\
                        framework.regionContainsObservedUniverse
                            region initial /\
                          framework.HomogeneityInterpretationBridge
                              region initial /\
                            framework.FlatnessInterpretationBridge
                              region initial

/--
The source's expanded homogeneous fluctuation region coexists with failure
of the distinct old standard-bubble mechanism. No reheating, baryogenesis,
completed new transition, or global viability is inferred.
-/
theorem fluctuation_patch_and_old_bubbles_realize_composed_inflation_comparison
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies framework.fluctuationExpansionMechanism
        framework.selectedModel initial)
    (homogeneous :
      framework.fluctuationRegionHomogeneous region initial)
    (expansion :
      framework.exponentialExpansionContinuesIn region initial)
    (coverage :
      framework.regionContainsObservedUniverse region initial)
    (homogeneityBridge :
      framework.HomogeneityInterpretationBridge region initial)
    (flatnessBridge :
      framework.FlatnessInterpretationBridge region initial)
    (distinctTargets :
      framework.homogeneityTarget ≠ framework.flatnessTarget)
    (distinctMechanisms :
      framework.fluctuationExpansionMechanism ≠
        framework.standardBubbleMechanism)
    (firstOrder :
      framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase)
    (enoughExpansion :
      framework.sufficientExpansionForCosmologicalPuzzles initial)
    (outpaced :
      framework.expansionDominatesBubbleProductionAndGrowth initial)
    (failureCalculation :
      framework.OldInflationFailureCalculation initial) :
    (framework.selectedReplacementInflationBubbleHandoff initial region)
      |>.NonvacuousInflationaryPatchBubbleObstructionAt := by
  apply
    InflationaryPatchBubbleObstructionHandoff.inflationary_patch_handoff_and_bubble_obstruction_realize_composition
      (framework.selectedReplacementInflationBubbleHandoff initial region)
  · exact
      framework.paper_bridges_exhibit_nonvacuous_shared_inflationary_patch
        initial region admissible applies homogeneous expansion coverage
          homogeneityBridge flatnessBridge distinctTargets
  · refine ⟨⟨rfl, rfl, distinctMechanisms⟩, ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, firstOrder, enoughExpansion, outpaced,
      failureCalculation, homogeneous, expansion, coverage, homogeneityBridge,
      flatnessBridge⟩
  · exact
      framework.old_inflation_exhibits_nonvacuous_shared_bubble_completion_obstruction
        initial firstOrder enoughExpansion outpaced failureCalculation

/--
The paper's successful fluctuation-region mechanism and failed old
first-order mechanism remain independently sourced and provably distinct.
-/
theorem
    fluctuation_patch_and_old_bubbles_realize_source_sensitive_composed_inflation_comparison
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies framework.fluctuationExpansionMechanism
        framework.selectedModel initial)
    (homogeneous :
      framework.fluctuationRegionHomogeneous region initial)
    (expansion :
      framework.exponentialExpansionContinuesIn region initial)
    (coverage :
      framework.regionContainsObservedUniverse region initial)
    (homogeneityBridge :
      framework.HomogeneityInterpretationBridge region initial)
    (flatnessBridge :
      framework.FlatnessInterpretationBridge region initial)
    (distinctTargets :
      framework.homogeneityTarget ≠ framework.flatnessTarget)
    (distinctMechanisms :
      framework.fluctuationExpansionMechanism ≠
        framework.standardBubbleMechanism)
    (firstOrder :
      framework.firstOrderTransition
        framework.symmetricPhase framework.brokenPhase)
    (enoughExpansion :
      framework.sufficientExpansionForCosmologicalPuzzles initial)
    (outpaced :
      framework.expansionDominatesBubbleProductionAndGrowth initial)
    (failureCalculation :
      framework.OldInflationFailureCalculation initial) :
    (framework.selectedReplacementInflationBubbleHandoff initial region)
      |>.SourceSensitiveInflationaryPatchBubbleObstructionAt
        (framework.toInflationaryPatchContext initial region)
          (framework.toBubbleTransitionCompletionContext initial)
            .homogeneousFluctuationRegionExpansionAndProblemTransfer
              (framework.albrechtSteinhardtInflationaryPatchDerivationObtains
                initial region)
              .standardBubbleFailureUnderSufficientExpansion
                (framework.albrechtSteinhardtBubbleCompletionDerivationObtains
                  initial)
                .homogeneousFluctuationReplacesFailedStandardBubble
                  (framework
                    |>.albrechtSteinhardtInflationBubbleHandoffDerivationObtains
                      initial region) := by
  let handoff :=
    framework.selectedReplacementInflationBubbleHandoff initial region
  apply
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_patch_bubble_composition
        (framework.toInflationaryPatchContext initial region)
          (framework.toBubbleTransitionCompletionContext initial)
  · exact
      framework
        |>.fluctuation_patch_and_old_bubbles_realize_composed_inflation_comparison
          initial region admissible applies homogeneous expansion coverage
            homogeneityBridge flatnessBridge distinctTargets
              distinctMechanisms firstOrder enoughExpansion outpaced
                failureCalculation
  · exact
      framework.inflationary_patch_model_retains_paper_selected_data
        initial region
  · exact framework.bubble_transition_model_retains_paper_selected_data initial
  · exact
      framework
        |>.homogeneous_fluctuation_region_source_inputs_realize_source_structural_inflationary_patch_explanation
          initial region
            ⟨admissible, applies, homogeneous, expansion, coverage,
              homogeneityBridge, flatnessBridge, distinctTargets⟩
  · exact
      framework
        |>.old_inflation_source_inputs_realize_source_structural_bubble_completion_obstruction_explanation
          initial ⟨firstOrder, enoughExpansion, outpaced, failureCalculation⟩
  · exact
      ⟨distinctMechanisms, firstOrder, enoughExpansion, outpaced,
        failureCalculation, homogeneous, expansion, coverage,
          homogeneityBridge, flatnessBridge⟩

theorem established_fluctuation_patch_realizes_every_shared_claim
    (framework : NewInflationFramework T)
    {initial : T.InitialCondition} {region : T.Region}
    (established :
      framework.toInflationaryPatchContext initial region
        |>.EstablishedInflationaryPatchAt
          (framework.inflationaryPatchModel initial region)) :
    ∀ claim,
      (framework.toInflationaryPatchContext initial region)
        |>.InflationaryPatchClaimHoldsAt
        (framework.inflationaryPatchModel initial region)
        claim :=
  framework.toInflationaryPatchContext initial region
    |>.established_patch_realizes_every_shared_claim established

/-- Journal p. 1223: one expanded fluctuation region gives a scoped solution. -/
theorem established_fluctuation_patch_realizes_scoped_solution
    (framework : NewInflationFramework T)
    {initial : T.InitialCondition} {region : T.Region}
    (established :
      framework.toInflationaryPatchContext initial region
        |>.EstablishedInflationaryPatchAt
          (framework.inflationaryPatchModel initial region)) :
    framework.selectedSolutionContext.SolvesAt
      framework.fluctuationExpansionMechanism framework.selectedModel initial
        framework.InflationTargets := by
  simpa [InflationTargets, InflationaryPatchContext.SelectedTargets] using
    (framework.toInflationaryPatchContext initial region
      |>.established_patch_realizes_scoped_solution established)

/--
Journal pp. 1221 and 1223: retain the standard-bubble failure and fluctuation-
expansion solution under their separately selected mechanism roles.
-/
theorem fluctuation_patch_solution_and_standard_bubble_failure_retain_selected_mechanisms
    (framework : NewInflationFramework T)
    {initial : T.InitialCondition} {region : T.Region}
    (patch :
      framework.toInflationaryPatchContext initial region
        |>.EstablishedInflationaryPatchAt
          (framework.inflationaryPatchModel initial region))
    (obstruction :
      framework.toBubbleTransitionCompletionContext initial
        |>.EstablishedBubbleCompletionObstructionAt
          initial framework.selectedRate framework.brokenPhase)
    (standardBubbleApplies :
      framework.mechanismApplies framework.standardBubbleMechanism
        framework.selectedModel initial)
    (unacceptable :
      framework.unacceptable framework.selectedModel
        framework.incompleteTransitionConsequence) :
    framework.selectedSolutionContext.SolvesAt
        framework.fluctuationExpansionMechanism framework.selectedModel
          initial framework.InflationTargets ∧
      framework.selectedViabilityContext.FailsViabilityAt
        framework.standardBubbleMechanism framework.selectedModel initial := by
  have solution :=
    framework.established_fluctuation_patch_realizes_scoped_solution patch
  exact
    ⟨solution,
      framework
        |>.established_old_inflation_obstruction_and_unacceptability_realize_scoped_viability_failure
          obstruction solution.1 standardBubbleApplies unacceptable⟩

/--
The exact fluctuation-region model, its selected admissible homogeneous setup,
and its theory/world roles establish grounding without assuming expansion,
coverage, either transfer bridge, or either produced target.
-/
theorem fluctuation_inputs_realize_selected_inflationary_patch_setup
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies
        framework.fluctuationExpansionMechanism
          framework.selectedModel initial)
    (homogeneous : framework.fluctuationRegionHomogeneous region initial)
    (distinctTargets :
      framework.homogeneityTarget ≠ framework.flatnessTarget) :
    (framework.toInflationaryPatchContext initial region)
      |>.SelectedInflationaryPatchSetupAt
        (framework.inflationaryPatchModel initial region) :=
  ⟨framework.inflationary_patch_model_retains_paper_selected_data
      initial region,
    admissible, applies, homogeneous,
    by
      simpa [inflationaryPatchModel, toInflationaryPatchContext,
        InflationaryPatchContext.selectedCalculation,
        InflationaryPatchContext.calculationModelAt] using distinctTargets⟩

theorem inflationary_patch_model_inputs_establish_theory_model_grounding
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies
        framework.fluctuationExpansionMechanism
          framework.selectedModel initial)
    (homogeneous : framework.fluctuationRegionHomogeneous region initial)
    (distinctTargets :
      framework.homogeneityTarget ≠ framework.flatnessTarget) :
    (framework.toInflationaryPatchContext initial region).TheoryModelGroundingAt
      (framework.toInflationaryPatchInterpretation initial region)
        .fluctuationRegionInflationTheory
          .selectedExpandedFluctuationRegion
            (framework.inflationaryPatchModel initial region) := by
  let calculation := framework.inflationaryPatchModel initial region
  have theoryUse :
      framework.toInflationaryPatchInterpretation initial region
        |>.theoryUsesInflationaryPatchModel
          .fluctuationRegionInflationTheory calculation :=
    ⟨rfl, rfl⟩
  have represents :
      framework.toInflationaryPatchInterpretation initial region
        |>.inflationaryPatchModelRepresentsWorld
          calculation .selectedExpandedFluctuationRegion :=
    ⟨rfl, rfl⟩
  apply
    framework.toInflationaryPatchContext initial region
      |>.theory_model_inputs_establish_grounding
        (framework.toInflationaryPatchInterpretation initial region)
        (framework
          |>.fluctuation_inputs_realize_selected_inflationary_patch_setup
            initial region admissible applies homogeneous distinctTargets)
        theoryUse represents
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem paper_bridges_establish_theory_model_grounded_inflationary_patch
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies
        framework.fluctuationExpansionMechanism
        framework.selectedModel initial)
    (homogeneous :
      framework.fluctuationRegionHomogeneous region initial)
    (expansion :
      framework.exponentialExpansionContinuesIn region initial)
    (coverage :
      framework.regionContainsObservedUniverse region initial)
    (homogeneityBridge :
      framework.HomogeneityInterpretationBridge region initial)
    (flatnessBridge :
      framework.FlatnessInterpretationBridge region initial)
    (distinctTargets :
      framework.homogeneityTarget ≠ framework.flatnessTarget) :
    framework.toInflationaryPatchContext initial region
      |>.TheoryModelGroundedInflationaryPatchAt
        (framework.toInflationaryPatchInterpretation initial region)
          .fluctuationRegionInflationTheory
            .selectedExpandedFluctuationRegion
              (framework.inflationaryPatchModel initial region) := by
  have established :=
    framework.paper_bridges_realize_shared_inflationary_patch
      initial region admissible applies homogeneous expansion coverage
        homogeneityBridge flatnessBridge distinctTargets
  exact
    framework.toInflationaryPatchContext initial region
      |>.established_patch_and_grounding_establish_grounded_patch
        (framework.toInflationaryPatchInterpretation initial region)
        established
          (framework
            |>.inflationary_patch_model_inputs_establish_theory_model_grounding
              initial region admissible applies homogeneous distinctTargets)

theorem grounded_fluctuation_patch_transfers_every_shared_claim
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies
        framework.fluctuationExpansionMechanism
        framework.selectedModel initial)
    (homogeneous :
      framework.fluctuationRegionHomogeneous region initial)
    (expansion :
      framework.exponentialExpansionContinuesIn region initial)
    (coverage :
      framework.regionContainsObservedUniverse region initial)
    (homogeneityBridge :
      framework.HomogeneityInterpretationBridge region initial)
    (flatnessBridge :
      framework.FlatnessInterpretationBridge region initial)
    (distinctTargets :
      framework.homogeneityTarget ≠ framework.flatnessTarget)
    (claim : InflationaryPatchClaim) :
    ((framework.toInflationaryPatchContext initial region)
      |>.toTheoryModelContext
        (framework.toInflationaryPatchInterpretation initial region)).theoryEntails
        (inflationaryPatchTheoryAt
          AlbrechtSteinhardtInflationaryTheory.fluctuationRegionInflationTheory
          (framework.inflationaryPatchModel initial region))
        claim () ∧
      ((framework.toInflationaryPatchContext initial region)
        |>.toTheoryModelContext
          (framework.toInflationaryPatchInterpretation initial region)).trueIn
          (inflationaryPatchWorldAt
            AlbrechtSteinhardtInflationaryWorld.selectedExpandedFluctuationRegion
            (framework.inflationaryPatchModel initial region))
          claim () := by
  have grounded :=
    framework
      |>.paper_bridges_establish_theory_model_grounded_inflationary_patch
        initial region admissible applies homogeneous expansion coverage
          homogeneityBridge flatnessBridge distinctTargets
  exact
    framework.toInflationaryPatchContext initial region
      |>.grounded_patch_transfers_all_patch_claims_to_theory_and_world
        grounded claim

theorem expanded_fluctuation_region_yields_scoped_cosmological_conclusions
    (framework : NewInflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) (field : T.FieldValue)
    (admissible :
      framework.admissibleInitial framework.selectedModel initial)
    (applies :
      framework.mechanismApplies
        framework.fluctuationExpansionMechanism
        framework.selectedModel initial)
    (constant : framework.fieldApproximatelyConstantIn field region)
    (expansion :
      framework.exponentialExpansionContinuesIn region initial)
    (coverage :
      framework.regionContainsObservedUniverse region initial)
    (consequences :
      framework.CosmologicalConsequencesCalculation
        initial region field)
    (homogeneityBridge :
      framework.HomogeneityInterpretationBridge region initial)
    (flatnessBridge :
      framework.FlatnessInterpretationBridge region initial)
    (distinctTargets :
      framework.homogeneityTarget ≠ framework.flatnessTarget) :
    framework.mechanismProduces
        framework.fluctuationExpansionMechanism
        framework.selectedModel initial framework.homogeneityTarget ∧
      framework.mechanismProduces
        framework.fluctuationExpansionMechanism
        framework.selectedModel initial framework.flatnessTarget ∧
      ¬framework.nonthermalMonopolesExpectedInObservedRegion
        framework.selectedMonopole region ∧
      framework.thermalMonopolesPossibleInObservedRegion
        framework.selectedMonopole region ∧
      framework.domainWallSeparationExceedsObservedRegion
        framework.selectedDomainWall region ∧
      framework.scalarPotentialEnergyConvertedToThermalEnergy region ∧
      framework.sizableEntropyDensityProducedIn region := by
  have physical := consequences constant coverage
  have established :=
    framework.paper_bridges_realize_shared_inflationary_patch
      initial region admissible applies physical.1 expansion coverage
        homogeneityBridge flatnessBridge distinctTargets
  have targets :=
    framework.toInflationaryPatchContext initial region
      |>.established_patch_produces_homogeneity_and_flatness established
  exact
    ⟨targets.1, targets.2, physical.2.2.1, physical.2.2.2.1,
      physical.2.2.2.2.1, physical.2.2.2.2.2.1,
      physical.2.2.2.2.2.2⟩

theorem flat_space_result_preserves_deferred_curvature_and_reheating_obligations
    (framework : NewInflationFramework T)
    (region : T.Region)
    (assessment : framework.DeferredPhysicsAssessment region) :
    framework.approximationUsedForRegion
        framework.flatSpaceApproximation region ∧
      ¬framework.curvatureEffectsIncludedInCalculation region ∧
      ¬framework.thermalEquilibriumEvolutionAnalyzed region ∧
      ¬framework.baryonAsymmetryProductionAnalyzed region ∧
      framework.fullerAnalysisDeferred region :=
  assessment

namespace Countermodels

structure ReducedOldInflationExitReadout where
  achievedExpansionOrders : Nat
  requiredExpansionOrders : Nat
  convertedVolumeUnits : Nat
  totalVolumeUnits : Nat

def ReducedOldInflationExitReadout.HasSufficientExpansion
    (readout : ReducedOldInflationExitReadout) : Prop :=
  0 < readout.requiredExpansionOrders ∧
    readout.requiredExpansionOrders ≤ readout.achievedExpansionOrders

def ReducedOldInflationExitReadout.TransitionCompletes
    (readout : ReducedOldInflationExitReadout) : Prop :=
  0 < readout.totalVolumeUnits ∧
    readout.convertedVolumeUnits = readout.totalVolumeUnits

def outpacedBubbleGrowth : ReducedOldInflationExitReadout where
  achievedExpansionOrders := 28
  requiredExpansionOrders := 28
  convertedVolumeUnits := 1
  totalVolumeUnits := 100

theorem exponential_expansion_does_not_imply_transition_completion :
    outpacedBubbleGrowth.HasSufficientExpansion ∧
      ¬outpacedBubbleGrowth.TransitionCompletes := by
  simp [ReducedOldInflationExitReadout.HasSufficientExpansion,
    ReducedOldInflationExitReadout.TransitionCompletes,
    outpacedBubbleGrowth]

structure ReducedFluctuationEvolutionReadout where
  barrierFreeEnergyOverTemperature : Nat
  steepestDescentTrustThreshold : Nat
  fieldEvolutionTimeUnits : Nat
  expansionTimeUnits : Nat

def ReducedFluctuationEvolutionReadout.SteepestDescentBreaksDown
    (readout : ReducedFluctuationEvolutionReadout) : Prop :=
  0 < readout.steepestDescentTrustThreshold ∧
    readout.barrierFreeEnergyOverTemperature ≤
      readout.steepestDescentTrustThreshold

def ReducedFluctuationEvolutionReadout.FieldEvolutionIsSlow
    (readout : ReducedFluctuationEvolutionReadout) : Prop :=
  readout.expansionTimeUnits < readout.fieldEvolutionTimeUnits

def rapidPostBarrierEvolution : ReducedFluctuationEvolutionReadout where
  barrierFreeEnergyOverTemperature := 1
  steepestDescentTrustThreshold := 1
  fieldEvolutionTimeUnits := 1
  expansionTimeUnits := 10

theorem steepest_descent_breakdown_does_not_imply_slow_field_evolution :
    rapidPostBarrierEvolution.SteepestDescentBreaksDown ∧
      ¬rapidPostBarrierEvolution.FieldEvolutionIsSlow := by
  simp [ReducedFluctuationEvolutionReadout.SteepestDescentBreaksDown,
    ReducedFluctuationEvolutionReadout.FieldEvolutionIsSlow,
    rapidPostBarrierEvolution]

structure ReducedThermalPotentialReadout where
  gaugeCouplingValue : Real
  symmetryBreakingScaleValue : Real
  potentialCoefficientAValue : Real
  potentialCoefficientBValue : Real
  temperatureValue : Real
  fieldMagnitudeValue : Real
  thermalIntegralValue : Real
  potentialValue : Real

def ReducedThermalPotentialReadout.HasFiniteTemperaturePotentialData
    (readout : ReducedThermalPotentialReadout) : Prop :=
  0 < readout.gaugeCouplingValue ∧
    0 < readout.symmetryBreakingScaleValue ∧
      0 < readout.temperatureValue ∧
        0 ≤ readout.fieldMagnitudeValue

noncomputable def ReducedThermalPotentialReadout.RetainsEquationOne
    (readout : ReducedThermalPotentialReadout) : Prop :=
  readout.potentialValue =
    (2 * readout.potentialCoefficientAValue -
        readout.potentialCoefficientBValue) *
        readout.symmetryBreakingScaleValue ^ 2 *
        readout.fieldMagnitudeValue ^ 2 -
      readout.potentialCoefficientAValue * readout.fieldMagnitudeValue ^ 4 +
      readout.potentialCoefficientBValue * readout.fieldMagnitudeValue ^ 4 *
        Real.log
          (readout.fieldMagnitudeValue ^ 2 /
            readout.symmetryBreakingScaleValue ^ 2) +
      18 * (readout.temperatureValue ^ 4 / Real.pi ^ 2) *
        readout.thermalIntegralValue

noncomputable def wrongThermalPotentialValue :
    ReducedThermalPotentialReadout where
  gaugeCouplingValue := 1
  symmetryBreakingScaleValue := 1
  potentialCoefficientAValue := 1
  potentialCoefficientBValue := 2
  temperatureValue := 1
  fieldMagnitudeValue := 1
  thermalIntegralValue := 0
  potentialValue := 0

theorem named_finite_temperature_potential_does_not_supply_equation_one :
    wrongThermalPotentialValue.HasFiniteTemperaturePotentialData ∧
      ¬wrongThermalPotentialValue.RetainsEquationOne := by
  norm_num [ReducedThermalPotentialReadout.HasFiniteTemperaturePotentialData,
    ReducedThermalPotentialReadout.RetainsEquationOne,
    wrongThermalPotentialValue]

structure ReducedVacuumExpansionReadout where
  planckMassValue : Real
  gutTemperatureValue : Real
  falseVacuumEnergyDensityValue : Real
  scaleFactorValue : Real
  scaleFactorDerivativeValue : Real

def ReducedVacuumExpansionReadout.HasVacuumExpansionData
    (readout : ReducedVacuumExpansionReadout) : Prop :=
  0 < readout.planckMassValue ∧
    0 < readout.gutTemperatureValue ∧
      0 < readout.falseVacuumEnergyDensityValue ∧
        0 < readout.scaleFactorValue ∧
          0 < readout.scaleFactorDerivativeValue

noncomputable def ReducedVacuumExpansionReadout.RetainsEquationTwo
    (readout : ReducedVacuumExpansionReadout) : Prop :=
  (readout.scaleFactorDerivativeValue / readout.scaleFactorValue) ^ 2 =
    8 * Real.pi / (3 * readout.planckMassValue ^ 2) *
      readout.falseVacuumEnergyDensityValue

noncomputable def expandingWithWrongVacuumRate :
    ReducedVacuumExpansionReadout where
  planckMassValue := 1
  gutTemperatureValue := 1
  falseVacuumEnergyDensityValue := 1
  scaleFactorValue := 1
  scaleFactorDerivativeValue := 1

theorem named_vacuum_expansion_does_not_supply_equation_two :
    expandingWithWrongVacuumRate.HasVacuumExpansionData ∧
      ¬expandingWithWrongVacuumRate.RetainsEquationTwo := by
  constructor
  · norm_num [ReducedVacuumExpansionReadout.HasVacuumExpansionData,
      expandingWithWrongVacuumRate]
  · intro equation
    have piLowerBound : 3 < Real.pi := Real.pi_gt_three
    norm_num [ReducedVacuumExpansionReadout.RetainsEquationTwo,
      expandingWithWrongVacuumRate] at equation
    linarith

structure ReducedInflationPatchReadout where
  efoldingCount : Nat
  requiredEfoldingCount : Nat
  initialFluctuationRadiusUnits : Nat
  expandedFluctuationRadiusUnits : Nat
  observedRegionRadiusUnits : Nat
  curvatureDeviationUnits : Nat
  allowedCurvatureDeviationUnits : Nat

def ReducedInflationPatchReadout.HasManyEfoldings
    (readout : ReducedInflationPatchReadout) : Prop :=
  0 < readout.initialFluctuationRadiusUnits ∧
    readout.requiredEfoldingCount ≤ readout.efoldingCount

def ReducedInflationPatchReadout.ContainsObservedRegion
    (readout : ReducedInflationPatchReadout) : Prop :=
  readout.observedRegionRadiusUnits ≤
    readout.expandedFluctuationRadiusUnits

def ReducedInflationPatchReadout.ProducesFlatness
    (readout : ReducedInflationPatchReadout) : Prop :=
  readout.curvatureDeviationUnits ≤
    readout.allowedCurvatureDeviationUnits

def insufficientFluctuationRadius : ReducedInflationPatchReadout where
  efoldingCount := 60
  requiredEfoldingCount := 60
  initialFluctuationRadiusUnits := 1
  expandedFluctuationRadiusUnits := 10
  observedRegionRadiusUnits := 100
  curvatureDeviationUnits := 0
  allowedCurvatureDeviationUnits := 1

theorem many_efoldings_do_not_imply_observed_region_containment :
    insufficientFluctuationRadius.HasManyEfoldings ∧
      ¬insufficientFluctuationRadius.ContainsObservedRegion := by
  simp [ReducedInflationPatchReadout.HasManyEfoldings,
    ReducedInflationPatchReadout.ContainsObservedRegion,
    insufficientFluctuationRadius]

def containedButCurvedPatch : ReducedInflationPatchReadout where
  efoldingCount := 60
  requiredEfoldingCount := 60
  initialFluctuationRadiusUnits := 1
  expandedFluctuationRadiusUnits := 100
  observedRegionRadiusUnits := 10
  curvatureDeviationUnits := 2
  allowedCurvatureDeviationUnits := 1

theorem observed_region_containment_does_not_by_itself_establish_flatness :
    containedButCurvedPatch.ContainsObservedRegion ∧
      ¬containedButCurvedPatch.ProducesFlatness := by
  simp [ReducedInflationPatchReadout.ContainsObservedRegion,
    ReducedInflationPatchReadout.ProducesFlatness,
    containedButCurvedPatch]

structure ReducedDeferredCosmologyReadout where
  expandedFluctuationRadiusUnits : Nat
  observedRegionRadiusUnits : Nat
  curvatureDeviationUnits : Nat
  allowedCurvatureDeviationUnits : Nat
  analyzedThermalizationChannels : Nat
  analyzedBaryogenesisChannels : Nat

def ReducedDeferredCosmologyReadout.SolvesSelectedTargets
    (readout : ReducedDeferredCosmologyReadout) : Prop :=
  readout.observedRegionRadiusUnits ≤
      readout.expandedFluctuationRadiusUnits ∧
    readout.curvatureDeviationUnits ≤
      readout.allowedCurvatureDeviationUnits

def ReducedDeferredCosmologyReadout.ThermalizationAnalyzed
    (readout : ReducedDeferredCosmologyReadout) : Prop :=
  0 < readout.analyzedThermalizationChannels

def ReducedDeferredCosmologyReadout.BaryogenesisAnalyzed
    (readout : ReducedDeferredCosmologyReadout) : Prop :=
  0 < readout.analyzedBaryogenesisChannels

def unresolvedPostInflationPhysics : ReducedDeferredCosmologyReadout where
  expandedFluctuationRadiusUnits := 100
  observedRegionRadiusUnits := 10
  curvatureDeviationUnits := 0
  allowedCurvatureDeviationUnits := 1
  analyzedThermalizationChannels := 0
  analyzedBaryogenesisChannels := 0

theorem solving_selected_targets_does_not_complete_deferred_calculations :
    unresolvedPostInflationPhysics.SolvesSelectedTargets ∧
      ¬unresolvedPostInflationPhysics.ThermalizationAnalyzed ∧
      ¬unresolvedPostInflationPhysics.BaryogenesisAnalyzed := by
  simp [ReducedDeferredCosmologyReadout.SolvesSelectedTargets,
    ReducedDeferredCosmologyReadout.ThermalizationAnalyzed,
    ReducedDeferredCosmologyReadout.BaryogenesisAnalyzed,
    unresolvedPostInflationPhysics]

end Countermodels

end NewInflationFramework

end PhysicsLogic.Papers.AlbrechtSteinhardt1982
