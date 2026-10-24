import PhysicsLogic.Framework.ThresholdedCollapseAbundance
import PhysicsLogic.Framework.StochasticStatePrediction
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Bond, Cole, Efstathiou, and Kaiser 1991

This module parses *Excursion Set Mass Functions for Hierarchical Gaussian
Fluctuations*. It separates:

* the hierarchy of smoothed Gaussian density fields and collapse threshold;
* the exact sharp `k`-space Markov first-upcrossing calculation;
* the non-Markovian numerical and bounded treatment of general filters;
* mean mass-function agreement from particle-by-particle halo identification;
* the two-barrier merger and constrained-region extension;
* the paper's explicit low-mass, rare-object, calibration, and galaxy-scope
  limitations.

Continuum path, reflection, Gaussian-tail differentiation, Langevin,
simulation, and halo-calibration inputs remain explicit paper-local
hypotheses. Selected Gaussian density calculus is checked below.
The shared abundance framework
captures only the route from a raw threshold count, through a separate
missing-mass accounting calculation, to a normalized differential spectrum.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991

open PhysicsLogic.Framework

universe u

structure ExcursionSetTypes where
  World : Type u
  Background : Type u
  Field : Type u
  Filter : Type u
  Scale : Type u
  ResolutionHistory : Type u
  Threshold : Type u
  Trajectory : Type u
  Spectrum : Type u
  Fraction : Type u
  Simulation : Type u
  Catalog : Type u
  Environment : Type u
  Epoch : Type u
  Calibration : Type u
  Regime : Type u
  RelativeError : Type u

/-- The sharp-`k` absorbing-barrier first-crossing source derivation. -/
inductive BondExcursionSetAbundanceDerivation where
  | sharpKAbsorbingBarrierFirstCrossingMassSpectrum

/--
Journal pp. 445-446, equations (3.1), (3.3), (3.5)-(3.7). Angular
integrals, Gaussian-process constructions, and derivatives remain imported
calculations, while their selected physical values and the two different
probability distributions are retained explicitly.
-/
structure SharpKFirstPassageReadout where
  collapseBarrierValue : Real
  varianceValue : Real
  varianceIncrementValue : Real
  incrementMeanValue : Real
  incrementVarianceValue : Real
  previousFieldIncrementCovarianceValue : Real
  unrestrictedDensityValueAt : Real -> Real
  survivingDensityValueAt : Real -> Real
  varianceDerivativeOfSurvivingDensityValueAt : Real -> Real
  secondFieldDerivativeOfSurvivingDensityValueAt : Real -> Real
  survivingDensityIntegralValue : Real
  rawGaussianTailFractionValue : Real
  reflectedPriorCrossingFractionValue : Real
  absorbedFirstCrossingFractionValue : Real
  selectedWaveNumberValue : Real
  distinctWaveNumberValue : Real
  selectedSeparationValue : Real
  logarithmicWaveNumberFieldDerivativeValue : Real
  stochasticForceValue : Real
  stochasticForceMeanValue : Real
  distinctWaveNumberDeltaValue : Real
  distinctWaveNumberForceCovarianceValue : Real
  linearPowerSpectrumValue : Real
  logarithmicWaveNumberVarianceDerivativeValue : Real
  fourierModeAmplitudeSquaredValue : Real

namespace SharpKFirstPassageReadout

def FormulaDomainAt (readout : SharpKFirstPassageReadout) : Prop :=
  0 < readout.collapseBarrierValue /\
    0 < readout.varianceValue /\
      0 < readout.varianceIncrementValue /\
        0 < readout.selectedWaveNumberValue /\
          0 < readout.distinctWaveNumberValue /\
            readout.selectedWaveNumberValue ≠
                readout.distinctWaveNumberValue /\
              0 < readout.selectedSeparationValue /\
                0 < readout.fourierModeAmplitudeSquaredValue

/-- The barrier-free one-point Gaussian displayed immediately before (3.1). -/
def UnrestrictedGaussianDensityAt
    (readout : SharpKFirstPassageReadout) : Prop :=
  forall field,
    readout.unrestrictedDensityValueAt field =
      (1 / Real.sqrt (2 * Real.pi * readout.varianceValue)) *
        Real.exp (-(field ^ 2 / (2 * readout.varianceValue)))

/-- Equation (3.1): surviving paths subtract the reflected Gaussian image. -/
def EquationThreeOneReflectedSurvivalDensityAt
    (readout : SharpKFirstPassageReadout) : Prop :=
  forall field,
    field <= readout.collapseBarrierValue ->
      readout.survivingDensityValueAt field =
        (1 / Real.sqrt (2 * Real.pi * readout.varianceValue)) *
          (Real.exp (-(field ^ 2 / (2 * readout.varianceValue))) -
            Real.exp
              (-((2 * readout.collapseBarrierValue - field) ^ 2 /
                (2 * readout.varianceValue))))

/-- The sharp-k specialization immediately after equations (3.3a)-(3.3c). -/
def EquationThreeThreeIndependentGaussianIncrementAt
    (readout : SharpKFirstPassageReadout) : Prop :=
  readout.incrementMeanValue = 0 /\
    readout.previousFieldIncrementCovarianceValue = 0 /\
      readout.incrementVarianceValue = readout.varianceIncrementValue

/-- Equation (3.5) and its independently indispensable absorbing boundary. -/
def EquationThreeFiveAbsorbingDiffusionAt
    (readout : SharpKFirstPassageReadout) : Prop :=
  readout.survivingDensityValueAt readout.collapseBarrierValue = 0 /\
    forall field,
      field < readout.collapseBarrierValue ->
        readout.varianceDerivativeOfSurvivingDensityValueAt field =
          (1 / 2 : Real) *
            readout.secondFieldDerivativeOfSurvivingDensityValueAt field

/--
Equations (3.6a)-(3.6c). The selected unequal wave numbers make the
logarithmic delta kernel, and therefore their force covariance, vanish.
-/
def EquationThreeSixLangevinAndPowerAt
    (readout : SharpKFirstPassageReadout) : Prop :=
  readout.logarithmicWaveNumberFieldDerivativeValue =
      readout.stochasticForceValue /\
    readout.stochasticForceMeanValue = 0 /\
      readout.distinctWaveNumberDeltaValue = 0 /\
        readout.distinctWaveNumberForceCovarianceValue =
            readout.distinctWaveNumberDeltaValue *
              readout.linearPowerSpectrumValue *
                (Real.sin
                    (readout.selectedWaveNumberValue *
                      readout.selectedSeparationValue) /
                  (readout.selectedWaveNumberValue *
                    readout.selectedSeparationValue)) /\
          readout.linearPowerSpectrumValue =
              readout.logarithmicWaveNumberVarianceDerivativeValue /\
            readout.linearPowerSpectrumValue =
              readout.selectedWaveNumberValue ^ 3 *
                readout.fourierModeAmplitudeSquaredValue /
                  (2 * Real.pi ^ 2)

/-- Equation (3.7): absorbed mass is one minus surviving-path probability. -/
def EquationThreeSevenAbsorbedMassFractionAt
    (readout : SharpKFirstPassageReadout) : Prop :=
  0 <= readout.survivingDensityIntegralValue /\
    readout.survivingDensityIntegralValue <= 1 /\
      readout.absorbedFirstCrossingFractionValue =
        1 - readout.survivingDensityIntegralValue

/-- The reflected trajectories supply a second copy of the raw Gaussian tail. -/
def ReflectedPriorCrossingAccountingAt
    (readout : SharpKFirstPassageReadout) : Prop :=
  0 < readout.rawGaussianTailFractionValue /\
    readout.reflectedPriorCrossingFractionValue =
        readout.rawGaussianTailFractionValue /\
      readout.absorbedFirstCrossingFractionValue =
        readout.rawGaussianTailFractionValue +
          readout.reflectedPriorCrossingFractionValue

def SourceFormulaAt (readout : SharpKFirstPassageReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.UnrestrictedGaussianDensityAt /\
      readout.EquationThreeOneReflectedSurvivalDensityAt /\
        readout.EquationThreeThreeIndependentGaussianIncrementAt /\
          readout.EquationThreeFiveAbsorbingDiffusionAt /\
            readout.EquationThreeSixLangevinAndPowerAt /\
              readout.EquationThreeSevenAbsorbedMassFractionAt /\
                readout.ReflectedPriorCrossingAccountingAt

theorem reflected_survival_density_vanishes_at_absorbing_barrier
    (readout : SharpKFirstPassageReadout)
    (reflected : readout.EquationThreeOneReflectedSurvivalDensityAt) :
    readout.survivingDensityValueAt readout.collapseBarrierValue = 0 := by
  have boundary := reflected readout.collapseBarrierValue (le_refl _)
  have reflectedField :
      2 * readout.collapseBarrierValue - readout.collapseBarrierValue =
        readout.collapseBarrierValue := by ring
  simpa [reflectedField] using boundary

theorem unrestricted_gaussian_density_is_positive_at_absorbing_barrier
    (readout : SharpKFirstPassageReadout)
    (domain : readout.FormulaDomainAt)
    (gaussian : readout.UnrestrictedGaussianDensityAt) :
    0 < readout.unrestrictedDensityValueAt readout.collapseBarrierValue := by
  rw [gaussian]
  have variancePositive := domain.2.1
  have normalizationPositive :
      0 < Real.sqrt (2 * Real.pi * readout.varianceValue) := by
    exact Real.sqrt_pos.2
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) variancePositive)
  exact mul_pos (one_div_pos.mpr normalizationPositive) (Real.exp_pos _)

theorem unrestricted_and_surviving_distributions_disagree_at_barrier
    (readout : SharpKFirstPassageReadout)
    (formulas : readout.SourceFormulaAt) :
    0 < readout.unrestrictedDensityValueAt readout.collapseBarrierValue /\
      readout.survivingDensityValueAt readout.collapseBarrierValue = 0 :=
  ⟨readout.unrestricted_gaussian_density_is_positive_at_absorbing_barrier
      formulas.1 formulas.2.1,
    readout.reflected_survival_density_vanishes_at_absorbing_barrier
      formulas.2.2.1⟩

theorem reflected_prior_crossings_double_the_raw_gaussian_tail
    (readout : SharpKFirstPassageReadout)
    (accounting : readout.ReflectedPriorCrossingAccountingAt) :
    readout.absorbedFirstCrossingFractionValue =
      2 * readout.rawGaussianTailFractionValue := by
  rw [accounting.2.2, accounting.2.1]
  ring

theorem distinct_sharp_k_impulses_have_zero_force_covariance
    (readout : SharpKFirstPassageReadout)
    (langevin : readout.EquationThreeSixLangevinAndPowerAt) :
    readout.distinctWaveNumberForceCovarianceValue = 0 := by
  rw [langevin.2.2.2.1, langevin.2.2.1]
  ring

namespace Countermodels

noncomputable def assignedSharpKFirstPassageReadout :
    SharpKFirstPassageReadout where
  collapseBarrierValue := 1
  varianceValue := 1
  varianceIncrementValue := 1
  incrementMeanValue := 0
  incrementVarianceValue := 1
  previousFieldIncrementCovarianceValue := 0
  unrestrictedDensityValueAt := fun field =>
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(field ^ 2 / 2))
  survivingDensityValueAt := fun field =>
    (1 / Real.sqrt (2 * Real.pi)) *
      (Real.exp (-(field ^ 2 / 2)) -
        Real.exp (-((2 - field) ^ 2 / 2)))
  varianceDerivativeOfSurvivingDensityValueAt := fun _ => 0
  secondFieldDerivativeOfSurvivingDensityValueAt := fun _ => 0
  survivingDensityIntegralValue := 1 / 2
  rawGaussianTailFractionValue := 1 / 4
  reflectedPriorCrossingFractionValue := 1 / 4
  absorbedFirstCrossingFractionValue := 1 / 2
  selectedWaveNumberValue := 1
  distinctWaveNumberValue := 2
  selectedSeparationValue := 1
  logarithmicWaveNumberFieldDerivativeValue := 0
  stochasticForceValue := 0
  stochasticForceMeanValue := 0
  distinctWaveNumberDeltaValue := 0
  distinctWaveNumberForceCovarianceValue := 0
  linearPowerSpectrumValue := 1
  logarithmicWaveNumberVarianceDerivativeValue := 1
  fourierModeAmplitudeSquaredValue := 2 * Real.pi ^ 2

theorem the_assigned_sharp_k_formula_readouts_are_satisfiable :
    assignedSharpKFirstPassageReadout.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt, assignedSharpKFirstPassageReadout,
      Real.pi_pos, Real.pi_ne_zero]
  · intro field
    norm_num [UnrestrictedGaussianDensityAt,
      assignedSharpKFirstPassageReadout]
  · intro field _selected
    norm_num [EquationThreeOneReflectedSurvivalDensityAt,
      assignedSharpKFirstPassageReadout]
  · norm_num [EquationThreeThreeIndependentGaussianIncrementAt,
      assignedSharpKFirstPassageReadout]
  · constructor
    · norm_num [assignedSharpKFirstPassageReadout]
    · intro field _selected
      norm_num [assignedSharpKFirstPassageReadout]
  · norm_num [EquationThreeSixLangevinAndPowerAt,
      assignedSharpKFirstPassageReadout, Real.pi_ne_zero]
  · norm_num [EquationThreeSevenAbsorbedMassFractionAt,
      assignedSharpKFirstPassageReadout]
  · norm_num [ReflectedPriorCrossingAccountingAt,
      assignedSharpKFirstPassageReadout]

noncomputable def assignedIncrementMomentsWithoutReflectedImage :
    SharpKFirstPassageReadout :=
  { assignedSharpKFirstPassageReadout with
    survivingDensityValueAt :=
      assignedSharpKFirstPassageReadout.unrestrictedDensityValueAt }

theorem assigned_increment_moments_do_not_supply_a_reflected_density :
    assignedIncrementMomentsWithoutReflectedImage.FormulaDomainAt /\
      UnrestrictedGaussianDensityAt
          assignedIncrementMomentsWithoutReflectedImage /\
        EquationThreeThreeIndependentGaussianIncrementAt
            assignedIncrementMomentsWithoutReflectedImage /\
          Not
            (EquationThreeOneReflectedSurvivalDensityAt
              assignedIncrementMomentsWithoutReflectedImage) := by
  have source := the_assigned_sharp_k_formula_readouts_are_satisfiable
  have domain : assignedIncrementMomentsWithoutReflectedImage.FormulaDomainAt := by
    simpa [assignedIncrementMomentsWithoutReflectedImage] using source.1
  have gaussian :
      UnrestrictedGaussianDensityAt
        assignedIncrementMomentsWithoutReflectedImage := by
    simpa [assignedIncrementMomentsWithoutReflectedImage] using source.2.1
  refine ⟨domain, gaussian, ?_, ?_⟩
  · simpa [assignedIncrementMomentsWithoutReflectedImage] using
      source.2.2.2.1
  · intro reflected
    have boundary :=
      assignedIncrementMomentsWithoutReflectedImage
        |>.reflected_survival_density_vanishes_at_absorbing_barrier reflected
    have positive :=
      assignedIncrementMomentsWithoutReflectedImage
        |>.unrestricted_gaussian_density_is_positive_at_absorbing_barrier
          domain gaussian
    have survivingPositive :
        0 <
          assignedIncrementMomentsWithoutReflectedImage.survivingDensityValueAt
            assignedIncrementMomentsWithoutReflectedImage.collapseBarrierValue := by
      simpa [assignedIncrementMomentsWithoutReflectedImage] using positive
    exact (ne_of_gt survivingPositive) boundary

noncomputable def assignedImageWithoutPriorCrossingAccounting :
    SharpKFirstPassageReadout :=
  { assignedSharpKFirstPassageReadout with
    survivingDensityIntegralValue := 3 / 4
    reflectedPriorCrossingFractionValue := 0
    absorbedFirstCrossingFractionValue := 1 / 4 }

theorem assigned_density_and_integral_values_do_not_supply_returned_probability :
    EquationThreeOneReflectedSurvivalDensityAt
        assignedImageWithoutPriorCrossingAccounting /\
      EquationThreeSevenAbsorbedMassFractionAt
          assignedImageWithoutPriorCrossingAccounting /\
        Not
          (ReflectedPriorCrossingAccountingAt
            assignedImageWithoutPriorCrossingAccounting) := by
  have source := the_assigned_sharp_k_formula_readouts_are_satisfiable
  refine ⟨?_, ?_, ?_⟩
  · simpa [assignedImageWithoutPriorCrossingAccounting] using source.2.2.1
  · norm_num [EquationThreeSevenAbsorbedMassFractionAt,
      assignedImageWithoutPriorCrossingAccounting,
      assignedSharpKFirstPassageReadout]
  · intro accounting
    have reflection := accounting.2.1
    norm_num [assignedImageWithoutPriorCrossingAccounting,
      assignedSharpKFirstPassageReadout] at reflection

noncomputable def assignedIncrementWithoutForceCovariance :
    SharpKFirstPassageReadout :=
  { assignedSharpKFirstPassageReadout with
    distinctWaveNumberForceCovarianceValue := 1 }

theorem assigned_increment_moments_do_not_supply_force_covariance :
    EquationThreeThreeIndependentGaussianIncrementAt
        assignedIncrementWithoutForceCovariance /\
      Not
        (EquationThreeSixLangevinAndPowerAt
          assignedIncrementWithoutForceCovariance) := by
  have source := the_assigned_sharp_k_formula_readouts_are_satisfiable
  refine ⟨?_, ?_⟩
  · simpa [assignedIncrementWithoutForceCovariance] using
      source.2.2.2.1
  · intro langevin
    have covariance :=
      assignedIncrementWithoutForceCovariance
        |>.distinct_sharp_k_impulses_have_zero_force_covariance langevin
    norm_num [assignedIncrementWithoutForceCovariance,
      assignedSharpKFirstPassageReadout] at covariance

end Countermodels

end SharpKFirstPassageReadout

/--
Journal pp. 447-448, equation (3.10), footnote 5, and the integer
upcrossing/downcrossing inequalities preceding equations (3.12)-(3.13).
These are scalar formula readouts, not a realization of conditional
probability laws. Actual joint histories, survivor conditioning, and
history-dependent prediction are defined in `SurvivalHistory` below.
-/
structure CorrelatedFilterCrossingReadout where
  collapseBarrierValue : Real
  varianceValue : Real
  latestFieldValue : Real
  firstPriorHistoryValue : Real
  secondPriorHistoryValue : Real
  nextProbabilityGivenFirstHistoryValue : Real
  nextProbabilityGivenSecondHistoryValue : Real
  incrementCovarianceValue : Real
  unrestrictedOnePointDensityValueAt : Real -> Real
  survivingDensityValueAt : Real -> Real
  onePointDiffusionCoefficientValue : Real
  upcrossingCount : Nat
  downcrossingCount : Nat
  firstUpcrossingCount : Nat
  netUpDownCrossingCount : Nat
  upcrossingRateValue : Real
  downcrossingRateValue : Real
  firstUpcrossingRateValue : Real
  netUpDownCrossingRateValue : Real

namespace CorrelatedFilterCrossingReadout

def FormulaDomainAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  0 < readout.collapseBarrierValue /\
    0 < readout.varianceValue /\
      0 <= readout.nextProbabilityGivenFirstHistoryValue /\
        readout.nextProbabilityGivenFirstHistoryValue <= 1 /\
          0 <= readout.nextProbabilityGivenSecondHistoryValue /\
            readout.nextProbabilityGivenSecondHistoryValue <= 1

/-- Footnote 5: unrestricted one-point statistics remain Gaussian. -/
def UnrestrictedOnePointGaussianAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  forall field,
    readout.unrestrictedOnePointDensityValueAt field =
      (1 / Real.sqrt (2 * Real.pi * readout.varianceValue)) *
        Real.exp (-(field ^ 2 / (2 * readout.varianceValue)))

/-- Assigned zero diffusion coefficient; this alone is not an evolution equation. -/
def UnrestrictedOnePointDriftOnlyAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  readout.onePointDiffusionCoefficientValue = 0

/-- Unequal assigned numbers; no actual conditioning or surviving history is implied. -/
def AssignedHistoryProbabilityContrastAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  readout.incrementCovarianceValue ≠ 0 /\
    readout.firstPriorHistoryValue ≠ readout.secondPriorHistoryValue /\
      readout.nextProbabilityGivenFirstHistoryValue ≠
        readout.nextProbabilityGivenSecondHistoryValue

/-- Scalar interpolation at one argument, not existence of a conditional transition kernel. -/
def SingleValueFitsAssignedProbabilitiesAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  exists transition : Real -> Real,
    transition readout.latestFieldValue =
        readout.nextProbabilityGivenFirstHistoryValue /\
      transition readout.latestFieldValue =
        readout.nextProbabilityGivenSecondHistoryValue

def AbsorbingSurvivalBoundaryAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  readout.survivingDensityValueAt readout.collapseBarrierValue = 0

/-- Integer bookkeeping before (3.12); the point-process rates are defined separately below. -/
def EquationThreeTwelveCrossingCountsAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  readout.downcrossingCount <= readout.upcrossingCount /\
    readout.netUpDownCrossingCount =
        readout.upcrossingCount - readout.downcrossingCount /\
      (readout.netUpDownCrossingCount = 0 \/
        readout.netUpDownCrossingCount = 1)

/-- First crossing stays one after a later downcrossing. -/
def FirstUpcrossingIndicatorAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  (readout.firstUpcrossingCount = 0 \/
      readout.firstUpcrossingCount = 1) /\
    (readout.firstUpcrossingCount = 0 <-> readout.upcrossingCount = 0)

/-- Original p. 448: `N_up >= N_1up >= N_ud`. -/
def FirstCrossingCountBoundsAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  readout.netUpDownCrossingCount <= readout.firstUpcrossingCount /\
    readout.firstUpcrossingCount <= readout.upcrossingCount

/-- Original p. 448: the upcrossing rate upper-bounds the first-crossing rate. -/
def FirstCrossingRateBoundAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  0 <= readout.upcrossingRateValue /\
    0 <= readout.downcrossingRateValue /\
      0 <= readout.firstUpcrossingRateValue /\
        readout.firstUpcrossingRateValue <= readout.upcrossingRateValue /\
          readout.netUpDownCrossingRateValue =
            readout.upcrossingRateValue - readout.downcrossingRateValue

def SourceFormulaAt
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.UnrestrictedOnePointGaussianAt /\
      readout.UnrestrictedOnePointDriftOnlyAt /\
        readout.AssignedHistoryProbabilityContrastAt /\
          readout.AbsorbingSurvivalBoundaryAt /\
            readout.EquationThreeTwelveCrossingCountsAt /\
              readout.FirstUpcrossingIndicatorAt /\
                readout.FirstCrossingCountBoundsAt /\
                  readout.FirstCrossingRateBoundAt

theorem unequal_assigned_probabilities_exclude_single_value_fitting
    (readout : CorrelatedFilterCrossingReadout)
    (history : readout.AssignedHistoryProbabilityContrastAt) :
    Not readout.SingleValueFitsAssignedProbabilitiesAt := by
  rintro ⟨transition, first, second⟩
  exact history.2.2 (first.symm.trans second)

theorem unrestricted_one_point_gaussian_is_positive_at_absorbing_barrier
    (readout : CorrelatedFilterCrossingReadout)
    (domain : readout.FormulaDomainAt)
    (gaussian : readout.UnrestrictedOnePointGaussianAt) :
    0 < readout.unrestrictedOnePointDensityValueAt
      readout.collapseBarrierValue := by
  rw [gaussian]
  have variancePositive := domain.2.1
  have normalizationPositive :
      0 < Real.sqrt (2 * Real.pi * readout.varianceValue) := by
    exact Real.sqrt_pos.2
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) variancePositive)
  exact mul_pos (one_div_pos.mpr normalizationPositive) (Real.exp_pos _)

theorem assigned_density_and_probability_readouts_remain_distinct
    (readout : CorrelatedFilterCrossingReadout)
    (formulas : readout.SourceFormulaAt) :
    0 < readout.unrestrictedOnePointDensityValueAt
        readout.collapseBarrierValue /\
      readout.survivingDensityValueAt readout.collapseBarrierValue = 0 /\
        Not readout.SingleValueFitsAssignedProbabilitiesAt :=
  ⟨readout.unrestricted_one_point_gaussian_is_positive_at_absorbing_barrier
      formulas.1 formulas.2.1,
    formulas.2.2.2.2.1,
    readout.unequal_assigned_probabilities_exclude_single_value_fitting
      formulas.2.2.2.1⟩

theorem first_crossing_persists_after_a_selected_downcrossing
    (readout : CorrelatedFilterCrossingReadout)
    (indicator : readout.FirstUpcrossingIndicatorAt)
    (upcrossed : 0 < readout.upcrossingCount) :
    readout.firstUpcrossingCount = 1 := by
  rcases indicator.1 with absent | present
  · have noUpcrossing := indicator.2.mp absent
    exact False.elim ((Nat.ne_of_gt upcrossed) noUpcrossing)
  · exact present

namespace Countermodels

/-- Scalar satisfiability only: the second prior value even equals the barrier. -/
noncomputable def sourceRepeatedCorrelatedCrossingReadout :
    CorrelatedFilterCrossingReadout where
  collapseBarrierValue := 1
  varianceValue := 1
  latestFieldValue := 0
  firstPriorHistoryValue := -1
  secondPriorHistoryValue := 1
  nextProbabilityGivenFirstHistoryValue := 1 / 4
  nextProbabilityGivenSecondHistoryValue := 3 / 4
  incrementCovarianceValue := 1 / 2
  unrestrictedOnePointDensityValueAt := fun field =>
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(field ^ 2 / 2))
  survivingDensityValueAt := fun field =>
    if field = 1 then 0 else
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(field ^ 2 / 2)) / 2
  onePointDiffusionCoefficientValue := 0
  upcrossingCount := 2
  downcrossingCount := 1
  firstUpcrossingCount := 1
  netUpDownCrossingCount := 1
  upcrossingRateValue := 2
  downcrossingRateValue := 1
  firstUpcrossingRateValue := 1
  netUpDownCrossingRateValue := 1

theorem the_assigned_correlated_crossing_formulas_are_satisfiable :
    sourceRepeatedCorrelatedCrossingReadout.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt, sourceRepeatedCorrelatedCrossingReadout]
  · intro field
    norm_num [UnrestrictedOnePointGaussianAt,
      sourceRepeatedCorrelatedCrossingReadout]
  · norm_num [UnrestrictedOnePointDriftOnlyAt,
      sourceRepeatedCorrelatedCrossingReadout]
  · norm_num [AssignedHistoryProbabilityContrastAt,
      sourceRepeatedCorrelatedCrossingReadout]
  · norm_num [AbsorbingSurvivalBoundaryAt,
      sourceRepeatedCorrelatedCrossingReadout]
  · norm_num [EquationThreeTwelveCrossingCountsAt,
      sourceRepeatedCorrelatedCrossingReadout]
  · norm_num [FirstUpcrossingIndicatorAt,
      sourceRepeatedCorrelatedCrossingReadout]
  · norm_num [FirstCrossingCountBoundsAt,
      sourceRepeatedCorrelatedCrossingReadout]
  · norm_num [FirstCrossingRateBoundAt,
      sourceRepeatedCorrelatedCrossingReadout]
    rfl

noncomputable def crossedAndLaterDowncrossedReadout :
    CorrelatedFilterCrossingReadout :=
  { sourceRepeatedCorrelatedCrossingReadout with
    upcrossingCount := 1
    downcrossingCount := 1
    firstUpcrossingCount := 1
    netUpDownCrossingCount := 0
    upcrossingRateValue := 1
    downcrossingRateValue := 1
    firstUpcrossingRateValue := 0
    netUpDownCrossingRateValue := 0 }

theorem a_downcrossed_trajectory_retains_its_earlier_first_crossing :
    crossedAndLaterDowncrossedReadout.SourceFormulaAt /\
      crossedAndLaterDowncrossedReadout.firstUpcrossingCount = 1 /\
        crossedAndLaterDowncrossedReadout.netUpDownCrossingCount = 0 := by
  have source := the_assigned_correlated_crossing_formulas_are_satisfiable
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [crossedAndLaterDowncrossedReadout] using source.1
    · simpa [crossedAndLaterDowncrossedReadout] using source.2.1
    · simpa [crossedAndLaterDowncrossedReadout] using source.2.2.1
    · simpa [crossedAndLaterDowncrossedReadout] using source.2.2.2.1
    · simpa [crossedAndLaterDowncrossedReadout] using source.2.2.2.2.1
    · norm_num [EquationThreeTwelveCrossingCountsAt,
        crossedAndLaterDowncrossedReadout,
        sourceRepeatedCorrelatedCrossingReadout]
    · norm_num [FirstUpcrossingIndicatorAt,
        crossedAndLaterDowncrossedReadout,
        sourceRepeatedCorrelatedCrossingReadout]
    · norm_num [FirstCrossingCountBoundsAt,
        crossedAndLaterDowncrossedReadout,
        sourceRepeatedCorrelatedCrossingReadout]
    · norm_num [FirstCrossingRateBoundAt,
        crossedAndLaterDowncrossedReadout,
        sourceRepeatedCorrelatedCrossingReadout]
  · rfl
  · rfl

theorem unrestricted_gaussian_drift_does_not_supply_absorbing_survival :
    UnrestrictedOnePointGaussianAt
        sourceRepeatedCorrelatedCrossingReadout /\
      UnrestrictedOnePointDriftOnlyAt
          sourceRepeatedCorrelatedCrossingReadout /\
        Not
          (sourceRepeatedCorrelatedCrossingReadout.unrestrictedOnePointDensityValueAt
              sourceRepeatedCorrelatedCrossingReadout.collapseBarrierValue =
                0) := by
  have source := the_assigned_correlated_crossing_formulas_are_satisfiable
  refine ⟨source.2.1, source.2.2.1, ?_⟩
  exact ne_of_gt
    (sourceRepeatedCorrelatedCrossingReadout
      |>.unrestricted_one_point_gaussian_is_positive_at_absorbing_barrier
        source.1 source.2.1)

theorem the_assigned_history_probabilities_cannot_share_one_value :
    AssignedHistoryProbabilityContrastAt
        sourceRepeatedCorrelatedCrossingReadout /\
      Not
        (SingleValueFitsAssignedProbabilitiesAt
          sourceRepeatedCorrelatedCrossingReadout) := by
  have history :=
    the_assigned_correlated_crossing_formulas_are_satisfiable.2.2.2.1
  exact
    ⟨history,
      sourceRepeatedCorrelatedCrossingReadout
        |>.unequal_assigned_probabilities_exclude_single_value_fitting history⟩

theorem repeated_upcrossings_do_not_count_multiple_first_crossings :
    FirstCrossingCountBoundsAt
        sourceRepeatedCorrelatedCrossingReadout /\
      Not
        (sourceRepeatedCorrelatedCrossingReadout.upcrossingCount =
          sourceRepeatedCorrelatedCrossingReadout.firstUpcrossingCount) := by
  refine ⟨?_, ?_⟩
  · exact
      the_assigned_correlated_crossing_formulas_are_satisfiable
        |>.2.2.2.2.2.2.2.1
  · norm_num [sourceRepeatedCorrelatedCrossingReadout]

theorem a_later_downcrossing_does_not_erase_first_upcrossing :
    crossedAndLaterDowncrossedReadout.firstUpcrossingCount = 1 /\
      Not (crossedAndLaterDowncrossedReadout.netUpDownCrossingCount = 1) := by
  norm_num [crossedAndLaterDowncrossedReadout]

end Countermodels

end CorrelatedFilterCrossingReadout

/--
Original journal p. 446, equation (3.9), with positive differential abundance
kept separate from the literal signed boundary expression and printed Gaussian
typography. The actual density and mass-calibration realizations below bind
these readouts to derivatives; the formula table alone is not that realization.
-/
structure EquationThreeNineMassSpectrumReadout where
  selectedMassValue : Real
  totalMassDensityValue : Real
  collapseBarrierValue : Real
  varianceValueAt : Real -> Real
  differentialMassDensityPerLogMassValueAt : Real -> Real
  literallyPrintedBoundaryMassDerivativeValueAt : Real -> Real
  literallyPrintedGaussianMassDerivativeValueAt : Real -> Real
  logarithmicVarianceDerivativeValueAt : Real -> Real
  absorbingBarrierDerivativeJumpValueAt : Real -> Real
  massInSelectedDomainAt : Real -> Prop

namespace EquationThreeNineMassSpectrumReadout

/--
The selected mass is an actual positive point in the hierarchical spectrum
domain. Positive total density, barrier, and variance make the printed
normalization and Gaussian factor meaningful; the decreasing variance with
mass retains the hierarchical branch used for a nonnegative abundance.
-/
def FormulaDomainAt
    (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  0 < readout.selectedMassValue /\
    readout.massInSelectedDomainAt readout.selectedMassValue /\
      (forall mass, readout.massInSelectedDomainAt mass -> 0 < mass) /\
        0 < readout.totalMassDensityValue /\
          0 < readout.collapseBarrierValue /\
            (forall mass,
              readout.massInSelectedDomainAt mass ->
                0 < readout.varianceValueAt mass) /\
              (forall mass,
                readout.massInSelectedDomainAt mass ->
                  readout.logarithmicVarianceDerivativeValueAt mass < 0)

/--
Positive differential mass abundance uses `+Lambda/2` multiplying the
negative left boundary derivative and the negative log-variance slope.
The printed `-Lambda/2` instead gives the signed cumulative derivative;
that literal expression is retained separately.
-/
def PhysicalAbsorbingBoundaryFormAt
    (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  forall mass,
    readout.massInSelectedDomainAt mass ->
      readout.differentialMassDensityPerLogMassValueAt mass /
          readout.totalMassDensityValue =
        readout.logarithmicVarianceDerivativeValueAt mass *
          (readout.varianceValueAt mass / 2) *
            readout.absorbingBarrierDerivativeJumpValueAt mass

/--
The physically consistent Gaussian result obtained by differentiating the
reflected density in equation (3.1): its prefactor is linear in `f_v`,
while its exponential contains `f_v^2`.

The journal's printed final expression instead places the square on the
prefactor and omits it from the exponential. That apparent typographical
expression is retained separately below rather than silently combined with
the corrected exponential.
-/
def GaussianPressSchechterFormAt
    (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  forall mass,
    readout.massInSelectedDomainAt mass ->
      readout.differentialMassDensityPerLogMassValueAt mass /
          readout.totalMassDensityValue =
        -(1 / Real.sqrt (2 * Real.pi)) *
          (readout.collapseBarrierValue /
            Real.sqrt (readout.varianceValueAt mass)) *
            Real.exp
              (-(readout.collapseBarrierValue ^ 2 /
                (2 * readout.varianceValueAt mass))) *
              readout.logarithmicVarianceDerivativeValueAt mass

/--
The first printed expression in (3.9) retains its negative variance factor.
For the reflected density its lower-end derivative vanishes; the selected
jump is therefore its left derivative at the absorbing barrier. This is a
signed cumulative derivative, not positive differential abundance.
-/
def LiterallyPrintedEquationThreeNineBoundaryAt
    (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  forall mass,
    readout.massInSelectedDomainAt mass ->
      readout.literallyPrintedBoundaryMassDerivativeValueAt mass =
        readout.logarithmicVarianceDerivativeValueAt mass *
          (-readout.varianceValueAt mass / 2) *
            readout.absorbingBarrierDerivativeJumpValueAt mass

/--
The literal expression actually printed on journal p. 446, equation (3.9):
`-(1/sqrt(2 pi)) (f_v^2/sqrt(Lambda)) exp[-f_v/(2 Lambda)]
  d ln Lambda/d ln M`.

It is recorded as a separate source-transcription readout, not asserted to
equal the physically derived normalized mass derivative.
-/
def LiterallyPrintedEquationThreeNineGaussianAt
    (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  forall mass,
    readout.massInSelectedDomainAt mass ->
      readout.literallyPrintedGaussianMassDerivativeValueAt mass =
        -(1 / Real.sqrt (2 * Real.pi)) *
          (readout.collapseBarrierValue ^ 2 /
            Real.sqrt (readout.varianceValueAt mass)) *
            Real.exp
              (-(readout.collapseBarrierValue /
                (2 * readout.varianceValueAt mass))) *
              readout.logarithmicVarianceDerivativeValueAt mass

def EquationThreeNineAt
    (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  readout.PhysicalAbsorbingBoundaryFormAt /\
    readout.GaussianPressSchechterFormAt /\
      readout.LiterallyPrintedEquationThreeNineBoundaryAt /\
        readout.LiterallyPrintedEquationThreeNineGaussianAt

def SourceFormulaAt
    (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationThreeNineAt

/-- Treating the printed typographical expression as the physical result. -/
def PrintedExpressionEqualsPhysicalMassSpectrumAt
    (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  forall mass,
    readout.massInSelectedDomainAt mass ->
      readout.differentialMassDensityPerLogMassValueAt mass /
          readout.totalMassDensityValue =
        readout.literallyPrintedGaussianMassDerivativeValueAt mass

/-- The earlier hybrid incorrectly kept the printed squared prefactor. -/
def HybridSquaredPrefactorGaussianAt
    (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  forall mass,
    readout.massInSelectedDomainAt mass ->
      readout.differentialMassDensityPerLogMassValueAt mass /
          readout.totalMassDensityValue =
        -(1 / Real.sqrt (2 * Real.pi)) *
          (readout.collapseBarrierValue ^ 2 /
            Real.sqrt (readout.varianceValueAt mass)) *
            Real.exp
              (-(readout.collapseBarrierValue ^ 2 /
                (2 * readout.varianceValueAt mass))) *
              readout.logarithmicVarianceDerivativeValueAt mass

/--
The positive abundance convention identifies the actual boundary-flux form
with the Gaussian formula. It does not assert the literal printed chain.
-/
theorem physical_abundance_equates_barrier_and_gaussian_forms
    (readout : EquationThreeNineMassSpectrumReadout)
    (formula : readout.SourceFormulaAt) :
    readout.logarithmicVarianceDerivativeValueAt readout.selectedMassValue *
        (readout.varianceValueAt readout.selectedMassValue / 2) *
          readout.absorbingBarrierDerivativeJumpValueAt
            readout.selectedMassValue =
      -(1 / Real.sqrt (2 * Real.pi)) *
        (readout.collapseBarrierValue /
          Real.sqrt
            (readout.varianceValueAt readout.selectedMassValue)) *
          Real.exp
            (-(readout.collapseBarrierValue ^ 2 /
              (2 * readout.varianceValueAt readout.selectedMassValue))) *
            readout.logarithmicVarianceDerivativeValueAt
              readout.selectedMassValue := by
  rcases formula with ⟨domain, barrier, gaussian, _printed⟩
  have selected := domain.2.1
  calc
    readout.logarithmicVarianceDerivativeValueAt readout.selectedMassValue *
          (readout.varianceValueAt readout.selectedMassValue / 2) *
            readout.absorbingBarrierDerivativeJumpValueAt
              readout.selectedMassValue =
        readout.differentialMassDensityPerLogMassValueAt
            readout.selectedMassValue / readout.totalMassDensityValue :=
      (barrier readout.selectedMassValue selected).symm
    _ = -(1 / Real.sqrt (2 * Real.pi)) *
          (readout.collapseBarrierValue /
            Real.sqrt
              (readout.varianceValueAt readout.selectedMassValue)) *
            Real.exp
              (-(readout.collapseBarrierValue ^ 2 /
                (2 * readout.varianceValueAt readout.selectedMassValue))) *
              readout.logarithmicVarianceDerivativeValueAt
                readout.selectedMassValue :=
      gaussian readout.selectedMassValue selected

theorem equation_three_nine_separately_retains_literal_printed_typography
    (readout : EquationThreeNineMassSpectrumReadout)
    (formula : readout.SourceFormulaAt) :
    readout.GaussianPressSchechterFormAt /\
      readout.LiterallyPrintedEquationThreeNineBoundaryAt /\
        readout.LiterallyPrintedEquationThreeNineGaussianAt :=
  ⟨formula.2.2.1, formula.2.2.2⟩

namespace Countermodels

def NamedSharpKMassSpectrumAt
    (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedSharpKMassSpectrum :
    EquationThreeNineMassSpectrumReadout where
  selectedMassValue := 1
  totalMassDensityValue := 1
  collapseBarrierValue := 1
  varianceValueAt := fun _ => 1
  differentialMassDensityPerLogMassValueAt := fun _ => 1
  literallyPrintedBoundaryMassDerivativeValueAt := fun _ => 0
  literallyPrintedGaussianMassDerivativeValueAt := fun _ => 1
  logarithmicVarianceDerivativeValueAt := fun _ => -1
  absorbingBarrierDerivativeJumpValueAt := fun _ => 0
  massInSelectedDomainAt := fun mass => mass = 1

/--
A named spectrum domain does not supply a boundary-flux calculation:
the assigned normalized abundance is one but its assigned flux is zero.
-/
theorem named_sharp_k_spectrum_does_not_supply_equation_three_nine :
    NamedSharpKMassSpectrumAt wrongNamedSharpKMassSpectrum /\
      ¬wrongNamedSharpKMassSpectrum.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedSharpKMassSpectrumAt, FormulaDomainAt,
      wrongNamedSharpKMassSpectrum]
  intro formula
  have barrier := formula.2.1 1 rfl
  norm_num [PhysicalAbsorbingBoundaryFormAt,
    wrongNamedSharpKMassSpectrum] at barrier

noncomputable def reflectionConsistentNonunitBarrierReadout :
    EquationThreeNineMassSpectrumReadout where
  selectedMassValue := 1
  totalMassDensityValue := 1
  collapseBarrierValue := 2
  varianceValueAt := fun mass => (mass ^ 2)⁻¹
  differentialMassDensityPerLogMassValueAt := fun _ =>
    4 * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-2)
  literallyPrintedBoundaryMassDerivativeValueAt := fun _ =>
    -4 * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-2)
  literallyPrintedGaussianMassDerivativeValueAt := fun _ =>
    8 * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-1)
  logarithmicVarianceDerivativeValueAt := fun _ => -2
  absorbingBarrierDerivativeJumpValueAt := fun _ =>
    -4 * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-2)
  massInSelectedDomainAt := fun mass => mass = 1

set_option backward.isDefEq.respectTransparency false in
theorem nonunit_barrier_realizes_reflection_consistent_and_printed_values :
    reflectionConsistentNonunitBarrierReadout.SourceFormulaAt := by
  have selectedVariance : reflectionConsistentNonunitBarrierReadout.varianceValueAt 1 = 1 := by
    norm_num [reflectionConsistentNonunitBarrierReadout]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt, reflectionConsistentNonunitBarrierReadout]
  · intro mass selected
    subst mass
    rw [selectedVariance]
    norm_num [PhysicalAbsorbingBoundaryFormAt, reflectionConsistentNonunitBarrierReadout]
  · intro mass selected
    subst mass
    rw [selectedVariance]
    norm_num [GaussianPressSchechterFormAt, reflectionConsistentNonunitBarrierReadout]
    ring
  · intro mass selected
    subst mass
    rw [selectedVariance]
    norm_num [LiterallyPrintedEquationThreeNineBoundaryAt, reflectionConsistentNonunitBarrierReadout]
  · intro mass selected
    subst mass
    rw [selectedVariance]
    norm_num [LiterallyPrintedEquationThreeNineGaussianAt, reflectionConsistentNonunitBarrierReadout]
    ring

set_option backward.isDefEq.respectTransparency false in
theorem literal_printed_typography_does_not_equal_physical_first_passage_result :
    reflectionConsistentNonunitBarrierReadout.SourceFormulaAt /\
      Not
        (reflectionConsistentNonunitBarrierReadout
          |>.PrintedExpressionEqualsPhysicalMassSpectrumAt) := by
  refine ⟨nonunit_barrier_realizes_reflection_consistent_and_printed_values, ?_⟩
  intro identified
  have equality := identified 1 rfl
  norm_num [PrintedExpressionEqualsPhysicalMassSpectrumAt,
    reflectionConsistentNonunitBarrierReadout] at equality
  have normalizationPositive :
      0 < (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹ := by positivity
  have exponentialOrder : Real.exp (-2 : Real) < Real.exp (-1 : Real) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have scaledDifference :
      0 < ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹) *
        (Real.exp (-1 : Real) - Real.exp (-2 : Real)) :=
    mul_pos normalizationPositive (sub_pos.mpr exponentialOrder)
  have scaledExponential :
      0 < ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹) * Real.exp (-1 : Real) :=
    mul_pos normalizationPositive (Real.exp_pos _)
  nlinarith

set_option backward.isDefEq.respectTransparency false in
theorem squared_prefactor_hybrid_does_not_equal_reflection_derived_spectrum :
    reflectionConsistentNonunitBarrierReadout.SourceFormulaAt /\
      Not
        (reflectionConsistentNonunitBarrierReadout
          |>.HybridSquaredPrefactorGaussianAt) := by
  refine ⟨nonunit_barrier_realizes_reflection_consistent_and_printed_values, ?_⟩
  intro hybrid
  have equality := hybrid 1 rfl
  have selectedVariance : reflectionConsistentNonunitBarrierReadout.varianceValueAt 1 = 1 := by
    norm_num [reflectionConsistentNonunitBarrierReadout]
  rw [selectedVariance] at equality
  norm_num [HybridSquaredPrefactorGaussianAt, reflectionConsistentNonunitBarrierReadout] at equality
  have normalizationPositive :
      0 < (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹ := by positivity
  have weightPositive :
      0 < ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹) * Real.exp (-2 : Real) :=
    mul_pos normalizationPositive (Real.exp_pos _)
  nlinarith

end Countermodels

end EquationThreeNineMassSpectrumReadout

/--
Paper-local data and proposition-valued semantics. No proof of a first
crossing, mass function, simulation agreement, or halo interpretation is
stored in the structure.
-/
structure ExcursionSetFramework (T : ExcursionSetTypes) where
  selectedWorld : T.World
  selectedBackground : T.Background
  initialDensityField : T.Field
  sharpKFilter : T.Filter
  gaussianFilter : T.Filter
  topHatFilter : T.Filter
  selectedScale : T.Scale
  selectedResolutionHistory : T.ResolutionHistory
  collapseThreshold : T.Threshold
  selectedTrajectory : T.Trajectory
  sharpKSpectrum : T.Spectrum
  gaussianSpectrum : T.Spectrum
  topHatSpectrum : T.Spectrum
  selectedRawTailFraction : T.Fraction
  selectedCompletedCollapsedFraction : T.Fraction
  selectedSimulation : T.Simulation
  selectedCatalog : T.Catalog
  clusterEnvironment : T.Environment
  fieldEnvironment : T.Environment
  earlyEpoch : T.Epoch
  lateEpoch : T.Epoch
  selectedCalibration : T.Calibration
  calibratedMassiveHaloRegime : T.Regime
  lowMassRegime : T.Regime
  rareObjectRegime : T.Regime
  selectedPeakAbundanceErrorBound : T.RelativeError
  equationThreeNineMassSpectrumReadout :
    EquationThreeNineMassSpectrumReadout
  sharpKFirstPassageReadout : SharpKFirstPassageReadout
  gaussianFilterCrossingReadout : CorrelatedFilterCrossingReadout
  topHatFilterCrossingReadout : CorrelatedFilterCrossingReadout
  equationThreeNineMassSpectrumRepresentsAt :
    EquationThreeNineMassSpectrumReadout -> T.Field -> T.Filter ->
      T.Threshold -> T.Fraction -> T.Scale -> T.Spectrum -> T.Calibration ->
        T.ResolutionHistory -> Prop
  sharpKFirstPassageRepresentsAt :
    SharpKFirstPassageReadout -> T.Field -> T.Filter -> T.Trajectory ->
      T.Threshold -> T.Scale -> T.ResolutionHistory -> Prop
  correlatedFilterCrossingRepresentsAt :
    CorrelatedFilterCrossingReadout -> T.Field -> T.Filter -> T.Trajectory ->
      T.Threshold -> T.ResolutionHistory -> Prop

  modelDescribesWorld : T.Background → T.World → Prop
  hierarchicalGravitationalInstability : T.Background → Prop
  gaussianInitialFluctuationsIn : T.Field → T.Background → Prop
  homogeneousAndIsotropic : T.Field → Prop
  uniquelySpecifiedByPowerSpectrum : T.Field → Prop
  selectedScaleOccursInResolutionHistory :
    T.Scale → T.ResolutionHistory → Prop
  continuouslySmoothedAlongHistoryBy :
    T.Field → T.Filter → T.ResolutionHistory → Prop
  varianceParameterizesResolutionHistory :
    T.Field → T.Filter → T.ResolutionHistory → Prop
  linearGrowthEncodedByMovingThreshold :
    T.Field → T.Threshold → T.Epoch → Prop
  collapseThresholdImportedFromSphericalModel :
    T.Threshold → T.Background → Prop
  filterScaleMappedToMassBy :
    T.Filter → T.Scale → T.Calibration → Prop
  thresholdExcursionInterpretedAsVirializedMass :
    T.Field → T.Filter → T.Threshold → T.Calibration → Prop
  cloudInCloudMiscountAffectsRawThresholding :
    T.Field → T.Filter → Prop

  sharpKAddsIndependentGaussianModes :
    T.Field → T.Filter → Prop
  trajectoryUnderFilterHistory :
    T.Trajectory → T.Field → T.Filter → T.ResolutionHistory → Prop
  trajectoryIsMarkovBrownian :
    T.Trajectory → T.Filter → Prop
  absorbingBarrierImposedAt :
    T.Trajectory → T.Threshold → Prop
  reflectionPairsCrossedTrajectories :
    T.Trajectory → T.Threshold → Prop
  diffusionEquationWithAbsorbingBoundarySolved :
    T.Trajectory → T.Threshold → Prop
  langevinEquationRealizesSameWalk :
    T.Trajectory → T.Filter → Prop
  rawGaussianTailCounted :
    T.Field → T.Filter → T.Threshold → T.Fraction → T.Scale →
      T.Spectrum → Prop
  firstUpcrossingRateCalculated :
    T.Trajectory → T.Threshold → T.Fraction → T.Scale →
      T.Spectrum → Prop
  firstCrossingAccountsForPriorCrossings :
    T.Trajectory → T.Threshold → T.Spectrum → Prop
  firstCrossingDoublesRawTail :
    T.Fraction → T.Fraction → T.Scale → T.Spectrum → Prop
  collapsedMassFractionNormalized :
    T.Fraction → T.Scale → T.Spectrum → Prop
  differentialMassSpectrumObtained :
    T.Fraction → T.Scale → T.Spectrum → T.Calibration → Prop
  spectrumEqualsPressSchechterFormula :
    T.Spectrum → Prop

  generalFilterHasCorrelatedHistory :
    T.Field → T.Filter → Prop
  trajectoryIsNonMarkov :
    T.Trajectory → T.Filter → Prop
  noLocalSmoluchowskiEquationForSurvival :
    T.Filter → Prop
  langevinTrajectoryEnsembleGenerated :
    T.Field → T.Filter → T.Trajectory → Prop
  upAndDownCrossingBoundsCalculated :
    T.Trajectory → T.Threshold → Prop
  exactGeneralFirstCrossingAnalyticallyUnavailable :
    T.Filter → Prop
  numericalFirstCrossingSpectrumCalculated :
    T.Trajectory → T.Filter → T.Spectrum → Prop
  generalFilterHasFewerHighMassObjects :
    T.Spectrum → T.Spectrum → Prop
  generalFilterHasMoreLowMassObjects :
    T.Spectrum → T.Spectrum → Prop
  spectrumDependsOnFilter :
    T.Spectrum → T.Filter → Prop

  gaussianPowerLawSimulation :
    T.Simulation → T.Background → Prop
  friendsOfFriendsCatalog :
    T.Catalog → T.Simulation → Prop
  thresholdAndMassRelationCalibratedBy :
    T.Threshold → T.Calibration → T.Simulation → Prop
  excursionAssignmentsComparedWithCatalog :
    T.Spectrum → T.Catalog → Prop
  massiveRegionsRoughlyCorrespond :
    T.Spectrum → T.Catalog → T.Regime → Prop
  lowMassParticleIdentificationPoor :
    T.Spectrum → T.Catalog → T.Regime → Prop
  meanMassFunctionFitsReasonably :
    T.Spectrum → T.Catalog → T.Regime → Prop
  simulationRangeLimited :
    T.Simulation → Prop
  rareObjectStatisticsInsufficient :
    T.Simulation → T.Regime → Prop
  noFilterDecisivelySelected :
    T.Simulation → Prop
  relativeErrorHasNaturalPercentValue :
    T.RelativeError → Nat → Prop
  peakAbundanceOverestimatedByAtMost :
    T.Spectrum → T.Catalog → T.RelativeError → Prop
  peakAbundanceUnderestimatedByComparableAmount :
    T.Spectrum → T.Catalog → T.RelativeError → Prop

  twoBarrierHistorySelected :
    T.Trajectory → T.Threshold → T.Epoch → T.Epoch → Prop
  sharpKConditionalFirstCrossingCalculated :
    T.Trajectory → T.Epoch → T.Epoch → Prop
  generalFilterConditionalCrossingCalculatedNumerically :
    T.Trajectory → T.Filter → T.Epoch → T.Epoch → Prop
  constrainedMassFunctionObtained :
    T.Spectrum → T.Environment → T.Epoch → Prop
  massiveClustersBuiltFromBiasedMassiveProgenitors :
    T.Environment → T.Epoch → T.Epoch → Prop
  constrainedPredictionAgreesWithSimulation :
    T.Spectrum → T.Simulation → Prop

  cloudInCloudSolvedWithinExcursionSet :
    T.Field → Prop
  fieldScaleToHaloMapRemainsModelDependent :
    T.Field → T.Calibration → Prop
  localFilterMissesHaloEdges :
    T.Filter → T.Regime → Prop
  excursionSetBreaksDownAtLowMass :
    T.Regime → Prop
  highMassStatisticalEstimateReasonable :
    T.Spectrum → T.Regime → Prop
  galaxyApplicationRequiresDissipativePhysics :
    T.Spectrum → Prop

namespace ExcursionSetFramework

variable {T : ExcursionSetTypes}

def ResolutionHierarchySetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.selectedScaleOccursInResolutionHistory
      framework.selectedScale framework.selectedResolutionHistory ∧
    framework.continuouslySmoothedAlongHistoryBy
        framework.initialDensityField framework.sharpKFilter
          framework.selectedResolutionHistory ∧
      framework.continuouslySmoothedAlongHistoryBy
          framework.initialDensityField framework.gaussianFilter
            framework.selectedResolutionHistory ∧
        framework.continuouslySmoothedAlongHistoryBy
            framework.initialDensityField framework.topHatFilter
              framework.selectedResolutionHistory ∧
          framework.varianceParameterizesResolutionHistory
            framework.initialDensityField framework.sharpKFilter
              framework.selectedResolutionHistory

def GaussianHierarchySetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.modelDescribesWorld
      framework.selectedBackground framework.selectedWorld ∧
    framework.hierarchicalGravitationalInstability
        framework.selectedBackground ∧
      framework.gaussianInitialFluctuationsIn
          framework.initialDensityField framework.selectedBackground ∧
        framework.homogeneousAndIsotropic framework.initialDensityField ∧
          framework.uniquelySpecifiedByPowerSpectrum
              framework.initialDensityField ∧
            framework.ResolutionHierarchySetup ∧
              framework.linearGrowthEncodedByMovingThreshold
                framework.initialDensityField framework.collapseThreshold
                  framework.lateEpoch ∧
                framework.collapseThresholdImportedFromSphericalModel
                  framework.collapseThreshold
                    framework.selectedBackground

theorem gaussian_hierarchy_retains_continuous_resolution_history
    (framework : ExcursionSetFramework T)
    (hierarchy : framework.GaussianHierarchySetup) :
    framework.ResolutionHierarchySetup :=
  hierarchy.2.2.2.2.2.1

def ThresholdMassInterpretationSetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.filterScaleMappedToMassBy
      framework.sharpKFilter framework.selectedScale
        framework.selectedCalibration ∧
    framework.thresholdExcursionInterpretedAsVirializedMass
      framework.initialDensityField framework.sharpKFilter
        framework.collapseThreshold framework.selectedCalibration ∧
      framework.cloudInCloudMiscountAffectsRawThresholding
        framework.initialDensityField framework.sharpKFilter

def EstablishedExcursionSetSetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.GaussianHierarchySetup ∧
    framework.ThresholdMassInterpretationSetup

theorem gaussian_hierarchy_and_threshold_mapping_establish_excursion_setup
    (framework : ExcursionSetFramework T)
    (hierarchy : framework.GaussianHierarchySetup)
    (mapping : framework.ThresholdMassInterpretationSetup) :
    framework.EstablishedExcursionSetSetup :=
  ⟨hierarchy, mapping⟩

def SharpKFirstCrossingLocalSetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.sharpKAddsIndependentGaussianModes
      framework.initialDensityField framework.sharpKFilter ∧
    framework.trajectoryUnderFilterHistory
        framework.selectedTrajectory framework.initialDensityField
          framework.sharpKFilter framework.selectedResolutionHistory ∧
      framework.trajectoryIsMarkovBrownian
          framework.selectedTrajectory framework.sharpKFilter ∧
        framework.absorbingBarrierImposedAt
          framework.selectedTrajectory framework.collapseThreshold

def SharpKFirstCrossingSetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.EstablishedExcursionSetSetup ∧
    framework.SharpKFirstCrossingLocalSetup

theorem sharp_k_setup_retains_continuous_resolution_history
    (framework : ExcursionSetFramework T)
    (setup : framework.SharpKFirstCrossingSetup) :
    framework.ResolutionHierarchySetup ∧
      framework.trajectoryUnderFilterHistory
        framework.selectedTrajectory framework.initialDensityField
          framework.sharpKFilter framework.selectedResolutionHistory :=
  ⟨framework.gaussian_hierarchy_retains_continuous_resolution_history
      setup.1.1,
    setup.2.2.1⟩

/--
The selected equation-(3.9) readout is attached to the exact initial field,
sharp-k filter, collapse threshold, completed fraction, scale, spectrum,
calibration, and resolution history used by the first-crossing route. The
formula remains Bond-et-al.-local.
-/
def EquationThreeNineMassSpectrumFormulaAt
    (framework : ExcursionSetFramework T) : Prop :=
  framework.equationThreeNineMassSpectrumRepresentsAt
      framework.equationThreeNineMassSpectrumReadout
        framework.initialDensityField framework.sharpKFilter
          framework.collapseThreshold
            framework.selectedCompletedCollapsedFraction
              framework.selectedScale framework.sharpKSpectrum
                framework.selectedCalibration
                  framework.selectedResolutionHistory /\
    framework.equationThreeNineMassSpectrumReadout.SourceFormulaAt

/--
The selected sharp-k readout carries the reflected Gaussian, independent
increments, absorbing diffusion, Langevin force, and first-passage mass
fraction at the same threshold and variance as equation (3.9).
-/
def SharpKFirstPassageSourceFormulaAt
    (framework : ExcursionSetFramework T) : Prop :=
  framework.sharpKFirstPassageRepresentsAt
      framework.sharpKFirstPassageReadout framework.initialDensityField
        framework.sharpKFilter framework.selectedTrajectory
          framework.collapseThreshold framework.selectedScale
            framework.selectedResolutionHistory /\
    framework.sharpKFirstPassageReadout.SourceFormulaAt /\
      framework.sharpKFirstPassageReadout.collapseBarrierValue =
          framework.equationThreeNineMassSpectrumReadout.collapseBarrierValue /\
        framework.sharpKFirstPassageReadout.varianceValue =
          framework.equationThreeNineMassSpectrumReadout.varianceValueAt
            framework.equationThreeNineMassSpectrumReadout.selectedMassValue

/--
Both correlated filters retain their own Gaussian one-point distribution,
history-dependent survival transition, absorbing boundary, and distinct
integer first-crossing bounds.
-/
def GeneralFilterCrossingSourceFormulaAt
    (framework : ExcursionSetFramework T) : Prop :=
  framework.sharpKFilter ≠ framework.gaussianFilter /\
    framework.sharpKFilter ≠ framework.topHatFilter /\
      framework.gaussianFilter ≠ framework.topHatFilter /\
        framework.correlatedFilterCrossingRepresentsAt
            framework.gaussianFilterCrossingReadout
              framework.initialDensityField framework.gaussianFilter
                framework.selectedTrajectory framework.collapseThreshold
                  framework.selectedResolutionHistory /\
          framework.gaussianFilterCrossingReadout.SourceFormulaAt /\
            framework.correlatedFilterCrossingRepresentsAt
                framework.topHatFilterCrossingReadout
                  framework.initialDensityField framework.topHatFilter
                    framework.selectedTrajectory framework.collapseThreshold
                      framework.selectedResolutionHistory /\
              framework.topHatFilterCrossingReadout.SourceFormulaAt /\
                framework.gaussianFilterCrossingReadout.collapseBarrierValue =
                    framework.sharpKFirstPassageReadout.collapseBarrierValue /\
                  framework.topHatFilterCrossingReadout.collapseBarrierValue =
                    framework.sharpKFirstPassageReadout.collapseBarrierValue

/--
The exact outputs of the sharp `k`-space reflection, diffusion, and
first-passage calculation.
-/
def SharpKFirstCrossingCalculation
    (framework : ExcursionSetFramework T) : Prop :=
  framework.SharpKFirstCrossingSetup →
    framework.reflectionPairsCrossedTrajectories
        framework.selectedTrajectory framework.collapseThreshold ∧
      framework.diffusionEquationWithAbsorbingBoundarySolved
          framework.selectedTrajectory framework.collapseThreshold ∧
        framework.langevinEquationRealizesSameWalk
            framework.selectedTrajectory framework.sharpKFilter ∧
          framework.rawGaussianTailCounted
            framework.initialDensityField framework.sharpKFilter
              framework.collapseThreshold framework.selectedRawTailFraction
                framework.selectedScale framework.sharpKSpectrum ∧
            framework.firstUpcrossingRateCalculated
              framework.selectedTrajectory framework.collapseThreshold
                framework.selectedCompletedCollapsedFraction
                  framework.selectedScale framework.sharpKSpectrum ∧
              framework.firstCrossingAccountsForPriorCrossings
                framework.selectedTrajectory framework.collapseThreshold
                  framework.sharpKSpectrum ∧
                framework.firstCrossingDoublesRawTail
                    framework.selectedRawTailFraction
                      framework.selectedCompletedCollapsedFraction
                        framework.selectedScale framework.sharpKSpectrum ∧
                  framework.collapsedMassFractionNormalized
                      framework.selectedCompletedCollapsedFraction
                        framework.selectedScale framework.sharpKSpectrum ∧
                    framework.differentialMassSpectrumObtained
                      framework.selectedCompletedCollapsedFraction
                        framework.selectedScale framework.sharpKSpectrum
                          framework.selectedCalibration ∧
                      framework.spectrumEqualsPressSchechterFormula
                        framework.sharpKSpectrum ∧
                        framework.EquationThreeNineMassSpectrumFormulaAt ∧
                          framework.SharpKFirstPassageSourceFormulaAt

def EstablishedSharpKMassSpectrum
    (framework : ExcursionSetFramework T) : Prop :=
  framework.SharpKFirstCrossingSetup ∧
    framework.reflectionPairsCrossedTrajectories
        framework.selectedTrajectory framework.collapseThreshold ∧
      framework.diffusionEquationWithAbsorbingBoundarySolved
          framework.selectedTrajectory framework.collapseThreshold ∧
        framework.langevinEquationRealizesSameWalk
            framework.selectedTrajectory framework.sharpKFilter ∧
          framework.rawGaussianTailCounted
        framework.initialDensityField framework.sharpKFilter
          framework.collapseThreshold framework.selectedRawTailFraction
            framework.selectedScale framework.sharpKSpectrum ∧
            framework.firstUpcrossingRateCalculated
                framework.selectedTrajectory framework.collapseThreshold
                  framework.selectedCompletedCollapsedFraction
                    framework.selectedScale framework.sharpKSpectrum ∧
              framework.firstCrossingAccountsForPriorCrossings
                  framework.selectedTrajectory framework.collapseThreshold
                    framework.sharpKSpectrum ∧
                framework.firstCrossingDoublesRawTail
                    framework.selectedRawTailFraction
                      framework.selectedCompletedCollapsedFraction
                        framework.selectedScale framework.sharpKSpectrum ∧
                  framework.collapsedMassFractionNormalized
                      framework.selectedCompletedCollapsedFraction
                        framework.selectedScale framework.sharpKSpectrum ∧
                    framework.differentialMassSpectrumObtained
                        framework.selectedCompletedCollapsedFraction
                          framework.selectedScale framework.sharpKSpectrum
                          framework.selectedCalibration ∧
                      framework.spectrumEqualsPressSchechterFormula
                        framework.sharpKSpectrum

theorem sharp_k_absorbing_barrier_establishes_normalized_mass_spectrum
    (framework : ExcursionSetFramework T)
    (setup : framework.SharpKFirstCrossingSetup)
    (calculation : framework.SharpKFirstCrossingCalculation) :
    framework.EstablishedSharpKMassSpectrum := by
  rcases calculation setup with
    ⟨reflection, diffusion, langevin, raw, firstRate, priorCrossings,
      doublesRawTail, normalized, differential, pressSchechter, _formula,
      _firstPassage⟩
  exact
    ⟨setup, reflection, diffusion, langevin, raw, firstRate,
      priorCrossings, doublesRawTail, normalized, differential,
      pressSchechter⟩

/--
The source-map sharp-k output retains the established first-crossing spectrum
together with the literal equation-(3.9) mass-spectrum formula.
-/
def SharpKMassSpectrumResult
    (framework : ExcursionSetFramework T) : Prop :=
  framework.EstablishedSharpKMassSpectrum ∧
    framework.EquationThreeNineMassSpectrumFormulaAt ∧
      framework.SharpKFirstPassageSourceFormulaAt

theorem
    sharp_k_absorbing_barrier_establishes_normalized_mass_spectrum_with_equation_three_nine
    (framework : ExcursionSetFramework T)
    (setup : framework.SharpKFirstCrossingSetup)
    (calculation : framework.SharpKFirstCrossingCalculation) :
    framework.SharpKMassSpectrumResult := by
  rcases calculation setup with
    ⟨reflection, diffusion, langevin, raw, firstRate, priorCrossings,
      doublesRawTail, normalized, differential, pressSchechter, formula,
      firstPassage⟩
  exact
    ⟨⟨setup, reflection, diffusion, langevin, raw, firstRate,
        priorCrossings, doublesRawTail, normalized, differential,
        pressSchechter⟩,
      formula, firstPassage⟩

theorem sharp_k_mass_spectrum_result_retains_equation_three_nine
    (framework : ExcursionSetFramework T)
    (result : framework.SharpKMassSpectrumResult) :
    framework.EquationThreeNineMassSpectrumFormulaAt :=
  result.2.1

theorem sharp_k_mass_spectrum_result_retains_reflection_diffusion_and_first_passage
    (framework : ExcursionSetFramework T)
    (result : framework.SharpKMassSpectrumResult) :
    framework.SharpKFirstPassageSourceFormulaAt :=
  result.2.2

theorem sharp_k_mass_spectrum_distinguishes_one_point_and_survival_densities
    (framework : ExcursionSetFramework T)
    (result : framework.SharpKMassSpectrumResult) :
    0 <
        framework.sharpKFirstPassageReadout.unrestrictedDensityValueAt
          framework.sharpKFirstPassageReadout.collapseBarrierValue /\
      framework.sharpKFirstPassageReadout.survivingDensityValueAt
          framework.sharpKFirstPassageReadout.collapseBarrierValue = 0 :=
  framework.sharpKFirstPassageReadout
    |>.unrestricted_and_surviving_distributions_disagree_at_barrier
      result.2.2.2.1

theorem sharp_k_mass_spectrum_derives_factor_two_from_reflected_prior_crossings
    (framework : ExcursionSetFramework T)
    (result : framework.SharpKMassSpectrumResult) :
    framework.sharpKFirstPassageReadout.absorbedFirstCrossingFractionValue =
      2 * framework.sharpKFirstPassageReadout.rawGaussianTailFractionValue :=
  framework.sharpKFirstPassageReadout
    |>.reflected_prior_crossings_double_the_raw_gaussian_tail
      result.2.2.2.1.2.2.2.2.2.2.2

/-- Source-specific commitments; the local-equation claim is not a universal kernel nonexistence theorem. -/
def GeneralFilterLocalSetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.trajectoryUnderFilterHistory
      framework.selectedTrajectory framework.initialDensityField
        framework.gaussianFilter framework.selectedResolutionHistory ∧
    framework.trajectoryUnderFilterHistory
        framework.selectedTrajectory framework.initialDensityField
          framework.topHatFilter framework.selectedResolutionHistory ∧
      framework.generalFilterHasCorrelatedHistory
          framework.initialDensityField framework.gaussianFilter ∧
        framework.generalFilterHasCorrelatedHistory
          framework.initialDensityField framework.topHatFilter ∧
          framework.trajectoryIsNonMarkov
              framework.selectedTrajectory framework.gaussianFilter ∧
            framework.trajectoryIsNonMarkov
              framework.selectedTrajectory framework.topHatFilter ∧
              framework.noLocalSmoluchowskiEquationForSurvival
                  framework.gaussianFilter ∧
                framework.noLocalSmoluchowskiEquationForSurvival
                  framework.topHatFilter

def GeneralFilterSetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.EstablishedExcursionSetSetup ∧
    framework.GeneralFilterLocalSetup

def GeneralFilterCalculation
    (framework : ExcursionSetFramework T) : Prop :=
  framework.GeneralFilterSetup →
    framework.langevinTrajectoryEnsembleGenerated
        framework.initialDensityField framework.gaussianFilter
          framework.selectedTrajectory ∧
      framework.langevinTrajectoryEnsembleGenerated
          framework.initialDensityField framework.topHatFilter
            framework.selectedTrajectory ∧
        framework.upAndDownCrossingBoundsCalculated
            framework.selectedTrajectory framework.collapseThreshold ∧
          framework.exactGeneralFirstCrossingAnalyticallyUnavailable
              framework.gaussianFilter ∧
            framework.exactGeneralFirstCrossingAnalyticallyUnavailable
                framework.topHatFilter ∧
              framework.numericalFirstCrossingSpectrumCalculated
                  framework.selectedTrajectory framework.gaussianFilter
                    framework.gaussianSpectrum ∧
                framework.numericalFirstCrossingSpectrumCalculated
                    framework.selectedTrajectory framework.topHatFilter
                      framework.topHatSpectrum ∧
                  framework.generalFilterHasFewerHighMassObjects
                      framework.gaussianSpectrum framework.sharpKSpectrum ∧
                    framework.generalFilterHasFewerHighMassObjects
                        framework.topHatSpectrum framework.sharpKSpectrum ∧
                      framework.generalFilterHasMoreLowMassObjects
                          framework.gaussianSpectrum framework.sharpKSpectrum ∧
                        framework.generalFilterHasMoreLowMassObjects
                            framework.topHatSpectrum framework.sharpKSpectrum ∧
                          framework.spectrumDependsOnFilter
                              framework.gaussianSpectrum
                                framework.gaussianFilter ∧
                            framework.spectrumDependsOnFilter
                              framework.topHatSpectrum framework.topHatFilter ∧
                              framework.GeneralFilterCrossingSourceFormulaAt

def EstablishedGeneralFilterAssessment
    (framework : ExcursionSetFramework T) : Prop :=
  framework.GeneralFilterSetup ∧
    framework.langevinTrajectoryEnsembleGenerated
        framework.initialDensityField framework.gaussianFilter
          framework.selectedTrajectory ∧
      framework.langevinTrajectoryEnsembleGenerated
          framework.initialDensityField framework.topHatFilter
            framework.selectedTrajectory ∧
        framework.upAndDownCrossingBoundsCalculated
            framework.selectedTrajectory framework.collapseThreshold ∧
          framework.exactGeneralFirstCrossingAnalyticallyUnavailable
              framework.gaussianFilter ∧
            framework.exactGeneralFirstCrossingAnalyticallyUnavailable
                framework.topHatFilter ∧
              framework.numericalFirstCrossingSpectrumCalculated
                  framework.selectedTrajectory framework.gaussianFilter
                    framework.gaussianSpectrum ∧
                framework.numericalFirstCrossingSpectrumCalculated
                    framework.selectedTrajectory framework.topHatFilter
                      framework.topHatSpectrum ∧
                  framework.generalFilterHasFewerHighMassObjects
                      framework.gaussianSpectrum framework.sharpKSpectrum ∧
                    framework.generalFilterHasFewerHighMassObjects
                        framework.topHatSpectrum framework.sharpKSpectrum ∧
                      framework.generalFilterHasMoreLowMassObjects
                          framework.gaussianSpectrum framework.sharpKSpectrum ∧
                        framework.generalFilterHasMoreLowMassObjects
                            framework.topHatSpectrum
                              framework.sharpKSpectrum ∧
                          framework.spectrumDependsOnFilter
                              framework.gaussianSpectrum
                                framework.gaussianFilter ∧
                            framework.spectrumDependsOnFilter
                              framework.topHatSpectrum framework.topHatFilter ∧
                              framework.GeneralFilterCrossingSourceFormulaAt

theorem correlated_filter_histories_require_numerical_first_crossings
    (framework : ExcursionSetFramework T)
    (setup : framework.GeneralFilterSetup)
    (calculation : framework.GeneralFilterCalculation) :
    framework.EstablishedGeneralFilterAssessment :=
  ⟨setup, calculation setup⟩

theorem general_filter_assessment_retains_selected_crossing_formula_readouts
    (framework : ExcursionSetFramework T)
    (assessment : framework.EstablishedGeneralFilterAssessment) :
    framework.GeneralFilterCrossingSourceFormulaAt := by
  rcases assessment with
    ⟨_setup, _gaussianEnsemble, _topHatEnsemble, _bounds,
      _gaussianUnavailable, _topHatUnavailable, _gaussianSpectrum,
      _topHatSpectrum, _gaussianHigh, _topHatHigh, _gaussianLow,
      _topHatLow, _gaussianDependence, _topHatDependence, formulas⟩
  exact formulas

theorem correlated_filter_assessment_retains_distinct_assigned_readouts
    (framework : ExcursionSetFramework T)
    (assessment : framework.EstablishedGeneralFilterAssessment) :
    (0 < framework.gaussianFilterCrossingReadout.unrestrictedOnePointDensityValueAt
            framework.gaussianFilterCrossingReadout.collapseBarrierValue /\
        framework.gaussianFilterCrossingReadout.survivingDensityValueAt
            framework.gaussianFilterCrossingReadout.collapseBarrierValue = 0 /\
          Not
            (CorrelatedFilterCrossingReadout.SingleValueFitsAssignedProbabilitiesAt
              framework.gaussianFilterCrossingReadout)) /\
      (0 < framework.topHatFilterCrossingReadout.unrestrictedOnePointDensityValueAt
            framework.topHatFilterCrossingReadout.collapseBarrierValue /\
        framework.topHatFilterCrossingReadout.survivingDensityValueAt
            framework.topHatFilterCrossingReadout.collapseBarrierValue = 0 /\
          Not
            (CorrelatedFilterCrossingReadout.SingleValueFitsAssignedProbabilitiesAt
              framework.topHatFilterCrossingReadout)) := by
  have formulas :=
    framework.general_filter_assessment_retains_selected_crossing_formula_readouts
      assessment
  exact
    ⟨framework.gaussianFilterCrossingReadout
        |>.assigned_density_and_probability_readouts_remain_distinct
          formulas.2.2.2.2.1,
      framework.topHatFilterCrossingReadout
        |>.assigned_density_and_probability_readouts_remain_distinct
          formulas.2.2.2.2.2.2.1⟩

def NBodyComparisonLocalSetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.gaussianPowerLawSimulation
      framework.selectedSimulation framework.selectedBackground ∧
    framework.friendsOfFriendsCatalog
        framework.selectedCatalog framework.selectedSimulation ∧
      framework.thresholdAndMassRelationCalibratedBy
          framework.collapseThreshold framework.selectedCalibration
            framework.selectedSimulation ∧
        framework.excursionAssignmentsComparedWithCatalog
          framework.sharpKSpectrum framework.selectedCatalog ∧
          framework.excursionAssignmentsComparedWithCatalog
            framework.gaussianSpectrum framework.selectedCatalog ∧
            framework.excursionAssignmentsComparedWithCatalog
              framework.topHatSpectrum framework.selectedCatalog

def NBodyComparisonSetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.EstablishedSharpKMassSpectrum ∧
    framework.EstablishedGeneralFilterAssessment ∧
      framework.NBodyComparisonLocalSetup

def NBodyComparisonCalculation
    (framework : ExcursionSetFramework T) : Prop :=
  framework.NBodyComparisonSetup →
    framework.massiveRegionsRoughlyCorrespond
        framework.sharpKSpectrum framework.selectedCatalog
          framework.calibratedMassiveHaloRegime ∧
      framework.lowMassParticleIdentificationPoor
          framework.sharpKSpectrum framework.selectedCatalog
            framework.lowMassRegime ∧
        framework.lowMassParticleIdentificationPoor
            framework.gaussianSpectrum framework.selectedCatalog
              framework.lowMassRegime ∧
          framework.lowMassParticleIdentificationPoor
              framework.topHatSpectrum framework.selectedCatalog
                framework.lowMassRegime ∧
            framework.meanMassFunctionFitsReasonably
                framework.sharpKSpectrum framework.selectedCatalog
                  framework.calibratedMassiveHaloRegime ∧
              framework.meanMassFunctionFitsReasonably
                  framework.gaussianSpectrum framework.selectedCatalog
                    framework.calibratedMassiveHaloRegime ∧
                framework.meanMassFunctionFitsReasonably
                    framework.topHatSpectrum framework.selectedCatalog
                      framework.calibratedMassiveHaloRegime ∧
                  framework.simulationRangeLimited
                      framework.selectedSimulation ∧
                    framework.rareObjectStatisticsInsufficient
                        framework.selectedSimulation framework.rareObjectRegime ∧
                      framework.noFilterDecisivelySelected
                          framework.selectedSimulation ∧
                        framework.relativeErrorHasNaturalPercentValue
                            framework.selectedPeakAbundanceErrorBound 20 ∧
                          framework.peakAbundanceOverestimatedByAtMost
                              framework.sharpKSpectrum
                                framework.selectedCatalog
                                  framework.selectedPeakAbundanceErrorBound ∧
                            framework.peakAbundanceUnderestimatedByComparableAmount
                                framework.gaussianSpectrum
                                  framework.selectedCatalog
                                    framework.selectedPeakAbundanceErrorBound ∧
                              framework.peakAbundanceUnderestimatedByComparableAmount
                                framework.topHatSpectrum
                                  framework.selectedCatalog
                                    framework.selectedPeakAbundanceErrorBound

def QualifiedNBodyAssessment
    (framework : ExcursionSetFramework T) : Prop :=
  framework.NBodyComparisonSetup ∧
    framework.massiveRegionsRoughlyCorrespond
        framework.sharpKSpectrum framework.selectedCatalog
          framework.calibratedMassiveHaloRegime ∧
      framework.lowMassParticleIdentificationPoor
          framework.sharpKSpectrum framework.selectedCatalog
            framework.lowMassRegime ∧
        framework.lowMassParticleIdentificationPoor
            framework.gaussianSpectrum framework.selectedCatalog
              framework.lowMassRegime ∧
          framework.lowMassParticleIdentificationPoor
              framework.topHatSpectrum framework.selectedCatalog
                framework.lowMassRegime ∧
            framework.meanMassFunctionFitsReasonably
                framework.sharpKSpectrum framework.selectedCatalog
                  framework.calibratedMassiveHaloRegime ∧
              framework.meanMassFunctionFitsReasonably
                  framework.gaussianSpectrum framework.selectedCatalog
                    framework.calibratedMassiveHaloRegime ∧
                framework.meanMassFunctionFitsReasonably
                    framework.topHatSpectrum framework.selectedCatalog
                      framework.calibratedMassiveHaloRegime ∧
                  framework.simulationRangeLimited
                      framework.selectedSimulation ∧
                    framework.rareObjectStatisticsInsufficient
                        framework.selectedSimulation
                          framework.rareObjectRegime ∧
                      framework.noFilterDecisivelySelected
                          framework.selectedSimulation ∧
                        framework.relativeErrorHasNaturalPercentValue
                            framework.selectedPeakAbundanceErrorBound 20 ∧
                          framework.peakAbundanceOverestimatedByAtMost
                              framework.sharpKSpectrum
                                framework.selectedCatalog
                                  framework.selectedPeakAbundanceErrorBound ∧
                            framework.peakAbundanceUnderestimatedByComparableAmount
                                framework.gaussianSpectrum
                                  framework.selectedCatalog
                                    framework.selectedPeakAbundanceErrorBound ∧
                              framework.peakAbundanceUnderestimatedByComparableAmount
                                framework.topHatSpectrum
                                  framework.selectedCatalog
                                    framework.selectedPeakAbundanceErrorBound

theorem mean_mass_function_agreement_retains_particle_level_failure
    (framework : ExcursionSetFramework T)
    (setup : framework.NBodyComparisonSetup)
    (calculation : framework.NBodyComparisonCalculation) :
    framework.QualifiedNBodyAssessment :=
  ⟨setup, calculation setup⟩

/--
Journal p. 454: the sharp-`k` Press-Schechter curve overshoots the peak by at
most 20 percent, while the Gaussian and top-hat curves undershoot it by
comparable amounts.
-/
theorem qualified_nbody_assessment_retains_peak_abundance_comparison
    (framework : ExcursionSetFramework T)
    (assessment : framework.QualifiedNBodyAssessment) :
    framework.relativeErrorHasNaturalPercentValue
        framework.selectedPeakAbundanceErrorBound 20 ∧
      framework.peakAbundanceOverestimatedByAtMost
          framework.sharpKSpectrum framework.selectedCatalog
            framework.selectedPeakAbundanceErrorBound ∧
        framework.peakAbundanceUnderestimatedByComparableAmount
            framework.gaussianSpectrum framework.selectedCatalog
              framework.selectedPeakAbundanceErrorBound ∧
          framework.peakAbundanceUnderestimatedByComparableAmount
            framework.topHatSpectrum framework.selectedCatalog
              framework.selectedPeakAbundanceErrorBound := by
  rcases assessment with
    ⟨_setup, _massive, _sharpLow, _gaussianLow, _topHatLow, _sharpMean,
      _gaussianMean, _topHatMean, _range, _rare, _selection, percent,
      sharpOverestimate, gaussianUnderestimate, topHatUnderestimate⟩
  exact
    ⟨percent, sharpOverestimate, gaussianUnderestimate,
      topHatUnderestimate⟩

def TwoBarrierLocalSetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.twoBarrierHistorySelected
      framework.selectedTrajectory framework.collapseThreshold
        framework.earlyEpoch framework.lateEpoch ∧
    framework.trajectoryIsMarkovBrownian
      framework.selectedTrajectory framework.sharpKFilter

def TwoBarrierSetup
    (framework : ExcursionSetFramework T) : Prop :=
  framework.EstablishedSharpKMassSpectrum ∧
    framework.TwoBarrierLocalSetup

def TwoBarrierCalculation
    (framework : ExcursionSetFramework T) : Prop :=
  framework.TwoBarrierSetup →
    framework.sharpKConditionalFirstCrossingCalculated
        framework.selectedTrajectory framework.earlyEpoch
          framework.lateEpoch ∧
      framework.generalFilterConditionalCrossingCalculatedNumerically
          framework.selectedTrajectory framework.gaussianFilter
            framework.earlyEpoch framework.lateEpoch ∧
        framework.generalFilterConditionalCrossingCalculatedNumerically
            framework.selectedTrajectory framework.topHatFilter
              framework.earlyEpoch framework.lateEpoch ∧
          framework.constrainedMassFunctionObtained
              framework.sharpKSpectrum framework.clusterEnvironment
                framework.earlyEpoch ∧
            framework.massiveClustersBuiltFromBiasedMassiveProgenitors
                framework.clusterEnvironment framework.earlyEpoch
                  framework.lateEpoch ∧
              framework.constrainedPredictionAgreesWithSimulation
                framework.sharpKSpectrum framework.selectedSimulation

def EstablishedMergerAndBiasResult
    (framework : ExcursionSetFramework T) : Prop :=
  framework.TwoBarrierSetup ∧
    framework.sharpKConditionalFirstCrossingCalculated
        framework.selectedTrajectory framework.earlyEpoch
          framework.lateEpoch ∧
      framework.generalFilterConditionalCrossingCalculatedNumerically
          framework.selectedTrajectory framework.gaussianFilter
            framework.earlyEpoch framework.lateEpoch ∧
        framework.generalFilterConditionalCrossingCalculatedNumerically
            framework.selectedTrajectory framework.topHatFilter
              framework.earlyEpoch framework.lateEpoch ∧
          framework.constrainedMassFunctionObtained
              framework.sharpKSpectrum framework.clusterEnvironment
                framework.earlyEpoch ∧
            framework.massiveClustersBuiltFromBiasedMassiveProgenitors
                framework.clusterEnvironment framework.earlyEpoch
                  framework.lateEpoch ∧
              framework.constrainedPredictionAgreesWithSimulation
                framework.sharpKSpectrum framework.selectedSimulation

theorem two_barrier_absorption_establishes_merger_bias_result
    (framework : ExcursionSetFramework T)
    (setup : framework.TwoBarrierSetup)
    (calculation : framework.TwoBarrierCalculation) :
    framework.EstablishedMergerAndBiasResult :=
  ⟨setup, calculation setup⟩

def QualifiedScopeLocal
    (framework : ExcursionSetFramework T) : Prop :=
  framework.cloudInCloudSolvedWithinExcursionSet
      framework.initialDensityField ∧
    framework.fieldScaleToHaloMapRemainsModelDependent
        framework.initialDensityField framework.selectedCalibration ∧
      framework.localFilterMissesHaloEdges
          framework.sharpKFilter framework.lowMassRegime ∧
        framework.excursionSetBreaksDownAtLowMass
            framework.lowMassRegime ∧
          framework.highMassStatisticalEstimateReasonable
              framework.sharpKSpectrum
                framework.calibratedMassiveHaloRegime ∧
            framework.galaxyApplicationRequiresDissipativePhysics
              framework.sharpKSpectrum

def EstablishedQualifiedScope
    (framework : ExcursionSetFramework T) : Prop :=
  framework.EstablishedSharpKMassSpectrum ∧
    framework.EstablishedGeneralFilterAssessment ∧
      framework.QualifiedNBodyAssessment ∧
        framework.QualifiedScopeLocal

theorem dependent_results_and_scope_establish_qualified_scope
    (framework : ExcursionSetFramework T)
    (sharpK : framework.EstablishedSharpKMassSpectrum)
    (general : framework.EstablishedGeneralFilterAssessment)
    (simulation : framework.QualifiedNBodyAssessment)
    (scope : framework.QualifiedScopeLocal) :
    framework.EstablishedQualifiedScope :=
  ⟨sharpK, general, simulation, scope⟩

def CompletePaperResult
    (framework : ExcursionSetFramework T) : Prop :=
  framework.EstablishedExcursionSetSetup ∧
    framework.SharpKMassSpectrumResult ∧
      framework.EstablishedGeneralFilterAssessment ∧
        framework.QualifiedNBodyAssessment ∧
          framework.EstablishedMergerAndBiasResult ∧
            framework.EstablishedQualifiedScope

theorem independent_routes_establish_complete_qualified_result
    (framework : ExcursionSetFramework T)
    (setup : framework.EstablishedExcursionSetSetup)
    (sharpK : framework.SharpKMassSpectrumResult)
    (general : framework.EstablishedGeneralFilterAssessment)
    (simulation : framework.QualifiedNBodyAssessment)
    (merger : framework.EstablishedMergerAndBiasResult)
    (scope : framework.EstablishedQualifiedScope) :
    framework.CompletePaperResult :=
  ⟨setup, sharpK, general, simulation, merger, scope⟩

def toSharedThresholdedAbundanceContext
    (framework : ExcursionSetFramework T) :
    ThresholdedCollapseAbundanceContext
      T.Field T.Background T.Spectrum where
  Fraction := T.Fraction
  Regime := T.Scale
  selectedField := framework.initialDensityField
  selectedPopulation := framework.selectedBackground
  selectedRawFraction := framework.selectedRawTailFraction
  selectedCompletedFraction := framework.selectedCompletedCollapsedFraction
  selectedSpectrum := framework.sharpKSpectrum
  selectedRegime := framework.selectedScale
  thresholdCountingSetupFor := fun field population regime spectrum =>
    field = framework.initialDensityField ∧
      population = framework.selectedBackground ∧
        regime = framework.selectedScale ∧
          spectrum = framework.sharpKSpectrum ∧
            framework.SharpKFirstCrossingSetup
  rawThresholdFractionFor := fun field population fraction regime spectrum =>
    field = framework.initialDensityField ∧
      population = framework.selectedBackground ∧
        fraction = framework.selectedRawTailFraction ∧
          regime = framework.selectedScale ∧
            spectrum = framework.sharpKSpectrum ∧
              framework.rawGaussianTailCounted
                field framework.sharpKFilter framework.collapseThreshold
                  fraction regime spectrum
  missingMassAccountedFor :=
      fun field population raw completed regime spectrum =>
    field = framework.initialDensityField ∧
      population = framework.selectedBackground ∧
        raw = framework.selectedRawTailFraction ∧
          completed = framework.selectedCompletedCollapsedFraction ∧
            regime = framework.selectedScale ∧
              spectrum = framework.sharpKSpectrum ∧
                framework.firstCrossingAccountsForPriorCrossings
              framework.selectedTrajectory framework.collapseThreshold
                spectrum ∧
            framework.firstCrossingDoublesRawTail
                raw completed regime spectrum ∧
              framework.collapsedMassFractionNormalized
                completed regime spectrum
  normalizedDifferentialSpectrumFor :=
      fun field population completed regime spectrum =>
    field = framework.initialDensityField ∧
      population = framework.selectedBackground ∧
        completed = framework.selectedCompletedCollapsedFraction ∧
          regime = framework.selectedScale ∧
            spectrum = framework.sharpKSpectrum ∧
              framework.differentialMassSpectrumObtained
              completed regime spectrum framework.selectedCalibration ∧
            framework.spectrumEqualsPressSchechterFormula spectrum

def sharedThresholdedAbundanceModel
    (framework : ExcursionSetFramework T) :
    ThresholdedCollapseAbundanceModel
      T.Field T.Background T.Spectrum :=
  framework.toSharedThresholdedAbundanceContext.selectedModel

theorem thresholded_abundance_model_retains_paper_semantics
    (framework : ExcursionSetFramework T) :
    framework.toSharedThresholdedAbundanceContext
      |>.SelectedThresholdedCollapseAbundanceSemanticsAt
        framework.sharedThresholdedAbundanceModel :=
  rfl

/-!
The source relation retains the sharp-`k` excursion-set setup and the complete
absorbing-barrier first-crossing calculation. It contains no completed sharp-
`k` mass spectrum or shared abundance endpoint.
-/
def bondExcursionSetAbundanceDerivationObtains
    (framework : ExcursionSetFramework T) :
    BondExcursionSetAbundanceDerivation -> Prop
  | .sharpKAbsorbingBarrierFirstCrossingMassSpectrum =>
      framework.SharpKFirstCrossingSetup ∧
        framework.SharpKFirstCrossingCalculation

/--
Journal pp. 441 and 445-447: execute the sharp-`k` absorbing-barrier
calculation from its excursion-set setup, then project only the independently
shared raw threshold, prior-crossing completion, and normalized spectrum.
-/
theorem bond_sharp_k_source_inputs_make_shared_abundance_route_applicable
    (framework : ExcursionSetFramework T)
    (setup : framework.SharpKFirstCrossingSetup)
    (calculation : framework.SharpKFirstCrossingCalculation) :
    framework.toSharedThresholdedAbundanceContext
      |>.ThresholdedAbundanceRouteApplicableAt
        framework.sharedThresholdedAbundanceModel := by
  rcases calculation setup with
    ⟨_reflection, _diffusion, _langevin, raw, _firstRate, priorCrossings,
      doublesRawTail, normalized, differential, formula, _equationThreeNine,
      _firstPassage⟩
  apply
    framework.toSharedThresholdedAbundanceContext
      |>.inputs_make_thresholded_abundance_route_applicable
  · exact
      ⟨framework.thresholded_abundance_model_retains_paper_semantics,
        ⟨rfl, rfl, rfl, rfl, setup⟩⟩
  · intro _sharedSetup
    exact ⟨rfl, rfl, rfl, rfl, rfl, raw⟩
  · intro _sharedSetup
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        priorCrossings, doublesRawTail, normalized⟩
  · intro _sharedSetup _raw _accounting
    exact ⟨rfl, rfl, rfl, rfl, rfl, differential, formula⟩

/--
The sharp-`k` source calculation realizes the scoped abundance derivational
reduction without assuming `EstablishedSharpKMassSpectrum` or either shared
abundance endpoint. General-filter calculations remain outside this route.
-/
theorem
    bond_sharp_k_source_inputs_realize_shared_abundance_derivational_reduction
    (framework : ExcursionSetFramework T)
    (setup : framework.SharpKFirstCrossingSetup)
    (calculation : framework.SharpKFirstCrossingCalculation) :
    framework.toSharedThresholdedAbundanceContext
      |>.DirectThresholdedAbundanceDerivationalReductionAt
        framework.sharedThresholdedAbundanceModel :=
  framework.toSharedThresholdedAbundanceContext
    |>.applicable_route_realizes_thresholded_abundance_derivational_reduction
      (framework
        |>.bond_sharp_k_source_inputs_make_shared_abundance_route_applicable
          setup calculation)

/--
The same raw sharp-`k` setup and first-crossing calculation structurally
explain the selected normalized abundance without consuming an established
shared endpoint or derivational reduction.
-/
theorem
    bond_sharp_k_source_inputs_realize_structural_thresholded_collapse_abundance_explanation
    (framework : ExcursionSetFramework T)
    (setup : framework.SharpKFirstCrossingSetup)
    (calculation : framework.SharpKFirstCrossingCalculation) :
    framework.toSharedThresholdedAbundanceContext
      |>.DirectStructuralThresholdedCollapseAbundanceExplanationAt
        framework.sharedThresholdedAbundanceModel :=
  framework.toSharedThresholdedAbundanceContext
    |>.applicable_route_realizes_structural_thresholded_collapse_abundance_explanation
      (framework
        |>.bond_sharp_k_source_inputs_make_shared_abundance_route_applicable
          setup calculation)

/--
The typed Bond et al. source reconstructs the raw shared abundance route
instead of storing a completed abundance or ordinary explanation.
-/
theorem
    bond_source_derivation_makes_shared_abundance_route_applicable
    (framework : ExcursionSetFramework T)
    (source :
      framework.bondExcursionSetAbundanceDerivationObtains
        .sharpKAbsorbingBarrierFirstCrossingMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.ThresholdedAbundanceRouteApplicableAt
        framework.sharedThresholdedAbundanceModel := by
  rcases source with ⟨setup, calculation⟩
  exact
    framework.bond_sharp_k_source_inputs_make_shared_abundance_route_applicable
      setup calculation

/--
The typed Bond et al. source realizes the stronger source-sensitive
structural explanation while remaining distinct from Press-Schechter's
underdense-accretion derivation.
-/
theorem
    bond_source_inputs_realize_source_structural_thresholded_collapse_abundance_explanation
    (framework : ExcursionSetFramework T)
    (source :
      framework.bondExcursionSetAbundanceDerivationObtains
        .sharpKAbsorbingBarrierFirstCrossingMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt
        framework.sharedThresholdedAbundanceModel
        .sharpKAbsorbingBarrierFirstCrossingMassSpectrum
        framework.bondExcursionSetAbundanceDerivationObtains := by
  apply
    framework.toSharedThresholdedAbundanceContext
      |>.source_derivation_and_applicable_route_realize_source_structural_thresholded_collapse_abundance_explanation
        framework.sharedThresholdedAbundanceModel
        .sharpKAbsorbingBarrierFirstCrossingMassSpectrum
        framework.bondExcursionSetAbundanceDerivationObtains
  · exact source
  · exact
      framework.bond_source_derivation_makes_shared_abundance_route_applicable
        source

/-!
Journal pp. 441 and 445-447: the sharp-`k` setup and absorbing-barrier
first-crossing calculation realize the source-sensitive reduction without
identifying it with Press-Schechter's underdense-accretion correction.
-/
theorem
    bond_sharp_k_source_inputs_realize_source_abundance_derivational_reduction
    (framework : ExcursionSetFramework T)
    (setup : framework.SharpKFirstCrossingSetup)
    (calculation : framework.SharpKFirstCrossingCalculation) :
    framework.toSharedThresholdedAbundanceContext
      |>.DirectSourceThresholdedAbundanceDerivationalReductionAt
        framework.sharedThresholdedAbundanceModel
          .sharpKAbsorbingBarrierFirstCrossingMassSpectrum
          framework.bondExcursionSetAbundanceDerivationObtains := by
  have route :=
    framework
      |>.bond_sharp_k_source_inputs_make_shared_abundance_route_applicable
        setup calculation
  exact
    framework.toSharedThresholdedAbundanceContext
      |>.source_derivation_and_applicable_route_realize_source_thresholded_abundance_derivational_reduction
        framework.sharedThresholdedAbundanceModel
        .sharpKAbsorbingBarrierFirstCrossingMassSpectrum
        framework.bondExcursionSetAbundanceDerivationObtains
        ⟨setup, calculation⟩ route

theorem established_sharp_k_result_realizes_shared_threshold_counting_setup
    (framework : ExcursionSetFramework T)
    (established : framework.EstablishedSharpKMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.ThresholdCountingSetupAt
        framework.sharedThresholdedAbundanceModel := by
  rcases established with ⟨setup, _⟩
  exact ⟨framework.thresholded_abundance_model_retains_paper_semantics,
    ⟨rfl, rfl, rfl, rfl, setup⟩⟩

theorem established_sharp_k_result_realizes_shared_raw_threshold_calculation
    (framework : ExcursionSetFramework T)
    (established : framework.EstablishedSharpKMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.RawThresholdCalculationAt
        framework.sharedThresholdedAbundanceModel := by
  rcases established with
    ⟨_setup, _reflection, _diffusion, _langevin, raw, _⟩
  intro _sharedSetup
  exact ⟨rfl, rfl, rfl, rfl, rfl, raw⟩

theorem established_sharp_k_result_realizes_shared_mass_accounting
    (framework : ExcursionSetFramework T)
    (established : framework.EstablishedSharpKMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.MassAccountingCalculationAt
        framework.sharedThresholdedAbundanceModel := by
  rcases established with
    ⟨_setup, _reflection, _diffusion, _langevin, _raw, _firstRate,
      priorCrossings, doublesRawTail, normalized, _⟩
  intro _sharedSetup
  exact
    ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      priorCrossings, doublesRawTail, normalized⟩

theorem established_sharp_k_result_realizes_shared_normalized_spectrum_calculation
    (framework : ExcursionSetFramework T)
    (established : framework.EstablishedSharpKMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.NormalizedSpectrumCalculationAt
        framework.sharedThresholdedAbundanceModel := by
  rcases established with
    ⟨_setup, _reflection, _diffusion, _langevin, _raw, _firstRate,
      _priorCrossings, _doublesRawTail, _normalized, differential, formula⟩
  intro _sharedSetup _rawCalculation _accountingCalculation
  exact ⟨rfl, rfl, rfl, rfl, rfl, differential, formula⟩

theorem established_sharp_k_result_makes_shared_abundance_route_applicable
    (framework : ExcursionSetFramework T)
    (established : framework.EstablishedSharpKMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.ThresholdedAbundanceRouteApplicableAt
        framework.sharedThresholdedAbundanceModel :=
  framework.toSharedThresholdedAbundanceContext
    |>.inputs_make_thresholded_abundance_route_applicable
      (framework
        |>.established_sharp_k_result_realizes_shared_threshold_counting_setup
          established)
      (framework
        |>.established_sharp_k_result_realizes_shared_raw_threshold_calculation
          established)
      (framework
        |>.established_sharp_k_result_realizes_shared_mass_accounting
          established)
      (framework
        |>.established_sharp_k_result_realizes_shared_normalized_spectrum_calculation
          established)

/--
Journal pp. 441 and 445-447: the sharp-`k` threshold trajectory, absorbing-
barrier first-crossing completion, prior-crossing accounting, and equation-
(3.9) differential mass fraction directly realize the shared scoped
derivational reduction. General-filter exactness, particle-by-particle halo
identity, and galaxy formation remain outside this projection.
-/
theorem bond_sharp_k_route_realizes_shared_abundance_derivational_reduction
    (framework : ExcursionSetFramework T)
    (established : framework.EstablishedSharpKMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.DirectThresholdedAbundanceDerivationalReductionAt
        framework.sharedThresholdedAbundanceModel :=
  framework.toSharedThresholdedAbundanceContext
    |>.applicable_route_realizes_thresholded_abundance_derivational_reduction
      (framework
        |>.established_sharp_k_result_makes_shared_abundance_route_applicable
          established)

theorem bond_established_sharp_k_result_realizes_shared_thresholded_abundance
    (framework : ExcursionSetFramework T)
    (established : framework.EstablishedSharpKMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.EstablishedThresholdedCollapseAbundanceAt
        framework.sharedThresholdedAbundanceModel :=
  framework.toSharedThresholdedAbundanceContext
    |>.applicable_route_establishes_thresholded_collapse_abundance
      (framework
        |>.established_sharp_k_result_makes_shared_abundance_route_applicable
          established)

/--
The one-point Gaussian tail has the raw ensemble-probability role. The
first-crossing completion and differential mass function remain distinct
outputs, matching the paper's warning not to confuse one-point and survival
probabilities.
-/
theorem bond_sharp_k_route_realizes_raw_threshold_ensemble_probability
    (framework : ExcursionSetFramework T)
    (established : framework.EstablishedSharpKMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.SelectedRawThresholdEnsembleProbability :=
  framework.toSharedThresholdedAbundanceContext
    |>.established_abundance_realizes_raw_threshold_ensemble_probability
      (framework
        |>.bond_established_sharp_k_result_realizes_shared_thresholded_abundance
          established)

/--
Journal pp. 445-446: the sharp-`k` Brownian first-crossing calculation and
absorbing-barrier reflection account for prior crossings and produce the
normalized differential mass function at one direct shared model.
-/
theorem bond_established_sharp_k_result_exhibits_nonvacuous_shared_abundance
    (framework : ExcursionSetFramework T)
    (established : framework.EstablishedSharpKMassSpectrum) :
    framework.sharedThresholdedAbundanceModel
      |>.NonvacuousThresholdedCollapseAbundanceAt :=
  framework.toSharedThresholdedAbundanceContext
    |>.established_abundance_exhibits_nonvacuous_thresholded_collapse_abundance
      (framework
        |>.bond_established_sharp_k_result_realizes_shared_thresholded_abundance
          established)

def toSharedThresholdedAbundanceInterpretation
    (framework : ExcursionSetFramework T) :
    ThresholdedCollapseAbundanceInterpretation
      (ExcursionSetFramework T) T.World
        T.Field T.Background T.Spectrum where
  theoryUsesAbundanceModel := fun theory model =>
    theory = framework ∧
      model = framework.sharedThresholdedAbundanceModel ∧
        (framework.toSharedThresholdedAbundanceContext
          |>.SelectedThresholdedCollapseAbundanceSemanticsAt model)
  abundanceModelRepresentsWorld := fun model world =>
    model = framework.sharedThresholdedAbundanceModel ∧
      world = framework.selectedWorld ∧
        framework.modelDescribesWorld
          framework.selectedBackground world ∧
          (framework.toSharedThresholdedAbundanceContext
            |>.SelectedThresholdedCollapseAbundanceSemanticsAt model)
  theoryClaim := fun _ model claim =>
    framework.toSharedThresholdedAbundanceContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedThresholdedAbundanceContext.ClaimHoldsAt model claim

theorem thresholded_abundance_model_inputs_establish_theory_model_grounding
    (framework : ExcursionSetFramework T)
    (setup : framework.SharpKFirstCrossingSetup)
    (represents :
      framework.modelDescribesWorld
        framework.selectedBackground framework.selectedWorld) :
    framework.toSharedThresholdedAbundanceContext
      |>.TheoryModelGroundingAt
        framework.toSharedThresholdedAbundanceInterpretation
          framework framework.selectedWorld
            framework.sharedThresholdedAbundanceModel := by
  apply
    framework.toSharedThresholdedAbundanceContext
      |>.theory_model_inputs_establish_grounding
        framework.toSharedThresholdedAbundanceInterpretation
  · exact
      ⟨framework.thresholded_abundance_model_retains_paper_semantics,
        ⟨rfl, rfl, rfl, rfl, setup⟩⟩
  · exact
      ⟨rfl, rfl,
        framework.thresholded_abundance_model_retains_paper_semantics⟩
  · exact
      ⟨rfl, rfl, represents,
        framework.thresholded_abundance_model_retains_paper_semantics⟩
  · intro _claim claimHolds
    exact claimHolds
  · intro _claim claimHolds
    exact claimHolds

theorem bond_established_sharp_k_result_establishes_grounded_shared_abundance
    (framework : ExcursionSetFramework T)
    (sharpK : framework.EstablishedSharpKMassSpectrum)
    (represents :
      framework.modelDescribesWorld
        framework.selectedBackground framework.selectedWorld) :
    framework.toSharedThresholdedAbundanceContext
      |>.TheoryModelGroundedThresholdedCollapseAbundanceAt
        framework.toSharedThresholdedAbundanceInterpretation
          framework framework.selectedWorld
            framework.sharedThresholdedAbundanceModel := by
  have established :=
    framework
      |>.bond_established_sharp_k_result_realizes_shared_thresholded_abundance
        sharpK
  exact
    framework.toSharedThresholdedAbundanceContext
      |>.established_abundance_and_grounding_establish_grounded_result
        established
          (framework
            |>.thresholded_abundance_model_inputs_establish_theory_model_grounding
              sharpK.1 represents)

theorem bond_sharp_k_abundance_transfers_every_shared_claim
    (framework : ExcursionSetFramework T)
    (grounded :
      framework.toSharedThresholdedAbundanceContext
        |>.TheoryModelGroundedThresholdedCollapseAbundanceAt
          framework.toSharedThresholdedAbundanceInterpretation
            framework framework.selectedWorld
              framework.sharedThresholdedAbundanceModel) :
    ∀ claim : ThresholdedCollapseAbundanceClaim,
      (framework.toSharedThresholdedAbundanceContext.toTheoryModelContext
        framework.toSharedThresholdedAbundanceInterpretation
        |>.theoryEntails
          (ThresholdedCollapseAbundanceContext.abundanceTheoryAt
            framework framework.sharedThresholdedAbundanceModel)
          claim ()) ∧
        (framework.toSharedThresholdedAbundanceContext.toTheoryModelContext
          framework.toSharedThresholdedAbundanceInterpretation
          |>.trueIn
            (ThresholdedCollapseAbundanceContext.abundanceWorldAt
              framework.selectedWorld
                framework.sharedThresholdedAbundanceModel)
            claim ()) :=
  framework.toSharedThresholdedAbundanceContext
    |>.grounded_abundance_transfers_all_claims_to_theory_and_world
      grounded

namespace Countermodels

structure ReducedExcursionStageModel where
  resolutionStepCount : Nat
  stageResidualValue : Real

def HasExcursionStageSetupAt
    (model : ReducedExcursionStageModel) : Prop :=
  1 < model.resolutionStepCount

def HasExcursionStageResultAt
    (model : ReducedExcursionStageModel) : Prop :=
  model.stageResidualValue = 0

def VacuousStageCalculationAt
    (model : ReducedExcursionStageModel) : Prop :=
  HasExcursionStageSetupAt model -> HasExcursionStageResultAt model

def HasDirectEstablishedStageResultAt
    (model : ReducedExcursionStageModel) : Prop :=
  HasExcursionStageSetupAt model ∧ HasExcursionStageResultAt model

def absentResolutionHistoryStage :
    ReducedExcursionStageModel where
  resolutionStepCount := 0
  stageResidualValue := 1

theorem vacuous_stage_calculation_does_not_establish_terminal_result :
    VacuousStageCalculationAt absentResolutionHistoryStage ∧
      ¬HasDirectEstablishedStageResultAt
        absentResolutionHistoryStage := by
  norm_num [VacuousStageCalculationAt, HasExcursionStageSetupAt,
    HasExcursionStageResultAt, HasDirectEstablishedStageResultAt,
    absentResolutionHistoryStage]

structure AssignedFirstCrossingBookkeeping where
  onePointTailFractionValue : Real
  resolutionStepCount : Nat
  firstCrossingCount : Nat

def HasInteriorAssignedTailFractionAt
    (model : AssignedFirstCrossingBookkeeping) : Prop :=
  0 < model.onePointTailFractionValue ∧
    model.onePointTailFractionValue < 1

def HasRecordedFirstCrossingCountsAt
    (model : AssignedFirstCrossingBookkeeping) : Prop :=
  1 < model.resolutionStepCount ∧
    0 < model.firstCrossingCount

noncomputable def assignedTailWithoutRecordedCrossings :
    AssignedFirstCrossingBookkeeping where
  onePointTailFractionValue := 1 / 2
  resolutionStepCount := 1
  firstCrossingCount := 0

theorem an_interior_assigned_fraction_does_not_record_first_crossing_counts :
    HasInteriorAssignedTailFractionAt assignedTailWithoutRecordedCrossings ∧
      ¬HasRecordedFirstCrossingCountsAt
        assignedTailWithoutRecordedCrossings := by
  norm_num [HasInteriorAssignedTailFractionAt, HasRecordedFirstCrossingCountsAt,
    assignedTailWithoutRecordedCrossings]

noncomputable section

open Filter
open scoped Topology

/- A selected value is not continuity of a resolution field; compare actual functions. -/
structure ReducedResolutionHistoryModel where
  selectedScaleValue : Real
  smoothedFieldValue : Real
  resolutionField : Real -> Real

def HasOneSmoothedScaleAt (model : ReducedResolutionHistoryModel) : Prop :=
  0 < model.selectedScaleValue ∧ model.smoothedFieldValue ≠ 0 ∧
    model.resolutionField model.selectedScaleValue = model.smoothedFieldValue

def HasContinuousResolutionHistoryAt (model : ReducedResolutionHistoryModel) : Prop :=
  model.resolutionField 0 = 0 ∧ ContinuousOn model.resolutionField (Set.Ici 0)

def oneSmoothedScaleWithoutHistory : ReducedResolutionHistoryModel where
  selectedScaleValue := 1
  smoothedFieldValue := 1
  resolutionField := fun resolution => if resolution = 1 then 1 else 0

def oneSmoothedScaleWithContinuousHistory : ReducedResolutionHistoryModel where
  selectedScaleValue := 1
  smoothedFieldValue := 1
  resolutionField := id

theorem the_selected_spike_is_not_a_continuous_resolution_field :
    ¬ContinuousOn oneSmoothedScaleWithoutHistory.resolutionField (Set.Ici 0) := by
  intro continuous
  have atSelected : ContinuousAt oneSmoothedScaleWithoutHistory.resolutionField 1 :=
    continuous.continuousAt (Ici_mem_nhds (by norm_num : (0 : Real) < 1))
  have frequentlyOutside : ∃ᶠ resolution : Real in nhds 1, resolution ∈ ({1}ᶜ : Set Real) :=
    mem_closure_iff_frequently.mp (dense_compl_singleton (1 : Real) 1)
  have lower : ∃ᶠ resolution : Real in nhds 1,
      oneSmoothedScaleWithoutHistory.resolutionField resolution ≤ 0 := by
    apply frequentlyOutside.mono
    intro resolution outside
    have different : resolution ≠ 1 := outside
    simp [oneSmoothedScaleWithoutHistory, different]
  have bound := le_of_tendsto_of_tendsto_of_frequently atSelected
    (continuousAt_const : ContinuousAt (fun _ : Real => (0 : Real)) 1) lower
  norm_num [oneSmoothedScaleWithoutHistory] at bound

theorem one_smoothed_scale_does_not_supply_a_continuous_resolution_history :
    HasOneSmoothedScaleAt oneSmoothedScaleWithoutHistory ∧
      ¬HasContinuousResolutionHistoryAt oneSmoothedScaleWithoutHistory := by
  refine ⟨by norm_num [HasOneSmoothedScaleAt, oneSmoothedScaleWithoutHistory], ?_⟩
  intro history
  exact the_selected_spike_is_not_a_continuous_resolution_field history.2

theorem an_actual_linear_resolution_field_realizes_the_same_selected_scale :
    HasOneSmoothedScaleAt oneSmoothedScaleWithContinuousHistory ∧
      HasContinuousResolutionHistoryAt oneSmoothedScaleWithContinuousHistory ∧
      oneSmoothedScaleWithContinuousHistory.selectedScaleValue =
        oneSmoothedScaleWithoutHistory.selectedScaleValue ∧
      oneSmoothedScaleWithContinuousHistory.smoothedFieldValue =
        oneSmoothedScaleWithoutHistory.smoothedFieldValue := by
  refine ⟨by norm_num [HasOneSmoothedScaleAt, oneSmoothedScaleWithContinuousHistory],
    ⟨rfl, continuous_id.continuousOn⟩, rfl, rfl⟩


end

structure ReducedMassFunctionIdentificationModel where
  meanMassFunctionErrorValue : Real
  allowedMeanMassFunctionErrorValue : Real
  misidentifiedParticleCount : Nat
  allowedMisidentifiedParticleCount : Nat

def HasMeanMassFunctionAgreementAt
    (model : ReducedMassFunctionIdentificationModel) : Prop :=
  |model.meanMassFunctionErrorValue| ≤
    model.allowedMeanMassFunctionErrorValue

def HasAccurateParticleIdentificationAt
    (model : ReducedMassFunctionIdentificationModel) : Prop :=
  model.misidentifiedParticleCount ≤
    model.allowedMisidentifiedParticleCount

def meanFitWithPoorParticleIdentification :
    ReducedMassFunctionIdentificationModel where
  meanMassFunctionErrorValue := 0
  allowedMeanMassFunctionErrorValue := 0
  misidentifiedParticleCount := 2
  allowedMisidentifiedParticleCount := 0

theorem a_mean_mass_function_fit_does_not_identify_halo_particles :
    HasMeanMassFunctionAgreementAt
        meanFitWithPoorParticleIdentification ∧
      ¬HasAccurateParticleIdentificationAt
        meanFitWithPoorParticleIdentification := by
  norm_num [HasMeanMassFunctionAgreementAt,
    HasAccurateParticleIdentificationAt,
    meanFitWithPoorParticleIdentification]

structure ReducedCloudHaloCalibrationModel where
  unaccountedCloudFractionValue : Real
  haloMassCalibrationResidualValue : Real
  allowedHaloMassCalibrationErrorValue : Real

def HasCompleteCloudAccountingAt
    (model : ReducedCloudHaloCalibrationModel) : Prop :=
  model.unaccountedCloudFractionValue = 0

def HasCalibratedHaloMapAt
    (model : ReducedCloudHaloCalibrationModel) : Prop :=
  |model.haloMassCalibrationResidualValue| ≤
    model.allowedHaloMassCalibrationErrorValue

def cloudAccountingWithoutHaloCalibration :
    ReducedCloudHaloCalibrationModel where
  unaccountedCloudFractionValue := 0
  haloMassCalibrationResidualValue := 1
  allowedHaloMassCalibrationErrorValue := 0

theorem solving_cloud_in_cloud_does_not_calibrate_the_halo_map :
    HasCompleteCloudAccountingAt
        cloudAccountingWithoutHaloCalibration ∧
      ¬HasCalibratedHaloMapAt
        cloudAccountingWithoutHaloCalibration := by
  norm_num [HasCompleteCloudAccountingAt, HasCalibratedHaloMapAt,
    cloudAccountingWithoutHaloCalibration]

structure ReducedFilterCorrelationModel where
  sharpKIncrementCovarianceValue : Real
  generalFilterIncrementCovarianceValue : Real

def HasSharpKMarkovIncrementsAt
    (model : ReducedFilterCorrelationModel) : Prop :=
  model.sharpKIncrementCovarianceValue = 0

def HasGeneralFilterMarkovIncrementsAt
    (model : ReducedFilterCorrelationModel) : Prop :=
  model.generalFilterIncrementCovarianceValue = 0

def sharpKMarkovWithCorrelatedGeneralFilter :
    ReducedFilterCorrelationModel where
  sharpKIncrementCovarianceValue := 0
  generalFilterIncrementCovarianceValue := 1

theorem sharp_k_markov_exactness_does_not_transfer_to_general_filters :
    HasSharpKMarkovIncrementsAt
        sharpKMarkovWithCorrelatedGeneralFilter ∧
      ¬HasGeneralFilterMarkovIncrementsAt
        sharpKMarkovWithCorrelatedGeneralFilter := by
  norm_num [HasSharpKMarkovIncrementsAt,
    HasGeneralFilterMarkovIncrementsAt,
    sharpKMarkovWithCorrelatedGeneralFilter]

end Countermodels

end ExcursionSetFramework

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.ResolutionPrediction

/-!
Source pp. 445-447, equations (3.2)-(3.3) and footnote 5, distinguish
history-independent sharp-k band additions from unrestricted Gaussian
one-point laws. The preparation below retains actual measures and the whole
observed history. Finite band realizations do not construct the continuum
Gaussian density field, a continuous Brownian path, or an absorbing-barrier
solution. Those remain separate mathematical and physical inputs.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction

variable {Index Sample : Type*} [Preorder Index] [MeasurableSpace Sample]

/-- A fixed-position density history, ordered by resolution rather than cosmic time. -/
structure GaussianResolutionHistory (Index Sample : Type*) [MeasurableSpace Sample] where
  initialLaw : Measure Sample
  field : Index -> Sample -> Real
  variance : Index -> NNReal
  observedScales : Set Index
  baseline : Index

namespace GaussianResolutionHistory

def bandIncrement (data : GaussianResolutionHistory Index Sample) (current future : Index) :
    Sample -> Real :=
  data.field future - data.field current

/-- The large-scale zero field and variance supply the starting point of the walk. -/
def ZeroBaselineAt (data : GaussianResolutionHistory Index Sample) : Prop :=
  data.baseline ∈ data.observedScales ∧
    (∀ scale ∈ data.observedScales, data.baseline ≤ scale) ∧
    data.variance data.baseline = 0 ∧ data.field data.baseline = fun _ => 0

/-- Source pp. 445-446: new Gaussian mode bands are independent of the entire earlier history. -/
def SharpKBandPreparationAt (data : GaussianResolutionHistory Index Sample) : Prop :=
  IsProbabilityMeasure data.initialLaw ∧
    (∀ scale ∈ data.observedScales, Measurable (data.field scale)) ∧
    data.ZeroBaselineAt ∧
    MonotoneOn data.variance data.observedScales ∧
    ∀ current ∈ data.observedScales, ∀ future ∈ data.observedScales, current ≤ future ->
      HasLaw (data.bandIncrement current future)
        (gaussianReal 0 (data.variance future - data.variance current)) data.initialLaw ∧
      IndepFun (data.bandIncrement current future)
        (pastRecord data.field data.observedScales current) data.initialLaw

theorem independent_sharp_k_bands_give_actual_current_state_prediction
    (data : GaussianResolutionHistory Index Sample) (prepared : data.SharpKBandPreparationAt) :
    MarkovOn data.field data.initialLaw data.observedScales := by
  apply history_independent_updates_give_the_actual_markov_property (Noise := Real)
    data.field data.initialLaw data.observedScales prepared.1
      ⟨data.baseline, prepared.2.2.1.1⟩ prepared.2.1
  intro current currentInside future futureInside before
  refine ⟨data.bandIncrement current future,
    (prepared.2.1 future futureInside).sub (prepared.2.1 current currentInside),
    (prepared.2.2.2.2 current currentInside future futureInside before).2,
    (fun pair : Real × Real => pair.1 + pair.2), by fun_prop, ?_⟩
  intro initial
  simp [bandIncrement]

theorem conditioning_on_the_whole_past_preserves_the_gaussian_band_law
    (data : GaussianResolutionHistory Index Sample) (prepared : data.SharpKBandPreparationAt)
    (current future : Index) (currentInside : current ∈ data.observedScales)
    (futureInside : future ∈ data.observedScales) (before : current ≤ future) :
    letI := prepared.1
    condDistrib (data.bandIncrement current future)
      (pastRecord data.field data.observedScales current) data.initialLaw
        =ᵐ[data.initialLaw.map (pastRecord data.field data.observedScales current)]
      Kernel.const _ (gaussianReal 0 (data.variance future - data.variance current)) := by
  letI := prepared.1
  have bands := prepared.2.2.2.2 current currentInside future futureInside before
  have unchanged := an_independent_input_keeps_its_actual_law_after_conditioning
    data.initialLaw prepared.1 (pastRecord data.field data.observedScales current)
      (data.bandIncrement current future)
      (measurable_observations_give_a_measurable_record_of_the_whole_past
        data.field data.observedScales prepared.2.1 current)
      ((prepared.2.1 future futureInside).sub (prepared.2.1 current currentInside)) bands.2
  rwa [bands.1.map_eq] at unchanged

theorem every_integrable_future_query_uses_the_actual_gaussian_transition
    (data : GaussianResolutionHistory Index Sample) (prepared : data.SharpKBandPreparationAt)
    (current future : Index) (currentInside : current ∈ data.observedScales)
    (futureInside : future ∈ data.observedScales) (before : current ≤ future)
    (query : Real -> Real) (measurableQuery : Measurable query)
    (integrable : Integrable (query ∘ data.field future) data.initialLaw) :
    data.initialLaw[query ∘ data.field future |
      pastInformation data.field data.observedScales current] =ᵐ[data.initialLaw]
        fun initial => ∫ increment, query (data.field current initial + increment)
          ∂gaussianReal 0 (data.variance future - data.variance current) := by
  let currentIndex : {scale : Index // scale ∈ data.observedScales ∧ scale ≤ current} :=
    ⟨current, currentInside, le_rfl⟩
  have form : (fun initial => query
      (pastRecord data.field data.observedScales current initial currentIndex +
        data.bandIncrement current future initial)) = query ∘ data.field future := by
    funext initial
    simp [pastRecord, currentIndex, bandIncrement]
  have bands := prepared.2.2.2.2 current currentInside future futureInside before
  have prediction := an_independent_input_gives_the_actual_conditional_query_integral
    data.initialLaw prepared.1 (pastRecord data.field data.observedScales current)
      (data.bandIncrement current future)
      (measurable_observations_give_a_measurable_record_of_the_whole_past
        data.field data.observedScales prepared.2.1 current)
      ((prepared.2.1 future futureInside).sub (prepared.2.1 current currentInside)) bands.2
      (fun pair => query (pair.1 currentIndex + pair.2))
      (measurableQuery.comp (((measurable_pi_apply currentIndex).comp measurable_fst).add measurable_snd))
      (by rw [form]; exact integrable)
  rw [form, the_actual_past_record_generates_exactly_the_observed_information,
    bands.1.map_eq] at prediction
  exact prediction

theorem the_zero_baseline_and_gaussian_bands_fix_each_one_point_law
    (data : GaussianResolutionHistory Index Sample) (prepared : data.SharpKBandPreparationAt)
    (scale : Index) (inside : scale ∈ data.observedScales) :
    HasLaw (data.field scale) (gaussianReal 0 (data.variance scale)) data.initialLaw := by
  have bands := (prepared.2.2.2.2 data.baseline prepared.2.2.1.1 scale inside
    (prepared.2.2.1.2.1 scale inside)).1
  rw [bandIncrement, prepared.2.2.1.2.2.1, prepared.2.2.1.2.2.2] at bands
  change HasLaw (data.field scale - 0) _ _ at bands
  simpa only [sub_zero, tsub_zero] using bands

theorem each_observed_variance_is_the_actual_field_variance
    (data : GaussianResolutionHistory Index Sample) (prepared : data.SharpKBandPreparationAt)
    (scale : Index) (inside : scale ∈ data.observedScales) :
    cov[data.field scale, data.field scale; data.initialLaw] = data.variance scale := by
  have gaussian := data.the_zero_baseline_and_gaussian_bands_fix_each_one_point_law prepared scale inside
  rw [covariance_self gaussian.aemeasurable, gaussian.variance_eq, variance_id_gaussianReal]

theorem positive_sharp_k_variance_gives_nonvacuous_markov_prediction
    (data : GaussianResolutionHistory Index Sample) (prepared : data.SharpKBandPreparationAt)
    (signal : ∃ scale ∈ data.observedScales, 0 < data.variance scale) :
    NonvacuousMarkovOn data.field data.initialLaw data.observedScales := by
  obtain ⟨scale, inside, positive⟩ := signal
  refine ⟨data.independent_sharp_k_bands_give_actual_current_state_prediction prepared,
    scale, inside, id, measurable_id, ?_, ?_⟩
  · exact (data.the_zero_baseline_and_gaussian_bands_fix_each_one_point_law
      prepared scale inside).hasGaussianLaw.memLp_two
  · simpa only [Function.id_comp,
      data.each_observed_variance_is_the_actual_field_variance prepared scale inside] using
        (show (0 : Real) < data.variance scale from positive)

theorem sharp_k_band_moments_follow_from_the_actual_independent_gaussian_law
    (data : GaussianResolutionHistory Index Sample) (prepared : data.SharpKBandPreparationAt)
    (current future : Index) (currentInside : current ∈ data.observedScales)
    (futureInside : future ∈ data.observedScales) (before : current ≤ future) :
    (∫ initial, data.bandIncrement current future initial ∂data.initialLaw) = 0 ∧
      cov[data.field current, data.bandIncrement current future; data.initialLaw] = 0 ∧
      cov[data.bandIncrement current future, data.bandIncrement current future; data.initialLaw] =
        (data.variance future : Real) - (data.variance current : Real) := by
  letI := prepared.1
  have bands := prepared.2.2.2.2 current currentInside future futureInside before
  have currentGaussian := data.the_zero_baseline_and_gaussian_bands_fix_each_one_point_law
    prepared current currentInside
  let currentIndex : {scale : Index // scale ∈ data.observedScales ∧ scale ≤ current} :=
    ⟨current, currentInside, le_rfl⟩
  have projectionMeasurable : Measurable
      (fun values : ({scale : Index // scale ∈ data.observedScales ∧ scale ≤ current} -> Real) =>
        values currentIndex) := measurable_pi_apply currentIndex
  have projected := bands.2.comp (φ := (id : Real -> Real))
      (ψ := fun values : ({scale : Index // scale ∈ data.observedScales ∧ scale ≤ current} -> Real) =>
        values currentIndex)
      measurable_id projectionMeasurable
  have separated : IndepFun (data.bandIncrement current future) (data.field current) data.initialLaw := by
    simpa only [Function.id_comp, Function.comp_def, pastRecord, currentIndex] using projected
  refine ⟨?_, separated.symm.covariance_eq_zero
    currentGaussian.hasGaussianLaw.memLp_two bands.1.hasGaussianLaw.memLp_two, ?_⟩
  · rw [bands.1.integral_eq, integral_id_gaussianReal]
  · rw [covariance_self bands.1.aemeasurable, bands.1.variance_eq, variance_id_gaussianReal,
      NNReal.coe_sub (prepared.2.2.2.1 currentInside futureInside before)]

/-- Tie the source formula's selected scalars to the actual increment, not to assigned moments. -/
def RealizesIncrementReadoutAt (data : GaussianResolutionHistory Index Sample)
    (current future : Index) (readout : SharpKFirstPassageReadout) : Prop :=
  readout.varianceIncrementValue = (data.variance future : Real) - (data.variance current : Real) ∧
    readout.incrementMeanValue =
      (∫ initial, data.bandIncrement current future initial ∂data.initialLaw) ∧
    readout.previousFieldIncrementCovarianceValue =
      cov[data.field current, data.bandIncrement current future; data.initialLaw] ∧
    readout.incrementVarianceValue =
      cov[data.bandIncrement current future, data.bandIncrement current future; data.initialLaw]

theorem actual_gaussian_band_preparation_supplies_the_source_increment_formula
    (data : GaussianResolutionHistory Index Sample) (prepared : data.SharpKBandPreparationAt)
    (current future : Index) (currentInside : current ∈ data.observedScales)
    (futureInside : future ∈ data.observedScales) (before : current ≤ future)
    (readout : SharpKFirstPassageReadout)
    (realized : data.RealizesIncrementReadoutAt current future readout) :
    readout.EquationThreeThreeIndependentGaussianIncrementAt := by
  have moments := data.sharp_k_band_moments_follow_from_the_actual_independent_gaussian_law
    prepared current future currentInside futureInside before
  exact ⟨realized.2.1.trans moments.1, realized.2.2.1.trans moments.2.1,
    realized.2.2.2.trans (moments.2.2.trans realized.1.symm)⟩

end GaussianResolutionHistory

namespace FiniteSharpKBands

variable {count : Nat}

def resolvedBands (scale : Nat) : Finset (Fin count) :=
  Finset.univ.filter (fun band => band.val < scale)

def sharpKField (scale : Nat) (initial : Fin count -> Real) : Real :=
  ∑ band ∈ resolvedBands scale, initial band

def initialLaw (variance : Fin count -> NNReal) : Measure (Fin count -> Real) :=
  Measure.pi (fun band => gaussianReal 0 (variance band))

theorem the_resolved_band_sets_grow_with_resolution (current future : Nat) (before : current ≤ future) :
    resolvedBands (count := count) current ⊆ resolvedBands future := by
  intro band inside
  simp only [resolvedBands, Finset.mem_filter, Finset.mem_univ, true_and] at inside ⊢
  exact inside.trans_le before

theorem the_increment_adds_only_newly_resolved_bands (current future : Nat) (before : current ≤ future)
    (initial : Fin count -> Real) :
    sharpKField future initial - sharpKField current initial =
      ∑ band ∈ resolvedBands future \ resolvedBands current, initial band := by
  exact (Finset.sum_sdiff_eq_sub
    (the_resolved_band_sets_grow_with_resolution current future before)).symm

set_option backward.isDefEq.respectTransparency false in
theorem new_bands_are_independent_of_the_entire_accumulated_past
    (law : Measure (Fin count -> Real))
    (independent : iIndepFun (fun band (initial : Fin count -> Real) => initial band) law)
    (domain : Set Nat) (current future : Nat) (before : current ≤ future) :
    IndepFun (sharpKField future - sharpKField current) (pastRecord sharpKField domain current) law := by
  let old : Finset (Fin count) := resolvedBands current
  let new : Finset (Fin count) := resolvedBands future \ old
  let reconstruct : (old -> Real) -> {earlier : Nat // earlier ∈ domain ∧ earlier ≤ current} -> Real :=
    fun values earlier => ∑ band : old, if band.val.val < earlier.val then values band else 0
  have reconstructMeasurable : Measurable reconstruct := by
    apply measurable_pi_lambda
    intro earlier
    apply Finset.measurable_sum
    intro band _
    by_cases earlierBand : band.val.val < earlier.val
    · simpa only [if_pos earlierBand] using measurable_pi_apply band
    · simp only [if_neg earlierBand]
      exact measurable_const
  have history : reconstruct ∘ (fun (initial : Fin count -> Real) (band : old) => initial band.val) =
      pastRecord sharpKField domain current := by
    funext initial earlier
    change (∑ band : old, if band.val.val < earlier.val then initial band else 0) = _
    rw [Finset.sum_coe_sort old
      (fun band : Fin count => if band.val < earlier.val then initial band else 0), ← Finset.sum_filter]
    have selected : old.filter (fun band => band.val < earlier.val) = resolvedBands earlier.val := by
      ext band
      simp only [old, resolvedBands, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro inside
        exact ⟨inside.trans_le earlier.2.2, inside⟩
    rw [selected]
    rfl
  have disjoint : Disjoint new old := by
    apply Finset.disjoint_left.mpr
    intro band newBand oldBand
    exact (Finset.mem_sdiff.mp newBand).2 oldBand
  have blocks := iIndepFun.indepFun_finset new old disjoint independent
    (fun band => measurable_pi_apply band)
  have mapped := blocks.comp (φ := fun values : new -> Real => ∑ band, values band)
    (ψ := reconstruct) (by fun_prop) reconstructMeasurable
  have increment : (fun values : new -> Real => ∑ band, values band) ∘
      (fun (initial : Fin count -> Real) (band : new) => initial band.val) = sharpKField future - sharpKField current := by
    funext initial
    simp only [Function.comp_apply, Pi.sub_apply]
    rw [Finset.sum_coe_sort new initial]
    exact (the_increment_adds_only_newly_resolved_bands current future before initial).symm
  rw [increment, history] at mapped
  exact mapped

theorem the_initial_band_coordinates_have_their_gaussian_laws
    (variance : Fin count -> NNReal) (band : Fin count) :
    HasLaw (fun initial : Fin count -> Real => initial band)
      (gaussianReal 0 (variance band)) (initialLaw variance) :=
  (measurePreserving_eval (fun band : Fin count => gaussianReal 0 (variance band)) band).hasLaw

theorem each_selected_band_sum_has_the_gaussian_sum_variance
    (variance : Fin count -> NNReal) (selected : Finset (Fin count)) :
    HasLaw (fun initial : Fin count -> Real => ∑ band ∈ selected, initial band)
      (gaussianReal 0 (∑ band ∈ selected, variance band)) (initialLaw variance) := by
  letI : IsProbabilityMeasure (initialLaw variance) := by unfold initialLaw; infer_instance
  have independent := iIndepFun_pi (fun band : Fin count =>
    (show AEMeasurable (id : Real -> Real) (gaussianReal 0 (variance band)) from aemeasurable_id))
  induction selected using Finset.induction_on with
  | empty =>
    refine ⟨by fun_prop, ?_⟩
    simp [gaussianReal_zero_var]
  | @insert band rest notInside induction =>
    have separated := (independent.indepFun_finset_sum_of_notMem
      (fun component => measurable_pi_apply component) notInside).symm
    change IndepFun (fun initial : Fin count -> Real => initial band)
      (∑ component ∈ rest, fun initial : Fin count -> Real => initial component) (initialLaw variance) at separated
    have sumFunction : (∑ component ∈ rest, fun initial : Fin count -> Real => initial component) =
        fun initial => ∑ component ∈ rest, initial component := by
      funext initial
      simp only [Finset.sum_apply]
    rw [sumFunction] at separated
    have gaussian := gaussianReal_add_gaussianReal_of_indepFun separated
      (the_initial_band_coordinates_have_their_gaussian_laws variance band).map_eq induction.map_eq
    refine ⟨by fun_prop, ?_⟩
    simpa only [Finset.sum_insert notInside, zero_add, Pi.add_def] using gaussian

def history (variance : Fin count -> NNReal) : GaussianResolutionHistory Nat (Fin count -> Real) where
  initialLaw := initialLaw variance
  field := sharpKField
  variance := fun scale => ∑ band ∈ resolvedBands scale, variance band
  observedScales := Set.Iic count
  baseline := 0

theorem actual_independent_gaussian_bands_realize_sharp_k_preparation
    (variance : Fin count -> NNReal) : (history variance).SharpKBandPreparationAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [history, initialLaw]
    infer_instance
  · intro scale _
    change Measurable (fun initial : Fin count -> Real => ∑ band ∈ resolvedBands scale, initial band)
    fun_prop
  · refine ⟨by simp [history], fun _ _ => Nat.zero_le _, ?_, ?_⟩
    · simp [history, resolvedBands]
    · funext initial
      simp [history, sharpKField, resolvedBands]
  · intro current _ future _ before
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (the_resolved_band_sets_grow_with_resolution current future before) (by intros; positivity)
  · intro current _ future _ before
    have form : (history variance).bandIncrement current future =
        fun initial => ∑ band ∈ resolvedBands future \ resolvedBands current, initial band := by
      funext initial
      exact the_increment_adds_only_newly_resolved_bands current future before initial
    refine ⟨?_, ?_⟩
    · rw [form]
      have gaussian := each_selected_band_sum_has_the_gaussian_sum_variance variance
        (resolvedBands future \ resolvedBands current)
      have difference := Finset.sum_sdiff
        (s₁ := resolvedBands (count := count) current) (s₂ := resolvedBands future)
        (f := variance) (the_resolved_band_sets_grow_with_resolution current future before)
      have actualVariance : (∑ band ∈ resolvedBands future \ resolvedBands current, variance band) =
          (history variance).variance future - (history variance).variance current := by
        change _ = (∑ band ∈ resolvedBands future, variance band) -
          ∑ band ∈ resolvedBands current, variance band
        rw [← difference, add_tsub_cancel_right]
      rwa [actualVariance] at gaussian
    · exact new_bands_are_independent_of_the_entire_accumulated_past (initialLaw variance)
        (iIndepFun_pi (fun band : Fin count =>
          (show AEMeasurable (id : Real -> Real) (gaussianReal 0 (variance band)) from aemeasurable_id)))
        (Set.Iic count) current future before

theorem a_positive_finite_band_gives_nonvacuous_sharp_k_prediction
    (variance : Fin count -> NNReal) (signal : ∃ band, 0 < variance band) :
    NonvacuousMarkovOn (history variance).field (history variance).initialLaw
      (history variance).observedScales := by
  apply (history variance).positive_sharp_k_variance_gives_nonvacuous_markov_prediction
    (actual_independent_gaussian_bands_realize_sharp_k_preparation variance)
  obtain ⟨band, positive⟩ := signal
  refine ⟨count, by simp [history], ?_⟩
  have allBands : resolvedBands (count := count) count = Finset.univ := by
    ext band
    simp [resolvedBands]
  change 0 < ∑ band ∈ resolvedBands count, variance band
  rw [allBands]
  exact Finset.sum_pos' (fun _ _ => zero_le _) ⟨band, Finset.mem_univ _, positive⟩

theorem three_actual_sharp_k_bands_are_markov_without_deterministic_closure :
    NonvacuousMarkovOn (history (fun _ : Fin 3 => 1)).field
      (history (fun _ : Fin 3 => 1)).initialLaw (Set.Iic 3) ∧
      ¬MeasurableStateClosureOn (history (fun _ : Fin 3 => 1)).field (Set.Iic 3) := by
  refine ⟨a_positive_finite_band_gives_nonvacuous_sharp_k_prediction
    (fun _ : Fin 3 => 1) ⟨0, by norm_num⟩, ?_⟩
  intro closed
  have impossible := closed_current_states_cannot_have_different_selected_futures
    (history (fun _ : Fin 3 => 1)).field (Set.Iic 3) closed 2 3
      (by norm_num) (by norm_num) (by norm_num) ![0, 0, 0] ![0, 0, 1]
      (by norm_num [history, sharpKField, resolvedBands, Finset.sum_filter, Fin.sum_univ_succ])
  norm_num [history, sharpKField, resolvedBands, Finset.sum_filter, Fin.sum_univ_succ] at impossible

end FiniteSharpKBands

namespace GaussianFilter

def law : Measure (Fin 2 -> Real) := FiniteSharpKBands.initialLaw (fun _ => 1)

local instance : IsProbabilityMeasure law := by
  unfold law FiniteSharpKBands.initialLaw
  infer_instance

def linearReadout (first second : Real) : (Fin 2 -> Real) -> Real :=
  fun initial => first * initial 0 + second * initial 1

def linearOperator (first second : Real) : (Fin 2 -> Real) →L[Real] Real :=
  first • ContinuousLinearMap.proj 0 + second • ContinuousLinearMap.proj 1

def gaussianFilteredField (resolution : Real) : (Fin 2 -> Real) -> Real :=
  linearReadout resolution (resolution ^ 2)

def gaussianWindow (waveNumberSquared radiusSquared : Real) : Real :=
  Real.exp (-waveNumberSquared * radiusSquared / 2)

def radiusSquared (resolution : Real) : Real := -2 * Real.log resolution

theorem a_positive_resolution_below_one_has_a_nonnegative_squared_radius
    (resolution : Real) (positive : 0 < resolution) (bounded : resolution ≤ 1) :
    0 ≤ radiusSquared resolution :=
  mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos positive.le bounded)

theorem the_gaussian_window_reweights_the_same_two_initial_bands
    (resolution : Real) (positive : 0 < resolution) (initial : Fin 2 -> Real) :
    gaussianFilteredField resolution initial =
      gaussianWindow 1 (radiusSquared resolution) * initial 0 +
        gaussianWindow 2 (radiusSquared resolution) * initial 1 := by
  have first : -(1 : Real) * (-2 * Real.log resolution) / 2 = Real.log resolution := by ring
  have second : -(2 : Real) * (-2 * Real.log resolution) / 2 =
      Real.log resolution + Real.log resolution := by ring
  simp only [gaussianFilteredField, linearReadout, gaussianWindow, radiusSquared, first, second,
    Real.exp_add, Real.exp_log positive, pow_two]

theorem the_two_initial_band_laws_are_actual_unit_gaussians (band : Fin 2) :
    HasLaw (fun initial : Fin 2 -> Real => initial band) (gaussianReal 0 1) law :=
  FiniteSharpKBands.the_initial_band_coordinates_have_their_gaussian_laws (fun _ => 1) band

theorem the_two_band_initial_law_is_jointly_gaussian :
    HasGaussianLaw (id : (Fin 2 -> Real) -> Fin 2 -> Real) law :=
  iIndepFun.hasGaussianLaw
    (fun band => (the_two_initial_band_laws_are_actual_unit_gaussians band).hasGaussianLaw)
    (iIndepFun_pi (fun _ : Fin 2 => (aemeasurable_id : AEMeasurable id (gaussianReal 0 1))))

theorem each_linear_readout_is_an_actual_gaussian (first second : Real) :
    HasGaussianLaw (linearReadout first second) law :=
  the_two_band_initial_law_is_jointly_gaussian.map (linearOperator first second)

theorem the_initial_band_covariances_are_orthonormal (first second : Fin 2) :
    cov[fun initial : Fin 2 -> Real => initial first, fun initial => initial second; law] =
      if first = second then 1 else 0 := by
  by_cases same : first = second
  · subst second
    rw [covariance_self (the_two_initial_band_laws_are_actual_unit_gaussians first).aemeasurable,
      (the_two_initial_band_laws_are_actual_unit_gaussians first).variance_eq,
      variance_id_gaussianReal]
    simp
  · rw [if_neg same]
    exact ((iIndepFun_pi (fun _ : Fin 2 =>
      (aemeasurable_id : AEMeasurable id (gaussianReal 0 1)))).indepFun same).covariance_eq_zero
        (the_two_initial_band_laws_are_actual_unit_gaussians first).hasGaussianLaw.memLp_two
        (the_two_initial_band_laws_are_actual_unit_gaussians second).hasGaussianLaw.memLp_two

theorem linear_readout_covariance_retains_both_spectral_weights (a b c d : Real) :
    cov[linearReadout a b, linearReadout c d; law] = a * c + b * d := by
  have first := (the_two_initial_band_laws_are_actual_unit_gaussians 0).hasGaussianLaw.memLp_two
  have second := (the_two_initial_band_laws_are_actual_unit_gaussians 1).hasGaussianLaw.memLp_two
  change cov[(fun initial : Fin 2 -> Real => a * initial 0) + (fun initial => b * initial 1),
    (fun initial : Fin 2 -> Real => c * initial 0) + (fun initial => d * initial 1); law] = _
  rw [covariance_add_left (first.const_mul a) (second.const_mul b)
    ((first.const_mul c).add (second.const_mul d)),
    covariance_add_right (first.const_mul a) (first.const_mul c) (second.const_mul d),
    covariance_add_right (second.const_mul b) (first.const_mul c) (second.const_mul d)]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    the_initial_band_covariances_are_orthonormal]
  norm_num
  ring

theorem each_linear_readout_has_actual_zero_mean (first second : Real) :
    (∫ initial, linearReadout first second initial ∂law) = 0 := by
  have firstMean := (the_two_initial_band_laws_are_actual_unit_gaussians 0).integral_eq
  have secondMean := (the_two_initial_band_laws_are_actual_unit_gaussians 1).integral_eq
  rw [integral_id_gaussianReal] at firstMean secondMean
  simp only [linearReadout]
  rw [integral_add
    ((the_two_initial_band_laws_are_actual_unit_gaussians 0).hasGaussianLaw.integrable.const_mul first)
    ((the_two_initial_band_laws_are_actual_unit_gaussians 1).hasGaussianLaw.integrable.const_mul second),
    integral_const_mul, integral_const_mul, firstMean, secondMean]
  ring

theorem each_filtered_one_point_law_is_the_actual_gaussian (resolution : Real) :
    HasLaw (gaussianFilteredField resolution) (gaussianReal 0 (resolution ^ 2 + resolution ^ 4).toNNReal) law := by
  have gaussian : HasGaussianLaw (gaussianFilteredField resolution) law :=
    each_linear_readout_is_an_actual_gaussian resolution (resolution ^ 2)
  refine ⟨gaussian.aemeasurable, ?_⟩
  have mean : (law.map (gaussianFilteredField resolution))[id] = 0 := by
    rw [integral_map gaussian.aemeasurable aestronglyMeasurable_id]
    exact each_linear_readout_has_actual_zero_mean resolution (resolution ^ 2)
  have variance : Var[id; law.map (gaussianFilteredField resolution)] = resolution ^ 2 + resolution ^ 4 := by
    rw [variance_map aemeasurable_id gaussian.aemeasurable, Function.id_comp,
      ← covariance_self gaussian.aemeasurable]
    change cov[linearReadout resolution (resolution ^ 2), linearReadout resolution (resolution ^ 2); law] = _
    rw [linear_readout_covariance_retains_both_spectral_weights]
    ring
  rw [gaussian.isGaussian_map.eq_gaussianReal, mean, variance]

def innovation : (Fin 2 -> Real) -> Real :=
  gaussianFilteredField 1 - (fun initial => (12 / 5 : Real) * gaussianFilteredField (1 / 2) initial)

theorem the_two_band_past_recovers_the_future (initial : Fin 2 -> Real) :
    gaussianFilteredField 1 initial = -8 * gaussianFilteredField (1 / 4) initial + 6 * gaussianFilteredField (1 / 2) initial := by
  simp only [gaussianFilteredField, linearReadout]
  ring

theorem the_actual_prediction_residual_retains_the_orthogonal_band_combination :
    innovation = linearReadout (-1 / 5) (2 / 5) := by
  funext initial
  simp only [innovation, Pi.sub_apply, gaussianFilteredField, linearReadout]
  ring

theorem the_actual_prediction_residual_has_positive_variance :
    cov[innovation, innovation; law] = 1 / 5 := by
  rw [the_actual_prediction_residual_retains_the_orthogonal_band_combination,
    linear_readout_covariance_retains_both_spectral_weights]
  norm_num

theorem the_gaussian_residual_is_independent_of_the_whole_present_state :
    IndepFun innovation (gaussianFilteredField (1 / 2)) law := by
  rw [the_actual_prediction_residual_retains_the_orthogonal_band_combination]
  have joint := the_two_band_initial_law_is_jointly_gaussian.map
    ((linearOperator (-1 / 5) (2 / 5)).prod (linearOperator (1 / 2) ((1 / 2) ^ 2)))
  apply HasGaussianLaw.indepFun_of_covariance_eq_zero joint
  change cov[linearReadout (-1 / 5) (2 / 5), linearReadout (1 / 2) ((1 / 2) ^ 2); law] = 0
  rw [linear_readout_covariance_retains_both_spectral_weights]
  norm_num

theorem gaussian_filtered_one_point_laws_do_not_make_the_history_markov :
    (∀ resolution, HasLaw (gaussianFilteredField resolution)
      (gaussianReal 0 (resolution ^ 2 + resolution ^ 4).toNNReal) law) ∧
      ¬MarkovOn gaussianFilteredField law (Set.Ioc 0 1) := by
  refine ⟨each_filtered_one_point_law_is_the_actual_gaussian, ?_⟩
  apply a_past_known_fluctuating_residual_independent_of_the_present_is_not_markov
    gaussianFilteredField law (Set.Ioc 0 1) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
      id (fun value => (12 / 5 : Real) * value) measurable_id (by fun_prop)
  · exact (each_linear_readout_is_an_actual_gaussian 1 (1 ^ 2)).memLp_two
  · exact ((each_linear_readout_is_an_actual_gaussian (1 / 2) ((1 / 2) ^ 2)).memLp_two).const_mul (12 / 5)
  · have earlier := a_measurable_query_of_an_earlier_state_is_known_from_the_past
      gaussianFilteredField (Set.Ioc 0 1) (1 / 4) (1 / 2) (by norm_num) (by norm_num) id measurable_id
    have current := a_measurable_query_of_an_earlier_state_is_known_from_the_past
      gaussianFilteredField (Set.Ioc 0 1) (1 / 2) (1 / 2) (by norm_num) le_rfl id measurable_id
    have future : StronglyMeasurable[pastInformation gaussianFilteredField (Set.Ioc 0 1) (1 / 2)] (gaussianFilteredField 1) := by
      have known := (earlier.const_mul (-8)).add (current.const_mul 6)
      convert known using 1
      funext initial
      exact the_two_band_past_recovers_the_future initial
    exact future.sub (current.const_mul (12 / 5))
  · exact the_gaussian_residual_is_independent_of_the_whole_present_state
  · change 0 < cov[innovation, innovation; law]
    rw [the_actual_prediction_residual_has_positive_variance]
    norm_num

end GaussianFilter

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.ResolutionPrediction

/-!
## Actual First-Passage Logic

Original pp. 445-447, Fig. 4 and equations (3.1), (3.5), and (3.7), distinguish
an ever-crossed trajectory from its instantaneous endpoint. The surviving
law below is a killed subprobability measure, not a normalized conditional
law. Reflection is an actual transformation of paths after their first hit;
its almost-sure geometry and preservation of the initial law are separate
mathematical inputs. They imply the missing returned-tail probability.

The selected source-formula bridge uses one variance-indexed killed density
family and actual derivatives. Construction of the continuous Gaussian field,
measurability of continuous-index crossing events, the reflection calculation,
and the physical field-to-halo identification are not inferred from the finite
Gaussian controls or from a scalar Markov label.
-/

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage

noncomputable section

open MeasureTheory

variable {Index Sample : Type*} [Preorder Index] [MeasurableSpace Sample]

def crossedBy (field : Index -> Sample -> Real) (domain : Set Index)
    (barrier : Real) (current : Index) : Set Sample :=
  {initial | ∃ earlier ∈ domain, earlier ≤ current ∧ barrier ≤ field earlier initial}

def survivedThrough (field : Index -> Sample -> Real) (domain : Set Index)
    (barrier : Real) (current : Index) : Set Sample :=
  {initial | ∀ earlier ∈ domain, earlier ≤ current -> field earlier initial < barrier}

def survivingLaw (field : Index -> Sample -> Real) (law : Measure Sample)
    (domain : Set Index) (barrier : Real) (current : Index) : Measure Real :=
  (law.restrict (survivedThrough field domain barrier current)).map (field current)

omit [MeasurableSpace Sample] in
theorem survival_is_the_complement_of_ever_crossing
    (field : Index -> Sample -> Real) (domain : Set Index) (barrier : Real) (current : Index) :
    survivedThrough field domain barrier current = (crossedBy field domain barrier current)ᶜ := by
  ext initial
  simp [survivedThrough, crossedBy]

omit [MeasurableSpace Sample] in
theorem an_earlier_crossing_cannot_be_erased_by_a_later_downcrossing
    (field : Index -> Sample -> Real) (domain : Set Index) (barrier : Real)
    (current future : Index) (before : current ≤ future) :
    crossedBy field domain barrier current ⊆ crossedBy field domain barrier future := by
  rintro initial ⟨earlier, inside, earlierBefore, crossed⟩
  exact ⟨earlier, inside, earlierBefore.trans before, crossed⟩

omit [MeasurableSpace Sample] in
theorem survival_at_a_selected_scale_implies_a_below_barrier_readout
    (field : Index -> Sample -> Real) (domain : Set Index) (barrier : Real)
    (current : Index) (inside : current ∈ domain) :
    survivedThrough field domain barrier current ⊆ {initial | field current initial < barrier} := by
  intro initial survived
  exact survived current inside le_rfl

omit [MeasurableSpace Sample] in
theorem every_current_tail_event_is_an_earlier_crossing_event
    (field : Index -> Sample -> Real) (domain : Set Index) (barrier : Real)
    (current : Index) (inside : current ∈ domain) :
    {initial | barrier ≤ field current initial} ⊆ crossedBy field domain barrier current := by
  intro initial above
  exact ⟨current, inside, le_rfl, above⟩

theorem a_countable_observation_domain_has_measurable_crossing_events
    (field : Index -> Sample -> Real) (domain : Set Index) (countable : domain.Countable)
    (measurableField : ∀ scale ∈ domain, Measurable (field scale))
    (barrier : Real) (current : Index) :
    MeasurableSet (crossedBy field domain barrier current) := by
  have representation : crossedBy field domain barrier current =
      ⋃ earlier ∈ domain ∩ Set.Iic current, {initial | barrier ≤ field earlier initial} := by
    ext initial
    simp [crossedBy, and_assoc]
  rw [representation]
  apply MeasurableSet.biUnion (countable.mono Set.inter_subset_left)
  intro earlier inside
  exact measurableSet_le measurable_const (measurableField earlier inside.1)

theorem surviving_probability_and_absorbed_probability_partition_the_initial_ensemble
    (field : Index -> Sample -> Real) (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (domain : Set Index) (barrier : Real) (current : Index)
    (measurableCrossing : MeasurableSet (crossedBy field domain barrier current)) :
    law (crossedBy field domain barrier current) +
      law (survivedThrough field domain barrier current) = 1 := by
  letI := normalized
  rw [survival_is_the_complement_of_ever_crossing, measure_add_measure_compl measurableCrossing,
    measure_univ]

theorem the_surviving_density_law_has_the_actual_survival_mass
    (field : Index -> Sample -> Real) (law : Measure Sample) (domain : Set Index)
    (barrier : Real) (current : Index) (measurableCurrent : Measurable (field current)) :
    survivingLaw field law domain barrier current Set.univ =
      law (survivedThrough field domain barrier current) := by
  rw [survivingLaw, Measure.map_apply measurableCurrent MeasurableSet.univ]
  simp

theorem the_killed_law_assigns_zero_mass_to_above_barrier_current_values
    (field : Index -> Sample -> Real) (law : Measure Sample) (domain : Set Index)
    (barrier : Real) (current : Index) (inside : current ∈ domain)
    (measurableCurrent : Measurable (field current)) :
    survivingLaw field law domain barrier current (Set.Ici barrier) = 0 := by
  rw [survivingLaw, Measure.map_apply measurableCurrent measurableSet_Ici,
    Measure.restrict_apply (measurableCurrent measurableSet_Ici)]
  have impossible : field current ⁻¹' Set.Ici barrier ∩ survivedThrough field domain barrier current = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro initial ⟨above, survived⟩
    exact (not_le_of_gt (survived current inside le_rfl)) above
  rw [impossible, measure_empty]

def crossedAndReturned (field : Index -> Sample -> Real) (domain : Set Index)
    (barrier : Real) (current : Index) : Set Sample :=
  crossedBy field domain barrier current ∩ {initial | field current initial < barrier}

omit [MeasurableSpace Sample] in
theorem absorbed_trajectories_split_into_the_current_tail_and_prior_returned_crossers
    (field : Index -> Sample -> Real) (domain : Set Index) (barrier : Real)
    (current : Index) (inside : current ∈ domain) :
    crossedBy field domain barrier current = {initial | barrier ≤ field current initial} ∪
      crossedAndReturned field domain barrier current := by
  ext initial
  constructor
  · intro crossed
    by_cases below : field current initial < barrier
    · exact Or.inr ⟨crossed, below⟩
    · exact Or.inl (le_of_not_gt below)
  · rintro (above | returned)
    · exact every_current_tail_event_is_an_earlier_crossing_event field domain barrier current inside above
    · exact returned.1

theorem the_actual_absorbed_mass_retains_the_missing_returned_trajectories
    (field : Index -> Sample -> Real) (law : Measure Sample) (domain : Set Index)
    (barrier : Real) (current : Index) (inside : current ∈ domain)
    (measurableCurrent : Measurable (field current))
    (measurableCrossing : MeasurableSet (crossedBy field domain barrier current)) :
    law (crossedBy field domain barrier current) =
      law {initial | barrier ≤ field current initial} +
        law (crossedAndReturned field domain barrier current) := by
  have disjoint : Disjoint {initial | barrier ≤ field current initial}
      (crossedAndReturned field domain barrier current) := by
    apply Set.disjoint_left.mpr
    intro initial above returned
    have below : field current initial < barrier := returned.2
    exact (not_le_of_gt below) (show barrier ≤ field current initial from above)
  rw [absorbed_trajectories_split_into_the_current_tail_and_prior_returned_crossers
    field domain barrier current inside]
  exact measure_union disjoint (measurableCrossing.inter (measurableSet_lt measurableCurrent measurable_const))

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage


namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage

noncomputable section

open MeasureTheory ProbabilityTheory

variable {Index Sample : Type*} [Preorder Index] [MeasurableSpace Sample]

theorem actual_absorption_is_one_minus_actual_survival
    (field : Index -> Sample -> Real) (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (domain : Set Index) (barrier : Real) (current : Index)
    (measurableCrossing : MeasurableSet (crossedBy field domain barrier current)) :
    law.real (crossedBy field domain barrier current) =
      1 - law.real (survivedThrough field domain barrier current) := by
  letI := normalized
  have partition := measureReal_add_measureReal_compl (μ := law) measurableCrossing
  rw [← survival_is_the_complement_of_ever_crossing, probReal_univ] at partition
  linarith

theorem positive_absorption_prevents_a_normalized_surviving_law
    (field : Index -> Sample -> Real) (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (domain : Set Index) (barrier : Real) (current : Index)
    (measurableCurrent : Measurable (field current))
    (measurableCrossing : MeasurableSet (crossedBy field domain barrier current))
    (absorbs : 0 < law.real (crossedBy field domain barrier current)) :
    ¬IsProbabilityMeasure (survivingLaw field law domain barrier current) := by
  intro survivesNormalized
  letI := survivesNormalized
  have survival := the_surviving_density_law_has_the_actual_survival_mass
    field law domain barrier current measurableCurrent
  rw [measure_univ] at survival
  have survivalReal : law.real (survivedThrough field domain barrier current) = 1 := by
    simp [Measure.real, ← survival]
  have absorption := actual_absorption_is_one_minus_actual_survival field law normalized
    domain barrier current measurableCrossing
  rw [survivalReal] at absorption
  linarith

/-- The density represents the killed law below the barrier, without renormalization. -/
def KilledDensityAt (field : Index -> Sample -> Real) (law : Measure Sample)
    (domain : Set Index) (barrier : Real) (current : Index) (density : Real -> Real) : Prop :=
  IntegrableOn density (Set.Iio barrier) volume ∧
    (∀ᵐ value ∂volume.restrict (Set.Iio barrier), 0 ≤ density value) ∧
      survivingLaw field law domain barrier current =
        (volume.restrict (Set.Iio barrier)).withDensity (fun value => ENNReal.ofReal (density value))

theorem an_actual_killed_density_integrates_to_survival_probability
    (field : Index -> Sample -> Real) (law : Measure Sample)
    (domain : Set Index) (barrier : Real) (current : Index) (density : Real -> Real)
    (measurableCurrent : Measurable (field current))
    (realizes : KilledDensityAt field law domain barrier current density) :
    ∫ value in Set.Iio barrier, density value =
      law.real (survivedThrough field domain barrier current) := by
  have mass := the_surviving_density_law_has_the_actual_survival_mass
    field law domain barrier current measurableCurrent
  rw [realizes.2.2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at mass
  rw [integral_eq_lintegral_of_nonneg_ae realizes.2.1 realizes.1.aestronglyMeasurable, mass]
  rfl

/-- Selected readouts are tied to events and an actual integral, not supplied probability formulas. -/
def RealizesFirstPassageReadoutAt (field : Index -> Sample -> Real) (law : Measure Sample)
    (domain : Set Index) (current : Index) (readout : SharpKFirstPassageReadout) : Prop :=
  readout.survivingDensityIntegralValue =
    ∫ value in Set.Iio readout.collapseBarrierValue, readout.survivingDensityValueAt value ∧
  readout.rawGaussianTailFractionValue =
    law.real {initial | readout.collapseBarrierValue ≤ field current initial} ∧
  readout.reflectedPriorCrossingFractionValue =
    law.real (crossedAndReturned field domain readout.collapseBarrierValue current) ∧
  readout.absorbedFirstCrossingFractionValue =
    law.real (crossedBy field domain readout.collapseBarrierValue current)

theorem actual_path_measure_accounting_supplies_equation_three_seven
    (field : Index -> Sample -> Real) (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (domain : Set Index) (current : Index) (readout : SharpKFirstPassageReadout)
    (measurableCurrent : Measurable (field current))
    (measurableCrossing : MeasurableSet (crossedBy field domain readout.collapseBarrierValue current))
    (density : KilledDensityAt field law domain readout.collapseBarrierValue current
      readout.survivingDensityValueAt)
    (realizes : RealizesFirstPassageReadoutAt field law domain current readout) :
    readout.EquationThreeSevenAbsorbedMassFractionAt := by
  letI := normalized
  have integralValue := an_actual_killed_density_integrates_to_survival_probability
    field law domain readout.collapseBarrierValue current readout.survivingDensityValueAt
    measurableCurrent density
  have absorption := actual_absorption_is_one_minus_actual_survival field law normalized
    domain readout.collapseBarrierValue current measurableCrossing
  refine ⟨?_, ?_, ?_⟩
  · rw [realizes.1, integralValue]
    exact measureReal_nonneg
  · rw [realizes.1, integralValue]
    exact measureReal_le_one
  · rw [realizes.2.2.2, realizes.1, integralValue]
    exact absorption

theorem actual_returned_trajectories_supply_the_missing_mass_term
    (field : Index -> Sample -> Real) (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (domain : Set Index) (current : Index) (inside : current ∈ domain)
    (readout : SharpKFirstPassageReadout)
    (measurableCurrent : Measurable (field current))
    (measurableCrossing : MeasurableSet (crossedBy field domain readout.collapseBarrierValue current))
    (realizes : RealizesFirstPassageReadoutAt field law domain current readout) :
    readout.absorbedFirstCrossingFractionValue =
      readout.rawGaussianTailFractionValue + readout.reflectedPriorCrossingFractionValue := by
  letI := normalized
  rw [realizes.2.2.2, realizes.2.1, realizes.2.2.1]
  have split := the_actual_absorbed_mass_retains_the_missing_returned_trajectories field law
    domain readout.collapseBarrierValue current inside measurableCurrent measurableCrossing
  simpa only [Measure.real, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using
    congrArg ENNReal.toReal split

end

section Reflection

open MeasureTheory ProbabilityTheory

variable {Index Sample : Type*} [LinearOrder Index]

/-- Original p. 445, Fig. 4: unchanged up to the actual first hit, then reflected about the barrier. -/
def ReflectsAfterFirstHitAt (field : Index -> Sample -> Real) (domain : Set Index)
    (barrier : Real) (current : Index) (firstHit : Sample -> Index)
    (reflection : Sample -> Sample) (initial : Sample) : Prop :=
  (initial ∈ crossedBy field domain barrier current ->
    firstHit initial ∈ domain ∧ firstHit initial ≤ current ∧
    field (firstHit initial) initial = barrier ∧
    (∀ earlier ∈ domain, earlier < firstHit initial -> field earlier initial < barrier) ∧
    (∀ scale ∈ domain, scale ≤ current ->
      field scale (reflection initial) =
        if scale ≤ firstHit initial then field scale initial else 2 * barrier - field scale initial)) ∧
  (initial ∉ crossedBy field domain barrier current ->
    ∀ scale ∈ domain, scale ≤ current -> field scale (reflection initial) = field scale initial)

theorem actual_first_hit_reflection_preserves_whether_a_path_has_crossed
    (field : Index -> Sample -> Real) (domain : Set Index) (barrier : Real)
    (current : Index) (firstHit : Sample -> Index) (reflection : Sample -> Sample)
    (initial : Sample)
    (reflected : ReflectsAfterFirstHitAt field domain barrier current firstHit reflection initial) :
    reflection initial ∈ crossedBy field domain barrier current ↔
      initial ∈ crossedBy field domain barrier current := by
  constructor
  · intro crossed
    by_contra absent
    obtain ⟨earlier, inside, before, above⟩ := crossed
    rw [reflected.2 absent earlier inside before] at above
    exact absent ⟨earlier, inside, before, above⟩
  · intro crossed
    obtain ⟨hitInside, hitBefore, hits, _, geometry⟩ := reflected.1 crossed
    refine ⟨firstHit initial, hitInside, hitBefore, ?_⟩
    rw [geometry _ hitInside hitBefore, if_pos le_rfl, hits]

theorem an_actual_reflected_crossing_has_the_reflected_endpoint
    (field : Index -> Sample -> Real) (domain : Set Index) (barrier : Real)
    (current : Index) (inside : current ∈ domain) (firstHit : Sample -> Index)
    (reflection : Sample -> Sample) (initial : Sample)
    (reflected : ReflectsAfterFirstHitAt field domain barrier current firstHit reflection initial)
    (crossed : initial ∈ crossedBy field domain barrier current) :
    field current (reflection initial) = 2 * barrier - field current initial := by
  obtain ⟨_, hitBefore, hits, _, geometry⟩ := reflected.1 crossed
  rw [geometry current inside le_rfl]
  split_ifs with beforeHit
  · have same : current = firstHit initial := le_antisymm beforeHit hitBefore
    rw [same, hits]
    ring
  · rfl

theorem reflection_pairs_returned_crossings_with_the_strict_current_tail
    (field : Index -> Sample -> Real) (domain : Set Index) (barrier : Real)
    (current : Index) (inside : current ∈ domain) (firstHit : Sample -> Index)
    (reflection : Sample -> Sample) (initial : Sample)
    (reflected : ReflectsAfterFirstHitAt field domain barrier current firstHit reflection initial) :
    reflection initial ∈ crossedAndReturned field domain barrier current ↔
      barrier < field current initial := by
  have same := actual_first_hit_reflection_preserves_whether_a_path_has_crossed field domain
    barrier current firstHit reflection initial reflected
  constructor
  · rintro ⟨crossed, below⟩
    have endpoint := an_actual_reflected_crossing_has_the_reflected_endpoint field domain barrier
      current inside firstHit reflection initial reflected (same.mp crossed)
    change field current (reflection initial) < barrier at below
    rw [endpoint] at below
    linarith
  · intro above
    have crossed : initial ∈ crossedBy field domain barrier current :=
      ⟨current, inside, le_rfl, above.le⟩
    refine ⟨same.mpr crossed, ?_⟩
    change field current (reflection initial) < barrier
    rw [an_actual_reflected_crossing_has_the_reflected_endpoint field domain barrier
      current inside firstHit reflection initial reflected crossed]
    linarith

variable [MeasurableSpace Sample]

theorem law_preserving_first_hit_reflection_gives_the_actual_returned_tail_probability
    (field : Index -> Sample -> Real) (law : Measure Sample)
    (domain : Set Index) (barrier : Real) (current : Index) (inside : current ∈ domain)
    (firstHit : Sample -> Index) (reflection : Sample -> Sample)
    (measurableCurrent : Measurable (field current))
    (measurableCrossing : MeasurableSet (crossedBy field domain barrier current))
    (reflects : ∀ᵐ initial ∂law,
      ReflectsAfterFirstHitAt field domain barrier current firstHit reflection initial)
    (preserves : MeasurePreserving reflection law law) :
    law (crossedAndReturned field domain barrier current) =
      law {initial | barrier < field current initial} := by
  have paired : reflection ⁻¹' crossedAndReturned field domain barrier current =ᵐ[law]
      {initial | barrier < field current initial} := by
    filter_upwards [reflects] with initial reflected
    exact propext (reflection_pairs_returned_crossings_with_the_strict_current_tail
      field domain barrier current inside firstHit reflection initial reflected)
  have measurableReturned : MeasurableSet (crossedAndReturned field domain barrier current) :=
    measurableCrossing.inter (measurableSet_lt measurableCurrent measurable_const)
  calc
    law (crossedAndReturned field domain barrier current) =
      law (reflection ⁻¹' crossedAndReturned field domain barrier current) := by
        exact (preserves.measure_preimage measurableReturned.nullMeasurableSet).symm
    _ = _ := measure_congr paired

end Reflection

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage

noncomputable section

open MeasureTheory ProbabilityTheory

variable {Index Sample : Type*} [LinearOrder Index] [MeasurableSpace Sample]

omit [LinearOrder Index] in
theorem a_nondegenerate_gaussian_endpoint_has_no_barrier_atom
    (field : Index -> Sample -> Real) (law : Measure Sample)
    (current : Index) (barrier : Real) (variance : NNReal) (positive : variance ≠ 0)
    (measurableCurrent : Measurable (field current))
    (gaussian : HasLaw (field current) (gaussianReal 0 variance) law) :
    law {initial | field current initial = barrier} = 0 ∧
      law {initial | barrier < field current initial} =
        law {initial | barrier ≤ field current initial} := by
  letI := noAtoms_gaussianReal (μ := 0) positive
  have singleton : law {initial | field current initial = barrier} = 0 := by
    change law (field current ⁻¹' {barrier}) = 0
    rw [← Measure.map_apply measurableCurrent (measurableSet_singleton _), gaussian.map_eq,
      measure_singleton]
  refine ⟨singleton, ?_⟩
  change law (field current ⁻¹' Set.Ioi barrier) = law (field current ⁻¹' Set.Ici barrier)
  rw [← Measure.map_apply measurableCurrent measurableSet_Ioi,
    ← Measure.map_apply measurableCurrent measurableSet_Ici, gaussian.map_eq]
  exact measure_congr Ioi_ae_eq_Ici

theorem law_preserving_path_reflection_doubles_the_actual_gaussian_tail
    (field : Index -> Sample -> Real) (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (domain : Set Index) (barrier : Real) (current : Index) (inside : current ∈ domain)
    (firstHit : Sample -> Index) (reflection : Sample -> Sample)
    (measurableCurrent : Measurable (field current))
    (measurableCrossing : MeasurableSet (crossedBy field domain barrier current))
    (variance : NNReal) (positive : variance ≠ 0)
    (gaussian : HasLaw (field current) (gaussianReal 0 variance) law)
    (reflects : ∀ᵐ initial ∂law,
      ReflectsAfterFirstHitAt field domain barrier current firstHit reflection initial)
    (preserves : MeasurePreserving reflection law law) :
    law.real (crossedBy field domain barrier current) =
      2 * law.real {initial | barrier ≤ field current initial} := by
  letI := normalized
  have returned := law_preserving_first_hit_reflection_gives_the_actual_returned_tail_probability
    field law domain barrier current inside firstHit reflection measurableCurrent
    measurableCrossing reflects preserves
  have noAtom := a_nondegenerate_gaussian_endpoint_has_no_barrier_atom field law current barrier
    variance positive measurableCurrent gaussian
  have split := the_actual_absorbed_mass_retains_the_missing_returned_trajectories field law
    domain barrier current inside measurableCurrent measurableCrossing
  rw [returned, noAtom.2] at split
  have realSplit := congrArg ENNReal.toReal split
  simp only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at realSplit
  change law.real (crossedBy field domain barrier current) =
    law.real {initial | barrier ≤ field current initial} +
      law.real {initial | barrier ≤ field current initial} at realSplit
  linarith

theorem nondegenerate_gaussian_tails_have_positive_actual_probability
    (barrier : Real) (variance : NNReal) (positive : variance ≠ 0) :
    0 < (gaussianReal 0 variance).real (Set.Ici barrier) := by
  apply ENNReal.toReal_pos
  · apply ne_of_gt
    apply (gaussianReal_absolutelyContinuous' 0 positive).pos_mono
    exact (isOpen_Ioi.measure_pos volume ⟨barrier + 1, by simp⟩).trans_le
      (measure_mono Set.Ioi_subset_Ici_self)
  · exact measure_ne_top _ _

theorem actual_reflection_and_event_readouts_supply_the_source_missing_mass_accounting
    (field : Index -> Sample -> Real) (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (domain : Set Index) (current : Index) (inside : current ∈ domain)
    (firstHit : Sample -> Index) (reflection : Sample -> Sample)
    (readout : SharpKFirstPassageReadout)
    (measurableCurrent : Measurable (field current))
    (measurableCrossing : MeasurableSet (crossedBy field domain readout.collapseBarrierValue current))
    (variance : NNReal) (positive : variance ≠ 0)
    (gaussian : HasLaw (field current) (gaussianReal 0 variance) law)
    (reflects : ∀ᵐ initial ∂law,
      ReflectsAfterFirstHitAt field domain readout.collapseBarrierValue current firstHit reflection initial)
    (preserves : MeasurePreserving reflection law law)
    (realizes : RealizesFirstPassageReadoutAt field law domain current readout) :
    readout.ReflectedPriorCrossingAccountingAt := by
  have returned := law_preserving_first_hit_reflection_gives_the_actual_returned_tail_probability
    field law domain readout.collapseBarrierValue current inside firstHit reflection measurableCurrent
    measurableCrossing reflects preserves
  have noAtom := a_nondegenerate_gaussian_endpoint_has_no_barrier_atom field law current
    readout.collapseBarrierValue variance positive measurableCurrent gaussian
  refine ⟨?_, ?_, ?_⟩
  · rw [realizes.2.1]
    have same : law {initial | readout.collapseBarrierValue ≤ field current initial} =
        gaussianReal 0 variance (Set.Ici readout.collapseBarrierValue) := by
      rw [← gaussian.map_eq, Measure.map_apply measurableCurrent measurableSet_Ici]
      rfl
    simpa only [Measure.real, same] using
      nondegenerate_gaussian_tails_have_positive_actual_probability readout.collapseBarrierValue
        variance positive
  · rw [realizes.2.2.1, realizes.2.1]
    exact congrArg ENNReal.toReal (returned.trans noAtom.2)
  · exact actual_returned_trajectories_supply_the_missing_mass_term field law normalized
      domain current inside readout measurableCurrent measurableCrossing realizes

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage.GaussianHistories

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction
open ResolutionPrediction.FiniteSharpKBands

def twoBandLaw : Measure (Fin 2 -> Real) := initialLaw (fun _ => 1)

local instance : IsProbabilityMeasure twoBandLaw := by
  unfold twoBandLaw initialLaw
  infer_instance

def independentBandHistory (scale : Nat) : (Fin 2 -> Real) -> Real := sharpKField scale

def coherentBandHistory (scale : Nat) (initial : Fin 2 -> Real) : Real :=
  Real.sqrt scale * initial 0

theorem the_two_histories_start_at_zero_and_have_the_same_first_observation (initial : Fin 2 -> Real) :
    independentBandHistory 0 initial = 0 ∧ coherentBandHistory 0 initial = 0 ∧
    independentBandHistory 1 initial = initial 0 ∧ coherentBandHistory 1 initial = initial 0 ∧
    independentBandHistory 2 initial = initial 0 + initial 1 ∧
    coherentBandHistory 2 initial = Real.sqrt 2 * initial 0 := by
  norm_num [independentBandHistory, coherentBandHistory, sharpKField, resolvedBands,
    Finset.sum_filter, Fin.sum_univ_succ]

theorem both_resolution_histories_have_measurable_observations (scale : Nat) :
    Measurable (independentBandHistory scale) ∧ Measurable (coherentBandHistory scale) := by
  constructor
  · unfold independentBandHistory sharpKField
    fun_prop
  · unfold coherentBandHistory
    fun_prop

theorem every_selected_one_point_gaussian_law_agrees (scale : Nat) (inside : scale ≤ 2) :
    HasLaw (independentBandHistory scale) (gaussianReal 0 scale) twoBandLaw ∧
      HasLaw (coherentBandHistory scale) (gaussianReal 0 scale) twoBandLaw := by
  constructor
  · change HasLaw (fun initial : Fin 2 -> Real => ∑ band ∈ resolvedBands scale, initial band)
      (gaussianReal 0 scale) (initialLaw (fun _ => 1))
    have law := each_selected_band_sum_has_the_gaussian_sum_variance
      (fun _ : Fin 2 => 1) (resolvedBands scale)
    have variance : (∑ band ∈ resolvedBands (count := 2) scale, (1 : NNReal)) = scale := by
      interval_cases scale <;>
        norm_num [resolvedBands, Finset.sum_filter, Fin.sum_univ_succ, Finset.filter_eq']
    simpa only [variance] using law
  · have coordinate := the_initial_band_coordinates_have_their_gaussian_laws
      (fun _ : Fin 2 => 1) 0
    have scaled := gaussianReal_const_mul coordinate (Real.sqrt scale)
    have variance : (⟨(Real.sqrt scale) ^ 2, sq_nonneg _⟩ : NNReal) = scale := by
      ext
      change (Real.sqrt (scale : Real)) ^ 2 = ((scale : NNReal) : Real)
      norm_cast
      simp
    simpa only [coherentBandHistory, twoBandLaw, mul_zero, mul_one, variance] using scaled

theorem the_independent_band_history_has_nonvacuous_markov_prediction :
    NonvacuousMarkovOn independentBandHistory twoBandLaw (Set.Iic 2) :=
  a_positive_finite_band_gives_nonvacuous_sharp_k_prediction
    (fun _ : Fin 2 => 1) ⟨0, by norm_num⟩

theorem the_coherent_history_retains_no_past_information_beyond_its_current_value
    (current : Nat) (inside : current ∈ Set.Iic 2) :
    pastInformation coherentBandHistory (Set.Iic 2) current =
      currentInformation coherentBandHistory current := by
  apply le_antisymm
  · apply iSup_le
    intro earlier
    by_cases zero : current = 0
    · have earlierZero : earlier.val = 0 := Nat.eq_zero_of_le_zero (zero ▸ earlier.2.2)
      rw [earlierZero, zero]
    · have nonzero : Real.sqrt (current : Real) ≠ 0 := by
        exact ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)))
      let rescale : Real -> Real := fun value => Real.sqrt earlier.val / Real.sqrt current * value
      have measurableRescale : Measurable rescale := by fun_prop
      have recovers : coherentBandHistory earlier.val = rescale ∘ coherentBandHistory current := by
        funext initial
        dsimp [coherentBandHistory, rescale]
        field_simp
      change MeasurableSpace.comap (coherentBandHistory earlier.val) inferInstance ≤
        MeasurableSpace.comap (coherentBandHistory current) inferInstance
      rw [recovers, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurableRescale.comap_le
  · exact current_information_is_part_of_the_actual_past coherentBandHistory (Set.Iic 2)
      current inside

theorem the_coherent_band_history_has_nonvacuous_markov_prediction :
    NonvacuousMarkovOn coherentBandHistory twoBandLaw (Set.Iic 2) := by
  have gaussian := (every_selected_one_point_gaussian_law_agrees 1 (by norm_num)).2
  refine ⟨⟨inferInstance, ⟨0, by norm_num⟩,
    fun scale _ => (both_resolution_histories_have_measurable_observations scale).2, ?_⟩,
      1, by norm_num, id, measurable_id, gaussian.hasGaussianLaw.memLp_two, ?_⟩
  · intro current inside future _ _ query _ _
    rw [the_coherent_history_retains_no_past_information_beyond_its_current_value current inside]
  · change 0 < cov[coherentBandHistory 1, coherentBandHistory 1; twoBandLaw]
    rw [covariance_self gaussian.aemeasurable, gaussian.variance_eq, variance_id_gaussianReal]
    norm_num

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage.GaussianHistories

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage.GaussianHistories

noncomputable section

open MeasureTheory ProbabilityTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction

local instance : IsProbabilityMeasure twoBandLaw := by
  unfold twoBandLaw ResolutionPrediction.FiniteSharpKBands.initialLaw
  infer_instance

theorem the_coherent_history_has_no_previously_crossed_paths_below_the_current_barrier :
    crossedBy coherentBandHistory (Set.Iic 2) 1 2 =
      {initial | 1 ≤ coherentBandHistory 2 initial} := by
  ext initial
  constructor
  · rintro ⟨earlier, inside, _, above⟩
    have formulas := the_two_histories_start_at_zero_and_have_the_same_first_observation initial
    change earlier ≤ 2 at inside
    interval_cases earlier
    · rw [formulas.2.1] at above
      norm_num at above
    · rw [formulas.2.2.2.1] at above
      change 1 ≤ coherentBandHistory 2 initial
      rw [formulas.2.2.2.2.2]
      have root : (1 : Real) ≤ Real.sqrt 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
      nlinarith
    · exact above
  · intro above
    exact ⟨2, by norm_num, le_rfl, above⟩

theorem the_independent_band_history_has_positive_probability_of_crossing_and_returning :
    0 < twoBandLaw.real (crossedAndReturned independentBandHistory (Set.Iic 2) 1 2) := by
  let rectangle : Set (Fin 2 -> Real) :=
    Set.univ.pi (fun band => if band = 0 then Set.Ioo 2 3 else Set.Ioo (-4) (-3))
  have inside : rectangle ⊆ crossedAndReturned independentBandHistory (Set.Iic 2) 1 2 := by
    intro initial selected
    have first : (2 : Real) < initial 0 ∧ initial 0 < 3 := by
      simpa [rectangle] using selected 0 (Set.mem_univ _)
    have second : (-4 : Real) < initial 1 ∧ initial 1 < -3 := by
      simpa [rectangle] using selected 1 (Set.mem_univ _)
    have formulas := the_two_histories_start_at_zero_and_have_the_same_first_observation initial
    refine ⟨⟨1, by norm_num, by norm_num, ?_⟩, ?_⟩
    · rw [formulas.2.2.1]
      linarith
    · change independentBandHistory 2 initial < 1
      rw [formulas.2.2.2.2.1]
      linarith
  have firstPositive : 0 < gaussianReal 0 1 (Set.Ioo 2 3) :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)).pos_mono
      (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr (by norm_num)))
  have secondPositive : 0 < gaussianReal 0 1 (Set.Ioo (-4) (-3)) :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)).pos_mono
      (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr (by norm_num)))
  have rectangleMass : twoBandLaw rectangle =
      gaussianReal 0 1 (Set.Ioo 2 3) * gaussianReal 0 1 (Set.Ioo (-4) (-3)) := by
    unfold twoBandLaw ResolutionPrediction.FiniteSharpKBands.initialLaw rectangle
    rw [Measure.pi_pi]
    norm_num [Fin.prod_univ_two]
  have positive : 0 < twoBandLaw rectangle := by
    rw [rectangleMass]
    exact ENNReal.mul_pos (ne_of_gt firstPositive) (ne_of_gt secondPositive)
  exact ENNReal.toReal_pos (ne_of_gt (positive.trans_le (measure_mono inside))) (measure_ne_top _ _)

theorem matching_current_gaussians_give_the_same_instantaneous_tail_probability :
    twoBandLaw.real {initial | 1 ≤ coherentBandHistory 2 initial} =
      twoBandLaw.real {initial | 1 ≤ independentBandHistory 2 initial} := by
  have laws := every_selected_one_point_gaussian_law_agrees 2 (by norm_num)
  norm_num only [Nat.cast_ofNat] at laws
  have measurable := both_resolution_histories_have_measurable_observations 2
  have first : twoBandLaw {initial | 1 ≤ coherentBandHistory 2 initial} =
      gaussianReal 0 2 (Set.Ici 1) := by
    rw [← laws.2.map_eq, Measure.map_apply measurable.2 measurableSet_Ici]
    rfl
  have second : twoBandLaw {initial | 1 ≤ independentBandHistory 2 initial} =
      gaussianReal 0 2 (Set.Ici 1) := by
    rw [← laws.1.map_eq, Measure.map_apply measurable.1 measurableSet_Ici]
    rfl
  exact congrArg ENNReal.toReal (first.trans second.symm)

theorem matching_markov_gaussian_marginals_have_different_actual_absorbed_probabilities :
    twoBandLaw.real (crossedBy coherentBandHistory (Set.Iic 2) 1 2) <
      twoBandLaw.real (crossedBy independentBandHistory (Set.Iic 2) 1 2) := by
  have measurableCrossing : MeasurableSet (crossedBy independentBandHistory (Set.Iic 2) 1 2) :=
    a_countable_observation_domain_has_measurable_crossing_events independentBandHistory
      (Set.Iic 2) (Set.to_countable _)
      (fun scale _ => (both_resolution_histories_have_measurable_observations scale).1) 1 2
  have split := the_actual_absorbed_mass_retains_the_missing_returned_trajectories
    independentBandHistory twoBandLaw (Set.Iic 2) 1 2 (by norm_num)
    (both_resolution_histories_have_measurable_observations 2).1 measurableCrossing
  have realSplit := congrArg ENNReal.toReal split
  simp only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at realSplit
  change twoBandLaw.real (crossedBy independentBandHistory (Set.Iic 2) 1 2) =
    twoBandLaw.real {initial | 1 ≤ independentBandHistory 2 initial} +
      twoBandLaw.real (crossedAndReturned independentBandHistory (Set.Iic 2) 1 2) at realSplit
  rw [the_coherent_history_has_no_previously_crossed_paths_below_the_current_barrier,
    matching_current_gaussians_give_the_same_instantaneous_tail_probability]
  linarith [the_independent_band_history_has_positive_probability_of_crossing_and_returning]

theorem identical_gaussian_marginals_and_markov_prediction_do_not_fix_first_crossing_probability :
    NonvacuousMarkovOn independentBandHistory twoBandLaw (Set.Iic 2) ∧
      NonvacuousMarkovOn coherentBandHistory twoBandLaw (Set.Iic 2) ∧
      (∀ scale ≤ 2, HasLaw (independentBandHistory scale) (gaussianReal 0 scale) twoBandLaw ∧
        HasLaw (coherentBandHistory scale) (gaussianReal 0 scale) twoBandLaw) ∧
      twoBandLaw.real (crossedBy coherentBandHistory (Set.Iic 2) 1 2) <
        twoBandLaw.real (crossedBy independentBandHistory (Set.Iic 2) 1 2) :=
  ⟨the_independent_band_history_has_nonvacuous_markov_prediction,
    the_coherent_band_history_has_nonvacuous_markov_prediction,
    every_selected_one_point_gaussian_law_agrees,
    matching_markov_gaussian_marginals_have_different_actual_absorbed_probabilities⟩

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage.GaussianHistories

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage.GaussianHistories

noncomputable section

open MeasureTheory ProbabilityTheory

local instance : IsProbabilityMeasure twoBandLaw := by
  unfold twoBandLaw ResolutionPrediction.FiniteSharpKBands.initialLaw
  infer_instance

theorem the_coherent_history_survives_exactly_when_its_current_value_is_below_the_barrier :
    survivedThrough coherentBandHistory (Set.Iic 2) 1 2 =
      coherentBandHistory 2 ⁻¹' Set.Iio 1 := by
  rw [survival_is_the_complement_of_ever_crossing,
    the_coherent_history_has_no_previously_crossed_paths_below_the_current_barrier]
  ext initial
  simp

theorem the_coherent_history_has_an_actual_truncated_gaussian_survival_law :
    KilledDensityAt coherentBandHistory twoBandLaw (Set.Iic 2) 1 2
      (gaussianPDFReal 0 2) := by
  refine ⟨(integrable_gaussianPDFReal 0 2).restrict,
    Filter.Eventually.of_forall (fun _ => gaussianPDFReal_nonneg _ _ _), ?_⟩
  have gaussian := (every_selected_one_point_gaussian_law_agrees 2 (by norm_num)).2
  norm_num only [Nat.cast_ofNat] at gaussian
  rw [survivingLaw,
    the_coherent_history_survives_exactly_when_its_current_value_is_below_the_barrier,
    ← Measure.restrict_map (both_resolution_histories_have_measurable_observations 2).2 measurableSet_Iio,
    gaussian.map_eq, gaussianReal_of_var_ne_zero 0 (by norm_num : (2 : NNReal) ≠ 0)]
  exact restrict_withDensity (μ := (volume : Measure Real))
    (s := Set.Iio (1 : Real)) measurableSet_Iio (gaussianPDF 0 (2 : NNReal))

theorem the_coherent_history_has_strictly_positive_actual_absorption :
    0 < twoBandLaw.real (crossedBy coherentBandHistory (Set.Iic 2) 1 2) := by
  have gaussian := (every_selected_one_point_gaussian_law_agrees 2 (by norm_num)).2
  norm_num only [Nat.cast_ofNat] at gaussian
  rw [the_coherent_history_has_no_previously_crossed_paths_below_the_current_barrier]
  have same : twoBandLaw {initial | 1 ≤ coherentBandHistory 2 initial} =
      gaussianReal 0 2 (Set.Ici 1) := by
    rw [← gaussian.map_eq, Measure.map_apply
      (both_resolution_histories_have_measurable_observations 2).2 measurableSet_Ici]
    rfl
  simpa only [Measure.real, same] using
    nondegenerate_gaussian_tails_have_positive_actual_probability 1 2 (by norm_num)

theorem the_actual_gaussian_survival_law_is_not_a_normalized_conditioned_distribution :
    KilledDensityAt coherentBandHistory twoBandLaw (Set.Iic 2) 1 2 (gaussianPDFReal 0 2) ∧
      ¬IsProbabilityMeasure (survivingLaw coherentBandHistory twoBandLaw (Set.Iic 2) 1 2) := by
  refine ⟨the_coherent_history_has_an_actual_truncated_gaussian_survival_law, ?_⟩
  apply positive_absorption_prevents_a_normalized_surviving_law coherentBandHistory twoBandLaw
    inferInstance (Set.Iic 2) 1 2
    (both_resolution_histories_have_measurable_observations 2).2
  · exact a_countable_observation_domain_has_measurable_crossing_events coherentBandHistory
      (Set.Iic 2) (Set.to_countable _)
      (fun scale _ => (both_resolution_histories_have_measurable_observations scale).2) 1 2
  · exact the_coherent_history_has_strictly_positive_actual_absorption

theorem an_actual_killed_density_law_does_not_supply_a_pointwise_absorbing_boundary :
    KilledDensityAt coherentBandHistory twoBandLaw (Set.Iic 2) 1 2 (gaussianPDFReal 0 2) ∧
      survivingLaw coherentBandHistory twoBandLaw (Set.Iic 2) 1 2 (Set.Ici 1) = 0 ∧
      gaussianPDFReal 0 2 1 ≠ 0 := by
  refine ⟨the_coherent_history_has_an_actual_truncated_gaussian_survival_law, ?_, ?_⟩
  · exact the_killed_law_assigns_zero_mass_to_above_barrier_current_values coherentBandHistory
      twoBandLaw (Set.Iic 2) 1 2 (by norm_num)
      (both_resolution_histories_have_measurable_observations 2).2
  · exact ne_of_gt (gaussianPDFReal_pos 0 2 1 (by norm_num))

theorem an_actual_coherent_gaussian_history_does_not_supply_the_reflection_factor_two :
    PhysicsLogic.Framework.InitialEnsemblePrediction.NonvacuousMarkovOn
      coherentBandHistory twoBandLaw (Set.Iic 2) ∧
      twoBandLaw.real (crossedBy coherentBandHistory (Set.Iic 2) 1 2) ≠
        2 * twoBandLaw.real {initial | 1 ≤ coherentBandHistory 2 initial} := by
  refine ⟨the_coherent_band_history_has_nonvacuous_markov_prediction, ?_⟩
  have positive := the_coherent_history_has_strictly_positive_actual_absorption
  rw [the_coherent_history_has_no_previously_crossed_paths_below_the_current_barrier] at positive ⊢
  linarith

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage.GaussianHistories

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage

noncomputable section

open MeasureTheory ProbabilityTheory

/-- Equation (3.5) concerns derivatives of one density family, not independent scalar assignments. -/
def RealizesDiffusionReadoutAt (surface : Real -> Real -> Real)
    (readout : SharpKFirstPassageReadout) : Prop :=
  readout.survivingDensityValueAt = surface readout.varianceValue ∧
    ∀ value < readout.collapseBarrierValue,
      DifferentiableAt Real (surface readout.varianceValue) value ∧
      HasDerivAt (fun variance => surface variance value)
        (readout.varianceDerivativeOfSurvivingDensityValueAt value) readout.varianceValue ∧
      HasDerivAt (deriv (surface readout.varianceValue))
        (readout.secondFieldDerivativeOfSurvivingDensityValueAt value) value

def ActualAbsorbingDiffusionAt (surface : Real -> Real -> Real)
    (variance barrier : Real) : Prop :=
  surface variance barrier = 0 ∧
    ∀ value < barrier,
      deriv (fun selectedVariance => surface selectedVariance value) variance =
        (1 / 2 : Real) * deriv (deriv (surface variance)) value

theorem realized_diffusion_readouts_are_equivalent_to_the_actual_selected_pde
    (surface : Real -> Real -> Real) (readout : SharpKFirstPassageReadout)
    (realizes : RealizesDiffusionReadoutAt surface readout) :
    readout.EquationThreeFiveAbsorbingDiffusionAt ↔
      ActualAbsorbingDiffusionAt surface readout.varianceValue readout.collapseBarrierValue := by
  constructor
  · rintro ⟨boundary, diffusion⟩
    refine ⟨?_, ?_⟩
    · simpa only [realizes.1] using boundary
    · intro value below
      rw [(realizes.2 value below).2.1.deriv, (realizes.2 value below).2.2.deriv]
      exact diffusion value below
  · rintro ⟨boundary, diffusion⟩
    refine ⟨?_, ?_⟩
    · simpa only [realizes.1] using boundary
    · intro value below
      rw [← (realizes.2 value below).2.1.deriv, ← (realizes.2 value below).2.2.deriv]
      exact diffusion value below

/-- Nearby variance slices must represent the same actual killed path family. -/
def RealizesKilledDensityFamilyOn {Sample : Type*} [MeasurableSpace Sample]
    (field : Real -> Sample -> Real) (law : Measure Sample) (barrier : Real)
    (surface : Real -> Real -> Real) (varianceDomain : Set Real) : Prop :=
  ∀ variance ∈ varianceDomain,
    KilledDensityAt field law (Set.Ici 0) barrier variance (surface variance)

theorem a_realized_diffusion_family_retains_the_actual_surviving_path_law
    {Sample : Type*} [MeasurableSpace Sample]
    (field : Real -> Sample -> Real) (law : Measure Sample)
    (surface : Real -> Real -> Real) (varianceDomain : Set Real)
    (readout : SharpKFirstPassageReadout)
    (nearby : varianceDomain ∈ nhds readout.varianceValue)
    (family : RealizesKilledDensityFamilyOn field law readout.collapseBarrierValue surface varianceDomain)
    (realizes : RealizesDiffusionReadoutAt surface readout)
    (diffusion : readout.EquationThreeFiveAbsorbingDiffusionAt) :
    KilledDensityAt field law (Set.Ici 0) readout.collapseBarrierValue readout.varianceValue
      readout.survivingDensityValueAt ∧
      ActualAbsorbingDiffusionAt surface readout.varianceValue readout.collapseBarrierValue := by
  refine ⟨?_, (realized_diffusion_readouts_are_equivalent_to_the_actual_selected_pde
    surface readout realizes).mp diffusion⟩
  rw [realizes.1]
  exact family readout.varianceValue (mem_of_mem_nhds nearby)

theorem actual_survival_and_reflection_complete_the_selected_first_passage_source_formula
    {Sample : Type*} [MeasurableSpace Sample]
    (field : Real -> Sample -> Real) (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (firstHit : Sample -> Real) (reflection : Sample -> Sample)
    (readout : SharpKFirstPassageReadout)
    (measurableCurrent : Measurable (field readout.varianceValue))
    (measurableCrossing : MeasurableSet
      (crossedBy field (Set.Ici 0) readout.collapseBarrierValue readout.varianceValue))
    (gaussian : HasLaw (field readout.varianceValue)
      (gaussianReal 0 readout.varianceValue.toNNReal) law)
    (reflects : ∀ᵐ initial ∂law,
      ReflectsAfterFirstHitAt field (Set.Ici 0) readout.collapseBarrierValue readout.varianceValue
        firstHit reflection initial)
    (preserves : MeasurePreserving reflection law law)
    (realizes : RealizesFirstPassageReadoutAt field law (Set.Ici 0) readout.varianceValue readout)
    (domain : readout.FormulaDomainAt)
    (unrestricted : readout.UnrestrictedGaussianDensityAt)
    (image : readout.EquationThreeOneReflectedSurvivalDensityAt)
    (increments : readout.EquationThreeThreeIndependentGaussianIncrementAt)
    (surface : Real -> Real -> Real) (varianceDomain : Set Real)
    (nearby : varianceDomain ∈ nhds readout.varianceValue)
    (family : RealizesKilledDensityFamilyOn field law readout.collapseBarrierValue surface varianceDomain)
    (derivatives : RealizesDiffusionReadoutAt surface readout)
    (diffusion : ActualAbsorbingDiffusionAt surface readout.varianceValue readout.collapseBarrierValue)
    (langevin : readout.EquationThreeSixLangevinAndPowerAt) :
    readout.SourceFormulaAt := by
  have sourceDiffusion := (realized_diffusion_readouts_are_equivalent_to_the_actual_selected_pde
    surface readout derivatives).mpr diffusion
  have density := (a_realized_diffusion_family_retains_the_actual_surviving_path_law
    field law surface varianceDomain readout nearby family derivatives sourceDiffusion).1
  have positive : readout.varianceValue.toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr domain.2.1).ne'
  refine ⟨domain, unrestricted, image, increments, sourceDiffusion, langevin, ?_, ?_⟩
  · exact actual_path_measure_accounting_supplies_equation_three_seven field law normalized
      (Set.Ici 0) readout.varianceValue readout measurableCurrent measurableCrossing density realizes
  · exact actual_reflection_and_event_readouts_supply_the_source_missing_mass_accounting
      field law normalized (Set.Ici 0) readout.varianceValue domain.2.1.le firstHit reflection readout
      measurableCurrent measurableCrossing readout.varianceValue.toNNReal positive gaussian
      reflects preserves realizes
end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.FirstPassage

/-!
## Actual sampled counts

Original p. 448: cumulative count bounds and the separate finite-window
increment inequality. These are counts of selected observations, not an
assertion that a finite mesh resolves every continuous crossing.
-/

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SampledCrossings

noncomputable section

open FirstPassage

variable {Sample : Type*}

def aboveFlag (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) : Nat :=
  if barrier ≤ field time initial then 1 else 0

def upStep (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) : Nat :=
  if field time initial < barrier ∧ barrier ≤ field (time + 1) initial then 1 else 0

def downStep (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) : Nat :=
  if barrier ≤ field time initial ∧ field (time + 1) initial < barrier then 1 else 0

def upCount (field : Nat -> Sample -> Real) (barrier : Real) : Nat -> Sample -> Nat
  | 0, _ => 0
  | time + 1, initial => upCount field barrier time initial + upStep field barrier time initial

def downCount (field : Nat -> Sample -> Real) (barrier : Real) : Nat -> Sample -> Nat
  | 0, _ => 0
  | time + 1, initial => downCount field barrier time initial + downStep field barrier time initial

def firstFlag (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) : Nat := by
  classical
  exact if initial ∈ crossedBy field Set.univ barrier time then 1 else 0

def firstStep (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) : Nat := by
  classical
  exact if initial ∈ survivedThrough field Set.univ barrier time ∧
      barrier ≤ field (time + 1) initial then 1 else 0

theorem the_next_crossing_event_retains_all_previous_crossings
    (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) :
    initial ∈ crossedBy field Set.univ barrier (time + 1) ↔
      initial ∈ crossedBy field Set.univ barrier time ∨ barrier ≤ field (time + 1) initial := by
  constructor
  · rintro ⟨earlier, _, before, above⟩
    by_cases same : earlier = time + 1
    · exact Or.inr (same ▸ above)
    · exact Or.inl ⟨earlier, Set.mem_univ _, by omega, above⟩
  · rintro (crossed | above)
    · exact an_earlier_crossing_cannot_be_erased_by_a_later_downcrossing field Set.univ barrier
        time (time + 1) (by omega) crossed
    · exact ⟨time + 1, Set.mem_univ _, le_rfl, above⟩

theorem a_new_first_crossing_is_an_actual_upward_step
    (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) :
    firstStep field barrier time initial ≤ upStep field barrier time initial := by
  classical
  unfold firstStep upStep
  split_ifs with first up up
  · exact le_rfl
  · exfalso
    exact up ⟨first.1 time (Set.mem_univ _) le_rfl, first.2⟩
  · omega
  · exact le_rfl

theorem first_crossing_flags_gain_only_a_new_first_crossing
    (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) :
    firstFlag field barrier (time + 1) initial =
      firstFlag field barrier time initial + firstStep field barrier time initial := by
  classical
  rw [firstFlag, the_next_crossing_event_retains_all_previous_crossings]
  rw [firstFlag, firstStep, survival_is_the_complement_of_ever_crossing]
  by_cases crossed : initial ∈ crossedBy field Set.univ barrier time
  · simp [crossed]
  · by_cases above : barrier ≤ field (time + 1) initial <;> simp [crossed, above]

theorem signed_step_changes_equal_the_change_of_current_occupancy
    (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) :
    upStep field barrier time initial + aboveFlag field barrier time initial =
      downStep field barrier time initial + aboveFlag field barrier (time + 1) initial := by
  unfold upStep downStep aboveFlag
  by_cases current : barrier ≤ field time initial <;>
    by_cases future : barrier ≤ field (time + 1) initial <;>
    simp [current, future, not_lt_of_ge, lt_of_not_ge]

theorem actual_crossing_counts_telescope_to_current_occupancy
    (field : Nat -> Sample -> Real) (barrier : Real) (initial : Sample)
    (startsBelow : field 0 initial < barrier) (time : Nat) :
    upCount field barrier time initial =
      downCount field barrier time initial + aboveFlag field barrier time initial := by
  induction time with
  | zero => simp [upCount, downCount, aboveFlag, not_le_of_gt startsBelow]
  | succ time induction =>
    have step := signed_step_changes_equal_the_change_of_current_occupancy field barrier time initial
    simp only [upCount, downCount]
    omega

theorem the_actual_first_crossing_flag_is_bounded_by_the_number_of_upward_steps
    (field : Nat -> Sample -> Real) (barrier : Real) (initial : Sample)
    (startsBelow : field 0 initial < barrier) (time : Nat) :
    firstFlag field barrier time initial ≤ upCount field barrier time initial := by
  induction time with
  | zero =>
    have absent : initial ∉ crossedBy field Set.univ barrier 0 := by
      rintro ⟨earlier, _, before, above⟩
      have same : earlier = 0 := Nat.eq_zero_of_le_zero before
      subst earlier
      exact (not_le_of_gt startsBelow) above
    simp [firstFlag, absent, upCount]
  | succ time induction =>
    rw [first_crossing_flags_gain_only_a_new_first_crossing, upCount]
    exact Nat.add_le_add induction (a_new_first_crossing_is_an_actual_upward_step field barrier time initial)

theorem current_above_barrier_occupancy_is_bounded_by_the_actual_first_crossing_flag
    (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) :
    aboveFlag field barrier time initial ≤ firstFlag field barrier time initial := by
  classical
  by_cases above : barrier ≤ field time initial
  · have crossed : initial ∈ crossedBy field Set.univ barrier time :=
      ⟨time, Set.mem_univ _, le_rfl, above⟩
    simp [aboveFlag, firstFlag, above, crossed]
  · simp [aboveFlag, above]

theorem the_source_count_bounds_follow_from_the_actual_sampled_trajectory
    (field : Nat -> Sample -> Real) (barrier : Real) (initial : Sample)
    (startsBelow : field 0 initial < barrier) (time : Nat) :
    downCount field barrier time initial ≤ upCount field barrier time initial ∧
      upCount field barrier time initial - downCount field barrier time initial =
        aboveFlag field barrier time initial ∧
      upCount field barrier time initial - downCount field barrier time initial ≤
        firstFlag field barrier time initial ∧
      firstFlag field barrier time initial ≤ upCount field barrier time initial := by
  have net := actual_crossing_counts_telescope_to_current_occupancy field barrier initial startsBelow time
  have lower := current_above_barrier_occupancy_is_bounded_by_the_actual_first_crossing_flag
    field barrier time initial
  have upper := the_actual_first_crossing_flag_is_bounded_by_the_number_of_upward_steps
    field barrier initial startsBelow time
  omega

theorem the_first_crossing_increment_is_bounded_by_the_upcrossing_increment
    (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) :
    firstFlag field barrier (time + 1) initial - firstFlag field barrier time initial ≤
      upCount field barrier (time + 1) initial - upCount field barrier time initial := by
  rw [first_crossing_flags_gain_only_a_new_first_crossing, upCount,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  exact a_new_first_crossing_is_an_actual_upward_step field barrier time initial

theorem the_first_crossing_increment_bound_holds_for_every_sampled_window
    (field : Nat -> Sample -> Real) (barrier : Real) (initial : Sample)
    (earlier later : Nat) (before : earlier ≤ later) :
    firstFlag field barrier later initial - firstFlag field barrier earlier initial ≤
      upCount field barrier later initial - upCount field barrier earlier initial := by
  have stronger : ∀ future, earlier ≤ future ->
      upCount field barrier earlier initial + firstFlag field barrier future initial ≤
        upCount field barrier future initial + firstFlag field barrier earlier initial := by
    intro future laterThan
    induction future, laterThan using Nat.le_induction with
    | base => omega
    | succ future _ induction =>
      have step := a_new_first_crossing_is_an_actual_upward_step field barrier future initial
      rw [first_crossing_flags_gain_only_a_new_first_crossing, upCount]
      omega
  have comparison := stronger later before
  omega

theorem cumulative_order_alone_does_not_supply_the_source_rate_bound :
    (∀ time ∈ Set.Icc (0 : Real) 1, 0 ≤ time ^ 2 ∧ time ^ 2 ≤ time ∧ time ≤ 1) ∧
      HasDerivAt (fun time : Real => time ^ 2) (3 / 2) (3 / 4) ∧
      HasDerivAt (fun time : Real => time) 1 (3 / 4) ∧
      (1 : Real) < 3 / 2 := by
  refine ⟨?_, ?_, hasDerivAt_id _, by norm_num⟩
  · intro time inside
    exact ⟨sq_nonneg _, by nlinarith [inside.1, inside.2], inside.2⟩
  · convert (hasDerivAt_id (3 / 4 : Real)).pow 2 using 1
    norm_num


theorem the_first_crossing_flag_is_binary
    (field : Nat -> Sample -> Real) (barrier : Real) (time : Nat) (initial : Sample) :
    firstFlag field barrier time initial = 0 ∨ firstFlag field barrier time initial = 1 := by
  classical
  unfold firstFlag
  split_ifs <;> simp

theorem no_first_crossing_means_no_upcrossing
    (field : Nat -> Sample -> Real) (barrier : Real) (initial : Sample)
    (time : Nat) (noFirst : firstFlag field barrier time initial = 0) :
    upCount field barrier time initial = 0 := by
  induction time with
  | zero => rfl
  | succ time induction =>
    have step := first_crossing_flags_gain_only_a_new_first_crossing field barrier time initial
    have previous : firstFlag field barrier time initial = 0 := by omega
    have noCurrent : ¬barrier ≤ field (time + 1) initial := by
      intro above
      have crossed : initial ∈ crossedBy field Set.univ barrier (time + 1) :=
        ⟨time + 1, Set.mem_univ _, le_rfl, above⟩
      simp [firstFlag, crossed] at noFirst
    simp [upCount, induction previous, upStep, noCurrent]

theorem the_actual_first_crossing_flag_vanishes_exactly_when_no_upcrossing_occurred
    (field : Nat -> Sample -> Real) (barrier : Real) (initial : Sample)
    (startsBelow : field 0 initial < barrier) (time : Nat) :
    firstFlag field barrier time initial = 0 ↔ upCount field barrier time initial = 0 := by
  constructor
  · exact no_first_crossing_means_no_upcrossing field barrier initial time
  · intro absent
    have bound := the_actual_first_crossing_flag_is_bounded_by_the_number_of_upward_steps
      field barrier initial startsBelow time
    omega

def RealizesCountReadoutAt (field : Nat -> Sample -> Real) (time : Nat) (initial : Sample)
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  readout.latestFieldValue = field time initial ∧
    readout.upcrossingCount = upCount field readout.collapseBarrierValue time initial ∧
    readout.downcrossingCount = downCount field readout.collapseBarrierValue time initial ∧
    readout.firstUpcrossingCount = firstFlag field readout.collapseBarrierValue time initial ∧
    readout.netUpDownCrossingCount =
      upCount field readout.collapseBarrierValue time initial -
        downCount field readout.collapseBarrierValue time initial

theorem actual_sampled_counts_supply_the_source_integer_bookkeeping_contracts
    (field : Nat -> Sample -> Real) (time : Nat) (initial : Sample)
    (readout : CorrelatedFilterCrossingReadout)
    (startsBelow : field 0 initial < readout.collapseBarrierValue)
    (realizes : RealizesCountReadoutAt field time initial readout) :
    readout.EquationThreeTwelveCrossingCountsAt ∧ readout.FirstUpcrossingIndicatorAt ∧
      readout.FirstCrossingCountBoundsAt := by
  have counts := the_source_count_bounds_follow_from_the_actual_sampled_trajectory
    field readout.collapseBarrierValue initial startsBelow time
  have flag := the_first_crossing_flag_is_binary field readout.collapseBarrierValue time initial
  have absent := the_actual_first_crossing_flag_vanishes_exactly_when_no_upcrossing_occurred
    field readout.collapseBarrierValue initial startsBelow time
  have netBinary : aboveFlag field readout.collapseBarrierValue time initial = 0 ∨
      aboveFlag field readout.collapseBarrierValue time initial = 1 := by
    unfold aboveFlag
    split_ifs <;> simp
  unfold CorrelatedFilterCrossingReadout.EquationThreeTwelveCrossingCountsAt
    CorrelatedFilterCrossingReadout.FirstUpcrossingIndicatorAt
    CorrelatedFilterCrossingReadout.FirstCrossingCountBoundsAt
  rcases realizes with ⟨_, up, down, first, net⟩
  rw [up, down, first, net]
  exact ⟨⟨counts.1, rfl, counts.2.1 ▸ netBinary⟩, ⟨flag, absent⟩, counts.2.2⟩

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SampledCrossings



/-!
## Continuous transverse crossing measures

Original pp. 448-449, equations (3.12a-c), (3.13), and (3.19): count actual
positive-resolution roots with their derivative orientations; select the
first upcrossing using strictly earlier events. The point-process part of
(3.12) is a measure, not a finite real rate at each root.

Two-sided derivatives here describe the smooth transverse regime. The
source's one-sided sharp-k limit, infinitely many crossings, Gaussian
field-gradient integration, and halo interpretation are separate inputs.
The parameter called time is resolution variance, not cosmic time.
-/

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.CrossingPoints

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

def upTimes (field : Real -> Real) (barrier : Real) : Set Real :=
  {time | 0 < time ∧ field time = barrier ∧
    ∃ slope, HasDerivAt field slope time ∧ 0 < slope}

def downTimes (field : Real -> Real) (barrier : Real) : Set Real :=
  {time | 0 < time ∧ field time = barrier ∧
    ∃ slope, HasDerivAt field slope time ∧ slope < 0}

def noEarlierUp (field : Real -> Real) (barrier time : Real) : Prop :=
  ∀ earlier, earlier < time -> earlier ∉ upTimes field barrier

def firstTimes (field : Real -> Real) (barrier : Real) : Set Real :=
  {time | time ∈ upTimes field barrier ∧ noEarlierUp field barrier time}

def upMeasure (field : Real -> Real) (barrier : Real) : Measure Real :=
  Measure.count.restrict (upTimes field barrier)

def downMeasure (field : Real -> Real) (barrier : Real) : Measure Real :=
  Measure.count.restrict (downTimes field barrier)

def firstMeasure (field : Real -> Real) (barrier : Real) : Measure Real :=
  Measure.count.restrict (firstTimes field barrier)

def RegularBarrierPath (field : Real -> Real) (barrier : Real) : Prop :=
  field 0 < barrier ∧ ContinuousOn field (Set.Ici 0) ∧
    ∀ time, 0 < time -> field time = barrier ->
      ∃ slope, HasDerivAt field slope time ∧ slope ≠ 0

theorem an_actual_transverse_first_hit_is_the_first_upcrossing_point
    (field : Real -> Real) (barrier time slope : Real)
    (positiveTime : 0 < time) (hit : field time = barrier)
    (derivative : HasDerivAt field slope time) (positiveSlope : 0 < slope)
    (earlierBelow : ∀ earlier ∈ Set.Ico 0 time, field earlier < barrier) :
    time ∈ firstTimes field barrier := by
  refine ⟨⟨positiveTime, hit, slope, derivative, positiveSlope⟩, ?_⟩
  intro earlier before crossing
  have below := earlierBelow earlier ⟨crossing.1.le, before⟩
  exact (ne_of_lt below) crossing.2.1

theorem an_actual_crossing_cannot_have_both_orientations
    (field : Real -> Real) (barrier : Real) :
    Disjoint (upTimes field barrier) (downTimes field barrier) := by
  apply Set.disjoint_left.mpr
  rintro time ⟨_, _, up, upDerivative, positive⟩
    ⟨_, _, down, downDerivative, negative⟩
  have same := upDerivative.unique downDerivative
  linarith

theorem the_first_crossing_point_measure_is_dominated_by_all_upcrossings
    (field : Real -> Real) (barrier : Real) :
    firstMeasure field barrier ≤ upMeasure field barrier := by
  exact Measure.restrict_mono_set _ (fun _ first => first.1)

theorem first_crossing_points_use_the_strictly_earlier_history
    (field : Real -> Real) (barrier time : Real) :
    time ∈ firstTimes field barrier ↔
      time ∈ upTimes field barrier ∧
        upTimes field barrier ∩ Set.Iio time = ∅ := by
  simp only [firstTimes, Set.mem_setOf_eq, noEarlierUp,
    Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, Set.mem_Iio]
  tauto

theorem the_actual_first_crossing_set_has_at_most_one_point
    (field : Real -> Real) (barrier : Real) :
    (firstTimes field barrier).Subsingleton := by
  intro first firstMem second secondMem
  rcases lt_trichotomy first second with before | same | after
  · exact False.elim (secondMem.2 first before firstMem.1)
  · exact same
  · exact False.elim (firstMem.2 second after secondMem.1)

theorem including_the_current_event_in_the_void_condition_erases_every_first_crossing
    (field : Real -> Real) (barrier : Real) :
    {time | time ∈ upTimes field barrier ∧
      ∀ earlier, earlier ≤ time -> earlier ∉ upTimes field barrier} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro time ⟨up, absent⟩
  exact absent time le_rfl up

theorem an_actual_first_event_has_exactly_one_dirac_mass
    (field : Real -> Real) (barrier time : Real)
    (first : time ∈ firstTimes field barrier) :
    firstMeasure field barrier = Measure.dirac time := by
  have points : firstTimes field barrier = {time} :=
    (the_actual_first_crossing_set_has_at_most_one_point field barrier).eq_singleton_of_mem first
  simp [firstMeasure, points, Measure.restrict_singleton]

theorem the_total_first_crossing_mass_is_zero_or_one
    (field : Real -> Real) (barrier : Real) :
    firstMeasure field barrier Set.univ = 0 ∨ firstMeasure field barrier Set.univ = 1 := by
  by_cases occupied : (firstTimes field barrier).Nonempty
  · obtain ⟨time, first⟩ := occupied
    right
    rw [an_actual_first_event_has_exactly_one_dirac_mass field barrier time first]
    simp
  · left
    have absent : firstTimes field barrier = ∅ := Set.not_nonempty_iff_eq_empty.mp occupied
    simp [firstMeasure, absent]

theorem an_actual_first_crossing_point_mass_is_not_an_ordinary_density
    (field : Real -> Real) (barrier time : Real)
    (first : time ∈ firstTimes field barrier) (density : Real -> ENNReal) :
    firstMeasure field barrier ≠ volume.withDensity density := by
  intro equal
  have atom := congrArg (fun measure : Measure Real => measure {time}) equal
  rw [an_actual_first_event_has_exactly_one_dirac_mass field barrier time first] at atom
  simp at atom

theorem the_first_crossing_increment_bound_holds_on_every_continuous_window
    (field : Real -> Real) (barrier earlier later : Real) :
    firstMeasure field barrier (Set.Ioc earlier later) ≤
      upMeasure field barrier (Set.Ioc earlier later) :=
  the_first_crossing_point_measure_is_dominated_by_all_upcrossings field barrier _

def meanMeasure {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (points : Sample -> Measure Real) : Measure Real :=
  law.bind points

/-- A measurable random counting measure and its actual Lebesgue intensity. -/
def RealizesMeanIntensity {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (points : Sample -> Measure Real) (rate : Real -> Real) : Prop :=
  AEMeasurable points law ∧ Measurable rate ∧ (∀ time, 0 ≤ rate time) ∧
    meanMeasure law points = volume.withDensity (fun time => ENNReal.ofReal (rate time))

theorem realized_ensemble_intensities_integrate_actual_crossing_counts
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (points : Sample -> Measure Real) (rate : Real -> Real)
    (realizes : RealizesMeanIntensity law points rate)
    (window : Set Real) (measurableWindow : MeasurableSet window) :
    (∫⁻ initial, points initial window ∂law) =
      ∫⁻ time in window, ENNReal.ofReal (rate time) ∂volume := by
  rw [← Measure.bind_apply measurableWindow realizes.1]
  change meanMeasure law points window = _
  rw [realizes.2.2.2]
  exact withDensity_apply (fun time => ENNReal.ofReal (rate time)) measurableWindow

theorem actual_point_measure_domination_survives_ensemble_averaging
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (first up : Sample -> Measure Real)
    (firstMeasurable : AEMeasurable first law) (upMeasurable : AEMeasurable up law)
    (dominated : ∀ᵐ initial ∂law, first initial ≤ up initial) :
    meanMeasure law first ≤ meanMeasure law up := by
  apply Measure.le_iff.mpr
  intro window measurableWindow
  rw [meanMeasure, meanMeasure, Measure.bind_apply measurableWindow firstMeasurable,
    Measure.bind_apply measurableWindow upMeasurable]
  exact lintegral_mono_ae (dominated.mono fun _ bound => bound window)

theorem normalized_ensembles_have_at_most_one_mean_first_crossing
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (field : Sample -> Real -> Real) (barrier : Real)
    (measurable : AEMeasurable (fun initial => firstMeasure (field initial) barrier) law) :
    meanMeasure law (fun initial => firstMeasure (field initial) barrier) Set.univ ≤ 1 := by
  letI := normalized
  rw [meanMeasure, Measure.bind_apply MeasurableSet.univ measurable]
  calc
    _ ≤ ∫⁻ _initial, (1 : ENNReal) ∂law := lintegral_mono fun initial => by
      rcases the_total_first_crossing_mass_is_zero_or_one (field initial) barrier with empty | occupied
      · rw [empty]
        exact zero_le _
      · exact occupied.le
    _ = 1 := by simp

theorem actual_first_crossing_intensities_are_bounded_almost_everywhere
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field : Sample -> Real -> Real) (barrier : Real)
    (firstRate upRate : Real -> Real)
    (firstRealizes : RealizesMeanIntensity law (fun initial => firstMeasure (field initial) barrier) firstRate)
    (upRealizes : RealizesMeanIntensity law (fun initial => upMeasure (field initial) barrier) upRate) :
    ∀ᵐ time ∂volume, firstRate time ≤ upRate time := by
  have dominated := actual_point_measure_domination_survives_ensemble_averaging law
    (fun initial => firstMeasure (field initial) barrier)
    (fun initial => upMeasure (field initial) barrier)
    firstRealizes.1 upRealizes.1
    (ae_of_all _ fun initial =>
      the_first_crossing_point_measure_is_dominated_by_all_upcrossings (field initial) barrier)
  have bound : (fun time => ENNReal.ofReal (firstRate time)) ≤ᵐ[volume]
      (fun time => ENNReal.ofReal (upRate time)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite firstRealizes.2.1.ennreal_ofReal
    intro window measurableWindow _
    calc
      _ = (volume.withDensity (fun time => ENNReal.ofReal (firstRate time))) window :=
        (withDensity_apply _ measurableWindow).symm
      _ = meanMeasure law (fun initial => firstMeasure (field initial) barrier) window :=
        congrArg (fun measure : Measure Real => measure window) firstRealizes.2.2.2.symm
      _ ≤ meanMeasure law (fun initial => upMeasure (field initial) barrier) window := dominated window
      _ = (volume.withDensity (fun time => ENNReal.ofReal (upRate time))) window :=
        congrArg (fun measure : Measure Real => measure window) upRealizes.2.2.2
      _ = _ := withDensity_apply _ measurableWindow
  filter_upwards [bound] with time bound
  exact (ENNReal.ofReal_le_ofReal_iff (upRealizes.2.2.1 time)).mp bound

theorem continuous_selected_intensities_obey_the_pointwise_source_bound
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field : Sample -> Real -> Real) (barrier : Real)
    (firstRate upRate : Real -> Real) (time : Real)
    (firstRealizes : RealizesMeanIntensity law (fun initial => firstMeasure (field initial) barrier) firstRate)
    (upRealizes : RealizesMeanIntensity law (fun initial => upMeasure (field initial) barrier) upRate)
    (firstContinuous : ContinuousAt firstRate time) (upContinuous : ContinuousAt upRate time) :
    firstRate time ≤ upRate time := by
  have dense := Measure.dense_of_ae
    (actual_first_crossing_intensities_are_bounded_almost_everywhere
      law field barrier firstRate upRate firstRealizes upRealizes)
  exact le_of_tendsto_of_tendsto_of_frequently firstContinuous upContinuous
    (mem_closure_iff_frequently.mp (dense time))

def RealizesRateReadoutAt (upRate downRate firstRate : Real -> Real)
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  readout.upcrossingRateValue = upRate readout.varianceValue ∧
    readout.downcrossingRateValue = downRate readout.varianceValue ∧
    readout.firstUpcrossingRateValue = firstRate readout.varianceValue ∧
    readout.netUpDownCrossingRateValue =
      upRate readout.varianceValue - downRate readout.varianceValue

theorem realized_crossing_intensities_supply_the_selected_source_rate_contract
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field : Sample -> Real -> Real)
    (upRate downRate firstRate : Real -> Real) (readout : CorrelatedFilterCrossingReadout)
    (upRealizes : RealizesMeanIntensity law
      (fun initial => upMeasure (field initial) readout.collapseBarrierValue) upRate)
    (downRealizes : RealizesMeanIntensity law
      (fun initial => downMeasure (field initial) readout.collapseBarrierValue) downRate)
    (firstRealizes : RealizesMeanIntensity law
      (fun initial => firstMeasure (field initial) readout.collapseBarrierValue) firstRate)
    (firstContinuous : ContinuousAt firstRate readout.varianceValue)
    (upContinuous : ContinuousAt upRate readout.varianceValue)
    (readoutRealizes : RealizesRateReadoutAt upRate downRate firstRate readout) :
    readout.FirstCrossingRateBoundAt := by
  rcases readoutRealizes with ⟨upValue, downValue, firstValue, netValue⟩
  unfold CorrelatedFilterCrossingReadout.FirstCrossingRateBoundAt
  rw [upValue, downValue, firstValue, netValue]
  exact ⟨upRealizes.2.2.1 _, downRealizes.2.2.1 _, firstRealizes.2.2.1 _,
    continuous_selected_intensities_obey_the_pointwise_source_bound law field _ _ _ _
      firstRealizes upRealizes firstContinuous upContinuous, rfl⟩

/- A constructed smooth control ensemble, not a cosmological Gaussian field. -/
namespace RepeatedCrossing

def field (shift time : Real) : Real :=
  1 + (time - shift - 1) * (time - shift - 2) * (time - shift - 3)

theorem the_control_trajectory_has_actual_smooth_crossing_derivatives
    (shift time : Real) :
    HasDerivAt (field shift)
      ((time - shift - 2) * (time - shift - 3) +
        (time - shift - 1) * (time - shift - 3) +
          (time - shift - 1) * (time - shift - 2)) time := by
  convert (((((hasDerivAt_id time).sub_const shift).sub_const 1).mul
    (((hasDerivAt_id time).sub_const shift).sub_const 2)).mul
      (((hasDerivAt_id time).sub_const shift).sub_const 3)).const_add 1 using 1
  dsimp
  ring

theorem the_control_has_exactly_three_barrier_roots (shift time : Real) :
    field shift time = 1 ↔ time = shift + 1 ∨ time = shift + 2 ∨ time = shift + 3 := by
  unfold field
  constructor
  · intro hit
    have product : (time - shift - 1) * (time - shift - 2) * (time - shift - 3) = 0 := by linarith
    rcases mul_eq_zero.mp product with pair | third
    · rcases mul_eq_zero.mp pair with first | second
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> ring

theorem the_control_starts_below_the_positive_barrier
    (shift : Real) (nonnegative : 0 ≤ shift) :
    field shift 0 < 1 := by
  have first : 0 < shift + 1 := by linarith
  have second : 0 < shift + 2 := by linarith
  have third : 0 < shift + 3 := by linarith
  have product := mul_pos (mul_pos first second) third
  unfold field
  nlinarith

theorem the_three_roots_have_up_down_up_slopes (shift : Real) :
    HasDerivAt (field shift) 2 (shift + 1) ∧
      HasDerivAt (field shift) (-1) (shift + 2) ∧
      HasDerivAt (field shift) 2 (shift + 3) := by
  refine ⟨?_, ?_, ?_⟩
  · convert the_control_trajectory_has_actual_smooth_crossing_derivatives shift (shift + 1) using 1
    ring
  · convert the_control_trajectory_has_actual_smooth_crossing_derivatives shift (shift + 2) using 1
    ring
  · convert the_control_trajectory_has_actual_smooth_crossing_derivatives shift (shift + 3) using 1
    ring

theorem the_actual_upcrossings_are_the_first_and_third_roots
    (shift : Real) (nonnegative : 0 ≤ shift) :
    upTimes (field shift) 1 = {shift + 1, shift + 3} := by
  have slopes := the_three_roots_have_up_down_up_slopes shift
  ext time
  constructor
  · rintro ⟨_, hit, slope, derivative, positive⟩
    rcases (the_control_has_exactly_three_barrier_roots shift time).mp hit with rfl | rfl | rfl
    · simp
    · have same := derivative.unique slopes.2.1
      linarith
    · simp
  · intro member
    rcases Set.mem_insert_iff.mp member with rfl | last
    · exact ⟨by linarith, (the_control_has_exactly_three_barrier_roots _ _).mpr (Or.inl rfl),
        2, slopes.1, by norm_num⟩
    · have same := Set.mem_singleton_iff.mp last
      subst time
      exact ⟨by linarith, (the_control_has_exactly_three_barrier_roots _ _).mpr (Or.inr (Or.inr rfl)),
        2, slopes.2.2, by norm_num⟩

theorem the_actual_downcrossing_is_the_middle_root
    (shift : Real) (nonnegative : 0 ≤ shift) :
    downTimes (field shift) 1 = {shift + 2} := by
  have slopes := the_three_roots_have_up_down_up_slopes shift
  ext time
  constructor
  · rintro ⟨_, hit, slope, derivative, negative⟩
    rcases (the_control_has_exactly_three_barrier_roots shift time).mp hit with rfl | rfl | rfl
    · have same := derivative.unique slopes.1
      linarith
    · simp
    · have same := derivative.unique slopes.2.2
      linarith
  · intro member
    have same := Set.mem_singleton_iff.mp member
    subst time
    exact ⟨by linarith, (the_control_has_exactly_three_barrier_roots _ _).mpr (Or.inr (Or.inl rfl)),
      -1, slopes.2.1, by norm_num⟩

theorem the_first_event_does_not_recur_at_the_last_upcrossing
    (shift : Real) (nonnegative : 0 ≤ shift) :
    firstTimes (field shift) 1 = {shift + 1} := by
  have ups := the_actual_upcrossings_are_the_first_and_third_roots shift nonnegative
  have first : shift + 1 ∈ firstTimes (field shift) 1 := by
    refine ⟨by rw [ups]; simp, ?_⟩
    intro earlier before earlierUp
    rw [ups] at earlierUp
    rcases Set.mem_insert_iff.mp earlierUp with same | same
    · linarith
    · have same := Set.mem_singleton_iff.mp same
      linarith
  exact (the_actual_first_crossing_set_has_at_most_one_point _ _).eq_singleton_of_mem first

theorem the_control_has_two_up_masses_one_down_mass_and_one_first_mass
    (shift : Real) (nonnegative : 0 ≤ shift) :
    upMeasure (field shift) 1 = Measure.dirac (shift + 1) + Measure.dirac (shift + 3) ∧
      downMeasure (field shift) 1 = Measure.dirac (shift + 2) ∧
      firstMeasure (field shift) 1 = Measure.dirac (shift + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [upMeasure, the_actual_upcrossings_are_the_first_and_third_roots shift nonnegative]
    have distinct : Disjoint ({shift + 1} : Set Real) {shift + 3} := by
      apply Set.disjoint_left.mpr
      intro time first last
      have first := Set.mem_singleton_iff.mp first
      have last := Set.mem_singleton_iff.mp last
      linarith
    rw [show ({shift + 1, shift + 3} : Set Real) = {shift + 1} ∪ {shift + 3} by ext; simp [or_comm],
      Measure.restrict_union distinct (measurableSet_singleton _)]
    simp [Measure.restrict_singleton]
  · simp [downMeasure, the_actual_downcrossing_is_the_middle_root shift nonnegative,
      Measure.restrict_singleton]
  · simp [firstMeasure, the_first_event_does_not_recur_at_the_last_upcrossing shift nonnegative,
      Measure.restrict_singleton]

theorem the_control_is_a_regular_barrier_path
    (shift : Real) (nonnegative : 0 ≤ shift) :
    RegularBarrierPath (field shift) 1 := by
  refine ⟨the_control_starts_below_the_positive_barrier shift nonnegative, ?_, ?_⟩
  · apply Continuous.continuousOn
    unfold field
    fun_prop
  · intro time _ hit
    have slopes := the_three_roots_have_up_down_up_slopes shift
    rcases (the_control_has_exactly_three_barrier_roots shift time).mp hit with rfl | rfl | rfl
    · exact ⟨2, slopes.1, by norm_num⟩
    · exact ⟨-1, slopes.2.1, by norm_num⟩
    · exact ⟨2, slopes.2.2, by norm_num⟩

def shiftLaw : Measure Real := volume.restrict (Set.Ioo 0 1)

def windowRate (offset time : Real) : Real :=
  (Set.Ioo offset (offset + 1)).indicator (fun _ => 1) time

def firstRate : Real -> Real := windowRate 1
def downRate : Real -> Real := windowRate 2
def upRate (time : Real) : Real := windowRate 1 time + windowRate 3 time

theorem the_shift_ensemble_is_normalized : IsProbabilityMeasure shiftLaw := by
  constructor
  simp [shiftLaw]

theorem the_shift_ensemble_almost_surely_has_regular_crossing_paths :
    ∀ᵐ shift ∂shiftLaw, RegularBarrierPath (field shift) 1 := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Real)) measurableSet_Ioo] with shift inside
  exact the_control_is_a_regular_barrier_path shift inside.1.le

theorem interval_intensities_are_measurable_and_nonnegative (offset : Real) :
    Measurable (windowRate offset) ∧ ∀ time, 0 ≤ windowRate offset time := by
  refine ⟨measurable_const.indicator measurableSet_Ioo, ?_⟩
  intro time
  by_cases inside : time ∈ Set.Ioo offset (offset + 1) <;> simp [windowRate, inside]

theorem a_uniform_crossing_time_has_the_actual_translated_intensity (offset : Real) :
    shiftLaw.map (fun shift => shift + offset) =
      volume.withDensity (fun time => ENNReal.ofReal (windowRate offset time)) := by
  have preimage : (fun shift : Real => shift + offset) ⁻¹' Set.Ioo offset (offset + 1) =
      Set.Ioo 0 1 := by
    ext shift
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨left, right⟩ <;> constructor <;> linarith
  have translated := Measure.restrict_map (μ := (volume : Measure Real))
    (measurable_id.add_const offset) (measurableSet_Ioo : MeasurableSet (Set.Ioo offset (offset + 1)))
  dsimp only [id_eq] at translated
  rw [preimage, map_add_right_eq_self] at translated
  have density : (volume : Measure Real).withDensity
      (fun time => ENNReal.ofReal (windowRate offset time)) =
        volume.restrict (Set.Ioo offset (offset + 1)) := by
    calc
      _ = volume.withDensity ((Set.Ioo offset (offset + 1)).indicator 1) := by
        congr 1
        funext time
        by_cases inside : time ∈ Set.Ioo offset (offset + 1) <;> simp [windowRate, inside]
      _ = _ := withDensity_indicator_one measurableSet_Ioo
  exact translated.symm.trans density.symm

theorem the_actual_crossing_measure_families_are_measurable :
    AEMeasurable (fun shift => upMeasure (field shift) 1) shiftLaw ∧
      AEMeasurable (fun shift => downMeasure (field shift) 1) shiftLaw ∧
      AEMeasurable (fun shift => firstMeasure (field shift) 1) shiftLaw := by
  have shifted (offset : Real) : Measurable (fun shift : Real => Measure.dirac (shift + offset)) :=
    Measure.measurable_dirac.comp (measurable_id.add_const offset)
  have inside : ∀ᵐ shift ∂shiftLaw, 0 ≤ shift := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Real)) measurableSet_Ioo] with shift member
    exact member.1.le
  refine ⟨?_, ?_, ?_⟩
  · exact ((shifted 1).add (shifted 3)).aemeasurable.congr
      (inside.mono fun shift positive =>
        (the_control_has_two_up_masses_one_down_mass_and_one_first_mass shift positive).1.symm)
  · exact (shifted 2).aemeasurable.congr
      (inside.mono fun shift positive =>
        (the_control_has_two_up_masses_one_down_mass_and_one_first_mass shift positive).2.1.symm)
  · exact (shifted 1).aemeasurable.congr
      (inside.mono fun shift positive =>
        (the_control_has_two_up_masses_one_down_mass_and_one_first_mass shift positive).2.2.symm)

theorem the_actual_mean_crossing_measures_are_translated_uniform_laws :
    meanMeasure shiftLaw (fun shift => upMeasure (field shift) 1) =
        shiftLaw.map (fun shift => shift + 1) + shiftLaw.map (fun shift => shift + 3) ∧
      meanMeasure shiftLaw (fun shift => downMeasure (field shift) 1) =
        shiftLaw.map (fun shift => shift + 2) ∧
      meanMeasure shiftLaw (fun shift => firstMeasure (field shift) 1) =
        shiftLaw.map (fun shift => shift + 1) := by
  have inside : ∀ᵐ shift ∂shiftLaw, 0 ≤ shift := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Real)) measurableSet_Ioo] with shift member
    exact member.1.le
  have shifted (offset : Real) : Measurable (fun shift : Real => Measure.dirac (shift + offset)) :=
    Measure.measurable_dirac.comp (measurable_id.add_const offset)
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = shiftLaw.bind (fun shift => Measure.dirac (shift + 1) + Measure.dirac (shift + 3)) :=
        Measure.bind_congr_right (inside.mono fun shift positive =>
          (the_control_has_two_up_masses_one_down_mass_and_one_first_mass shift positive).1)
      _ = shiftLaw.bind (fun shift => Measure.dirac (shift + 1)) +
          shiftLaw.bind (fun shift => Measure.dirac (shift + 3)) := by
        ext window measurableWindow
        simp only [Measure.bind_apply measurableWindow ((shifted 1).add (shifted 3)).aemeasurable,
          Measure.add_apply, Measure.bind_apply measurableWindow (shifted 1).aemeasurable,
          Measure.bind_apply measurableWindow (shifted 3).aemeasurable]
        exact lintegral_add_left ((Measure.measurable_coe measurableWindow).comp (shifted 1)) _
      _ = _ := congrArg₂ (fun first last : Measure Real => first + last)
        (Measure.bind_dirac_eq_map _ (measurable_id.add_const 1))
        (Measure.bind_dirac_eq_map _ (measurable_id.add_const 3))
  · calc
      _ = shiftLaw.bind (fun shift => Measure.dirac (shift + 2)) :=
        Measure.bind_congr_right (inside.mono fun shift positive =>
          (the_control_has_two_up_masses_one_down_mass_and_one_first_mass shift positive).2.1)
      _ = _ := Measure.bind_dirac_eq_map _ (measurable_id.add_const 2)
  · calc
      _ = shiftLaw.bind (fun shift => Measure.dirac (shift + 1)) :=
        Measure.bind_congr_right (inside.mono fun shift positive =>
          (the_control_has_two_up_masses_one_down_mass_and_one_first_mass shift positive).2.2)
      _ = _ := Measure.bind_dirac_eq_map _ (measurable_id.add_const 1)

theorem all_three_crossing_rates_realize_the_actual_ensemble_intensities :
    RealizesMeanIntensity shiftLaw (fun shift => upMeasure (field shift) 1) upRate ∧
      RealizesMeanIntensity shiftLaw (fun shift => downMeasure (field shift) 1) downRate ∧
      RealizesMeanIntensity shiftLaw (fun shift => firstMeasure (field shift) 1) firstRate := by
  have measurable := the_actual_crossing_measure_families_are_measurable
  have means := the_actual_mean_crossing_measures_are_translated_uniform_laws
  have interval := interval_intensities_are_measurable_and_nonnegative
  refine ⟨⟨measurable.1, (interval 1).1.add (interval 3).1,
    fun time => add_nonneg ((interval 1).2 time) ((interval 3).2 time), ?_⟩,
    ⟨measurable.2.1, (interval 2).1, (interval 2).2, ?_⟩,
    ⟨measurable.2.2, (interval 1).1, (interval 1).2, ?_⟩⟩
  · rw [means.1, a_uniform_crossing_time_has_the_actual_translated_intensity 1,
      a_uniform_crossing_time_has_the_actual_translated_intensity 3]
    have addition := withDensity_add_left (μ := (volume : Measure Real))
      (interval 1).1.ennreal_ofReal (fun time => ENNReal.ofReal (windowRate 3 time))
    convert addition.symm using 1
    congr 1
    funext time
    exact ENNReal.ofReal_add ((interval 1).2 time) ((interval 3).2 time)
  · exact means.2.1.trans (a_uniform_crossing_time_has_the_actual_translated_intensity 2)
  · exact means.2.2.trans (a_uniform_crossing_time_has_the_actual_translated_intensity 1)

theorem actual_ensemble_upcrossings_strictly_overcount_first_events_after_a_return :
    firstRate (7 / 2) = 0 ∧ upRate (7 / 2) = 1 ∧ downRate (7 / 2) = 0 ∧
      firstRate (7 / 2) < upRate (7 / 2) - downRate (7 / 2) ∧
      upRate (5 / 2) - downRate (5 / 2) < 0 := by
  norm_num [firstRate, upRate, downRate, windowRate, Set.indicator, Set.mem_Ioo]

theorem the_continuous_control_retains_the_source_cumulative_count_bounds
    (shift : Real) (nonnegative : 0 ≤ shift) (time : Real) :
    upMeasure (field shift) 1 (Set.Ioc 0 time) - downMeasure (field shift) 1 (Set.Ioc 0 time) ≤
        firstMeasure (field shift) 1 (Set.Ioc 0 time) ∧
      firstMeasure (field shift) 1 (Set.Ioc 0 time) ≤ upMeasure (field shift) 1 (Set.Ioc 0 time) := by
  refine ⟨?_, the_first_crossing_point_measure_is_dominated_by_all_upcrossings _ _ _⟩
  have masses := the_control_has_two_up_masses_one_down_mass_and_one_first_mass shift nonnegative
  have firstPositive : 0 < shift + 1 := by linarith
  have downPositive : 0 < shift + 2 := by linarith
  have lastPositive : 0 < shift + 3 := by linarith
  rw [masses.1, masses.2.1, masses.2.2]
  by_cases afterLast : shift + 3 ≤ time
  · have afterFirst : shift + 1 ≤ time := by linarith
    have afterDown : shift + 2 ≤ time := by linarith
    simp [Measure.dirac_apply', firstPositive, downPositive, lastPositive,
      afterFirst, afterDown, afterLast]
  · simp [Measure.dirac_apply', lastPositive, afterLast]

theorem a_downcrossing_endpoint_is_not_the_closed_above_barrier_indicator :
    field 0 2 = 1 ∧
      upMeasure (field 0) 1 (Set.Ioc 0 2) = 1 ∧
      downMeasure (field 0) 1 (Set.Ioc 0 2) = 1 ∧
      upMeasure (field 0) 1 (Set.Ioc 0 2) - downMeasure (field 0) 1 (Set.Ioc 0 2) = 0 ∧
      (1 : Real) ≤ field 0 2 := by
  have masses := the_control_has_two_up_masses_one_down_mass_and_one_first_mass 0 (by norm_num)
  rw [masses.1, masses.2.1]
  norm_num [field, Measure.dirac_apply']
  exact ⟨rfl, le_rfl⟩

theorem the_actual_intensities_are_continuous_at_the_selected_comparison :
    ContinuousAt firstRate (7 / 2) ∧ ContinuousAt upRate (7 / 2) := by
  have near : Set.Ioo (3 : Real) 4 ∈ nhds (7 / 2 : Real) :=
    isOpen_Ioo.mem_nhds (by norm_num)
  have firstConstant : firstRate =ᶠ[nhds (7 / 2)] (fun _ => (0 : Real)) := by
    filter_upwards [near] with time inside
    have outside : time ∉ Set.Ioo (1 : Real) (1 + 1) := by
      simp only [Set.mem_Ioo, not_and_or, not_lt]
      right
      linarith [inside.1]
    simp [firstRate, windowRate, outside]
  have upConstant : upRate =ᶠ[nhds (7 / 2)] (fun _ => (1 : Real)) := by
    filter_upwards [near, firstConstant] with time inside firstZero
    have last : time ∈ Set.Ioo (3 : Real) (3 + 1) := by
      exact ⟨inside.1, by linarith [inside.2]⟩
    change windowRate 1 time + windowRate 3 time = 1
    change windowRate 1 time = 0 at firstZero
    rw [firstZero]
    simp [windowRate, last]
  exact ⟨firstConstant.continuousAt, upConstant.continuousAt⟩

def spikedFirstRate (time : Real) : Real :=
  if time = 7 / 2 then 2 else firstRate time

theorem changing_one_intensity_value_preserves_the_actual_mean_crossing_measure :
    RealizesMeanIntensity shiftLaw (fun shift => firstMeasure (field shift) 1) spikedFirstRate := by
  have actual := all_three_crossing_rates_realize_the_actual_ensemble_intensities.2.2
  refine ⟨actual.1, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_singleton (7 / 2 : Real)) measurable_const actual.2.1
  · intro time
    by_cases selected : time = 7 / 2
    · simp [spikedFirstRate, selected]
    · simpa [spikedFirstRate, selected] using actual.2.2.1 time
  · refine actual.2.2.2.trans (withDensity_congr_ae ?_)
    filter_upwards [(volume : Measure Real).ae_ne (7 / 2)] with time different
    simp [spikedFirstRate, different]

theorem actual_mean_intensity_realization_alone_does_not_bound_a_selected_representative :
    RealizesMeanIntensity shiftLaw (fun shift => firstMeasure (field shift) 1) spikedFirstRate ∧
      RealizesMeanIntensity shiftLaw (fun shift => upMeasure (field shift) 1) upRate ∧
      upRate (7 / 2) < spikedFirstRate (7 / 2) := by
  refine ⟨changing_one_intensity_value_preserves_the_actual_mean_crossing_measure,
    all_three_crossing_rates_realize_the_actual_ensemble_intensities.1, ?_⟩
  norm_num [spikedFirstRate, upRate, windowRate, Set.indicator, Set.mem_Ioo]

theorem the_spiked_representative_fails_the_required_selected_continuity :
    ¬ContinuousAt spikedFirstRate (7 / 2) := by
  intro continuous
  have bad := actual_mean_intensity_realization_alone_does_not_bound_a_selected_representative
  have bound := continuous_selected_intensities_obey_the_pointwise_source_bound
    shiftLaw field 1 spikedFirstRate upRate (7 / 2) bad.1 bad.2.1 continuous
      the_actual_intensities_are_continuous_at_the_selected_comparison.2
  exact (not_le_of_gt bad.2.2) bound

end RepeatedCrossing

/- Original p. 449: divergent up/down rates need a separate regulated difference. -/
namespace SingularLimit

def RegulatedNetRate (up down : Nat -> Real) (net : Real) : Prop :=
  Tendsto (fun cutoff => up cutoff - down cutoff) atTop (nhds net)

theorem separately_diverging_rates_can_have_any_prescribed_finite_difference (net : Real) :
    Tendsto (fun cutoff : Nat => (cutoff : Real) + net) atTop atTop ∧
      Tendsto (fun cutoff : Nat => (cutoff : Real)) atTop atTop ∧
      RegulatedNetRate (fun cutoff : Nat => (cutoff : Real) + net)
        (fun cutoff : Nat => (cutoff : Real)) net := by
  have diverges : Tendsto (fun cutoff : Nat => (cutoff : Real)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  refine ⟨tendsto_atTop_add_const_right atTop net diverges, diverges, ?_⟩
  have values : (fun cutoff : Nat => (cutoff : Real) + net - (cutoff : Real)) =
      (fun _cutoff : Nat => net) := by funext cutoff; ring
  unfold RegulatedNetRate
  rw [values]
  exact tendsto_const_nhds

theorem separate_infinite_limits_do_not_determine_the_regulated_net_rate :
    (∀ cutoff : Nat, 0 ≤ (cutoff : Real) ∧
      0 ≤ (cutoff : Real) + 1 ∧ 0 ≤ (cutoff : Real) + 2) ∧
      Tendsto (fun cutoff : Nat => (cutoff : Real) + 1) atTop atTop ∧
      Tendsto (fun cutoff : Nat => (cutoff : Real) + 2) atTop atTop ∧
      Tendsto (fun cutoff : Nat => (cutoff : Real)) atTop atTop ∧
      RegulatedNetRate (fun cutoff : Nat => (cutoff : Real) + 1)
        (fun cutoff : Nat => (cutoff : Real)) 1 ∧
      RegulatedNetRate (fun cutoff : Nat => (cutoff : Real) + 2)
        (fun cutoff : Nat => (cutoff : Real)) 2 ∧ (1 : Real) ≠ 2 := by
  have first := separately_diverging_rates_can_have_any_prescribed_finite_difference 1
  have second := separately_diverging_rates_can_have_any_prescribed_finite_difference 2
  refine ⟨fun cutoff => ⟨Nat.cast_nonneg cutoff, by positivity, by positivity⟩,
    first.1, second.1, first.2.1, first.2.2, second.2.2, by norm_num⟩

end SingularLimit

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.CrossingPoints


namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.CrossingPoints.RepeatedCrossing

noncomputable section

def coarselySampledField (time : Nat) (_initial : Unit) : Real :=
  field 0 ((time : Real) * (5 / 2))

theorem a_smooth_continuous_first_crossing_can_be_missed_by_the_sampled_counts :
    RegularBarrierPath (field 0) 1 ∧
      SampledCrossings.upCount coarselySampledField 1 1 () = 0 ∧
      SampledCrossings.firstFlag coarselySampledField 1 1 () = 0 ∧
      firstMeasure (field 0) 1 (Set.Ioc 0 (5 / 2)) = 1 := by
  have noSampledCrossing : () ∉ FirstPassage.crossedBy coarselySampledField Set.univ 1 1 := by
    rintro ⟨time, _, before, above⟩
    have possibilities : time = 0 ∨ time = 1 := by omega
    rcases possibilities with rfl | rfl <;>
      norm_num [coarselySampledField, field] at above
  refine ⟨the_control_is_a_regular_barrier_path 0 (by norm_num), ?_, ?_, ?_⟩
  · norm_num [SampledCrossings.upCount, SampledCrossings.upStep, coarselySampledField, field]
  · simp [SampledCrossings.firstFlag, noSampledCrossing]
  · rw [(the_control_has_two_up_masses_one_down_mass_and_one_first_mass 0 (by norm_num)).2.2]
    norm_num [MeasureTheory.Measure.dirac_apply']

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.CrossingPoints.RepeatedCrossing

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.CrossingPoints.SingularLimit

open Filter

theorem separate_divergence_does_not_transfer_a_regulated_difference :
    Tendsto (fun cutoff : Nat => (cutoff : Real) + 1) atTop atTop ∧
      Tendsto (fun cutoff : Nat => (cutoff : Real) + 2) atTop atTop ∧
      Tendsto (fun cutoff : Nat => (cutoff : Real)) atTop atTop ∧
      RegulatedNetRate (fun cutoff : Nat => (cutoff : Real) + 1)
        (fun cutoff : Nat => (cutoff : Real)) 1 ∧
      ¬RegulatedNetRate (fun cutoff : Nat => (cutoff : Real) + 2)
        (fun cutoff : Nat => (cutoff : Real)) 1 := by
  have first := separately_diverging_rates_can_have_any_prescribed_finite_difference 1
  have second := separately_diverging_rates_can_have_any_prescribed_finite_difference 2
  refine ⟨first.1, second.1, first.2.1, first.2.2, ?_⟩
  intro wrong
  have same : (1 : Real) = 2 := tendsto_nhds_unique wrong second.2.2
  norm_num at same

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.CrossingPoints.SingularLimit


/-!
## Actual Continuous Counts and Resolving Meshes

Original p. 448, the integer counts preceding (3.12). Natural readouts equal
actual crossing measures; this excludes infinite windows without truncating
infinity to zero. A mesh must resolve those same point measures before its
sampled counts can be substituted. Existence of such a mesh is not assumed.
-/

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.ContinuousCounts

noncomputable section

open MeasureTheory CrossingPoints
open scoped ENNReal

def RealizesContinuousCountReadoutAt (field : Real -> Real)
    (readout : CorrelatedFilterCrossingReadout) : Prop :=
  readout.latestFieldValue = field readout.varianceValue ∧
    (readout.upcrossingCount : ENNReal) =
      upMeasure field readout.collapseBarrierValue (Set.Ioc 0 readout.varianceValue) ∧
    (readout.downcrossingCount : ENNReal) =
      downMeasure field readout.collapseBarrierValue (Set.Ioc 0 readout.varianceValue) ∧
    (readout.firstUpcrossingCount : ENNReal) =
      firstMeasure field readout.collapseBarrierValue (Set.Ioc 0 readout.varianceValue) ∧
    readout.netUpDownCrossingCount = readout.upcrossingCount - readout.downcrossingCount

theorem actual_natural_count_readouts_require_finite_continuous_windows
    (field : Real -> Real) (readout : CorrelatedFilterCrossingReadout)
    (realizes : RealizesContinuousCountReadoutAt field readout) :
    upMeasure field readout.collapseBarrierValue (Set.Ioc 0 readout.varianceValue) < ∞ ∧
      downMeasure field readout.collapseBarrierValue (Set.Ioc 0 readout.varianceValue) < ∞ := by
  rw [← realizes.2.1, ← realizes.2.2.1]
  simp

theorem every_actual_first_crossing_window_has_mass_at_most_one
    (field : Real -> Real) (barrier : Real) (window : Set Real) :
    firstMeasure field barrier window ≤ 1 := by
  have monotone : firstMeasure field barrier window ≤ firstMeasure field barrier Set.univ :=
    measure_mono (Set.subset_univ _)
  rcases the_total_first_crossing_mass_is_zero_or_one field barrier with empty | occupied
  · exact monotone.trans (empty.le.trans (by norm_num))
  · exact monotone.trans occupied.le

theorem actual_continuous_first_counts_are_binary_and_bounded_by_upcounts
    (field : Real -> Real) (readout : CorrelatedFilterCrossingReadout)
    (realizes : RealizesContinuousCountReadoutAt field readout) :
    (readout.firstUpcrossingCount = 0 ∨ readout.firstUpcrossingCount = 1) ∧
      readout.firstUpcrossingCount ≤ readout.upcrossingCount := by
  have upper : (readout.firstUpcrossingCount : ENNReal) ≤ 1 := by
    rw [realizes.2.2.2.1]
    exact every_actual_first_crossing_window_has_mass_at_most_one field readout.collapseBarrierValue _
  have countUpper : readout.firstUpcrossingCount ≤ 1 := by exact_mod_cast upper
  have dominated : (readout.firstUpcrossingCount : ENNReal) ≤ readout.upcrossingCount := by
    rw [realizes.2.2.2.1, realizes.2.1]
    exact the_first_crossing_point_measure_is_dominated_by_all_upcrossings field readout.collapseBarrierValue _
  have countDominated : readout.firstUpcrossingCount ≤ readout.upcrossingCount := by exact_mod_cast dominated
  exact ⟨by omega, countDominated⟩

theorem a_finite_nonempty_upcrossing_window_contains_the_actual_first_event
    (field : Real -> Real) (current barrier : Real)
    (finite : upMeasure field barrier (Set.Ioc 0 current) < ∞)
    (occupied : upMeasure field barrier (Set.Ioc 0 current) ≠ 0) :
    ∃ first ∈ Set.Ioc 0 current, first ∈ firstTimes field barrier := by
  let events := Set.Ioc 0 current ∩ upTimes field barrier
  have mass : upMeasure field barrier (Set.Ioc 0 current) = (Measure.count : Measure Real) events :=
    Measure.restrict_apply measurableSet_Ioc
  have finiteEvents : events.Finite := Measure.count_apply_lt_top.mp (mass ▸ finite)
  have hasEvent : events.Nonempty := Measure.count_ne_zero_iff.mp (by rwa [← mass])
  obtain ⟨first, firstMem, earliest⟩ := Set.exists_min_image events id finiteEvents hasEvent
  refine ⟨first, firstMem.1, firstMem.2, ?_⟩
  intro earlier before up
  have earlierMem : earlier ∈ events :=
    ⟨⟨up.1, before.le.trans firstMem.1.2⟩, up⟩
  exact (not_le_of_gt before) (earliest earlier earlierMem)

theorem realized_continuous_first_counts_vanish_exactly_with_all_upcrossings
    (field : Real -> Real) (readout : CorrelatedFilterCrossingReadout)
    (realizes : RealizesContinuousCountReadoutAt field readout) :
    readout.firstUpcrossingCount = 0 ↔ readout.upcrossingCount = 0 := by
  constructor
  · intro noFirst
    by_contra hasUp
    have finite := (actual_natural_count_readouts_require_finite_continuous_windows field readout realizes).1
    have occupied : upMeasure field readout.collapseBarrierValue (Set.Ioc 0 readout.varianceValue) ≠ 0 := by
      rw [← realizes.2.1]
      exact_mod_cast hasUp
    obtain ⟨first, inside, firstEvent⟩ :=
      a_finite_nonempty_upcrossing_window_contains_the_actual_first_event field readout.varianceValue
        readout.collapseBarrierValue finite occupied
    have one : firstMeasure field readout.collapseBarrierValue (Set.Ioc 0 readout.varianceValue) = 1 := by
      rw [an_actual_first_event_has_exactly_one_dirac_mass field readout.collapseBarrierValue first firstEvent]
      simp [Measure.dirac_apply', inside]
    have value := realizes.2.2.2.1.trans one
    rw [noFirst] at value
    norm_num at value
  · intro noUp
    have bound := (actual_continuous_first_counts_are_binary_and_bounded_by_upcounts field readout realizes).2
    omega

def sampledField (field : Real -> Real) (clock : Nat -> Real) (index : Nat) (_initial : Unit) : Real :=
  field (clock index)

def ResolvesContinuousCrossingsOn (field : Real -> Real) (barrier : Real)
    (clock : Nat -> Real) (steps : Nat) : Prop :=
  clock 0 = 0 ∧
    (∀ index < steps, clock index < clock (index + 1)) ∧
    ∀ index < steps,
      upMeasure field barrier (Set.Ioc (clock index) (clock (index + 1))) =
        (SampledCrossings.upStep (sampledField field clock) barrier index () : ENNReal) ∧
      downMeasure field barrier (Set.Ioc (clock index) (clock (index + 1))) =
        (SampledCrossings.downStep (sampledField field clock) barrier index () : ENNReal)

theorem a_resolved_clock_stays_on_nonnegative_resolution
    (field : Real -> Real) (barrier : Real) (clock : Nat -> Real) (steps : Nat)
    (resolves : ResolvesContinuousCrossingsOn field barrier clock steps)
    (index : Nat) (inside : index ≤ steps) :
    0 ≤ clock index := by
  induction index with
  | zero => rw [resolves.1]
  | succ index induction =>
    exact (induction (by omega)).trans (resolves.2.1 index (by omega)).le

theorem adjacent_resolution_windows_add_the_actual_crossing_measures
    (points : Measure Real) (earlier later : Real)
    (nonnegative : 0 ≤ earlier) (ordered : earlier ≤ later) :
    points (Set.Ioc 0 later) = points (Set.Ioc 0 earlier) + points (Set.Ioc earlier later) := by
  have disjoint : Disjoint (Set.Ioc (0 : Real) earlier) (Set.Ioc earlier later) := by
    apply Set.disjoint_left.mpr
    intro time first second
    exact (not_le_of_gt second.1) first.2
  rw [← Set.Ioc_union_Ioc_eq_Ioc nonnegative ordered, measure_union disjoint measurableSet_Ioc]

theorem a_resolving_mesh_counts_the_same_continuous_up_and_down_events
    (field : Real -> Real) (barrier : Real) (clock : Nat -> Real) (steps : Nat)
    (resolves : ResolvesContinuousCrossingsOn field barrier clock steps)
    (index : Nat) (inside : index ≤ steps) :
    upMeasure field barrier (Set.Ioc 0 (clock index)) =
        (SampledCrossings.upCount (sampledField field clock) barrier index () : ENNReal) ∧
      downMeasure field barrier (Set.Ioc 0 (clock index)) =
        (SampledCrossings.downCount (sampledField field clock) barrier index () : ENNReal) := by
  induction index with
  | zero => simp [resolves.1, SampledCrossings.upCount, SampledCrossings.downCount]
  | succ index induction =>
    have earlier := induction (by omega)
    have step := resolves.2.2 index (by omega)
    have nonnegative := a_resolved_clock_stays_on_nonnegative_resolution field barrier clock steps
      resolves index (by omega)
    have ordered := (resolves.2.1 index (by omega)).le
    rw [adjacent_resolution_windows_add_the_actual_crossing_measures _ _ _ nonnegative ordered,
      adjacent_resolution_windows_add_the_actual_crossing_measures _ _ _ nonnegative ordered,
      earlier.1, earlier.2, step.1, step.2]
    simp [SampledCrossings.upCount, SampledCrossings.downCount]

theorem a_resolved_continuous_readout_has_the_same_first_flag_as_its_samples
    (field : Real -> Real) (clock : Nat -> Real) (steps : Nat)
    (readout : CorrelatedFilterCrossingReadout)
    (startsBelow : field 0 < readout.collapseBarrierValue)
    (realizes : RealizesContinuousCountReadoutAt field readout)
    (resolves : ResolvesContinuousCrossingsOn field readout.collapseBarrierValue clock steps)
    (sameResolution : clock steps = readout.varianceValue) :
    SampledCrossings.RealizesCountReadoutAt (sampledField field clock) steps () readout := by
  have counts := a_resolving_mesh_counts_the_same_continuous_up_and_down_events field
    readout.collapseBarrierValue clock steps resolves steps le_rfl
  rw [sameResolution] at counts
  have up : readout.upcrossingCount = SampledCrossings.upCount (sampledField field clock)
      readout.collapseBarrierValue steps () := by exact_mod_cast realizes.2.1.trans counts.1
  have down : readout.downcrossingCount = SampledCrossings.downCount (sampledField field clock)
      readout.collapseBarrierValue steps () := by exact_mod_cast realizes.2.2.1.trans counts.2
  have starts : sampledField field clock 0 () < readout.collapseBarrierValue := by
    simpa [sampledField, resolves.1] using startsBelow
  have actualBinary := (actual_continuous_first_counts_are_binary_and_bounded_by_upcounts field readout realizes).1
  have sampledBinary := SampledCrossings.the_first_crossing_flag_is_binary
    (sampledField field clock) readout.collapseBarrierValue steps ()
  have actualAbsent := realized_continuous_first_counts_vanish_exactly_with_all_upcrossings field readout realizes
  have sampledAbsent := SampledCrossings.the_actual_first_crossing_flag_vanishes_exactly_when_no_upcrossing_occurred
    (sampledField field clock) readout.collapseBarrierValue () starts steps
  have first : readout.firstUpcrossingCount = SampledCrossings.firstFlag (sampledField field clock)
      readout.collapseBarrierValue steps () := by
    rw [up] at actualAbsent
    omega
  exact ⟨by simpa [sampledField, sameResolution] using realizes.1,
    up, down, first, by simpa [up, down] using realizes.2.2.2.2⟩

theorem actual_continuous_counts_supply_the_source_integer_contracts_on_a_resolving_mesh
    (field : Real -> Real) (clock : Nat -> Real) (steps : Nat)
    (readout : CorrelatedFilterCrossingReadout)
    (startsBelow : field 0 < readout.collapseBarrierValue)
    (realizes : RealizesContinuousCountReadoutAt field readout)
    (resolves : ResolvesContinuousCrossingsOn field readout.collapseBarrierValue clock steps)
    (sameResolution : clock steps = readout.varianceValue) :
    readout.EquationThreeTwelveCrossingCountsAt ∧ readout.FirstUpcrossingIndicatorAt ∧
      readout.FirstCrossingCountBoundsAt := by
  have sampled := a_resolved_continuous_readout_has_the_same_first_flag_as_its_samples
    field clock steps readout startsBelow realizes resolves sameResolution
  apply SampledCrossings.actual_sampled_counts_supply_the_source_integer_bookkeeping_contracts
    (sampledField field clock) steps () readout _ sampled
  simpa [sampledField, resolves.1] using startsBelow

namespace RepeatedCrossingControl

def resolvingClock (index : Nat) : Real := (index : Real) * (4 / 5)

theorem a_five_interval_mesh_resolves_every_actual_cubic_crossing :
    ResolvesContinuousCrossingsOn (RepeatedCrossing.field 0) 1 resolvingClock 5 := by
  have masses := RepeatedCrossing.the_control_has_two_up_masses_one_down_mass_and_one_first_mass
    0 (by norm_num)
  refine ⟨by norm_num [resolvingClock]; rfl, ?_, ?_⟩
  · intro index _
    unfold resolvingClock
    push_cast
    linarith
  · intro index before
    rw [masses.1, masses.2.1]
    interval_cases index <;>
      norm_num [resolvingClock, sampledField, SampledCrossings.upStep,
        SampledCrossings.downStep, RepeatedCrossing.field, Measure.dirac_apply']
    · change ((0 : Real) - 1) * (0 - 2) * (0 - 3) < 0
      norm_num
    · change (0 : Real) ≤ (4 - 1) * (4 - 2) * (4 - 3)
      norm_num

def observeCounts (otherReadouts : CorrelatedFilterCrossingReadout) : CorrelatedFilterCrossingReadout :=
  { otherReadouts with
    collapseBarrierValue := 1
    varianceValue := 4
    latestFieldValue := RepeatedCrossing.field 0 4
    upcrossingCount := 2
    downcrossingCount := 1
    firstUpcrossingCount := 1
    netUpDownCrossingCount := 1 }

theorem the_observed_integer_counts_are_the_actual_continuous_point_masses
    (otherReadouts : CorrelatedFilterCrossingReadout) :
    RealizesContinuousCountReadoutAt (RepeatedCrossing.field 0) (observeCounts otherReadouts) := by
  have masses := RepeatedCrossing.the_control_has_two_up_masses_one_down_mass_and_one_first_mass
    0 (by norm_num)
  unfold RealizesContinuousCountReadoutAt observeCounts
  rw [masses.1, masses.2.1, masses.2.2]
  norm_num [Measure.dirac_apply']

theorem the_resolved_control_realizes_all_three_source_count_contracts
    (otherReadouts : CorrelatedFilterCrossingReadout) :
    (observeCounts otherReadouts).EquationThreeTwelveCrossingCountsAt ∧
      (observeCounts otherReadouts).FirstUpcrossingIndicatorAt ∧
      (observeCounts otherReadouts).FirstCrossingCountBoundsAt := by
  apply actual_continuous_counts_supply_the_source_integer_contracts_on_a_resolving_mesh
    (RepeatedCrossing.field 0) resolvingClock 5 (observeCounts otherReadouts)
    (by norm_num [observeCounts, RepeatedCrossing.field])
    (the_observed_integer_counts_are_the_actual_continuous_point_masses otherReadouts)
    a_five_interval_mesh_resolves_every_actual_cubic_crossing
  norm_num [resolvingClock, observeCounts]
  rfl

theorem equal_below_barrier_endpoints_do_not_resolve_the_crossing_window :
    RepeatedCrossing.field 0 0 < 1 ∧ RepeatedCrossing.field 0 (5 / 2) < 1 ∧
      ¬ResolvesContinuousCrossingsOn (RepeatedCrossing.field 0) 1
        (fun index => (index : Real) * (5 / 2)) 1 := by
  refine ⟨by norm_num [RepeatedCrossing.field], by norm_num [RepeatedCrossing.field], ?_⟩
  intro resolves
  have missed := (resolves.2.2 0 (by norm_num)).1
  have masses := RepeatedCrossing.the_control_has_two_up_masses_one_down_mass_and_one_first_mass
    0 (by norm_num)
  rw [masses.1] at missed
  norm_num [sampledField, SampledCrossings.upStep, RepeatedCrossing.field,
    Measure.dirac_apply'] at missed
  change (1 : Real) ≤ 0 at missed
  norm_num at missed

end RepeatedCrossingControl

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.ContinuousCounts


/-!
## Gaussian Field-Gradient Rates and Their Scope

Original pp. 448-449, (3.14)-(3.17). The field, its actual derivative, the
initial probability law, and Gaussian residuals are tied together. Rice
window integration, the Gaussian half-moment evaluation, and interchange of
variance differentiation with ensemble integration remain exact explicit
mathematical inputs where needed. The printed sign in (3.15a) is retained
separately from the positive mean-scale convention used in (3.14).
-/

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

def upwardGaussianFlux (mean : Real) (variance : NNReal) : Real :=
  ∫ slope in Set.Ioi 0, slope ∂gaussianReal mean variance

def downwardGaussianFlux (mean : Real) (variance : NNReal) : Real :=
  ∫ slope in Set.Iic 0, -slope ∂gaussianReal mean variance

theorem both_actual_gaussian_half_fluxes_are_nonnegative (mean : Real) (variance : NNReal) :
    0 ≤ upwardGaussianFlux mean variance ∧ 0 ≤ downwardGaussianFlux mean variance := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun slope positive => positive.le),
    setIntegral_nonneg measurableSet_Iic (fun slope nonpositive => neg_nonneg.mpr nonpositive)⟩

theorem the_signed_gaussian_flux_is_the_gaussian_mean (mean : Real) (variance : NNReal) :
    upwardGaussianFlux mean variance - downwardGaussianFlux mean variance = mean := by
  have integrable : Integrable (fun slope : Real => slope) (gaussianReal mean variance) :=
    IsGaussian.integrable_fun_id
  have partition := integral_add_compl (s := Set.Ioi (0 : Real)) measurableSet_Ioi integrable
  rw [Set.compl_Ioi, integral_id_gaussianReal] at partition
  unfold upwardGaussianFlux downwardGaussianFlux
  rw [integral_neg, sub_neg_eq_add]
  exact partition

def gaussianUpRate (fieldVariance residualVariance : NNReal) (drift barrier : Real) : Real :=
  gaussianPDFReal 0 fieldVariance barrier * upwardGaussianFlux (drift * barrier) residualVariance

def gaussianDownRate (fieldVariance residualVariance : NNReal) (drift barrier : Real) : Real :=
  gaussianPDFReal 0 fieldVariance barrier * downwardGaussianFlux (drift * barrier) residualVariance

theorem the_gaussian_up_and_down_rate_expressions_are_nonnegative
    (fieldVariance residualVariance : NNReal) (drift barrier : Real) :
    0 ≤ gaussianUpRate fieldVariance residualVariance drift barrier ∧
      0 ≤ gaussianDownRate fieldVariance residualVariance drift barrier := by
  have flux := both_actual_gaussian_half_fluxes_are_nonnegative (drift * barrier) residualVariance
  exact ⟨mul_nonneg (gaussianPDFReal_nonneg _ _ _) flux.1,
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) flux.2⟩

theorem the_net_gaussian_rate_retains_the_actual_drift_normalization
    (fieldVariance residualVariance : NNReal) (drift barrier : Real) :
    gaussianUpRate fieldVariance residualVariance drift barrier -
        gaussianDownRate fieldVariance residualVariance drift barrier =
      gaussianPDFReal 0 fieldVariance barrier * (drift * barrier) := by
  unfold gaussianUpRate gaussianDownRate
  rw [← mul_sub, the_signed_gaussian_flux_is_the_gaussian_mean]

namespace TwoBandLaws

open ResolutionPrediction.GaussianFilter

theorem every_linear_readout_has_its_exact_gaussian_law (first second : Real) :
    HasLaw (linearReadout first second) (gaussianReal 0 (first ^ 2 + second ^ 2).toNNReal) law := by
  have gaussian := each_linear_readout_is_an_actual_gaussian first second
  refine ⟨gaussian.aemeasurable, ?_⟩
  have mean : (law.map (linearReadout first second))[id] = 0 := by
    rw [integral_map gaussian.aemeasurable aestronglyMeasurable_id]
    exact each_linear_readout_has_actual_zero_mean first second
  have variance : Var[id; law.map (linearReadout first second)] = first ^ 2 + second ^ 2 := by
    rw [variance_map aemeasurable_id gaussian.aemeasurable, Function.id_comp,
      ← covariance_self gaussian.aemeasurable, linear_readout_covariance_retains_both_spectral_weights]
    ring
  rw [gaussian.isGaussian_map.eq_gaussianReal, mean, variance]

theorem orthogonal_actual_gaussian_readouts_are_independent (a b c d : Real)
    (orthogonal : a * c + b * d = 0) :
    IndepFun (linearReadout a b) (linearReadout c d) law := by
  have joint := the_two_band_initial_law_is_jointly_gaussian.map
    ((linearOperator a b).prod (linearOperator c d))
  apply HasGaussianLaw.indepFun_of_covariance_eq_zero joint
  change cov[linearReadout a b, linearReadout c d; law] = 0
  rw [linear_readout_covariance_retains_both_spectral_weights, orthogonal]

end TwoBandLaws

/- A smooth constructed Gaussian control, not a cosmological Fourier-window filter. -/
namespace RotatingGaussian

open ResolutionPrediction.GaussianFilter

local instance : IsProbabilityMeasure law := by
  unfold law ResolutionPrediction.FiniteSharpKBands.initialLaw
  infer_instance

def rotatingField (resolution : Real) : (Fin 2 -> Real) -> Real :=
  linearReadout (Real.sqrt resolution * Real.cos resolution) (Real.sqrt resolution * Real.sin resolution)

def rotatingResidual (resolution : Real) : (Fin 2 -> Real) -> Real :=
  linearReadout (-Real.sqrt resolution * Real.sin resolution) (Real.sqrt resolution * Real.cos resolution)

def rotatingGradient (resolution : Real) (initial : Fin 2 -> Real) : Real :=
  (1 / (2 * resolution)) * rotatingField resolution initial + rotatingResidual resolution initial

theorem the_smooth_gaussian_control_starts_at_zero (initial : Fin 2 -> Real) :
    rotatingField 0 initial = 0 := by
  simp [rotatingField, linearReadout]

theorem the_rotating_control_has_actual_derivative_bound_gradients
    (resolution : Real) (positive : 0 < resolution) (initial : Fin 2 -> Real) :
    HasDerivAt (fun selected => rotatingField selected initial) (rotatingGradient resolution initial) resolution := by
  have root := Real.hasDerivAt_sqrt positive.ne'
  have derivative := ((root.mul (Real.hasDerivAt_cos resolution)).mul_const (initial 0)).add
    ((root.mul (Real.hasDerivAt_sin resolution)).mul_const (initial 1))
  convert derivative using 1
  have nonzero : Real.sqrt resolution ≠ 0 := (Real.sqrt_pos.mpr positive).ne'
  have coefficient : (1 / (2 * resolution)) * Real.sqrt resolution =
      1 / (2 * Real.sqrt resolution) := by
    field_simp
    nlinarith [Real.sq_sqrt positive.le]
  dsimp [rotatingGradient, rotatingField, rotatingResidual, linearReadout]
  linear_combination (Real.cos resolution * initial 0 + Real.sin resolution * initial 1) * coefficient

theorem both_rotating_readouts_have_the_selected_variance
    (resolution : Real) (positive : 0 ≤ resolution) :
    (Real.sqrt resolution * Real.cos resolution) ^ 2 +
        (Real.sqrt resolution * Real.sin resolution) ^ 2 = resolution ∧
      (-Real.sqrt resolution * Real.sin resolution) ^ 2 +
        (Real.sqrt resolution * Real.cos resolution) ^ 2 = resolution := by
  have circle := Real.cos_sq_add_sin_sq resolution
  have root := Real.sq_sqrt positive
  constructor <;> nlinarith [sq_nonneg (Real.sqrt resolution)]

theorem the_field_and_gradient_residual_have_actual_gaussian_laws
    (resolution : Real) (positive : 0 ≤ resolution) :
    HasLaw (rotatingField resolution) (gaussianReal 0 resolution.toNNReal) law ∧
      HasLaw (rotatingResidual resolution) (gaussianReal 0 resolution.toNNReal) law := by
  have variances := both_rotating_readouts_have_the_selected_variance resolution positive
  have first := TwoBandLaws.every_linear_readout_has_its_exact_gaussian_law
    (Real.sqrt resolution * Real.cos resolution) (Real.sqrt resolution * Real.sin resolution)
  have second := TwoBandLaws.every_linear_readout_has_its_exact_gaussian_law
    (-Real.sqrt resolution * Real.sin resolution) (Real.sqrt resolution * Real.cos resolution)
  rw [variances.1] at first
  rw [variances.2] at second
  exact ⟨first, second⟩

theorem the_actual_gradient_residual_is_independent_of_the_current_field (resolution : Real) :
    IndepFun (rotatingResidual resolution) (rotatingField resolution) law := by
  apply TwoBandLaws.orthogonal_actual_gaussian_readouts_are_independent
  ring

theorem every_finite_set_of_resolutions_has_an_actual_joint_gaussian_law
    (count : Nat) (resolutions : Fin count -> Real) :
    HasGaussianLaw (fun initial selected => rotatingField (resolutions selected) initial) law := by
  exact the_two_band_initial_law_is_jointly_gaussian.map
    (ContinuousLinearMap.pi fun selected =>
      linearOperator (Real.sqrt (resolutions selected) * Real.cos (resolutions selected))
        (Real.sqrt (resolutions selected) * Real.sin (resolutions selected)))

theorem the_smooth_field_gradient_covariance_is_one_half
    (resolution : Real) (positive : 0 < resolution) :
    cov[rotatingField resolution, rotatingGradient resolution; law] = 1 / 2 := by
  have laws := the_field_and_gradient_residual_have_actual_gaussian_laws resolution positive.le
  have fieldL2 := laws.1.hasGaussianLaw.memLp_two
  have residualL2 := laws.2.hasGaussianLaw.memLp_two
  change cov[rotatingField resolution, (fun initial => (1 / (2 * resolution)) * rotatingField resolution initial) +
    rotatingResidual resolution; law] = _
  rw [covariance_add_right fieldL2 (fieldL2.const_mul (1 / (2 * resolution))) residualL2,
    covariance_const_mul_right,
    (the_actual_gradient_residual_is_independent_of_the_current_field resolution).symm.covariance_eq_zero
      fieldL2 residualL2,
    covariance_self laws.1.aemeasurable, laws.1.variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ positive.le]
  field_simp
  ring

end RotatingGaussian

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

def gradientResidual {Sample : Type*} (field gradient : Sample -> Real) (drift : Real) : Sample -> Real :=
  fun initial => gradient initial - drift * field initial

def RealizesGaussianGradientAt {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift : Real) : Prop :=
  Measurable field ∧ Measurable gradient ∧
    HasLaw field (gaussianReal 0 fieldVariance) law ∧
    HasLaw (gradientResidual field gradient drift) (gaussianReal 0 residualVariance) law ∧
    IndepFun (gradientResidual field gradient drift) field law

def jointGaussianGradientLaw (fieldVariance residualVariance : NNReal) (drift : Real) :
    Measure (Real × Real) :=
  ((gaussianReal 0 fieldVariance).prod (gaussianReal 0 residualVariance)).map
    (fun pair => (pair.1, drift * pair.1 + pair.2))

theorem the_gradient_is_recovered_from_the_field_and_its_actual_residual
    {Sample : Type*} (field gradient : Sample -> Real) (drift : Real) (initial : Sample) :
    drift * field initial + gradientResidual field gradient drift initial = gradient initial := by
  unfold gradientResidual
  ring

theorem realized_gaussian_gradients_have_the_actual_product_residual_law
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift : Real)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance drift) :
    HasLaw (fun initial => (field initial, gradientResidual field gradient drift initial))
      ((gaussianReal 0 fieldVariance).prod (gaussianReal 0 residualVariance)) law := by
  rcases realizes with ⟨fieldMeasurable, gradientMeasurable, fieldLaw, residualLaw, independent⟩
  letI : IsProbabilityMeasure law := fieldLaw.isProbabilityMeasure
  have residualMeasurable : Measurable (gradientResidual field gradient drift) :=
    gradientMeasurable.sub (fieldMeasurable.const_mul drift)
  refine ⟨(fieldMeasurable.prodMk residualMeasurable).aemeasurable, ?_⟩
  have product := (indepFun_iff_map_prod_eq_prod_map_map fieldLaw.aemeasurable
    residualLaw.aemeasurable).mp independent.symm
  rw [fieldLaw.map_eq, residualLaw.map_eq] at product
  exact product

theorem realized_field_gradient_pairs_have_the_canonical_joint_gaussian_law
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift : Real)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance drift) :
    HasLaw (fun initial => (field initial, gradient initial))
      (jointGaussianGradientLaw fieldVariance residualVariance drift) law := by
  have product := realized_gaussian_gradients_have_the_actual_product_residual_law
    law field gradient fieldVariance residualVariance drift realizes
  have transform : Measurable (fun pair : Real × Real => (pair.1, drift * pair.1 + pair.2)) := by
    fun_prop
  have mapped : HasLaw (fun pair : Real × Real => (pair.1, drift * pair.1 + pair.2))
      (jointGaussianGradientLaw fieldVariance residualVariance drift)
      ((gaussianReal 0 fieldVariance).prod (gaussianReal 0 residualVariance)) :=
    ⟨transform.aemeasurable, rfl⟩
  simpa only [Function.comp_def,
    the_gradient_is_recovered_from_the_field_and_its_actual_residual] using mapped.comp product

theorem the_actual_conditional_gradient_law_predicts_every_integrable_query
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift : Real)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance drift)
    (query : Real × Real -> Real) (queryMeasurable : Measurable query)
    (queryIntegrable : Integrable (fun initial => query (field initial, gradient initial)) law) :
    law[fun initial => query (field initial, gradient initial) |
        MeasurableSpace.comap field inferInstance] =ᵐ[law]
      fun initial => ∫ slope, query (field initial, slope)
        ∂gaussianReal (drift * field initial) residualVariance := by
  rcases realizes with ⟨fieldMeasurable, gradientMeasurable, fieldLaw, residualLaw, independent⟩
  letI : IsProbabilityMeasure law := fieldLaw.isProbabilityMeasure
  have residualMeasurable : Measurable (gradientResidual field gradient drift) :=
    gradientMeasurable.sub (fieldMeasurable.const_mul drift)
  have shiftedQueryMeasurable : Measurable
      (fun pair : Real × Real => query (pair.1, drift * pair.1 + pair.2)) := by
    fun_prop
  have shiftedQueryIntegrable : Integrable
      (fun initial => query (field initial,
        drift * field initial + gradientResidual field gradient drift initial)) law := by
    simpa only [the_gradient_is_recovered_from_the_field_and_its_actual_residual] using queryIntegrable
  have conditional := PhysicsLogic.Framework.InitialEnsemblePrediction.an_independent_input_gives_the_actual_conditional_query_integral law inferInstance
      field (gradientResidual field gradient drift) fieldMeasurable residualMeasurable independent
      (fun pair => query (pair.1, drift * pair.1 + pair.2)) shiftedQueryMeasurable shiftedQueryIntegrable
  simp only [the_gradient_is_recovered_from_the_field_and_its_actual_residual] at conditional
  refine conditional.trans (ae_of_all _ fun initial => ?_)
  rw [residualLaw.map_eq]
  have translated : HasLaw (fun noise : Real => drift * field initial + noise)
      (gaussianReal (drift * field initial) residualVariance) (gaussianReal 0 residualVariance) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [zero_add] using gaussianReal_map_const_add
      (μ := 0) (v := residualVariance) (drift * field initial)
  exact translated.integral_comp
    (queryMeasurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem the_gaussian_gradient_regression_is_actual_conditional_expectation
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift : Real)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance drift) :
    law[gradient | MeasurableSpace.comap field inferInstance] =ᵐ[law]
      fun initial => drift * field initial := by
  have integrable : Integrable gradient law := by
    have recovered : (fun initial => drift * field initial +
        gradientResidual field gradient drift initial) = gradient := by
      funext initial
      exact the_gradient_is_recovered_from_the_field_and_its_actual_residual field gradient drift initial
    rw [← recovered]
    exact (realizes.2.2.1.hasGaussianLaw.integrable.const_mul drift).add
      realizes.2.2.2.1.hasGaussianLaw.integrable
  have conditional := the_actual_conditional_gradient_law_predicts_every_integrable_query
    law field gradient fieldVariance residualVariance drift realizes Prod.snd measurable_snd integrable
  filter_upwards [conditional] with initial same
  simpa only [integral_id_gaussianReal] using same

theorem actual_gaussian_field_gradient_covariance_fixes_the_regression_coefficient
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift : Real)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance drift) :
    cov[field, gradient; law] = drift * fieldVariance := by
  rcases realizes with ⟨fieldMeasurable, gradientMeasurable, fieldLaw, residualLaw, independent⟩
  letI : IsProbabilityMeasure law := fieldLaw.isProbabilityMeasure
  have fieldL2 := fieldLaw.hasGaussianLaw.memLp_two
  have residualL2 := residualLaw.hasGaussianLaw.memLp_two
  have recovered : gradient = (fun initial => drift * field initial) +
      gradientResidual field gradient drift := by
    funext initial
    exact (the_gradient_is_recovered_from_the_field_and_its_actual_residual
      field gradient drift initial).symm
  rw [recovered, covariance_add_right fieldL2 (fieldL2.const_mul drift) residualL2,
    covariance_const_mul_right, independent.symm.covariance_eq_zero fieldL2 residualL2,
    covariance_self fieldLaw.aemeasurable, fieldLaw.variance_eq, variance_id_gaussianReal]
  ring

namespace RotatingGaussian

open ResolutionPrediction.GaussianFilter

theorem the_smooth_control_realizes_the_same_field_and_gradient_law
    (resolution : Real) (positive : 0 ≤ resolution) :
    RealizesGaussianGradientAt law (rotatingField resolution) (rotatingGradient resolution)
      resolution.toNNReal resolution.toNNReal (1 / (2 * resolution)) := by
  have laws := the_field_and_gradient_residual_have_actual_gaussian_laws resolution positive
  have residualEq : gradientResidual (rotatingField resolution) (rotatingGradient resolution)
      (1 / (2 * resolution)) = rotatingResidual resolution := by
    funext initial
    dsimp [gradientResidual, rotatingGradient]
    ring
  refine ⟨?_, ?_, laws.1, ?_, ?_⟩
  · exact (linearOperator _ _).measurable
  · exact ((linearOperator _ _).measurable.const_mul _).add (linearOperator _ _).measurable
  · rw [residualEq]
    exact laws.2
  · rw [residualEq]
    exact the_actual_gradient_residual_is_independent_of_the_current_field resolution

theorem the_smooth_control_has_the_actual_positive_conditional_drift
    (resolution : Real) (positive : 0 < resolution) :
    law[rotatingGradient resolution | MeasurableSpace.comap (rotatingField resolution) inferInstance] =ᵐ[law]
      fun initial => rotatingField resolution initial / (2 * resolution) := by
  have regression := the_gaussian_gradient_regression_is_actual_conditional_expectation
    law (rotatingField resolution) (rotatingGradient resolution) resolution.toNNReal resolution.toNNReal
      (1 / (2 * resolution))
      (the_smooth_control_realizes_the_same_field_and_gradient_law resolution positive.le)
  filter_upwards [regression] with initial same
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using same

end RotatingGaussian

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

noncomputable section

open MeasureTheory ProbabilityTheory Filter CrossingPoints
open scoped ENNReal NNReal ProbabilityTheory Topology

def residualVarianceFromScales (fieldVariance : NNReal) (coherenceScale : Real) : NNReal :=
  ((fieldVariance : Real) / coherenceScale ^ 2).toNNReal

def normalizedBarrier (fieldVariance : NNReal) (barrier : Real) : Real :=
  barrier / Real.sqrt fieldVariance

def scaleRatio (meanScale coherenceScale : Real) : Real := coherenceScale / meanScale

def standardGaussianTail (threshold : Real) : Real :=
  (gaussianReal 0 1).real (Set.Ici threshold)

def gaussianErfc (argument : Real) : Real :=
  2 * standardGaussianTail (Real.sqrt 2 * argument)

/-- Exact one-dimensional Gaussian integration input, not a crossing-intensity assumption. -/
def LowerGaussianHalfMomentCalculation (mean : Real) (variance : NNReal) : Prop :=
  downwardGaussianFlux mean variance =
    Real.sqrt variance * gaussianPDFReal 0 1 (mean / Real.sqrt variance) -
      mean * standardGaussianTail (mean / Real.sqrt variance)

theorem the_scaled_erfc_is_twice_the_actual_standard_gaussian_tail (argument : Real) :
    gaussianErfc (argument / Real.sqrt 2) = 2 * standardGaussianTail argument := by
  have root : Real.sqrt (2 : Real) ≠ 0 := by positivity
  have cancel : Real.sqrt 2 * (argument / Real.sqrt 2) = argument := by field_simp
  rw [gaussianErfc, cancel]

theorem positive_coherence_scales_fix_the_actual_residual_standard_deviation
    (fieldVariance : NNReal) (coherenceScale : Real) (positive : 0 < coherenceScale) :
    Real.sqrt (residualVarianceFromScales fieldVariance coherenceScale) =
      Real.sqrt fieldVariance / coherenceScale := by
  rw [residualVarianceFromScales, Real.coe_toNNReal _ (by positivity),
    Real.sqrt_div fieldVariance.coe_nonneg, Real.sqrt_sq_eq_abs, abs_of_pos positive]

theorem the_gaussian_density_expression_has_the_source_variance_rescaling
    (fieldVariance : NNReal) (barrier : Real) :
    gaussianPDFReal 0 fieldVariance barrier =
      gaussianPDFReal 0 1 (normalizedBarrier fieldVariance barrier) / Real.sqrt fieldVariance := by
  have nonnegative : 0 ≤ (fieldVariance : Real) := fieldVariance.coe_nonneg
  have exponent : -(barrier / Real.sqrt fieldVariance) ^ 2 / 2 =
      -barrier ^ 2 / (2 * fieldVariance) := by
    rw [div_pow, Real.sq_sqrt nonnegative]
    ring
  simp only [gaussianPDFReal, normalizedBarrier, sub_zero, NNReal.coe_one, mul_one]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), exponent, mul_inv_rev]
  ring

def sourceDownRate (fieldVariance : NNReal) (meanScale coherenceScale barrier : Real) : Real :=
  gaussianPDFReal 0 1 (normalizedBarrier fieldVariance barrier) * (1 / coherenceScale) *
    (gaussianPDFReal 0 1 (scaleRatio meanScale coherenceScale * normalizedBarrier fieldVariance barrier) -
      (scaleRatio meanScale coherenceScale * normalizedBarrier fieldVariance barrier / 2) *
        gaussianErfc (scaleRatio meanScale coherenceScale * normalizedBarrier fieldVariance barrier / Real.sqrt 2))

def sourceNetRate (fieldVariance : NNReal) (meanScale barrier : Real) : Real :=
  gaussianPDFReal 0 1 (normalizedBarrier fieldVariance barrier) *
    (normalizedBarrier fieldVariance barrier / meanScale)

def sourceUpRate (fieldVariance : NNReal) (meanScale coherenceScale barrier : Real) : Real :=
  sourceNetRate fieldVariance meanScale barrier + sourceDownRate fieldVariance meanScale coherenceScale barrier

theorem the_actual_gaussian_half_moment_calculation_supplies_all_three_source_rates
    (fieldVariance : NNReal) (meanScale coherenceScale barrier : Real)
    (variancePositive : 0 < fieldVariance) (meanPositive : 0 < meanScale)
    (coherencePositive : 0 < coherenceScale)
    (calculation : LowerGaussianHalfMomentCalculation (barrier / meanScale)
      (residualVarianceFromScales fieldVariance coherenceScale)) :
    gaussianUpRate fieldVariance (residualVarianceFromScales fieldVariance coherenceScale)
        (1 / meanScale) barrier = sourceUpRate fieldVariance meanScale coherenceScale barrier ∧
      gaussianDownRate fieldVariance (residualVarianceFromScales fieldVariance coherenceScale)
        (1 / meanScale) barrier = sourceDownRate fieldVariance meanScale coherenceScale barrier ∧
      gaussianUpRate fieldVariance (residualVarianceFromScales fieldVariance coherenceScale)
          (1 / meanScale) barrier -
        gaussianDownRate fieldVariance (residualVarianceFromScales fieldVariance coherenceScale)
          (1 / meanScale) barrier = sourceNetRate fieldVariance meanScale barrier := by
  have rootNonzero : Real.sqrt (fieldVariance : Real) ≠ 0 := by positivity
  have root := positive_coherence_scales_fix_the_actual_residual_standard_deviation
    fieldVariance coherenceScale coherencePositive
  have mean : (1 / meanScale) * barrier = barrier / meanScale := by ring
  have standardized : (barrier / meanScale) /
      Real.sqrt (residualVarianceFromScales fieldVariance coherenceScale) =
      scaleRatio meanScale coherenceScale * normalizedBarrier fieldVariance barrier := by
    rw [root]
    dsimp [scaleRatio, normalizedBarrier]
    field_simp
  have half := calculation
  unfold LowerGaussianHalfMomentCalculation at half
  rw [standardized, root] at half
  have down : gaussianDownRate fieldVariance (residualVarianceFromScales fieldVariance coherenceScale)
      (1 / meanScale) barrier = sourceDownRate fieldVariance meanScale coherenceScale barrier := by
    rw [gaussianDownRate, mean, half,
      the_gaussian_density_expression_has_the_source_variance_rescaling fieldVariance barrier]
    unfold sourceDownRate
    rw [the_scaled_erfc_is_twice_the_actual_standard_gaussian_tail]
    dsimp [scaleRatio, normalizedBarrier]
    field_simp
  have net : gaussianUpRate fieldVariance (residualVarianceFromScales fieldVariance coherenceScale)
        (1 / meanScale) barrier -
      gaussianDownRate fieldVariance (residualVarianceFromScales fieldVariance coherenceScale)
        (1 / meanScale) barrier = sourceNetRate fieldVariance meanScale barrier := by
    rw [the_net_gaussian_rate_retains_the_actual_drift_normalization,
      the_gaussian_density_expression_has_the_source_variance_rescaling fieldVariance barrier]
    unfold sourceNetRate normalizedBarrier
    ring
  refine ⟨?_, down, net⟩
  unfold sourceUpRate
  linarith

def upIntensity (meanScale coherenceScale : Real -> Real) (barrier resolution : Real) : Real :=
  if 0 < resolution then
    gaussianUpRate resolution.toNNReal
      (residualVarianceFromScales resolution.toNNReal (coherenceScale resolution))
      (1 / meanScale resolution) barrier
  else 0

def downIntensity (meanScale coherenceScale : Real -> Real) (barrier resolution : Real) : Real :=
  if 0 < resolution then
    gaussianDownRate resolution.toNNReal
      (residualVarianceFromScales resolution.toNNReal (coherenceScale resolution))
      (1 / meanScale resolution) barrier
  else 0

def GaussianGradientFieldOnPositiveResolution {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real -> Real)
    (meanScale coherenceScale : Real -> Real) : Prop :=
  (∀ resolution, 0 < resolution ->
    RealizesGaussianGradientAt law (fun initial => field initial resolution)
      (fun initial => gradient initial resolution) resolution.toNNReal
      (residualVarianceFromScales resolution.toNNReal (coherenceScale resolution))
      (1 / meanScale resolution)) ∧
    (∀ᵐ initial ∂law, ∀ resolution, 0 < resolution ->
      HasDerivAt (field initial) (gradient initial resolution) resolution) ∧
    ∀ (count : Nat) (resolutions : Fin count -> Real),
      (∀ selected, 0 < resolutions selected) ->
      HasGaussianLaw (fun initial selected => field initial (resolutions selected)) law

/--
The Rice/coarea calculation for this same path, gradient, law, and canonical
Gaussian version. Gaussian marginal laws alone do not establish this input.
-/
def GaussianCrossingWindowCalculation {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real -> Real)
    (meanScale coherenceScale : Real -> Real) (barrier : Real) : Prop :=
  GaussianGradientFieldOnPositiveResolution law field gradient meanScale coherenceScale ->
    (∀ᵐ initial ∂law, RegularBarrierPath (field initial) barrier) ->
    ∀ window : Set Real, MeasurableSet window ->
      (∫⁻ initial, upMeasure (field initial) barrier window ∂law) =
          ∫⁻ resolution in window, ENNReal.ofReal (upIntensity meanScale coherenceScale barrier resolution) ∂volume ∧
        (∫⁻ initial, downMeasure (field initial) barrier window ∂law) =
          ∫⁻ resolution in window, ENNReal.ofReal (downIntensity meanScale coherenceScale barrier resolution) ∂volume

theorem both_positive_resolution_gaussian_intensities_are_nonnegative
    (meanScale coherenceScale : Real -> Real) (barrier resolution : Real) :
    0 ≤ upIntensity meanScale coherenceScale barrier resolution ∧
      0 ≤ downIntensity meanScale coherenceScale barrier resolution := by
  by_cases positive : 0 < resolution
  · simpa only [upIntensity, downIntensity, if_pos positive] using
      the_gaussian_up_and_down_rate_expressions_are_nonnegative resolution.toNNReal
        (residualVarianceFromScales resolution.toNNReal (coherenceScale resolution))
        (1 / meanScale resolution) barrier
  · simp [upIntensity, downIntensity, positive]

theorem actual_gaussian_crossing_windows_realize_both_ensemble_intensities
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real -> Real)
    (meanScale coherenceScale : Real -> Real) (barrier : Real)
    (realizes : GaussianGradientFieldOnPositiveResolution law field gradient meanScale coherenceScale)
    (regular : ∀ᵐ initial ∂law, RegularBarrierPath (field initial) barrier)
    (calculation : GaussianCrossingWindowCalculation law field gradient meanScale coherenceScale barrier)
    (upMeasurable : AEMeasurable (fun initial => upMeasure (field initial) barrier) law)
    (downMeasurable : AEMeasurable (fun initial => downMeasure (field initial) barrier) law)
    (upRateMeasurable : Measurable (upIntensity meanScale coherenceScale barrier))
    (downRateMeasurable : Measurable (downIntensity meanScale coherenceScale barrier)) :
    RealizesMeanIntensity law (fun initial => upMeasure (field initial) barrier)
        (upIntensity meanScale coherenceScale barrier) ∧
      RealizesMeanIntensity law (fun initial => downMeasure (field initial) barrier)
        (downIntensity meanScale coherenceScale barrier) := by
  have windows := calculation realizes regular
  constructor
  · refine ⟨upMeasurable, upRateMeasurable,
      fun resolution => (both_positive_resolution_gaussian_intensities_are_nonnegative
        meanScale coherenceScale barrier resolution).1, ?_⟩
    apply Measure.ext
    intro window measurableWindow
    rw [meanMeasure, Measure.bind_apply measurableWindow upMeasurable]
    exact (windows window measurableWindow).1.trans (withDensity_apply _ measurableWindow).symm
  · refine ⟨downMeasurable, downRateMeasurable,
      fun resolution => (both_positive_resolution_gaussian_intensities_are_nonnegative
        meanScale coherenceScale barrier resolution).2, ?_⟩
    apply Measure.ext
    intro window measurableWindow
    rw [meanMeasure, Measure.bind_apply measurableWindow downMeasurable]
    exact (windows window measurableWindow).2.trans (withDensity_apply _ measurableWindow).symm

def EquationThreeFourteenAt (readout : CorrelatedFilterCrossingReadout)
    (meanScale coherenceScale : Real) : Prop :=
  readout.upcrossingRateValue = sourceUpRate readout.varianceValue.toNNReal
      meanScale coherenceScale readout.collapseBarrierValue ∧
    readout.downcrossingRateValue = sourceDownRate readout.varianceValue.toNNReal
      meanScale coherenceScale readout.collapseBarrierValue ∧
    readout.netUpDownCrossingRateValue = sourceNetRate readout.varianceValue.toNNReal
      meanScale readout.collapseBarrierValue

theorem realized_gaussian_rate_readouts_retain_the_three_closed_source_expressions
    (meanScale coherenceScale firstRate : Real -> Real) (readout : CorrelatedFilterCrossingReadout)
    (variancePositive : 0 < readout.varianceValue)
    (meanPositive : 0 < meanScale readout.varianceValue)
    (coherencePositive : 0 < coherenceScale readout.varianceValue)
    (calculation : LowerGaussianHalfMomentCalculation
      (readout.collapseBarrierValue / meanScale readout.varianceValue)
      (residualVarianceFromScales readout.varianceValue.toNNReal (coherenceScale readout.varianceValue)))
    (readoutRealizes : RealizesRateReadoutAt
      (upIntensity meanScale coherenceScale readout.collapseBarrierValue)
      (downIntensity meanScale coherenceScale readout.collapseBarrierValue) firstRate readout) :
    EquationThreeFourteenAt readout (meanScale readout.varianceValue) (coherenceScale readout.varianceValue) := by
  have formulas := the_actual_gaussian_half_moment_calculation_supplies_all_three_source_rates
    readout.varianceValue.toNNReal (meanScale readout.varianceValue) (coherenceScale readout.varianceValue)
      readout.collapseBarrierValue (Real.toNNReal_pos.mpr variancePositive) meanPositive coherencePositive calculation
  rcases readoutRealizes with ⟨upValue, downValue, _firstValue, netValue⟩
  unfold EquationThreeFourteenAt
  rw [upValue, downValue, netValue]
  simpa only [upIntensity, downIntensity, if_pos variancePositive] using formulas

namespace RotatingGaussian

open ResolutionPrediction.GaussianFilter

theorem the_smooth_control_realizes_a_variance_normalized_gaussian_gradient_field :
    GaussianGradientFieldOnPositiveResolution law
      (fun initial resolution => rotatingField resolution initial)
      (fun initial resolution => rotatingGradient resolution initial)
      (fun resolution => 2 * resolution) (fun _ => 1) := by
  constructor
  · intro resolution positive
    have realization := the_smooth_control_realizes_the_same_field_and_gradient_law resolution positive.le
    simpa [residualVarianceFromScales, max_eq_left positive.le] using realization
  · refine ⟨ae_of_all _ (fun initial resolution positive =>
      the_rotating_control_has_actual_derivative_bound_gradients resolution positive initial), ?_⟩
    intro count resolutions _positive
    exact every_finite_set_of_resolutions_has_an_actual_joint_gaussian_law count resolutions

end RotatingGaussian

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

noncomputable section

open MeasureTheory ProbabilityTheory Filter CrossingPoints
open scoped ENNReal NNReal ProbabilityTheory Topology

theorem a_realized_gaussian_gradient_has_a_finite_second_moment
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift : Real)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance drift) :
    MemLp gradient 2 law := by
  have recovered : (fun initial => drift * field initial) +
      gradientResidual field gradient drift = gradient := by
    funext initial
    exact the_gradient_is_recovered_from_the_field_and_its_actual_residual field gradient drift initial
  rw [← recovered]
  exact (realizes.2.2.1.hasGaussianLaw.memLp_two.const_mul drift).add
    realizes.2.2.2.1.hasGaussianLaw.memLp_two

theorem realized_gaussian_fields_gradients_and_residuals_have_zero_mean
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift : Real)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance drift) :
    law[field] = 0 ∧ law[gradient] = 0 ∧ law[gradientResidual field gradient drift] = 0 := by
  have fieldMean : law[field] = 0 := by
    rw [realizes.2.2.1.integral_eq, integral_id_gaussianReal]
  have residualMean : law[gradientResidual field gradient drift] = 0 := by
    rw [realizes.2.2.2.1.integral_eq, integral_id_gaussianReal]
  refine ⟨fieldMean, ?_, residualMean⟩
  have recovered : (fun initial => drift * field initial +
      gradientResidual field gradient drift initial) = gradient := by
    funext initial
    exact the_gradient_is_recovered_from_the_field_and_its_actual_residual field gradient drift initial
  rw [← recovered, integral_add (realizes.2.2.1.hasGaussianLaw.integrable.const_mul drift)
    realizes.2.2.2.1.hasGaussianLaw.integrable, integral_const_mul, fieldMean, residualMean]
  ring

theorem the_actual_gradient_variance_separates_regression_and_residual_dispersion
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift : Real)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance drift) :
    Var[gradient; law] = drift ^ 2 * fieldVariance + residualVariance := by
  rcases realizes with ⟨fieldMeasurable, gradientMeasurable, fieldLaw, residualLaw, independent⟩
  letI : IsProbabilityMeasure law := fieldLaw.isProbabilityMeasure
  have fieldL2 := fieldLaw.hasGaussianLaw.memLp_two
  have residualL2 := residualLaw.hasGaussianLaw.memLp_two
  have recovered : gradient = (fun initial => drift * field initial) +
      gradientResidual field gradient drift := by
    funext initial
    exact (the_gradient_is_recovered_from_the_field_and_its_actual_residual
      field gradient drift initial).symm
  rw [recovered, variance_add (fieldL2.const_mul drift) residualL2,
    variance_const_mul, covariance_const_mul_left,
    independent.symm.covariance_eq_zero fieldL2 residualL2,
    fieldLaw.variance_eq, residualLaw.variance_eq, variance_id_gaussianReal, variance_id_gaussianReal]
  ring

theorem the_source_second_moments_are_actual_gaussian_ensemble_integrals
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift : Real)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance drift) :
    (∫ initial, field initial ^ 2 ∂law) = fieldVariance ∧
      (∫ initial, field initial * gradient initial ∂law) = drift * fieldVariance ∧
      (∫ initial, gradient initial ^ 2 ∂law) = drift ^ 2 * fieldVariance + residualVariance := by
  letI : IsProbabilityMeasure law := realizes.2.2.1.isProbabilityMeasure
  have means := realized_gaussian_fields_gradients_and_residuals_have_zero_mean
    law field gradient fieldVariance residualVariance drift realizes
  have fieldL2 := realizes.2.2.1.hasGaussianLaw.memLp_two
  have gradientL2 := a_realized_gaussian_gradient_has_a_finite_second_moment
    law field gradient fieldVariance residualVariance drift realizes
  have fieldVarianceEq := realizes.2.2.1.variance_eq
  rw [variance_id_gaussianReal, variance_eq_integral realizes.2.2.1.aemeasurable,
    means.1] at fieldVarianceEq
  have covarianceEq := actual_gaussian_field_gradient_covariance_fixes_the_regression_coefficient
    law field gradient fieldVariance residualVariance drift realizes
  rw [covariance_eq_sub fieldL2 gradientL2, means.1, means.2.1] at covarianceEq
  have gradientVarianceEq := the_actual_gradient_variance_separates_regression_and_residual_dispersion
    law field gradient fieldVariance residualVariance drift realizes
  rw [variance_eq_integral realizes.2.1.aemeasurable, means.2.1] at gradientVarianceEq
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sub_zero] using fieldVarianceEq
  · simpa only [Pi.mul_apply, zero_mul, sub_zero] using covarianceEq
  · simpa only [sub_zero] using gradientVarianceEq

/-- Literal minus sign in original (3.15a), expressed through actual ensemble moments. -/
def PrintedSignedMeanScaleAt {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real) (meanScale : Real) : Prop :=
  1 / meanScale = -((∫ initial, field initial * gradient initial ∂law) /
    (∫ initial, field initial ^ 2 ∂law))

def EquationThreeFifteenDispersionAt {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real) (coherenceScale : Real) : Prop :=
  1 / coherenceScale ^ 2 = (∫ initial, gradient initial ^ 2 ∂law) /
      (∫ initial, field initial ^ 2 ∂law) -
    ((∫ initial, field initial * gradient initial ∂law) /
      (∫ initial, field initial ^ 2 ∂law)) ^ 2

theorem the_actual_gaussian_second_moments_supply_the_source_residual_dispersion
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance : NNReal) (meanScale coherenceScale : Real)
    (variancePositive : 0 < fieldVariance) (coherencePositive : 0 < coherenceScale)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance
      (residualVarianceFromScales fieldVariance coherenceScale) (1 / meanScale)) :
    EquationThreeFifteenDispersionAt law field gradient coherenceScale := by
  have moments := the_source_second_moments_are_actual_gaussian_ensemble_integrals
    law field gradient fieldVariance (residualVarianceFromScales fieldVariance coherenceScale)
      (1 / meanScale) realizes
  unfold EquationThreeFifteenDispersionAt
  rw [moments.1, moments.2.1, moments.2.2, residualVarianceFromScales,
    Real.coe_toNNReal _ (by positivity)]
  have varianceNonzero : (fieldVariance : Real) ≠ 0 := by exact_mod_cast variancePositive.ne'
  field_simp
  ring

theorem positive_regression_does_not_satisfy_the_literal_signed_mean_scale
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (meanScale : Real)
    (variancePositive : 0 < fieldVariance) (meanPositive : 0 < meanScale)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance (1 / meanScale)) :
    ¬PrintedSignedMeanScaleAt law field gradient meanScale := by
  have moments := the_source_second_moments_are_actual_gaussian_ensemble_integrals
    law field gradient fieldVariance residualVariance (1 / meanScale) realizes
  have varianceNonzero : (fieldVariance : Real) ≠ 0 := by exact_mod_cast variancePositive.ne'
  intro printed
  unfold PrintedSignedMeanScaleAt at printed
  rw [moments.1, moments.2.1, mul_div_cancel_right₀ _ varianceNonzero] at printed
  have positive := one_div_pos.mpr meanPositive
  linarith

theorem actual_gaussian_calculations_supply_source_rates_and_the_first_crossing_bound
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real -> Real)
    (meanScale coherenceScale firstRate : Real -> Real) (readout : CorrelatedFilterCrossingReadout)
    (variancePositive : 0 < readout.varianceValue)
    (meanPositive : 0 < meanScale readout.varianceValue)
    (coherencePositive : 0 < coherenceScale readout.varianceValue)
    (realizes : GaussianGradientFieldOnPositiveResolution law field gradient meanScale coherenceScale)
    (regular : ∀ᵐ initial ∂law, RegularBarrierPath (field initial) readout.collapseBarrierValue)
    (windowCalculation : GaussianCrossingWindowCalculation law field gradient
      meanScale coherenceScale readout.collapseBarrierValue)
    (halfMomentCalculation : LowerGaussianHalfMomentCalculation
      (readout.collapseBarrierValue / meanScale readout.varianceValue)
      (residualVarianceFromScales readout.varianceValue.toNNReal (coherenceScale readout.varianceValue)))
    (upMeasurable : AEMeasurable (fun initial => upMeasure (field initial) readout.collapseBarrierValue) law)
    (downMeasurable : AEMeasurable (fun initial => downMeasure (field initial) readout.collapseBarrierValue) law)
    (upRateMeasurable : Measurable (upIntensity meanScale coherenceScale readout.collapseBarrierValue))
    (downRateMeasurable : Measurable (downIntensity meanScale coherenceScale readout.collapseBarrierValue))
    (firstRealizes : RealizesMeanIntensity law
      (fun initial => firstMeasure (field initial) readout.collapseBarrierValue) firstRate)
    (firstContinuous : ContinuousAt firstRate readout.varianceValue)
    (upContinuous : ContinuousAt (upIntensity meanScale coherenceScale readout.collapseBarrierValue)
      readout.varianceValue)
    (readoutRealizes : RealizesRateReadoutAt
      (upIntensity meanScale coherenceScale readout.collapseBarrierValue)
      (downIntensity meanScale coherenceScale readout.collapseBarrierValue) firstRate readout) :
    EquationThreeFourteenAt readout (meanScale readout.varianceValue) (coherenceScale readout.varianceValue) ∧
      readout.FirstCrossingRateBoundAt := by
  have intensities := actual_gaussian_crossing_windows_realize_both_ensemble_intensities law
    field gradient meanScale coherenceScale readout.collapseBarrierValue realizes regular windowCalculation
    upMeasurable downMeasurable upRateMeasurable downRateMeasurable
  exact ⟨realized_gaussian_rate_readouts_retain_the_three_closed_source_expressions
      meanScale coherenceScale firstRate readout variancePositive meanPositive coherencePositive
      halfMomentCalculation readoutRealizes,
    realized_crossing_intensities_supply_the_selected_source_rate_contract law field _ _ firstRate
      readout intensities.1 intensities.2 firstRealizes firstContinuous upContinuous readoutRealizes⟩

namespace RotatingGaussian

open ResolutionPrediction.GaussianFilter

theorem the_smooth_gaussian_control_separates_the_printed_sign_from_positive_scales :
    GaussianGradientFieldOnPositiveResolution law
        (fun initial resolution => rotatingField resolution initial)
        (fun initial resolution => rotatingGradient resolution initial)
        (fun resolution => 2 * resolution) (fun _ => 1) ∧
      EquationThreeFifteenDispersionAt law (rotatingField 1) (rotatingGradient 1) 1 ∧
      ¬PrintedSignedMeanScaleAt law (rotatingField 1) (rotatingGradient 1) 2 := by
  have actual := the_smooth_control_realizes_the_same_field_and_gradient_law 1 (by norm_num)
  refine ⟨the_smooth_control_realizes_a_variance_normalized_gaussian_gradient_field, ?_, ?_⟩
  · apply the_actual_gaussian_second_moments_supply_the_source_residual_dispersion
      law (rotatingField 1) (rotatingGradient 1) 1 2 1 (by norm_num) (by norm_num)
    simpa [residualVarianceFromScales] using actual
  · apply positive_regression_does_not_satisfy_the_literal_signed_mean_scale
      law (rotatingField 1) (rotatingGradient 1) 1 1 2 (by norm_num) (by norm_num)
    simpa using actual

end RotatingGaussian

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

/- An actual Gaussian density-version control; no cosmological path law is claimed. -/
namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates.DensitySlice

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

def independentDensity (pair : Real × Real) : Real :=
  gaussianPDFReal 0 1 pair.1 * gaussianPDFReal 0 1 pair.2

def modifiedDensity (barrier : Real) (pair : Real × Real) : Real :=
  if pair.1 = barrier then 2 * independentDensity pair else independentDensity pair

def upwardSliceFlux (density : Real × Real -> Real) (barrier : Real) : Real :=
  ∫ slope in Set.Ioi 0, slope * density (barrier, slope) ∂volume

theorem the_independent_density_represents_an_actual_joint_gaussian_probability_law :
    (volume : Measure (Real × Real)).withDensity (fun pair => ENNReal.ofReal (independentDensity pair)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  simp only [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
  calc
    _ = (volume.prod volume).withDensity
        (fun pair : Real × Real => gaussianPDF 0 1 pair.1 * gaussianPDF 0 1 pair.2) := by
      congr 1
      funext pair
      exact ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 pair.1)
    _ = _ := (prod_withDensity (μ := (volume : Measure Real)) (ν := (volume : Measure Real))
      (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1)).symm

theorem a_barrier_line_has_zero_joint_lebesgue_measure (barrier : Real) :
    (volume : Measure (Real × Real)) {pair | pair.1 = barrier} = 0 := by
  have line : {pair : Real × Real | pair.1 = barrier} = {barrier} ×ˢ (Set.univ : Set Real) := by
    ext pair
    simp
  rw [line, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem modifying_the_entire_barrier_slice_preserves_the_joint_density_almost_everywhere
    (barrier : Real) :
    modifiedDensity barrier =ᵐ[(volume : Measure (Real × Real))] independentDensity := by
  have outside : ∀ᵐ pair : Real × Real ∂volume, pair.1 ≠ barrier := by
    rw [ae_iff]
    simpa using a_barrier_line_has_zero_joint_lebesgue_measure barrier
  filter_upwards [outside] with pair outside
  simp [modifiedDensity, outside]

theorem the_modified_slice_has_exactly_the_same_normalized_gaussian_joint_law
    (barrier : Real) :
    Measurable (modifiedDensity barrier) ∧ (∀ pair, 0 ≤ modifiedDensity barrier pair) ∧
      (volume : Measure (Real × Real)).withDensity (fun pair => ENNReal.ofReal (modifiedDensity barrier pair)) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have densityMeasurable : Measurable independentDensity := by
      unfold independentDensity
      fun_prop
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (densityMeasurable.const_mul 2) densityMeasurable
  · intro pair
    have nonnegative : 0 ≤ independentDensity pair :=
      mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (gaussianPDFReal_nonneg 0 1 _)
    unfold modifiedDensity
    split_ifs <;> positivity
  · rw [← the_independent_density_represents_an_actual_joint_gaussian_probability_law]
    apply withDensity_congr_ae
    exact (modifying_the_entire_barrier_slice_preserves_the_joint_density_almost_everywhere barrier).fun_comp ENNReal.ofReal

theorem the_actual_unit_gaussian_has_positive_upward_flux :
    0 < upwardGaussianFlux 0 1 := by
  have halfMass : 0 < (gaussianReal 0 1) (Set.Ioi (0 : Real)) := by
    apply pos_iff_ne_zero.mpr
    intro zero
    have volumeZero := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) zero
    simp at volumeZero
  have nonnegative : 0 ≤ᵐ[(gaussianReal 0 1).restrict (Set.Ioi 0)] (fun slope : Real => slope) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with slope positive
    exact positive.le
  have integrable : IntegrableOn (fun slope : Real => slope) (Set.Ioi 0) (gaussianReal 0 1) :=
    IsGaussian.integrable_fun_id.restrict
  apply (setIntegral_pos_iff_support_of_nonneg_ae nonnegative integrable).mpr
  have support : Function.support (fun slope : Real => slope) ∩ Set.Ioi 0 = Set.Ioi 0 := by
    ext slope
    simp only [Function.mem_support, Set.mem_inter_iff, Set.mem_Ioi]
    exact ⟨And.right, fun positive => ⟨positive.ne', positive⟩⟩
  rw [support]
  exact halfMass

theorem the_actual_gaussian_flux_equals_its_density_weighted_half_integral :
    upwardGaussianFlux 0 1 =
      ∫ slope in Set.Ioi 0, gaussianPDFReal 0 1 slope * slope ∂volume := by
  have conversion := integral_gaussianReal_eq_integral_smul
    (μ := 0) (v := 1) (f := (Set.Ioi 0).indicator (fun slope : Real => slope))
    (by norm_num : (1 : NNReal) ≠ 0)
  rw [integral_indicator measurableSet_Ioi] at conversion
  calc
    _ = ∫ slope, gaussianPDFReal 0 1 slope • (Set.Ioi 0).indicator (fun slope : Real => slope) slope := conversion
    _ = ∫ slope, (Set.Ioi 0).indicator (fun slope : Real => gaussianPDFReal 0 1 slope * slope) slope := by
      apply integral_congr_ae
      exact ae_of_all _ fun slope => by
        by_cases positive : slope ∈ Set.Ioi (0 : Real)
        · simp [positive, smul_eq_mul]
        · simp [positive]
    _ = _ := integral_indicator measurableSet_Ioi

theorem the_joint_gaussian_barrier_flux_is_positive_and_factorizes (barrier : Real) :
    upwardSliceFlux independentDensity barrier = gaussianPDFReal 0 1 barrier * upwardGaussianFlux 0 1 ∧
      0 < upwardSliceFlux independentDensity barrier := by
  have factorization : upwardSliceFlux independentDensity barrier =
      gaussianPDFReal 0 1 barrier * upwardGaussianFlux 0 1 := by
    rw [the_actual_gaussian_flux_equals_its_density_weighted_half_integral, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro slope _
    dsimp [independentDensity]
    ring
  refine ⟨factorization, ?_⟩
  rw [factorization]
  exact mul_pos (gaussianPDFReal_pos 0 1 barrier (by norm_num))
    the_actual_unit_gaussian_has_positive_upward_flux

theorem the_same_actual_joint_law_does_not_fix_a_barrier_slice_crossing_flux
    (barrier : Real) :
    (volume : Measure (Real × Real)).withDensity (fun pair => ENNReal.ofReal (modifiedDensity barrier pair)) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) ∧
      upwardSliceFlux (modifiedDensity barrier) barrier = 2 * upwardSliceFlux independentDensity barrier ∧
      upwardSliceFlux (modifiedDensity barrier) barrier ≠ upwardSliceFlux independentDensity barrier := by
  have doubled : upwardSliceFlux (modifiedDensity barrier) barrier =
      2 * upwardSliceFlux independentDensity barrier := by
    unfold upwardSliceFlux
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro slope _
    simp [modifiedDensity]
    ring
  refine ⟨(the_modified_slice_has_exactly_the_same_normalized_gaussian_joint_law barrier).2.2, doubled, ?_⟩
  have positive := (the_joint_gaussian_barrier_flux_is_positive_and_factorizes barrier).2
  rw [doubled]
  linarith

theorem the_modified_barrier_density_fails_the_required_continuous_version
    (barrier : Real) :
    ¬ContinuousAt (modifiedDensity barrier) (barrier, 0) := by
  intro continuous
  have baseContinuous : ContinuousAt independentDensity (barrier, 0) := by
    unfold independentDensity gaussianPDFReal
    fun_prop
  have dense := Measure.dense_of_ae
    ((modifying_the_entire_barrier_slice_preserves_the_joint_density_almost_everywhere barrier).mono
      fun _ same => same.le)
  have bound := le_of_tendsto_of_tendsto_of_frequently continuous baseContinuous
    (mem_closure_iff_frequently.mp (dense (barrier, 0)))
  simp [modifiedDensity] at bound
  have positive : 0 < independentDensity (barrier, 0) :=
    mul_pos (gaussianPDFReal_pos 0 1 barrier (by norm_num)) (gaussianPDFReal_pos 0 1 0 (by norm_num))
  linarith

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates.DensitySlice

/- Each pair has the sharp-k two-time Gaussian law. Reusing the two coordinates
across step sizes is not a construction of a consistent Brownian path law. -/
namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates.SharpKTwoTime

noncomputable section

open MeasureTheory ProbabilityTheory Filter ResolutionPrediction.GaussianFilter
open scoped ENNReal NNReal ProbabilityTheory Topology

local instance : IsProbabilityMeasure law := by
  unfold law ResolutionPrediction.FiniteSharpKBands.initialLaw
  infer_instance

def earlierField (resolution step : Real) : (Fin 2 -> Real) -> Real :=
  linearReadout (Real.sqrt (resolution - step)) 0

def increment (step : Real) : (Fin 2 -> Real) -> Real :=
  linearReadout 0 (Real.sqrt step)

def currentField (resolution step : Real) : (Fin 2 -> Real) -> Real :=
  linearReadout (Real.sqrt (resolution - step)) (Real.sqrt step)

def backwardSlope (step : Real) : (Fin 2 -> Real) -> Real :=
  linearReadout 0 (Real.sqrt step / step)

theorem the_backward_slope_is_the_actual_difference_of_the_two_field_values
    (resolution step : Real) (initial : Fin 2 -> Real) :
    backwardSlope step initial =
      (currentField resolution step initial - earlierField resolution step initial) / step := by
  dsimp [backwardSlope, currentField, earlierField, linearReadout]
  ring

theorem the_actual_two_time_gaussian_readouts_retain_all_four_variances
    (resolution step : Real) (stepPositive : 0 < step) (earlierPositive : step < resolution) :
    HasLaw (earlierField resolution step) (gaussianReal 0 (resolution - step).toNNReal) law ∧
      HasLaw (increment step) (gaussianReal 0 step.toNNReal) law ∧
      HasLaw (currentField resolution step) (gaussianReal 0 resolution.toNNReal) law ∧
      HasLaw (backwardSlope step) (gaussianReal 0 (1 / step).toNNReal) law := by
  have earlierSquare := Real.sq_sqrt (sub_nonneg.mpr earlierPositive.le)
  have incrementSquare := Real.sq_sqrt stepPositive.le
  have earlier := TwoBandLaws.every_linear_readout_has_its_exact_gaussian_law
    (Real.sqrt (resolution - step)) 0
  have fresh := TwoBandLaws.every_linear_readout_has_its_exact_gaussian_law 0 (Real.sqrt step)
  have current := TwoBandLaws.every_linear_readout_has_its_exact_gaussian_law
    (Real.sqrt (resolution - step)) (Real.sqrt step)
  have slope := TwoBandLaws.every_linear_readout_has_its_exact_gaussian_law 0 (Real.sqrt step / step)
  have slopeVariance : (Real.sqrt step / step) ^ 2 = 1 / step := by
    rw [div_pow, incrementSquare]
    field_simp
  have currentVariance : (resolution - step) + step = resolution := by ring
  simp only [zero_pow (by norm_num : (2 : Nat) ≠ 0), zero_add, add_zero,
    earlierSquare, incrementSquare, slopeVariance, currentVariance] at earlier fresh current slope
  exact ⟨earlier, fresh, current, slope⟩

theorem the_fresh_gaussian_increment_is_independent_of_the_earlier_field
    (resolution step : Real) :
    IndepFun (increment step) (earlierField resolution step) law := by
  apply TwoBandLaws.orthogonal_actual_gaussian_readouts_are_independent
  ring

theorem the_current_field_backward_slope_covariance_is_one
    (resolution step : Real) (stepPositive : 0 < step) :
    cov[currentField resolution step, backwardSlope step; law] = 1 := by
  change cov[linearReadout (Real.sqrt (resolution - step)) (Real.sqrt step),
    linearReadout 0 (Real.sqrt step / step); law] = 1
  rw [linear_readout_covariance_retains_both_spectral_weights]
  calc
    _ = (Real.sqrt step) ^ 2 / step := by ring
    _ = 1 := by rw [Real.sq_sqrt stepPositive.le, div_self stepPositive.ne']

theorem the_two_time_current_slope_residual_has_the_actual_conditional_variance
    (resolution step : Real) (stepPositive : 0 < step) (earlierPositive : step < resolution) :
    Var[gradientResidual (currentField resolution step) (backwardSlope step) (1 / resolution); law] =
      1 / step - 1 / resolution := by
  have laws := the_actual_two_time_gaussian_readouts_retain_all_four_variances
    resolution step stepPositive earlierPositive
  have fieldL2 := laws.2.2.1.hasGaussianLaw.memLp_two
  have slopeL2 := laws.2.2.2.hasGaussianLaw.memLp_two
  have positive : 0 < resolution := stepPositive.trans earlierPositive
  change Var[backwardSlope step - (fun initial => (1 / resolution) * currentField resolution step initial); law] = _
  rw [variance_sub slopeL2 (fieldL2.const_mul (1 / resolution)), variance_const_mul,
    covariance_const_mul_right, covariance_comm (backwardSlope step),
    the_current_field_backward_slope_covariance_is_one resolution step stepPositive,
    laws.2.2.1.variance_eq, laws.2.2.2.variance_eq, variance_id_gaussianReal, variance_id_gaussianReal,
    Real.coe_toNNReal _ positive.le, Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / step)]
  field_simp
  ring

theorem the_current_field_and_backward_slope_realize_the_actual_gaussian_regression
    (resolution step : Real) (stepPositive : 0 < step) (earlierPositive : step < resolution) :
    RealizesGaussianGradientAt law (currentField resolution step) (backwardSlope step)
      resolution.toNNReal (1 / step - 1 / resolution).toNNReal (1 / resolution) := by
  have laws := the_actual_two_time_gaussian_readouts_retain_all_four_variances
    resolution step stepPositive earlierPositive
  have positive : 0 < resolution := stepPositive.trans earlierPositive
  have fieldL2 := laws.2.2.1.hasGaussianLaw.memLp_two
  have slopeL2 := laws.2.2.2.hasGaussianLaw.memLp_two
  let first := -Real.sqrt (resolution - step) / resolution
  let second := Real.sqrt step / step - Real.sqrt step / resolution
  have residualEq : gradientResidual (currentField resolution step) (backwardSlope step)
      (1 / resolution) = linearReadout first second := by
    funext initial
    dsimp [gradientResidual, currentField, backwardSlope, first, second, linearReadout]
    ring
  have residualLaw := TwoBandLaws.every_linear_readout_has_its_exact_gaussian_law first second
  have coefficients : first ^ 2 + second ^ 2 = 1 / step - 1 / resolution := by
    have computed := the_two_time_current_slope_residual_has_the_actual_conditional_variance
      resolution step stepPositive earlierPositive
    rw [residualEq, ← covariance_self residualLaw.aemeasurable,
      linear_readout_covariance_retains_both_spectral_weights] at computed
    nlinarith
  rw [coefficients] at residualLaw
  refine ⟨(linearOperator _ _).measurable, (linearOperator _ _).measurable, laws.2.2.1, ?_, ?_⟩
  · rw [residualEq]
    exact residualLaw
  · have joint := the_two_band_initial_law_is_jointly_gaussian.map
      ((linearOperator first second).prod
        (linearOperator (Real.sqrt (resolution - step)) (Real.sqrt step)))
    rw [residualEq]
    apply HasGaussianLaw.indepFun_of_covariance_eq_zero joint
    change cov[linearReadout first second, currentField resolution step; law] = 0
    rw [← residualEq]
    change cov[backwardSlope step - (fun initial => (1 / resolution) * currentField resolution step initial),
      currentField resolution step; law] = 0
    rw [covariance_sub_left slopeL2 (fieldL2.const_mul (1 / resolution)) fieldL2,
      covariance_comm (backwardSlope step),
      the_current_field_backward_slope_covariance_is_one resolution step stepPositive,
      covariance_const_mul_left, covariance_self laws.2.2.1.aemeasurable,
      laws.2.2.1.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ positive.le]
    field_simp
    ring

theorem the_actual_backward_slope_has_zero_conditional_mean_given_the_past
    (resolution step : Real) (stepPositive : 0 < step) (earlierPositive : step < resolution) :
    law[backwardSlope step | MeasurableSpace.comap (earlierField resolution step) inferInstance] =ᵐ[law]
      fun _ => 0 := by
  have laws := the_actual_two_time_gaussian_readouts_retain_all_four_variances
    resolution step stepPositive earlierPositive
  have realizes : RealizesGaussianGradientAt law (earlierField resolution step) (backwardSlope step)
      (resolution - step).toNNReal (1 / step).toNNReal 0 := by
    have residualEq : gradientResidual (earlierField resolution step) (backwardSlope step) 0 =
        backwardSlope step := by
      funext initial
      simp [gradientResidual]
    refine ⟨(linearOperator _ _).measurable, (linearOperator _ _).measurable, laws.1, ?_, ?_⟩
    · rw [residualEq]
      exact laws.2.2.2
    · rw [residualEq]
      apply TwoBandLaws.orthogonal_actual_gaussian_readouts_are_independent
      ring
  simpa only [zero_mul] using the_gaussian_gradient_regression_is_actual_conditional_expectation
    law (earlierField resolution step) (backwardSlope step) (resolution - step).toNNReal
      (1 / step).toNNReal 0 realizes

theorem the_actual_backward_slope_has_nonzero_regression_on_the_current_field
    (resolution step : Real) (stepPositive : 0 < step) (earlierPositive : step < resolution) :
    law[backwardSlope step | MeasurableSpace.comap (currentField resolution step) inferInstance] =ᵐ[law]
      fun initial => currentField resolution step initial / resolution := by
  have realizes := the_current_field_and_backward_slope_realize_the_actual_gaussian_regression
    resolution step stepPositive earlierPositive
  have regression := the_gaussian_gradient_regression_is_actual_conditional_expectation
    law (currentField resolution step) (backwardSlope step) resolution.toNNReal
      (1 / step - 1 / resolution).toNNReal (1 / resolution) realizes
  filter_upwards [regression] with initial same
  calc
    _ = (1 / resolution) * currentField resolution step initial := same
    _ = _ := by ring

theorem current_conditioning_does_not_equal_past_conditioning_for_the_same_backward_slope
    (resolution step : Real) (stepPositive : 0 < step) (earlierPositive : step < resolution) :
    ¬(law[backwardSlope step | MeasurableSpace.comap (currentField resolution step) inferInstance] =ᵐ[law]
      law[backwardSlope step | MeasurableSpace.comap (earlierField resolution step) inferInstance]) := by
  intro same
  have positive : 0 < resolution := stepPositive.trans earlierPositive
  have current := the_actual_backward_slope_has_nonzero_regression_on_the_current_field
    resolution step stepPositive earlierPositive
  have past := the_actual_backward_slope_has_zero_conditional_mean_given_the_past
    resolution step stepPositive earlierPositive
  have erased : currentField resolution step =ᵐ[law] fun _ => 0 := by
    filter_upwards [current, past, same] with initial current past same
    have divided : currentField resolution step initial / resolution = 0 := current.symm.trans (same.trans past)
    exact (div_eq_zero_iff.mp divided).resolve_right positive.ne'
  have laws := the_actual_two_time_gaussian_readouts_retain_all_four_variances
    resolution step stepPositive earlierPositive
  have variance := laws.2.2.1.variance_eq
  have zeroVariance : Var[currentField resolution step; law] = 0 :=
    (variance_congr erased).trans (variance_zero law)
  rw [zeroVariance, variance_id_gaussianReal, Real.coe_toNNReal _ positive.le] at variance
  linarith

theorem the_two_time_residual_variance_is_positive
    (resolution step : Real) (stepPositive : 0 < step) (earlierPositive : step < resolution) :
    0 < 1 / step - 1 / resolution := by
  exact sub_pos.mpr ((one_div_lt_one_div (stepPositive.trans earlierPositive) stepPositive).mpr earlierPositive)

theorem the_current_conditioned_velocity_flux_is_twice_the_smooth_variance_normalized_flux
    (resolution step barrier : Real) :
    gaussianUpRate resolution.toNNReal (1 / step - 1 / resolution).toNNReal (1 / resolution) barrier -
        gaussianDownRate resolution.toNNReal (1 / step - 1 / resolution).toNNReal (1 / resolution) barrier =
      2 * (gaussianUpRate resolution.toNNReal resolution.toNNReal (1 / (2 * resolution)) barrier -
        gaussianDownRate resolution.toNNReal resolution.toNNReal (1 / (2 * resolution)) barrier) := by
  rw [the_net_gaussian_rate_retains_the_actual_drift_normalization,
    the_net_gaussian_rate_retains_the_actual_drift_normalization]
  ring

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates.SharpKTwoTime

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates.SharpKTwoTime

noncomputable section

open MeasureTheory ProbabilityTheory Filter ResolutionPrediction.GaussianFilter
open scoped ENNReal NNReal ProbabilityTheory Topology

local instance : IsProbabilityMeasure law := by
  unfold law ResolutionPrediction.FiniteSharpKBands.initialLaw
  infer_instance

def upEvent (resolution step barrier : Real) : Set (Fin 2 -> Real) :=
  {initial | barrier ≤ currentField resolution step initial} \
    {initial | barrier ≤ earlierField resolution step initial}

def downEvent (resolution step barrier : Real) : Set (Fin 2 -> Real) :=
  {initial | barrier ≤ earlierField resolution step initial} \
    {initial | barrier ≤ currentField resolution step initial}

def signedSampledRate (resolution step barrier : Real) : Real :=
  (law.real (upEvent resolution step barrier) - law.real (downEvent resolution step barrier)) / step

def gaussianTailFraction (barrier resolution : Real) : Real :=
  (gaussianReal 0 resolution.toNNReal).real (Set.Ici barrier)

/-- Derivative of the actual Gaussian tail, retained as a one-dimensional calculus input. -/
def GaussianTailDerivativeCalculation (barrier resolution : Real) : Prop :=
  HasDerivAt (gaussianTailFraction barrier)
    (gaussianPDFReal 0 resolution.toNNReal barrier * (barrier / (2 * resolution))) resolution

theorem the_signed_sampled_crossing_probability_is_the_difference_of_actual_gaussian_tails
    (resolution step barrier : Real) (stepPositive : 0 < step) (earlierPositive : step < resolution) :
    signedSampledRate resolution step barrier =
      (gaussianTailFraction barrier resolution - gaussianTailFraction barrier (resolution - step)) / step := by
  have laws := the_actual_two_time_gaussian_readouts_retain_all_four_variances
    resolution step stepPositive earlierPositive
  have earlierMeasurable : Measurable (earlierField resolution step) := (linearOperator _ _).measurable
  have currentMeasurable : Measurable (currentField resolution step) := (linearOperator _ _).measurable
  have pastAboveMeasurable : MeasurableSet {initial | barrier ≤ earlierField resolution step initial} :=
    measurableSet_le measurable_const earlierMeasurable
  have currentAboveMeasurable : MeasurableSet {initial | barrier ≤ currentField resolution step initial} :=
    measurableSet_le measurable_const currentMeasurable
  have upAccounting := measureReal_diff_add_inter (μ := law)
    (s := {initial | barrier ≤ currentField resolution step initial}) pastAboveMeasurable
  have downAccounting := measureReal_diff_add_inter (μ := law)
    (s := {initial | barrier ≤ earlierField resolution step initial}) currentAboveMeasurable
  rw [Set.inter_comm] at downAccounting
  have currentTail : law.real {initial | barrier ≤ currentField resolution step initial} =
      gaussianTailFraction barrier resolution := by
    unfold gaussianTailFraction
    rw [← laws.2.2.1.map_eq]
    change (law {initial | barrier ≤ currentField resolution step initial}).toReal =
      ((law.map (currentField resolution step)) (Set.Ici barrier)).toReal
    rw [Measure.map_apply currentMeasurable measurableSet_Ici]
    rfl
  have pastTail : law.real {initial | barrier ≤ earlierField resolution step initial} =
      gaussianTailFraction barrier (resolution - step) := by
    unfold gaussianTailFraction
    rw [← laws.1.map_eq]
    change (law {initial | barrier ≤ earlierField resolution step initial}).toReal =
      ((law.map (earlierField resolution step)) (Set.Ici barrier)).toReal
    rw [Measure.map_apply earlierMeasurable measurableSet_Ici]
    rfl
  unfold signedSampledRate upEvent downEvent
  rw [← currentTail, ← pastTail]
  congr 1
  linarith

theorem the_actual_two_time_residual_variance_diverges_as_the_step_vanishes
    (resolution : Real) (positive : 0 < resolution) :
    Tendsto (fun step =>
      Var[gradientResidual (currentField resolution step) (backwardSlope step) (1 / resolution); law])
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have inverseLimit : Tendsto (fun step : Real => 1 / step - 1 / resolution)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    apply tendsto_atTop.mpr
    intro bound
    have large := (tendsto_inv_nhdsGT_zero : Tendsto (fun step : Real => step⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) atTop).eventually (eventually_ge_atTop (bound + 1 / resolution))
    filter_upwards [large] with step large
    simp only [one_div] at large ⊢
    linarith
  have below : ∀ᶠ step : Real in nhdsWithin 0 (Set.Ioi 0), step < resolution :=
    (eventually_lt_nhds positive).filter_mono nhdsWithin_le_nhds
  apply inverseLimit.congr'
  filter_upwards [self_mem_nhdsWithin, below] with step stepPositive earlierPositive
  exact (the_two_time_current_slope_residual_has_the_actual_conditional_variance
    resolution step stepPositive earlierPositive).symm

theorem the_actual_sampled_count_regulator_converges_to_the_gaussian_tail_derivative
    (resolution barrier : Real) (positive : 0 < resolution)
    (calculation : GaussianTailDerivativeCalculation barrier resolution) :
    Tendsto (fun step => signedSampledRate resolution step barrier)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (gaussianPDFReal 0 resolution.toNNReal barrier * (barrier / (2 * resolution)))) := by
  have inner : HasDerivAt (fun step : Real => resolution - step) (-1) 0 :=
    (hasDerivAt_id 0).const_sub resolution
  have outer : HasDerivAt (gaussianTailFraction barrier)
      (gaussianPDFReal 0 resolution.toNNReal barrier * (barrier / (2 * resolution))) (resolution - 0) := by
    simpa only [sub_zero] using calculation
  have difference := (outer.comp 0 inner).tendsto_slope_zero_right.neg
  have quotient : Tendsto (fun step =>
      (gaussianTailFraction barrier resolution - gaussianTailFraction barrier (resolution - step)) / step)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (gaussianPDFReal 0 resolution.toNNReal barrier * (barrier / (2 * resolution)))) := by
    convert difference using 1
    · funext step
      simp only [Function.comp_def, zero_add, sub_zero, smul_eq_mul]
      ring
    · congr 1
      ring
  have below : ∀ᶠ step : Real in nhdsWithin 0 (Set.Ioi 0), step < resolution :=
    (eventually_lt_nhds positive).filter_mono nhdsWithin_le_nhds
  apply quotient.congr'
  filter_upwards [self_mem_nhdsWithin, below] with step stepPositive earlierPositive
  exact (the_signed_sampled_crossing_probability_is_the_difference_of_actual_gaussian_tails
    resolution step barrier stepPositive earlierPositive).symm

theorem the_sampled_count_limit_cannot_be_replaced_by_the_current_conditioned_velocity_flux
    (resolution barrier : Real) (positive : 0 < resolution) (barrierPositive : 0 < barrier)
    (calculation : GaussianTailDerivativeCalculation barrier resolution) :
    ¬Tendsto (fun step => signedSampledRate resolution step barrier)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (gaussianPDFReal 0 resolution.toNNReal barrier * (barrier / resolution))) := by
  intro wrongLimit
  have actualLimit := the_actual_sampled_count_regulator_converges_to_the_gaussian_tail_derivative
    resolution barrier positive calculation
  have equal := tendsto_nhds_unique actualLimit wrongLimit
  have densityPositive := gaussianPDFReal_pos 0 resolution.toNNReal barrier
    (Real.toNNReal_pos.mpr positive).ne'
  have ratePositive : 0 < gaussianPDFReal 0 resolution.toNNReal barrier * (barrier / (2 * resolution)) :=
    mul_pos densityPositive (div_pos barrierPositive (mul_pos (by norm_num) positive))
  have doubled : gaussianPDFReal 0 resolution.toNNReal barrier * (barrier / resolution) =
      2 * (gaussianPDFReal 0 resolution.toNNReal barrier * (barrier / (2 * resolution))) := by ring
  rw [doubled] at equal
  linarith

theorem matching_field_variance_does_not_identify_the_actual_gradient_fluxes
    (resolution step barrier : Real) (stepPositive : 0 < step)
    (earlierPositive : step < resolution) (barrierPositive : 0 < barrier) :
    RealizesGaussianGradientAt law (currentField resolution step) (backwardSlope step)
        resolution.toNNReal (1 / step - 1 / resolution).toNNReal (1 / resolution) ∧
      GaussianGradientFieldOnPositiveResolution law
        (fun initial selected => RotatingGaussian.rotatingField selected initial)
        (fun initial selected => RotatingGaussian.rotatingGradient selected initial)
        (fun selected => 2 * selected) (fun _ => 1) ∧
      gaussianUpRate resolution.toNNReal (1 / step - 1 / resolution).toNNReal (1 / resolution) barrier -
          gaussianDownRate resolution.toNNReal (1 / step - 1 / resolution).toNNReal (1 / resolution) barrier ≠
        gaussianUpRate resolution.toNNReal resolution.toNNReal (1 / (2 * resolution)) barrier -
          gaussianDownRate resolution.toNNReal resolution.toNNReal (1 / (2 * resolution)) barrier := by
  refine ⟨the_current_field_and_backward_slope_realize_the_actual_gaussian_regression
      resolution step stepPositive earlierPositive,
    RotatingGaussian.the_smooth_control_realizes_a_variance_normalized_gaussian_gradient_field, ?_⟩
  have positive : 0 < resolution := stepPositive.trans earlierPositive
  have densityPositive := gaussianPDFReal_pos 0 resolution.toNNReal barrier
    (Real.toNNReal_pos.mpr positive).ne'
  have smoothPositive : 0 < gaussianPDFReal 0 resolution.toNNReal barrier * ((1 / (2 * resolution)) * barrier) :=
    mul_pos densityPositive (mul_pos (one_div_pos.mpr (mul_pos (by norm_num) positive)) barrierPositive)
  rw [the_current_conditioned_velocity_flux_is_twice_the_smooth_variance_normalized_flux,
    the_net_gaussian_rate_retains_the_actual_drift_normalization]
  linarith

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates.SharpKTwoTime

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- Interchange for the actual path gradient, not for an unrelated finite-difference velocity. -/
def VarianceDerivativeInterchangeCalculation {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real -> Real) (resolution : Real) : Prop :=
  HasDerivAt (fun selected => ∫ initial, field initial selected ^ 2 ∂law)
    (2 * ∫ initial, field initial resolution * gradient initial resolution ∂law) resolution

theorem the_actual_variance_normalized_gaussian_ensemble_has_unit_second_moment_derivative
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real -> Real)
    (meanScale coherenceScale : Real -> Real)
    (realizes : GaussianGradientFieldOnPositiveResolution law field gradient meanScale coherenceScale)
    (resolution : Real) (positive : 0 < resolution) :
    HasDerivAt (fun selected => ∫ initial, field initial selected ^ 2 ∂law) 1 resolution := by
  apply (hasDerivAt_id resolution).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds positive] with selected selectedPositive
  have moments := the_source_second_moments_are_actual_gaussian_ensemble_integrals
    law (fun initial => field initial selected) (fun initial => gradient initial selected)
      selected.toNNReal (residualVarianceFromScales selected.toNNReal (coherenceScale selected))
      (1 / meanScale selected) (realizes.1 selected selectedPositive)
  simpa only [Real.coe_toNNReal _ selectedPositive.le] using moments.1

theorem differentiating_the_same_gaussian_variance_fixes_the_smooth_mean_scale
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real -> Real)
    (meanScale coherenceScale : Real -> Real)
    (realizes : GaussianGradientFieldOnPositiveResolution law field gradient meanScale coherenceScale)
    (resolution : Real) (positive : 0 < resolution)
    (calculation : VarianceDerivativeInterchangeCalculation law field gradient resolution) :
    meanScale resolution = 2 * resolution := by
  have unitDerivative := the_actual_variance_normalized_gaussian_ensemble_has_unit_second_moment_derivative
    law field gradient meanScale coherenceScale realizes resolution positive
  have moments := the_source_second_moments_are_actual_gaussian_ensemble_integrals
    law (fun initial => field initial resolution) (fun initial => gradient initial resolution)
      resolution.toNNReal (residualVarianceFromScales resolution.toNNReal (coherenceScale resolution))
      (1 / meanScale resolution) (realizes.1 resolution positive)
  have derivative := unitDerivative.unique calculation
  rw [moments.2.1, Real.coe_toNNReal _ positive.le] at derivative
  have nonzero : meanScale resolution ≠ 0 := by
    intro zero
    simp [zero] at derivative
  field_simp at derivative
  linarith

namespace RotatingGaussian

open ResolutionPrediction.GaussianFilter

theorem the_smooth_gaussian_control_realizes_the_variance_derivative_interchange
    (resolution : Real) (positive : 0 < resolution) :
    VarianceDerivativeInterchangeCalculation law
      (fun initial selected => rotatingField selected initial)
      (fun initial selected => rotatingGradient selected initial) resolution := by
  have unitDerivative := the_actual_variance_normalized_gaussian_ensemble_has_unit_second_moment_derivative
    law (fun initial selected => rotatingField selected initial) (fun initial selected => rotatingGradient selected initial)
      (fun selected => 2 * selected) (fun _ => 1)
      the_smooth_control_realizes_a_variance_normalized_gaussian_gradient_field resolution positive
  have moments := the_source_second_moments_are_actual_gaussian_ensemble_integrals law
    (rotatingField resolution) (rotatingGradient resolution) resolution.toNNReal resolution.toNNReal (1 / (2 * resolution))
      (the_smooth_control_realizes_the_same_field_and_gradient_law resolution positive.le)
  unfold VarianceDerivativeInterchangeCalculation
  have derivative : 2 * (∫ initial, rotatingField resolution initial * rotatingGradient resolution initial ∂law) = 1 := by
    rw [moments.2.1, Real.coe_toNNReal _ positive.le]
    field_simp
  rw [derivative]
  exact unitDerivative

end RotatingGaussian

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

/- The selected path and ensemble calculations share one field, law, and readout. -/
namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

noncomputable section

open MeasureTheory ProbabilityTheory CrossingPoints ContinuousCounts
open scoped ENNReal NNReal ProbabilityTheory Topology

theorem the_same_continuous_gaussian_ensemble_supplies_counts_rates_and_coherence
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real -> Real)
    (meanScale coherenceScale firstRate : Real -> Real) (readout : CorrelatedFilterCrossingReadout)
    (initial : Sample) (clock : Nat -> Real) (steps : Nat)
    (variancePositive : 0 < readout.varianceValue)
    (coherencePositive : 0 < coherenceScale readout.varianceValue)
    (gaussian : GaussianGradientFieldOnPositiveResolution law field gradient meanScale coherenceScale)
    (regular : ∀ᵐ state ∂law, RegularBarrierPath (field state) readout.collapseBarrierValue)
    (selectedRegular : RegularBarrierPath (field initial) readout.collapseBarrierValue)
    (countReadout : RealizesContinuousCountReadoutAt (field initial) readout)
    (resolves : ResolvesContinuousCrossingsOn (field initial) readout.collapseBarrierValue clock steps)
    (sameResolution : clock steps = readout.varianceValue)
    (windowCalculation : GaussianCrossingWindowCalculation law field gradient
      meanScale coherenceScale readout.collapseBarrierValue)
    (halfMomentCalculation : LowerGaussianHalfMomentCalculation
      (readout.collapseBarrierValue / meanScale readout.varianceValue)
      (residualVarianceFromScales readout.varianceValue.toNNReal (coherenceScale readout.varianceValue)))
    (varianceCalculation : VarianceDerivativeInterchangeCalculation law field gradient readout.varianceValue)
    (upMeasurable : AEMeasurable (fun state => upMeasure (field state) readout.collapseBarrierValue) law)
    (downMeasurable : AEMeasurable (fun state => downMeasure (field state) readout.collapseBarrierValue) law)
    (upRateMeasurable : Measurable (upIntensity meanScale coherenceScale readout.collapseBarrierValue))
    (downRateMeasurable : Measurable (downIntensity meanScale coherenceScale readout.collapseBarrierValue))
    (firstRealizes : RealizesMeanIntensity law
      (fun state => firstMeasure (field state) readout.collapseBarrierValue) firstRate)
    (firstContinuous : ContinuousAt firstRate readout.varianceValue)
    (upContinuous : ContinuousAt (upIntensity meanScale coherenceScale readout.collapseBarrierValue)
      readout.varianceValue)
    (rateReadout : RealizesRateReadoutAt
      (upIntensity meanScale coherenceScale readout.collapseBarrierValue)
      (downIntensity meanScale coherenceScale readout.collapseBarrierValue) firstRate readout) :
    readout.EquationThreeTwelveCrossingCountsAt ∧ readout.FirstUpcrossingIndicatorAt ∧
      readout.FirstCrossingCountBoundsAt ∧
      EquationThreeFourteenAt readout (meanScale readout.varianceValue) (coherenceScale readout.varianceValue) ∧
      readout.FirstCrossingRateBoundAt ∧
      EquationThreeFifteenDispersionAt law (fun state => field state readout.varianceValue)
        (fun state => gradient state readout.varianceValue) (coherenceScale readout.varianceValue) ∧
      meanScale readout.varianceValue = 2 * readout.varianceValue := by
  have counts := actual_continuous_counts_supply_the_source_integer_contracts_on_a_resolving_mesh
    (field initial) clock steps readout selectedRegular.1 countReadout resolves sameResolution
  have meanScaleValue := differentiating_the_same_gaussian_variance_fixes_the_smooth_mean_scale
    law field gradient meanScale coherenceScale gaussian readout.varianceValue variancePositive varianceCalculation
  have meanPositive : 0 < meanScale readout.varianceValue := by
    rw [meanScaleValue]
    positivity
  have rates := actual_gaussian_calculations_supply_source_rates_and_the_first_crossing_bound
    law field gradient meanScale coherenceScale firstRate readout variancePositive meanPositive coherencePositive
      gaussian regular windowCalculation halfMomentCalculation upMeasurable downMeasurable
      upRateMeasurable downRateMeasurable firstRealizes firstContinuous upContinuous rateReadout
  have dispersion := the_actual_gaussian_second_moments_supply_the_source_residual_dispersion law
    (fun state => field state readout.varianceValue) (fun state => gradient state readout.varianceValue)
      readout.varianceValue.toNNReal (meanScale readout.varianceValue) (coherenceScale readout.varianceValue)
      (Real.toNNReal_pos.mpr variancePositive) coherencePositive (gaussian.1 readout.varianceValue variancePositive)
  exact ⟨counts.1, counts.2.1, counts.2.2, rates.1, rates.2, dispersion, meanScaleValue⟩

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-- Literal residual definition immediately following original (3.15b). -/
def printedGradientResidual {Sample : Type*}
    (field gradient : Sample -> Real) (meanScale : Real) : Sample -> Real :=
  fun initial => gradient initial + (1 / meanScale) * field initial

theorem the_literal_signed_scale_recovers_the_actual_independent_residual
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field gradient : Sample -> Real)
    (fieldVariance residualVariance : NNReal) (drift meanScale : Real)
    (positive : 0 < fieldVariance)
    (realizes : RealizesGaussianGradientAt law field gradient fieldVariance residualVariance drift)
    (printed : PrintedSignedMeanScaleAt law field gradient meanScale) :
    printedGradientResidual field gradient meanScale = gradientResidual field gradient drift ∧
      HasLaw (printedGradientResidual field gradient meanScale) (gaussianReal 0 residualVariance) law ∧
      IndepFun (printedGradientResidual field gradient meanScale) field law := by
  have moments := the_source_second_moments_are_actual_gaussian_ensemble_integrals
    law field gradient fieldVariance residualVariance drift realizes
  have nonzero : (fieldVariance : Real) ≠ 0 := by exact_mod_cast positive.ne'
  unfold PrintedSignedMeanScaleAt at printed
  rw [moments.1, moments.2.1, mul_div_cancel_right₀ _ nonzero] at printed
  have same : printedGradientResidual field gradient meanScale = gradientResidual field gradient drift := by
    funext initial
    unfold printedGradientResidual gradientResidual
    rw [printed]
    ring
  refine ⟨same, ?_, ?_⟩
  · rw [same]
    exact realizes.2.2.2.1
  · rw [same]
    exact realizes.2.2.2.2

namespace RotatingGaussian

open ResolutionPrediction.GaussianFilter

theorem the_positive_scale_printed_residual_is_not_independent_of_the_field :
    RealizesGaussianGradientAt law (rotatingField 1) (rotatingGradient 1)
        (1 : Real).toNNReal (1 : Real).toNNReal (1 / (2 * 1)) ∧
      cov[rotatingField 1, printedGradientResidual (rotatingField 1) (rotatingGradient 1) 2; law] = 1 ∧
      ¬IndepFun (printedGradientResidual (rotatingField 1) (rotatingGradient 1) 2) (rotatingField 1) law := by
  have realizes := the_smooth_control_realizes_the_same_field_and_gradient_law 1 (by norm_num)
  letI : IsProbabilityMeasure law := realizes.2.2.1.isProbabilityMeasure
  have fieldL2 := realizes.2.2.1.hasGaussianLaw.memLp_two
  have gradientL2 := a_realized_gaussian_gradient_has_a_finite_second_moment law
    (rotatingField 1) (rotatingGradient 1) (1 : Real).toNNReal (1 : Real).toNNReal (1 / (2 * 1)) realizes
  have residualL2 : MemLp (printedGradientResidual (rotatingField 1) (rotatingGradient 1) 2) 2 law :=
    gradientL2.add (fieldL2.const_mul (1 / 2))
  have covariance : cov[rotatingField 1,
      printedGradientResidual (rotatingField 1) (rotatingGradient 1) 2; law] = 1 := by
    change cov[rotatingField 1, rotatingGradient 1 + (fun initial => (1 / 2) * rotatingField 1 initial); law] = 1
    rw [covariance_add_right fieldL2 gradientL2 (fieldL2.const_mul (1 / 2)), covariance_const_mul_right,
      the_smooth_field_gradient_covariance_is_one_half 1 (by norm_num),
      covariance_self realizes.2.2.1.aemeasurable, realizes.2.2.1.variance_eq, variance_id_gaussianReal]
    norm_num
  refine ⟨realizes, covariance, ?_⟩
  intro independent
  have zero := independent.symm.covariance_eq_zero fieldL2 residualL2
  rw [covariance] at zero
  norm_num at zero

end RotatingGaussian

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates.SharpKReflection

noncomputable section

open MeasureTheory ProbabilityTheory Filter FirstPassage
open scoped ProbabilityTheory Topology

def absorbedFraction {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field : Real -> Sample -> Real) (barrier resolution : Real) : Real :=
  law.real (crossedBy field (Set.Ici 0) barrier resolution)

/-- Original pp. 445-447: actual first-hit reflections and separate law preservation nearby. -/
def ReflectedGaussianFamilyNear {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field : Real -> Sample -> Real) (barrier resolution : Real) : Prop :=
  ∀ᶠ selected in nhds resolution,
    0 < selected ∧ Measurable (field selected) ∧
      MeasurableSet (crossedBy field (Set.Ici 0) barrier selected) ∧
      HasLaw (field selected) (gaussianReal 0 selected.toNNReal) law ∧
      ∃ (firstHit : Sample -> Real) (reflection : Sample -> Sample),
        (∀ᵐ initial ∂law,
          ReflectsAfterFirstHitAt field (Set.Ici 0) barrier selected firstHit reflection initial) ∧
        MeasurePreserving reflection law law

theorem actual_law_preserving_reflections_double_the_gaussian_absorption_family_nearby
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (field : Real -> Sample -> Real) (barrier resolution : Real)
    (family : ReflectedGaussianFamilyNear law field barrier resolution) :
    absorbedFraction law field barrier =ᶠ[nhds resolution]
      fun selected => 2 * SharpKTwoTime.gaussianTailFraction barrier selected := by
  filter_upwards [family] with selected data
  rcases data with ⟨positive, measurable, crossedMeasurable, gaussian, firstHit, reflection, reflects, preserves⟩
  have doubled := law_preserving_path_reflection_doubles_the_actual_gaussian_tail field law normalized
    (Set.Ici 0) barrier selected positive.le firstHit reflection measurable crossedMeasurable
      selected.toNNReal (Real.toNNReal_pos.mpr positive).ne' gaussian reflects preserves
  have tail : law.real {initial | barrier ≤ field selected initial} =
      (gaussianReal 0 selected.toNNReal).real (Set.Ici barrier) := by
    rw [← gaussian.map_eq]
    change (law {initial | barrier ≤ field selected initial}).toReal =
      ((law.map (field selected)) (Set.Ici barrier)).toReal
    rw [Measure.map_apply measurable measurableSet_Ici]
    rfl
  rw [tail] at doubled
  exact doubled

theorem reflection_doubling_and_gaussian_tail_calculus_give_the_actual_first_passage_rate
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (field : Real -> Sample -> Real) (barrier resolution : Real)
    (family : ReflectedGaussianFamilyNear law field barrier resolution)
    (calculation : SharpKTwoTime.GaussianTailDerivativeCalculation barrier resolution) :
    HasDerivAt (absorbedFraction law field barrier)
      (gaussianPDFReal 0 resolution.toNNReal barrier * (barrier / resolution)) resolution := by
  have doubled := actual_law_preserving_reflections_double_the_gaussian_absorption_family_nearby
    law normalized field barrier resolution family
  have derivative := (calculation.const_mul 2).congr_of_eventuallyEq doubled
  convert derivative using 1
  ring

theorem the_reflected_first_passage_rate_has_the_source_sharp_k_mean_scale_normalization
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (field : Real -> Sample -> Real) (barrier resolution : Real)
    (family : ReflectedGaussianFamilyNear law field barrier resolution)
    (calculation : SharpKTwoTime.GaussianTailDerivativeCalculation barrier resolution) :
    HasDerivAt (absorbedFraction law field barrier)
      (sourceNetRate resolution.toNNReal resolution barrier) resolution := by
  have derivative := reflection_doubling_and_gaussian_tail_calculus_give_the_actual_first_passage_rate
    law normalized field barrier resolution family calculation
  convert derivative using 1
  rw [the_gaussian_density_expression_has_the_source_variance_rescaling]
  unfold sourceNetRate normalizedBarrier
  ring

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.GaussianCrossingRates.SharpKReflection

/-!
## Actual Surviving Histories

Original p. 447, equation (3.10), restricts every preceding field value before
reading the next endpoint. A later restriction tests survival through that
endpoint. The joint-density interface excludes the fixed zero-resolution
baseline. Conditional prediction uses actual laws and all integrable queries,
not two arbitrary values of conditional versions on null histories.

The finite Gaussian-filter control below reuses the same two initial bands
at every resolution. It is a constructed logical test, not an author
numerical result or a construction of the full cosmological field.
-/

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

noncomputable section

open MeasureTheory ProbabilityTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction
open scoped ProbabilityTheory

variable {Sample : Type*} [MeasurableSpace Sample]

def survivedBefore (field : Nat -> Sample -> Real) (barrier : Real) (step : Nat) : Set Sample :=
  {initial | ∀ earlier < step, field earlier initial < barrier}

def propagatedSurvivorLaw (field : Nat -> Sample -> Real) (law : Measure Sample)
    (barrier : Real) (step : Nat) : Measure Real :=
  (law.restrict (survivedBefore field barrier step)).map (field step)

def conditionedSurvivorLaw (field : Nat -> Sample -> Real) (law : Measure Sample)
    (barrier : Real) (current : Nat) : Measure Sample :=
  law[|survivedBefore field barrier (current + 1)]

def observedPrefix (field : Nat -> Sample -> Real) (step : Nat) (initial : Sample) :
    Fin (step + 1) -> Real := fun index => field index.val initial

def finiteHistoryLaw (field : Nat -> Sample -> Real) (law : Measure Sample)
    (step : Nat) : Measure (Fin (step + 1) -> Real) :=
  law.map (observedPrefix field step)

def survivingEndpointRegion (barrier : Real) (step : Nat) (values : Set Real) :
    Set (Fin (step + 1) -> Real) :=
  {record | (∀ earlier : Fin step, record earlier.castSucc < barrier) ∧
    record (Fin.last step) ∈ values}

omit [MeasurableSpace Sample] in
theorem no_step_has_yet_been_removed_before_the_initial_observation
    (field : Nat -> Sample -> Real) (barrier : Real) :
    survivedBefore field barrier 0 = Set.univ := by
  ext initial
  simp [survivedBefore]

omit [MeasurableSpace Sample] in
theorem surviving_one_more_step_tests_the_new_field_value
    (field : Nat -> Sample -> Real) (barrier : Real) (step : Nat) :
    survivedBefore field barrier (step + 1) =
      survivedBefore field barrier step ∩ {initial | field step initial < barrier} := by
  ext initial
  constructor
  · intro survives
    exact ⟨fun earlier before => survives earlier (by omega), survives step (by omega)⟩
  · rintro ⟨survives, below⟩ earlier before
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with old | same
    · exact survives earlier old
    · simpa [same] using below

theorem the_pre_step_survival_event_is_measurable
    (field : Nat -> Sample -> Real) (barrier : Real) (step : Nat)
    (measurable : ∀ index, Measurable (field index)) :
    MeasurableSet (survivedBefore field barrier step) := by
  simp only [survivedBefore, Set.setOf_forall]
  exact MeasurableSet.iInter fun index => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable index) measurable_const

theorem the_observed_prefix_is_the_actual_measurable_history
    (field : Nat -> Sample -> Real) (step : Nat)
    (measurable : ∀ index, Measurable (field index)) :
    Measurable (observedPrefix field step) :=
  measurable_pi_iff.mpr fun index => measurable index.val

theorem the_surviving_history_region_is_measurable
    (barrier : Real) (step : Nat) (values : Set Real) (measurable : MeasurableSet values) :
    MeasurableSet (survivingEndpointRegion barrier step values) := by
  have earlier : MeasurableSet {record : Fin (step + 1) -> Real |
      ∀ index : Fin step, record index.castSucc < barrier} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun index =>
      measurableSet_lt (measurable_pi_apply index.castSucc) measurable_const
  exact earlier.inter ((measurable_pi_apply (Fin.last step)) measurable)

omit [MeasurableSpace Sample] in
theorem the_joint_history_region_retains_every_preceding_survival_test
    (field : Nat -> Sample -> Real) (barrier : Real) (step : Nat)
    (values : Set Real) (initial : Sample) :
    observedPrefix field step initial ∈ survivingEndpointRegion barrier step values ↔
      initial ∈ survivedBefore field barrier step ∧ field step initial ∈ values := by
  constructor
  · rintro ⟨earlier, current⟩
    exact ⟨fun index before => earlier ⟨index, before⟩, current⟩
  · rintro ⟨earlier, current⟩
    exact ⟨fun index => earlier index.val index.isLt, current⟩

theorem the_pre_step_law_retains_the_actual_observed_prefix
    (field : Nat -> Sample -> Real) (law : Measure Sample) (barrier : Real) (step : Nat)
    (measurable : ∀ index, Measurable (field index))
    (values : Set Real) (valuesMeasurable : MeasurableSet values) :
    propagatedSurvivorLaw field law barrier step values =
      finiteHistoryLaw field law step (survivingEndpointRegion barrier step values) := by
  rw [propagatedSurvivorLaw, Measure.map_apply (measurable step) valuesMeasurable,
    Measure.restrict_apply ((measurable step) valuesMeasurable), finiteHistoryLaw,
    Measure.map_apply (the_observed_prefix_is_the_actual_measurable_history field step measurable)
      (the_surviving_history_region_is_measurable barrier step values valuesMeasurable)]
  congr 1
  ext initial
  rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
    the_joint_history_region_retains_every_preceding_survival_test]
  exact and_comm

theorem the_pre_step_law_has_the_actual_remaining_mass
    (field : Nat -> Sample -> Real) (law : Measure Sample) (barrier : Real) (step : Nat)
    (measurable : Measurable (field step)) :
    propagatedSurvivorLaw field law barrier step Set.univ =
      law (survivedBefore field barrier step) := by
  rw [propagatedSurvivorLaw, Measure.map_apply measurable MeasurableSet.univ]
  simp

theorem killing_at_the_current_step_restricts_the_propagated_law
    (field : Nat -> Sample -> Real) (law : Measure Sample) (barrier : Real) (step : Nat)
    (measurable : ∀ index, Measurable (field index)) :
    (law.restrict (survivedBefore field barrier (step + 1))).map (field step) =
      (propagatedSurvivorLaw field law barrier step).restrict (Set.Iio barrier) := by
  apply Measure.ext
  intro values valuesMeasurable
  rw [Measure.map_apply (measurable step) valuesMeasurable,
    Measure.restrict_apply ((measurable step) valuesMeasurable),
    Measure.restrict_apply valuesMeasurable,
    propagatedSurvivorLaw, Measure.map_apply (measurable step) (valuesMeasurable.inter measurableSet_Iio),
    Measure.restrict_apply ((measurable step) (valuesMeasurable.inter measurableSet_Iio)),
    surviving_one_more_step_tests_the_new_field_value]
  congr 1
  ext initial
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Iio]
  tauto

omit [MeasurableSpace Sample] in
theorem pre_step_survival_and_the_existing_through_step_event_agree
    (field : Nat -> Sample -> Real) (barrier : Real) (current : Nat) :
    survivedBefore field barrier (current + 1) =
      FirstPassage.survivedThrough field Set.univ barrier current := by
  ext initial
  simp only [survivedBefore, FirstPassage.survivedThrough, Set.mem_setOf_eq,
    Set.mem_univ, true_implies, Nat.lt_succ_iff]

theorem the_existing_killed_law_is_the_after_step_restriction
    (field : Nat -> Sample -> Real) (law : Measure Sample) (barrier : Real) (current : Nat)
    (measurable : ∀ index, Measurable (field index)) :
    FirstPassage.survivingLaw field law Set.univ barrier current =
      (propagatedSurvivorLaw field law barrier current).restrict (Set.Iio barrier) := by
  unfold FirstPassage.survivingLaw
  rw [← pre_step_survival_and_the_existing_through_step_event_agree]
  exact killing_at_the_current_step_restricts_the_propagated_law field law barrier current measurable

theorem positive_surviving_mass_gives_an_actual_conditional_probability_law
    (field : Nat -> Sample -> Real) (law : Measure Sample) [IsProbabilityMeasure law]
    (barrier : Real) (current : Nat)
    (nonzero : law (survivedBefore field barrier (current + 1)) ≠ 0) :
    IsProbabilityMeasure (conditionedSurvivorLaw field law barrier current) :=
  cond_isProbabilityMeasure nonzero

theorem survivor_conditioning_preserves_null_events
    (field : Nat -> Sample -> Real) (law : Measure Sample) (barrier : Real) (current : Nat) :
    conditionedSurvivorLaw field law barrier current ≪ law :=
  cond_absolutelyContinuous

theorem an_integrable_query_remains_integrable_after_positive_survival_conditioning
    (field : Nat -> Sample -> Real) (law : Measure Sample) (barrier : Real) (current : Nat)
    (query : Sample -> Real) (integrable : Integrable query law)
    (nonzero : law (survivedBefore field barrier (current + 1)) ≠ 0) :
    Integrable query (conditionedSurvivorLaw field law barrier current) :=
  integrable.restrict.smul_measure (ENNReal.inv_ne_top.mpr nonzero)

def CurrentStateSufficesAfterSurvivalAt (field : Nat -> Sample -> Real)
    (law : Measure Sample) (barrier : Real) (current future : Nat) : Prop :=
  ∀ query : Real -> Real, Measurable query ->
    Integrable (query ∘ field future) (conditionedSurvivorLaw field law barrier current) ->
    (conditionedSurvivorLaw field law barrier current)[query ∘ field future |
      pastInformation field Set.univ current] =ᵐ[conditionedSurvivorLaw field law barrier current]
    (conditionedSurvivorLaw field law barrier current)[query ∘ field future |
      currentInformation field current]

def NoMeasurableCurrentRecovery (law : Measure Sample) (current future : Sample -> Real) : Prop :=
  ∀ recovery : Real -> Real, Measurable recovery ->
    law {initial | future initial = recovery (current initial)} = 0

theorem an_actual_past_known_future_with_no_current_recovery_has_survival_history_dependence
    (field : Nat -> Sample -> Real) (law : Measure Sample) [IsProbabilityMeasure law]
    (barrier : Real) (current future : Nat)
    (measurable : ∀ index, Measurable (field index))
    (nonzero : law (survivedBefore field barrier (current + 1)) ≠ 0)
    (integrable : Integrable (field future) law)
    (pastKnows : StronglyMeasurable[pastInformation field Set.univ current] (field future))
    (noRecovery : NoMeasurableCurrentRecovery law (field current) (field future)) :
    ¬CurrentStateSufficesAfterSurvivalAt field law barrier current future := by
  let selected := conditionedSurvivorLaw field law barrier current
  letI : IsProbabilityMeasure selected :=
    positive_surviving_mass_gives_an_actual_conditional_probability_law field law barrier current nonzero
  have moment : Integrable (field future) selected :=
    an_integrable_query_remains_integrable_after_positive_survival_conditioning
      field law barrier current (field future) integrable nonzero
  intro predicts
  have same := predicts id measurable_id moment
  change selected[field future | pastInformation field Set.univ current] =ᵐ[selected]
    selected[field future | currentInformation field current] at same
  rw [condExp_of_stronglyMeasurable
    (measurable_observations_give_a_valid_past_information_algebra field Set.univ
      (fun index _ => measurable index) current) pastKnows moment] at same
  obtain ⟨recovery, recoveryMeasurable, recovers⟩ :=
    (stronglyMeasurable_condExp (μ := selected) (m := currentInformation field current)
      (f := field future)).exists_eq_measurable_comp
  have null := noRecovery recovery recoveryMeasurable.measurable
  have selectedNull : selected {initial | field future initial = recovery (field current initial)} = 0 :=
    survivor_conditioning_preserves_null_events field law barrier current null
  rw [recovers] at same
  have full : ∀ᵐ initial ∂selected, field future initial = recovery (field current initial) := same
  have impossible := measure_eq_zero_iff_ae_notMem.mp selectedNull
  have conflict : ∀ᵐ initial ∂selected, False := by
    filter_upwards [full, impossible] with initial equal different
    exact different equal
  obtain ⟨_, contradiction⟩ := conflict.exists
  exact contradiction

theorem both_conditional_predictions_preserve_the_same_surviving_ensemble_average
    (field : Nat -> Sample -> Real) (law : Measure Sample) [IsProbabilityMeasure law]
    (barrier : Real) (current future : Nat)
    (measurable : ∀ index, Measurable (field index))
    (nonzero : law (survivedBefore field barrier (current + 1)) ≠ 0)
    (query : Real -> Real) (_queryMeasurable : Measurable query)
    (_queryIntegrable : Integrable (query ∘ field future)
      (conditionedSurvivorLaw field law barrier current)) :
    (∫ initial, (conditionedSurvivorLaw field law barrier current)[query ∘ field future |
      pastInformation field Set.univ current] initial ∂conditionedSurvivorLaw field law barrier current) =
    ∫ initial, (conditionedSurvivorLaw field law barrier current)[query ∘ field future |
      currentInformation field current] initial ∂conditionedSurvivorLaw field law barrier current := by
  letI := positive_surviving_mass_gives_an_actual_conditional_probability_law field law barrier current nonzero
  rw [integral_condExp (measurable_observations_give_a_valid_past_information_algebra
      field Set.univ (fun index _ => measurable index) current)]
  exact (integral_condExp (show currentInformation field current ≤ (inferInstance : MeasurableSpace Sample) from
    (measurable current).comap_le)).symm

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

noncomputable section

open MeasureTheory ProbabilityTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction
open scoped ProbabilityTheory

theorem a_nonatomic_independent_residual_prevents_every_current_state_reconstruction
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (current residual future : Sample -> Real)
    (currentLaw residualLaw : Measure Real) [SFinite currentLaw] [SFinite residualLaw] [NoAtoms residualLaw]
    (currentMeasurable : Measurable current) (residualMeasurable : Measurable residual)
    (joint : HasLaw (fun initial => (current initial, residual initial)) (currentLaw.prod residualLaw) law)
    (drift : Real) (reconstructs : ∀ initial, future initial = drift * current initial + residual initial) :
    NoMeasurableCurrentRecovery law current future := by
  intro recovery recoveryMeasurable
  let graph : Set (Real × Real) := {pair | pair.2 = recovery pair.1 - drift * pair.1}
  have graphMeasurable : MeasurableSet graph :=
    measurableSet_eq_fun measurable_snd
      ((recoveryMeasurable.comp measurable_fst).sub (measurable_fst.const_mul drift))
  have event : {initial | future initial = recovery (current initial)} =
      (fun initial => (current initial, residual initial)) ⁻¹' graph := by
    ext initial
    change future initial = recovery (current initial) ↔
      residual initial = recovery (current initial) - drift * current initial
    rw [reconstructs]
    constructor <;> intro equation <;> linarith
  rw [event, ← Measure.map_apply (currentMeasurable.prodMk residualMeasurable) graphMeasurable,
    joint.map_eq, Measure.prod_apply graphMeasurable]
  change (∫⁻ value, residualLaw {recovery value - drift * value} ∂currentLaw) = 0
  simp

namespace GaussianSurvivors

open ResolutionPrediction.GaussianFilter

local instance : IsProbabilityMeasure law := by
  unfold law ResolutionPrediction.FiniteSharpKBands.initialLaw
  infer_instance

def filterResolution : Nat -> Real
  | 0 => 0
  | 1 => 1 / 4
  | 2 => 1 / 2
  | _ => 1

def sampledFilter (step : Nat) : (Fin 2 -> Real) -> Real :=
  gaussianFilteredField (filterResolution step)

theorem every_sampled_filter_observation_has_its_actual_gaussian_law (step : Nat) :
    HasLaw (sampledFilter step)
      (gaussianReal 0 ((filterResolution step) ^ 2 + (filterResolution step) ^ 4).toNNReal) law :=
  each_filtered_one_point_law_is_the_actual_gaussian (filterResolution step)

theorem every_sampled_filter_observation_is_measurable (step : Nat) :
    Measurable (sampledFilter step) := by
  unfold sampledFilter gaussianFilteredField linearReadout
  fun_prop

theorem the_current_and_innovation_have_their_actual_product_gaussian_law :
    HasLaw (fun initial => (sampledFilter 2 initial, innovation initial))
      ((gaussianReal 0 (5 / 16)).prod (gaussianReal 0 (1 / 5))) law := by
  have currentLaw : HasLaw (sampledFilter 2) (gaussianReal 0 (5 / 16)) law := by
    have variance : ((1 / 2 : Real) ^ 2 + (1 / 2 : Real) ^ 4).toNNReal = (5 / 16 : NNReal) := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity)]
      norm_num
    have gaussian := each_filtered_one_point_law_is_the_actual_gaussian (1 / 2)
    rw [variance] at gaussian
    exact gaussian
  have residualLaw : HasLaw innovation (gaussianReal 0 (1 / 5)) law := by
    rw [the_actual_prediction_residual_retains_the_orthogonal_band_combination]
    have variance : ((-1 / 5 : Real) ^ 2 + (2 / 5 : Real) ^ 2).toNNReal = (1 / 5 : NNReal) := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity)]
      norm_num
    have gaussian := GaussianCrossingRates.TwoBandLaws.every_linear_readout_has_its_exact_gaussian_law
      (-1 / 5) (2 / 5)
    rwa [variance] at gaussian
  refine ⟨((every_sampled_filter_observation_is_measurable 2).prodMk
    (show Measurable innovation by
      rw [the_actual_prediction_residual_retains_the_orthogonal_band_combination]
      unfold linearReadout
      fun_prop)).aemeasurable, ?_⟩
  have product := (indepFun_iff_map_prod_eq_prod_map_map currentLaw.aemeasurable residualLaw.aemeasurable).mp
    the_gaussian_residual_is_independent_of_the_whole_present_state.symm
  rw [currentLaw.map_eq, residualLaw.map_eq] at product
  exact product

theorem the_actual_filter_future_has_no_measurable_reconstruction_from_the_current_field :
    NoMeasurableCurrentRecovery law (sampledFilter 2) (sampledFilter 3) := by
  letI := noAtoms_gaussianReal (μ := 0) (by norm_num : (1 / 5 : NNReal) ≠ 0)
  refine a_nonatomic_independent_residual_prevents_every_current_state_reconstruction
    law (sampledFilter 2) innovation (sampledFilter 3)
      (gaussianReal 0 (5 / 16)) (gaussianReal 0 (1 / 5))
      (every_sampled_filter_observation_is_measurable 2) ?_
      the_current_and_innovation_have_their_actual_product_gaussian_law (12 / 5) ?_
  · rw [the_actual_prediction_residual_retains_the_orthogonal_band_combination]
    unfold linearReadout
    fun_prop
  · intro initial
    change gaussianFilteredField 1 initial =
      (12 / 5 : Real) * gaussianFilteredField (1 / 2) initial + innovation initial
    simp only [innovation, Pi.sub_apply]
    ring

theorem a_positive_gaussian_rectangle_survives_the_entire_selected_past :
    0 < law (survivedBefore sampledFilter 1 3) := by
  let rectangle : Set (Fin 2 -> Real) := Set.univ.pi (fun _ => Set.Ioo (-1) 0)
  have inside : rectangle ⊆ survivedBefore sampledFilter 1 3 := by
    intro initial selected earlier before
    have first := selected 0 (Set.mem_univ _)
    have second := selected 1 (Set.mem_univ _)
    change -1 < initial 0 ∧ initial 0 < 0 at first
    change -1 < initial 1 ∧ initial 1 < 0 at second
    interval_cases earlier
    · norm_num [sampledFilter, filterResolution, gaussianFilteredField, linearReadout]
    · change (1 / 4 : Real) * initial 0 + (1 / 4 : Real) ^ 2 * initial 1 < 1
      linarith
    · change (1 / 2 : Real) * initial 0 + (1 / 2 : Real) ^ 2 * initial 1 < 1
      linarith
  have intervalPositive : 0 < (gaussianReal 0 1) (Set.Ioo (-1) 0) := by
    apply (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)).pos_mono
    exact isOpen_Ioo.measure_pos volume ⟨-(1 / 2 : Real), by norm_num⟩
  have rectanglePositive : 0 < law rectangle := by
    change 0 < (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) (Set.univ.pi (fun _ => Set.Ioo (-1) 0))
    rw [Measure.pi_pi, Fin.prod_univ_two]
    exact ENNReal.mul_pos intervalPositive.ne' intervalPositive.ne'
  exact rectanglePositive.trans_le (measure_mono inside)

theorem the_full_surviving_past_still_recovers_the_actual_future_field :
    StronglyMeasurable[pastInformation sampledFilter Set.univ 2] (sampledFilter 3) := by
  have earlier := a_measurable_query_of_an_earlier_state_is_known_from_the_past
    sampledFilter Set.univ 1 2 (Set.mem_univ _) (by norm_num) id measurable_id
  have current := a_measurable_query_of_an_earlier_state_is_known_from_the_past
    sampledFilter Set.univ 2 2 (Set.mem_univ _) le_rfl id measurable_id
  have identity : sampledFilter 3 = fun initial => -8 * sampledFilter 1 initial + 6 * sampledFilter 2 initial := by
    funext initial
    exact the_two_band_past_recovers_the_future initial
  rw [identity]
  exact (earlier.const_mul (-8)).add (current.const_mul 6)

theorem the_actual_gaussian_filter_retains_history_dependence_after_survival_conditioning :
    IsProbabilityMeasure (conditionedSurvivorLaw sampledFilter law 1 2) ∧
      ¬CurrentStateSufficesAfterSurvivalAt sampledFilter law 1 2 3 := by
  have nonzero := a_positive_gaussian_rectangle_survives_the_entire_selected_past.ne'
  refine ⟨positive_surviving_mass_gives_an_actual_conditional_probability_law sampledFilter law 1 2 nonzero, ?_⟩
  apply an_actual_past_known_future_with_no_current_recovery_has_survival_history_dependence
    sampledFilter law 1 2 3 every_sampled_filter_observation_is_measurable nonzero
      (every_sampled_filter_observation_has_its_actual_gaussian_law 3).hasGaussianLaw.integrable
      the_full_surviving_past_still_recovers_the_actual_future_field
      the_actual_filter_future_has_no_measurable_reconstruction_from_the_current_field

end GaussianSurvivors

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

noncomputable section

open MeasureTheory ProbabilityTheory

variable {Sample : Type*} [MeasurableSpace Sample]

/-- Original (3.10) integrates F_1,...,F_n, not the fixed zero-resolution baseline. -/
def positiveResolutionPrefix (field : Nat -> Sample -> Real) (preceding : Nat) (initial : Sample) :
    Fin (preceding + 1) -> Real := fun index => field (index.val + 1) initial

def positiveResolutionHistoryLaw (field : Nat -> Sample -> Real) (law : Measure Sample)
    (preceding : Nat) : Measure (Fin (preceding + 1) -> Real) :=
  law.map (positiveResolutionPrefix field preceding)

def RealizesPositiveHistoryDensity (field : Nat -> Sample -> Real) (law : Measure Sample)
    (preceding : Nat) (density : (Fin (preceding + 1) -> Real) -> ENNReal) : Prop :=
  Measurable density ∧ positiveResolutionHistoryLaw field law preceding = volume.withDensity density

theorem the_positive_resolution_prefix_is_measurable
    (field : Nat -> Sample -> Real) (preceding : Nat)
    (measurable : ∀ index, Measurable (field index)) :
    Measurable (positiveResolutionPrefix field preceding) :=
  measurable_pi_iff.mpr fun index => measurable (index.val + 1)

theorem equation_three_ten_uses_the_actual_joint_history_law
    (field : Nat -> Sample -> Real) (law : Measure Sample) (barrier : Real) (preceding : Nat)
    (baseline : ∀ᵐ initial ∂law, field 0 initial < barrier)
    (measurable : ∀ index, Measurable (field index))
    (values : Set Real) (valuesMeasurable : MeasurableSet values) :
    propagatedSurvivorLaw field law barrier (preceding + 1) values =
      positiveResolutionHistoryLaw field law preceding (survivingEndpointRegion barrier preceding values) := by
  rw [propagatedSurvivorLaw, Measure.map_apply (measurable (preceding + 1)) valuesMeasurable,
    Measure.restrict_apply ((measurable (preceding + 1)) valuesMeasurable), positiveResolutionHistoryLaw,
    Measure.map_apply (the_positive_resolution_prefix_is_measurable field preceding measurable)
      (the_surviving_history_region_is_measurable barrier preceding values valuesMeasurable)]
  apply measure_congr
  filter_upwards [baseline] with initial startsBelow
  apply propext
  change (field (preceding + 1) initial ∈ values ∧ initial ∈ survivedBefore field barrier (preceding + 1)) ↔
    (∀ earlier : Fin preceding, field (earlier.val + 1) initial < barrier) ∧
      field (preceding + 1) initial ∈ values
  constructor
  · rintro ⟨current, history⟩
    exact ⟨fun earlier => history (earlier.val + 1) (by omega), current⟩
  · rintro ⟨history, current⟩
    refine ⟨current, ?_⟩
    intro earlier before
    cases earlier with
    | zero => exact startsBelow
    | succ previous => exact history ⟨previous, by omega⟩

theorem an_actual_joint_density_supplies_the_source_history_integral
    (field : Nat -> Sample -> Real) (law : Measure Sample) (barrier : Real) (preceding : Nat)
    (baseline : ∀ᵐ initial ∂law, field 0 initial < barrier)
    (measurable : ∀ index, Measurable (field index))
    (density : (Fin (preceding + 1) -> Real) -> ENNReal)
    (realizes : RealizesPositiveHistoryDensity field law preceding density)
    (values : Set Real) (valuesMeasurable : MeasurableSet values) :
    propagatedSurvivorLaw field law barrier (preceding + 1) values =
      ∫⁻ record in survivingEndpointRegion barrier preceding values, density record := by
  rw [equation_three_ten_uses_the_actual_joint_history_law field law barrier preceding baseline
    measurable values valuesMeasurable, realizes.2]
  exact withDensity_apply (μ := (volume : Measure (Fin (preceding + 1) -> Real))) density
    (the_surviving_history_region_is_measurable barrier preceding values valuesMeasurable)

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

noncomputable section

open MeasureTheory ProbabilityTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction
open scoped ProbabilityTheory

def CurrentStatePredictionAt {Index Sample : Type*} [Preorder Index] [MeasurableSpace Sample]
    (field : Index -> Sample -> Real) (law : Measure Sample) (domain : Set Index)
    (current future : Index) : Prop :=
  ∀ query : Real -> Real, Measurable query -> Integrable (query ∘ field future) law ->
    law[query ∘ field future | pastInformation field domain current] =ᵐ[law]
      law[query ∘ field future | currentInformation field current]

def NoAlmostSureCurrentRecovery {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (current future : Sample -> Real) : Prop :=
  ∀ recovery : Real -> Real, Measurable recovery ->
    ¬future =ᵐ[law] recovery ∘ current

theorem a_markov_history_supplies_the_selected_forward_prediction
    {Index Sample : Type*} [Preorder Index] [MeasurableSpace Sample]
    (field : Index -> Sample -> Real) (law : Measure Sample) (domain : Set Index)
    (current future : Index) (currentInside : current ∈ domain) (futureInside : future ∈ domain)
    (forward : current ≤ future) (markov : MarkovOn field law domain) :
    CurrentStatePredictionAt field law domain current future :=
  markov.2.2.2 current currentInside future futureInside forward

theorem null_current_reconstruction_graphs_remain_impossible_after_positive_conditioning
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) [IsProbabilityMeasure law] (selected : Set Sample)
    (_measurable : MeasurableSet selected) (nonzero : law selected ≠ 0)
    (current future : Sample -> Real)
    (noRecovery : NoMeasurableCurrentRecovery law current future) :
    NoAlmostSureCurrentRecovery law[|selected] current future := by
  letI := cond_isProbabilityMeasure nonzero
  intro recovery recoveryMeasurable recovers
  have null : law[|selected] {initial | future initial = recovery (current initial)} = 0 :=
    cond_absolutelyContinuous (noRecovery recovery recoveryMeasurable)
  have excluded := measure_eq_zero_iff_ae_notMem.mp null
  have conflict : ∀ᵐ initial ∂law[|selected], False := by
    filter_upwards [recovers, excluded] with initial same different
    exact different same
  obtain ⟨_, contradiction⟩ := conflict.exists
  exact contradiction

theorem a_past_known_query_without_current_recovery_obstructs_the_selected_prediction
    {Index Sample : Type*} [Preorder Index] [MeasurableSpace Sample]
    (field : Index -> Sample -> Real) (law : Measure Sample) [IsProbabilityMeasure law]
    (domain : Set Index) (current future : Index)
    (measurable : ∀ index ∈ domain, Measurable (field index))
    (query : Real -> Real) (queryMeasurable : Measurable query)
    (integrable : Integrable (query ∘ field future) law)
    (pastKnows : StronglyMeasurable[pastInformation field domain current] (query ∘ field future))
    (noRecovery : NoAlmostSureCurrentRecovery law (field current) (query ∘ field future)) :
    ¬CurrentStatePredictionAt field law domain current future := by
  intro predicts
  have same := predicts query queryMeasurable integrable
  rw [condExp_of_stronglyMeasurable
    (measurable_observations_give_a_valid_past_information_algebra field domain measurable current)
      pastKnows integrable] at same
  obtain ⟨recovery, recoveryMeasurable, recovers⟩ :=
    (stronglyMeasurable_condExp (μ := law) (m := currentInformation field current)
      (f := query ∘ field future)).exists_eq_measurable_comp
  rw [recovers] at same
  exact noRecovery recovery recoveryMeasurable.measurable same

namespace ContinuousGaussianSurvivors

open ResolutionPrediction.GaussianFilter

local instance : IsProbabilityMeasure law := by
  unfold law ResolutionPrediction.FiniteSharpKBands.initialLaw
  infer_instance

def observedDomain : Set Real := Set.Icc 0 1

def survivalEvent : Set (Fin 2 -> Real) :=
  FirstPassage.survivedThrough gaussianFilteredField observedDomain 1 (1 / 2)

def survivorLaw : Measure (Fin 2 -> Real) := law[|survivalEvent]

theorem the_continuous_survival_event_tests_every_intermediate_resolution :
    survivalEvent = {initial | ∀ resolution ∈ Set.Icc (0 : Real) (1 / 2),
      gaussianFilteredField resolution initial < 1} := by
  ext initial
  constructor
  · intro survives resolution inside
    exact survives resolution ⟨inside.1, inside.2.trans (by norm_num)⟩ inside.2
  · intro survives resolution inside before
    exact survives resolution ⟨inside.1, before⟩

theorem the_continuous_gaussian_first_hit_event_is_closed (lastResolution : Real) :
    IsClosed {initial : Fin 2 -> Real |
      ∃ resolution : Set.Icc (0 : Real) lastResolution, 1 ≤ gaussianFilteredField resolution initial} := by
  letI : CompactSpace (Set.Icc (0 : Real) lastResolution) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let hit : Set ((Set.Icc (0 : Real) lastResolution) × (Fin 2 -> Real)) :=
    {pair | 1 ≤ gaussianFilteredField pair.1 pair.2}
  have closedHit : IsClosed hit := by
    apply isClosed_le continuous_const
    unfold gaussianFilteredField linearReadout
    fun_prop
  have projection : Prod.snd '' hit = {initial : Fin 2 -> Real |
      ∃ resolution : Set.Icc (0 : Real) lastResolution, 1 ≤ gaussianFilteredField resolution initial} := by
    ext initial
    constructor
    · rintro ⟨pair, crossed, rfl⟩
      exact ⟨pair.1, crossed⟩
    · rintro ⟨resolution, crossed⟩
      exact ⟨(resolution, initial), crossed, rfl⟩
  rw [← projection]
  exact isClosedMap_snd_of_compactSpace hit closedHit

theorem the_actual_continuous_survival_event_is_open_and_measurable :
    IsOpen survivalEvent ∧ MeasurableSet survivalEvent := by
  have complement : survivalEvent = {initial : Fin 2 -> Real |
      ∃ resolution : Set.Icc (0 : Real) (1 / 2), 1 ≤ gaussianFilteredField resolution initial}ᶜ := by
    rw [the_continuous_survival_event_tests_every_intermediate_resolution]
    ext initial
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_exists, not_le, Subtype.forall]
  have opened : IsOpen survivalEvent := by
    rw [complement]
    exact (the_continuous_gaussian_first_hit_event_is_closed (1 / 2)).isOpen_compl
  exact ⟨opened, opened.measurableSet⟩

theorem an_actual_positive_gaussian_population_survives_every_intermediate_resolution :
    0 < law survivalEvent := by
  let rectangle : Set (Fin 2 -> Real) := Set.univ.pi (fun _ => Set.Ioo (-1) 0)
  have inside : rectangle ⊆ survivalEvent := by
    rw [the_continuous_survival_event_tests_every_intermediate_resolution]
    intro initial selected resolution range
    have first := selected 0 (Set.mem_univ _)
    have second := selected 1 (Set.mem_univ _)
    change -1 < initial 0 ∧ initial 0 < 0 at first
    change -1 < initial 1 ∧ initial 1 < 0 at second
    change resolution * initial 0 + resolution ^ 2 * initial 1 < 1
    have negative := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos range.1 first.2.le)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg resolution) second.2.le)
    exact negative.trans_lt (by norm_num)
  have intervalPositive : 0 < (gaussianReal 0 1) (Set.Ioo (-1) 0) := by
    apply (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)).pos_mono
    exact isOpen_Ioo.measure_pos volume ⟨-(1 / 2 : Real), by norm_num⟩
  have rectanglePositive : 0 < law rectangle := by
    change 0 < (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) (Set.univ.pi (fun _ => Set.Ioo (-1) 0))
    rw [Measure.pi_pi, Fin.prod_univ_two]
    exact ENNReal.mul_pos intervalPositive.ne' intervalPositive.ne'
  exact rectanglePositive.trans_le (measure_mono inside)

theorem actual_continuous_survivors_have_a_normalized_initial_law :
    IsProbabilityMeasure survivorLaw :=
  cond_isProbabilityMeasure an_actual_positive_gaussian_population_survives_every_intermediate_resolution.ne'

theorem the_continuous_past_retains_the_future_reconstruction :
    StronglyMeasurable[pastInformation gaussianFilteredField observedDomain (1 / 2)]
      (gaussianFilteredField 1) := by
  have earlier := a_measurable_query_of_an_earlier_state_is_known_from_the_past
    gaussianFilteredField observedDomain (1 / 4) (1 / 2) (by norm_num [observedDomain])
      (by norm_num) id measurable_id
  have current := a_measurable_query_of_an_earlier_state_is_known_from_the_past
    gaussianFilteredField observedDomain (1 / 2) (1 / 2) (by norm_num [observedDomain])
      le_rfl id measurable_id
  have identity : gaussianFilteredField 1 =
      fun initial => -8 * gaussianFilteredField (1 / 4) initial + 6 * gaussianFilteredField (1 / 2) initial := by
    funext initial
    exact the_two_band_past_recovers_the_future initial
  rw [identity]
  exact (earlier.const_mul (-8)).add (current.const_mul 6)

theorem the_actual_gaussian_history_is_not_current_sufficient_even_after_continuous_survival :
    MeasurableSet survivalEvent ∧ 0 < law survivalEvent ∧ IsProbabilityMeasure survivorLaw ∧
      ¬CurrentStatePredictionAt gaussianFilteredField survivorLaw observedDomain (1 / 2) 1 := by
  have measurable := the_actual_continuous_survival_event_is_open_and_measurable.2
  have positive := an_actual_positive_gaussian_population_survives_every_intermediate_resolution
  have normalized := actual_continuous_survivors_have_a_normalized_initial_law
  letI := normalized
  refine ⟨measurable, positive, normalized, ?_⟩
  apply a_past_known_query_without_current_recovery_obstructs_the_selected_prediction
    gaussianFilteredField survivorLaw observedDomain (1 / 2) 1
      (fun resolution _ => by unfold gaussianFilteredField linearReadout; fun_prop) id measurable_id
  · exact (each_filtered_one_point_law_is_the_actual_gaussian 1).hasGaussianLaw.integrable.restrict.smul_measure
      (ENNReal.inv_ne_top.mpr positive.ne')
  · exact the_continuous_past_retains_the_future_reconstruction
  · exact null_current_reconstruction_graphs_remain_impossible_after_positive_conditioning
      law survivalEvent measurable positive.ne' (gaussianFilteredField (1 / 2)) (gaussianFilteredField 1)
        GaussianSurvivors.the_actual_filter_future_has_no_measurable_reconstruction_from_the_current_field

theorem the_conditioned_continuous_filter_history_is_not_markov :
    ¬MarkovOn gaussianFilteredField survivorLaw observedDomain := by
  intro markov
  exact the_actual_gaussian_history_is_not_current_sufficient_even_after_continuous_survival.2.2.2
    (a_markov_history_supplies_the_selected_forward_prediction gaussianFilteredField survivorLaw observedDomain
      (1 / 2) 1 (by norm_num [observedDomain]) (by norm_num [observedDomain]) (by norm_num) markov)

end ContinuousGaussianSurvivors

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Sample : Type*} [MeasurableSpace Sample]

def productCohort (current residual : Sample -> Real) (currentRange residualRange : Set Real) : Set Sample :=
  (fun initial => (current initial, residual initial)) ⁻¹' (currentRange ×ˢ residualRange)

theorem an_actual_product_cohort_has_the_product_probability
    (law : Measure Sample) (current residual : Sample -> Real)
    (currentLaw residualLaw : Measure Real) [IsProbabilityMeasure currentLaw] [IsProbabilityMeasure residualLaw]
    (currentMeasurable : Measurable current) (residualMeasurable : Measurable residual)
    (joint : HasLaw (fun initial => (current initial, residual initial)) (currentLaw.prod residualLaw) law)
    (currentRange residualRange : Set Real)
    (currentRangeMeasurable : MeasurableSet currentRange) (residualRangeMeasurable : MeasurableSet residualRange) :
    law (productCohort current residual currentRange residualRange) =
      currentLaw currentRange * residualLaw residualRange := by
  rw [productCohort, ← Measure.map_apply (currentMeasurable.prodMk residualMeasurable)
    (currentRangeMeasurable.prod residualRangeMeasurable), joint.map_eq, Measure.prod_prod]

theorem conditioning_an_actual_product_cohort_keeps_the_same_current_law
    (law : Measure Sample) [IsProbabilityMeasure law] (current residual : Sample -> Real)
    (currentLaw residualLaw : Measure Real) [IsProbabilityMeasure currentLaw] [IsProbabilityMeasure residualLaw]
    (currentMeasurable : Measurable current) (residualMeasurable : Measurable residual)
    (joint : HasLaw (fun initial => (current initial, residual initial)) (currentLaw.prod residualLaw) law)
    (currentRange residualRange : Set Real)
    (currentRangeMeasurable : MeasurableSet currentRange) (residualRangeMeasurable : MeasurableSet residualRange)
    (currentNonzero : currentLaw currentRange ≠ 0) (residualNonzero : residualLaw residualRange ≠ 0) :
    (law[|productCohort current residual currentRange residualRange]).map current =
      currentLaw[|currentRange] := by
  apply Measure.ext
  intro values valuesMeasurable
  have cohortMeasurable : MeasurableSet (productCohort current residual currentRange residualRange) :=
    (currentMeasurable.prodMk residualMeasurable) (currentRangeMeasurable.prod residualRangeMeasurable)
  have region : productCohort current residual currentRange residualRange ∩ current ⁻¹' values =
      productCohort current residual (currentRange ∩ values) residualRange := by
    ext initial
    simp only [productCohort, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  rw [Measure.map_apply currentMeasurable valuesMeasurable,
    cond_apply cohortMeasurable law, region,
    an_actual_product_cohort_has_the_product_probability law current residual currentLaw residualLaw
      currentMeasurable residualMeasurable joint (currentRange ∩ values) residualRange
      (currentRangeMeasurable.inter valuesMeasurable) residualRangeMeasurable,
    an_actual_product_cohort_has_the_product_probability law current residual currentLaw residualLaw
      currentMeasurable residualMeasurable joint currentRange residualRange
      currentRangeMeasurable residualRangeMeasurable,
    cond_apply currentRangeMeasurable currentLaw,
    ENNReal.mul_inv (Or.inl currentNonzero) (Or.inl (measure_ne_top _ _))]
  calc
    (currentLaw currentRange)⁻¹ * (residualLaw residualRange)⁻¹ *
        (currentLaw (currentRange ∩ values) * residualLaw residualRange) =
      ((currentLaw currentRange)⁻¹ * currentLaw (currentRange ∩ values)) *
        ((residualLaw residualRange)⁻¹ * residualLaw residualRange) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel residualNonzero (measure_ne_top _ _), mul_one]

theorem two_positive_surviving_cohorts_with_identical_current_laws_and_opposite_outcomes_exclude_current_recovery
    (law : Measure Sample) [IsProbabilityMeasure law]
    (selected first second : Set Sample)
    (selectedMeasurable : MeasurableSet selected)
    (firstMeasurable : MeasurableSet first) (secondMeasurable : MeasurableSet second)
    (firstInside : first ⊆ selected) (secondInside : second ⊆ selected)
    (firstNonzero : law first ≠ 0) (secondNonzero : law second ≠ 0)
    (current outcome : Sample -> Real) (currentMeasurable : Measurable current)
    (sameCurrent : (law[|first]).map current = (law[|second]).map current)
    (firstOutcome : ∀ initial ∈ first, outcome initial = 0)
    (secondOutcome : ∀ initial ∈ second, outcome initial = 1) :
    NoAlmostSureCurrentRecovery law[|selected] current outcome := by
  letI := cond_isProbabilityMeasure firstNonzero
  letI := cond_isProbabilityMeasure secondNonzero
  have firstConditioning : law[|selected][|first] = law[|first] := by
    rw [cond_cond_eq_cond_inter selectedMeasurable firstMeasurable law,
      Set.inter_eq_right.mpr firstInside]
  have secondConditioning : law[|selected][|second] = law[|second] := by
    rw [cond_cond_eq_cond_inter selectedMeasurable secondMeasurable law,
      Set.inter_eq_right.mpr secondInside]
  intro recovery recoveryMeasurable recovers
  have firstRecovers : outcome =ᵐ[law[|first]] recovery ∘ current := by
    have transferred := (cond_absolutelyContinuous (μ := law[|selected]) (s := first)).ae_eq recovers
    rwa [firstConditioning] at transferred
  have secondRecovers : outcome =ᵐ[law[|second]] recovery ∘ current := by
    have transferred := (cond_absolutelyContinuous (μ := law[|selected]) (s := second)).ae_eq recovers
    rwa [secondConditioning] at transferred
  have firstConstant : recovery ∘ current =ᵐ[law[|first]] fun _ => (0 : Real) :=
    firstRecovers.symm.trans (ae_cond_of_forall_mem firstMeasurable firstOutcome)
  have secondConstant : recovery ∘ current =ᵐ[law[|second]] fun _ => (1 : Real) :=
    secondRecovers.symm.trans (ae_cond_of_forall_mem secondMeasurable secondOutcome)
  have firstMap : (law[|first]).map (recovery ∘ current) = Measure.dirac (0 : Real) := by
    rw [Measure.map_congr firstConstant, Measure.map_const]
    simp
  have secondMap : (law[|second]).map (recovery ∘ current) = Measure.dirac (1 : Real) := by
    rw [Measure.map_congr secondConstant, Measure.map_const]
    simp
  have sameReadout : (law[|first]).map (recovery ∘ current) =
      (law[|second]).map (recovery ∘ current) := by
    simpa only [Measure.map_map recoveryMeasurable currentMeasurable] using
      congrArg (fun measure : Measure Real => measure.map recovery) sameCurrent
  have impossible := congrArg (fun measure : Measure Real => measure {0})
    (firstMap.symm.trans (sameReadout.trans secondMap))
  norm_num at impossible

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

/-!
The following continuous-survivor cohorts have positive probability and are
selected by the actual observed past. Their current conditional laws agree,
while both endpoint and first-passage outcomes differ. This constructed
two-band test does not rule out a one-time current-averaged forecast.
-/

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

noncomputable section

open MeasureTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction

def CurrentStatePredictsObservableAt {Index Sample : Type*} [Preorder Index] [MeasurableSpace Sample]
    (field : Index -> Sample -> Real) (law : Measure Sample) (domain : Set Index)
    (current : Index) (observable : Sample -> Real) : Prop :=
  law[observable | pastInformation field domain current] =ᵐ[law]
    law[observable | currentInformation field current]

theorem a_past_known_observable_without_current_recovery_obstructs_prediction
    {Index Sample : Type*} [Preorder Index] [MeasurableSpace Sample]
    (field : Index -> Sample -> Real) (law : Measure Sample) [IsProbabilityMeasure law]
    (domain : Set Index) (current : Index) (observable : Sample -> Real)
    (measurable : ∀ index ∈ domain, Measurable (field index))
    (integrable : Integrable observable law)
    (pastKnows : StronglyMeasurable[pastInformation field domain current] observable)
    (noRecovery : NoAlmostSureCurrentRecovery law (field current) observable) :
    ¬CurrentStatePredictsObservableAt field law domain current observable := by
  intro predicts
  change law[observable | pastInformation field domain current] =ᵐ[law]
    law[observable | currentInformation field current] at predicts
  rw [condExp_of_stronglyMeasurable
    (measurable_observations_give_a_valid_past_information_algebra field domain measurable current)
      pastKnows integrable] at predicts
  obtain ⟨recovery, recoveryMeasurable, recovers⟩ :=
    (stronglyMeasurable_condExp (μ := law) (m := currentInformation field current)
      (f := observable)).exists_eq_measurable_comp
  rw [recovers] at predicts
  exact noRecovery recovery recoveryMeasurable.measurable predicts

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory.SurvivalCohorts

noncomputable section

open MeasureTheory ProbabilityTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction
open ResolutionPrediction.GaussianFilter ContinuousGaussianSurvivors
open scoped ProbabilityTheory

local instance : IsProbabilityMeasure law := by
  unfold law ResolutionPrediction.FiniteSharpKBands.initialLaw
  infer_instance

def survivorCurrentWindow : Set Real := Set.Ioo 0 (1 / 10)

def lowSurvivorInnovationWindow : Set Real := Set.Ioo (-1 / 2) (-1 / 4)

def highSurvivorInnovationWindow : Set Real := Set.Ioo 2 3

def lowSurvivorCohort : Set (Fin 2 -> Real) :=
  productCohort (gaussianFilteredField (1 / 2)) innovation
    survivorCurrentWindow lowSurvivorInnovationWindow

def highSurvivorCohort : Set (Fin 2 -> Real) :=
  productCohort (gaussianFilteredField (1 / 2)) innovation
    survivorCurrentWindow highSurvivorInnovationWindow

def survivorEndpointEvent : Set (Fin 2 -> Real) :=
  {initial | 1 ≤ gaussianFilteredField 1 initial}

def survivorFirstPassageEvent : Set (Fin 2 -> Real) :=
  FirstPassage.crossedBy gaussianFilteredField observedDomain 1 1

theorem both_survivor_cohort_coordinates_are_measurable :
    Measurable (gaussianFilteredField (1 / 2)) ∧ Measurable innovation := by
  constructor
  · unfold gaussianFilteredField linearReadout
    fun_prop
  · rw [the_actual_prediction_residual_retains_the_orthogonal_band_combination]
    unfold linearReadout
    fun_prop

theorem an_actual_open_gaussian_interval_has_positive_probability
    (variance : NNReal) (nonzero : variance ≠ 0) (left right : Real) (ordered : left < right) :
    0 < (gaussianReal 0 variance) (Set.Ioo left right) := by
  apply (gaussianReal_absolutelyContinuous' 0 nonzero).pos_mono
  exact isOpen_Ioo.measure_pos volume ⟨(left + right) / 2, by constructor <;> linarith⟩

theorem both_actual_survivor_cohorts_are_measurable :
    MeasurableSet lowSurvivorCohort ∧ MeasurableSet highSurvivorCohort := by
  have coordinates := both_survivor_cohort_coordinates_are_measurable
  exact ⟨(coordinates.1.prodMk coordinates.2) (measurableSet_Ioo.prod measurableSet_Ioo),
    (coordinates.1.prodMk coordinates.2) (measurableSet_Ioo.prod measurableSet_Ioo)⟩

theorem both_actual_survivor_cohorts_have_positive_probability :
    0 < law lowSurvivorCohort ∧ 0 < law highSurvivorCohort := by
  have coordinates := both_survivor_cohort_coordinates_are_measurable
  have currentPositive := an_actual_open_gaussian_interval_has_positive_probability
    (5 / 16) (by norm_num) 0 (1 / 10) (by norm_num)
  have lowPositive := an_actual_open_gaussian_interval_has_positive_probability
    (1 / 5) (by norm_num) (-1 / 2) (-1 / 4) (by norm_num)
  have highPositive := an_actual_open_gaussian_interval_has_positive_probability
    (1 / 5) (by norm_num) 2 3 (by norm_num)
  constructor
  · rw [lowSurvivorCohort, an_actual_product_cohort_has_the_product_probability law
      (gaussianFilteredField (1 / 2)) innovation (gaussianReal 0 (5 / 16)) (gaussianReal 0 (1 / 5))
      coordinates.1 coordinates.2
      GaussianSurvivors.the_current_and_innovation_have_their_actual_product_gaussian_law
      survivorCurrentWindow lowSurvivorInnovationWindow measurableSet_Ioo measurableSet_Ioo]
    exact ENNReal.mul_pos currentPositive.ne' lowPositive.ne'
  · rw [highSurvivorCohort, an_actual_product_cohort_has_the_product_probability law
      (gaussianFilteredField (1 / 2)) innovation (gaussianReal 0 (5 / 16)) (gaussianReal 0 (1 / 5))
      coordinates.1 coordinates.2
      GaussianSurvivors.the_current_and_innovation_have_their_actual_product_gaussian_law
      survivorCurrentWindow highSurvivorInnovationWindow measurableSet_Ioo measurableSet_Ioo]
    exact ENNReal.mul_pos currentPositive.ne' highPositive.ne'

theorem both_cohorts_have_the_same_current_conditional_gaussian_law :
    (law[|lowSurvivorCohort]).map (gaussianFilteredField (1 / 2)) =
        (gaussianReal 0 (5 / 16))[|survivorCurrentWindow] ∧
      (law[|highSurvivorCohort]).map (gaussianFilteredField (1 / 2)) =
        (gaussianReal 0 (5 / 16))[|survivorCurrentWindow] := by
  have coordinates := both_survivor_cohort_coordinates_are_measurable
  have currentNonzero := (an_actual_open_gaussian_interval_has_positive_probability
    (5 / 16) (by norm_num) 0 (1 / 10) (by norm_num)).ne'
  constructor
  · exact conditioning_an_actual_product_cohort_keeps_the_same_current_law law
      (gaussianFilteredField (1 / 2)) innovation (gaussianReal 0 (5 / 16)) (gaussianReal 0 (1 / 5))
      coordinates.1 coordinates.2
      GaussianSurvivors.the_current_and_innovation_have_their_actual_product_gaussian_law
      survivorCurrentWindow lowSurvivorInnovationWindow measurableSet_Ioo measurableSet_Ioo
      currentNonzero (an_actual_open_gaussian_interval_has_positive_probability
        (1 / 5) (by norm_num) (-1 / 2) (-1 / 4) (by norm_num)).ne'
  · exact conditioning_an_actual_product_cohort_keeps_the_same_current_law law
      (gaussianFilteredField (1 / 2)) innovation (gaussianReal 0 (5 / 16)) (gaussianReal 0 (1 / 5))
      coordinates.1 coordinates.2
      GaussianSurvivors.the_current_and_innovation_have_their_actual_product_gaussian_law
      survivorCurrentWindow highSurvivorInnovationWindow measurableSet_Ioo measurableSet_Ioo
      currentNonzero (an_actual_open_gaussian_interval_has_positive_probability
        (1 / 5) (by norm_num) 2 3 (by norm_num)).ne'

theorem the_current_and_residual_reconstruct_both_band_amplitudes (initial : Fin 2 -> Real) :
    initial 0 = (8 / 5) * gaussianFilteredField (1 / 2) initial - innovation initial ∧
      initial 1 = (4 / 5) * gaussianFilteredField (1 / 2) initial + 2 * innovation initial := by
  simp only [innovation, Pi.sub_apply, gaussianFilteredField, linearReadout]
  constructor <;> ring

theorem every_resolution_retains_the_current_and_second_band (resolution : Real) (initial : Fin 2 -> Real) :
    gaussianFilteredField resolution initial =
      2 * resolution * gaussianFilteredField (1 / 2) initial +
        (resolution ^ 2 - resolution / 2) * initial 1 := by
  simp only [gaussianFilteredField, linearReadout]
  ring

theorem every_low_cohort_trajectory_survives_through_resolution_one
    (initial : Fin 2 -> Real) (selected : initial ∈ lowSurvivorCohort)
    (resolution : Real) (range : resolution ∈ Set.Icc (0 : Real) 1) :
    gaussianFilteredField resolution initial < 1 := by
  change (0 < gaussianFilteredField (1 / 2) initial ∧
    gaussianFilteredField (1 / 2) initial < 1 / 10) ∧
    (-1 / 2 < innovation initial ∧ innovation initial < -1 / 4) at selected
  have amplitudes := the_current_and_residual_reconstruct_both_band_amplitudes initial
  have firstBound : initial 0 < 3 / 4 := by linarith
  have secondNegative : initial 1 < 0 := by linarith
  have linearBound := mul_le_mul_of_nonneg_left firstBound.le range.1
  have quadraticBound := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg resolution) secondNegative.le
  change resolution * initial 0 + resolution ^ 2 * initial 1 < 1
  nlinarith [range.2]

theorem every_high_cohort_trajectory_survives_the_past_but_crosses_at_resolution_one
    (initial : Fin 2 -> Real) (selected : initial ∈ highSurvivorCohort) :
    initial ∈ survivalEvent ∧ 1 < gaussianFilteredField 1 initial := by
  change (0 < gaussianFilteredField (1 / 2) initial ∧
    gaussianFilteredField (1 / 2) initial < 1 / 10) ∧
    (2 < innovation initial ∧ innovation initial < 3) at selected
  have amplitudes := the_current_and_residual_reconstruct_both_band_amplitudes initial
  have secondPositive : 0 < initial 1 := by linarith
  constructor
  · rw [the_continuous_survival_event_tests_every_intermediate_resolution]
    intro resolution range
    have quadraticNonpositive : resolution ^ 2 - resolution / 2 ≤ 0 := by
      nlinarith [mul_nonneg range.1 (sub_nonneg.mpr range.2)]
    have quadraticBound := mul_nonpos_of_nonpos_of_nonneg quadraticNonpositive secondPositive.le
    have currentBound : 2 * resolution * gaussianFilteredField (1 / 2) initial ≤
        gaussianFilteredField (1 / 2) initial := by
      nlinarith [mul_nonneg selected.1.1.le (sub_nonneg.mpr range.2)]
    rw [every_resolution_retains_the_current_and_second_band]
    linarith [selected.1.2]
  · change 1 < gaussianFilteredField 1 initial
    have residual : innovation initial =
        gaussianFilteredField 1 initial - (12 / 5) * gaussianFilteredField (1 / 2) initial := rfl
    linarith [selected.1.1, selected.2.1]

theorem both_actual_cohorts_survive_the_entire_continuous_past :
    lowSurvivorCohort ⊆ survivalEvent ∧ highSurvivorCohort ⊆ survivalEvent := by
  constructor
  · intro initial selected
    rw [the_continuous_survival_event_tests_every_intermediate_resolution]
    intro resolution range
    exact every_low_cohort_trajectory_survives_through_resolution_one initial selected resolution
      ⟨range.1, range.2.trans (by norm_num)⟩
  · intro initial selected
    exact (every_high_cohort_trajectory_survives_the_past_but_crosses_at_resolution_one initial selected).1

theorem both_future_crossing_events_are_measurable :
    MeasurableSet survivorEndpointEvent ∧ MeasurableSet survivorFirstPassageEvent := by
  constructor
  · exact measurableSet_le measurable_const
      (show Measurable (gaussianFilteredField 1) by unfold gaussianFilteredField linearReadout; fun_prop)
  · have event : survivorFirstPassageEvent = {initial : Fin 2 -> Real |
        ∃ resolution : Set.Icc (0 : Real) 1, 1 ≤ gaussianFilteredField resolution initial} := by
      ext initial
      constructor
      · rintro ⟨resolution, range, _, crossed⟩
        exact ⟨⟨resolution, range⟩, crossed⟩
      · rintro ⟨resolution, crossed⟩
        exact ⟨resolution, resolution.property, resolution.property.2, crossed⟩
    rw [event]
    exact (the_continuous_gaussian_first_hit_event_is_closed 1).measurableSet

theorem the_two_positive_cohorts_have_opposite_endpoint_and_first_passage_outcomes :
    (∀ initial ∈ lowSurvivorCohort,
      initial ∉ survivorEndpointEvent ∧ initial ∉ survivorFirstPassageEvent) ∧
    (∀ initial ∈ highSurvivorCohort,
      initial ∈ survivorEndpointEvent ∧ initial ∈ survivorFirstPassageEvent) := by
  constructor
  · intro initial selected
    constructor
    · exact not_le.mpr (every_low_cohort_trajectory_survives_through_resolution_one
        initial selected 1 (by norm_num))
    · rintro ⟨resolution, range, _, crossed⟩
      exact (not_le.mpr (every_low_cohort_trajectory_survives_through_resolution_one
        initial selected resolution range)) crossed
  · intro initial selected
    have crosses := (every_high_cohort_trajectory_survives_the_past_but_crosses_at_resolution_one
      initial selected).2.le
    exact ⟨crosses, ⟨1, by norm_num [observedDomain], le_rfl, crosses⟩⟩

theorem the_actual_conditional_endpoint_crossing_probabilities_are_zero_and_one :
    law[|lowSurvivorCohort] survivorEndpointEvent = 0 ∧
      law[|highSurvivorCohort] survivorEndpointEvent = 1 := by
  have measurable := both_actual_survivor_cohorts_are_measurable
  have positive := both_actual_survivor_cohorts_have_positive_probability
  have outcomes := the_two_positive_cohorts_have_opposite_endpoint_and_first_passage_outcomes
  constructor
  · have empty : lowSurvivorCohort ∩ survivorEndpointEvent = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro initial selected
      exact (outcomes.1 initial selected.1).1 selected.2
    rw [cond_apply measurable.1 law, empty, measure_empty, mul_zero]
  · have all : highSurvivorCohort ∩ survivorEndpointEvent = highSurvivorCohort :=
      Set.inter_eq_left.mpr (fun initial selected => (outcomes.2 initial selected).1)
    rw [cond_apply measurable.2 law, all, ENNReal.inv_mul_cancel positive.2.ne' (measure_ne_top _ _)]

theorem the_actual_conditional_first_passage_probabilities_are_zero_and_one :
    law[|lowSurvivorCohort] survivorFirstPassageEvent = 0 ∧
      law[|highSurvivorCohort] survivorFirstPassageEvent = 1 := by
  have measurable := both_actual_survivor_cohorts_are_measurable
  have positive := both_actual_survivor_cohorts_have_positive_probability
  have outcomes := the_two_positive_cohorts_have_opposite_endpoint_and_first_passage_outcomes
  constructor
  · have empty : lowSurvivorCohort ∩ survivorFirstPassageEvent = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro initial selected
      exact (outcomes.1 initial selected.1).2 selected.2
    rw [cond_apply measurable.1 law, empty, measure_empty, mul_zero]
  · have all : highSurvivorCohort ∩ survivorFirstPassageEvent = highSurvivorCohort :=
      Set.inter_eq_left.mpr (fun initial selected => (outcomes.2 initial selected).2)
    rw [cond_apply measurable.2 law, all, ENNReal.inv_mul_cancel positive.2.ne' (measure_ne_top _ _)]

def survivorEndpointIndicator : (Fin 2 -> Real) -> Real :=
  survivorEndpointEvent.indicator (fun _ => 1)

def survivorFirstPassageIndicator : (Fin 2 -> Real) -> Real :=
  survivorFirstPassageEvent.indicator (fun _ => 1)

def endpointBarrierQuery : Real -> Real := (Set.Ici 1).indicator (fun _ => 1)

theorem the_endpoint_indicator_is_an_actual_future_field_query :
    endpointBarrierQuery ∘ gaussianFilteredField 1 = survivorEndpointIndicator := by
  funext initial
  simp only [endpointBarrierQuery, survivorEndpointIndicator, survivorEndpointEvent,
    Function.comp_apply, Set.indicator_apply, Set.mem_Ici, Set.mem_setOf_eq]

theorem the_two_band_past_measurably_reconstructs_the_entire_initial_sample :
    Measurable[pastInformation gaussianFilteredField observedDomain (1 / 2)]
      (id : (Fin 2 -> Real) -> (Fin 2 -> Real)) := by
  have current := a_measurable_query_of_an_earlier_state_is_known_from_the_past
    gaussianFilteredField observedDomain (1 / 2) (1 / 2) (by norm_num [observedDomain])
      le_rfl id measurable_id
  have future := the_continuous_past_retains_the_future_reconstruction
  have residual : StronglyMeasurable[pastInformation gaussianFilteredField observedDomain (1 / 2)]
      innovation := future.sub (current.const_mul (12 / 5))
  letI : MeasurableSpace (Fin 2 -> Real) :=
    pastInformation gaussianFilteredField observedDomain (1 / 2)
  apply measurable_pi_iff.mpr
  intro index
  fin_cases index
  · have coordinate : (fun initial : Fin 2 -> Real => initial 0) =
        fun initial => (8 / 5) * gaussianFilteredField (1 / 2) initial - innovation initial :=
      funext (fun initial => (the_current_and_residual_reconstruct_both_band_amplitudes initial).1)
    change Measurable[pastInformation gaussianFilteredField observedDomain (1 / 2)]
      (fun initial : Fin 2 -> Real => initial 0)
    rw [coordinate]
    exact ((current.const_mul (8 / 5)).sub residual).measurable
  · have coordinate : (fun initial : Fin 2 -> Real => initial 1) =
        fun initial => (4 / 5) * gaussianFilteredField (1 / 2) initial + 2 * innovation initial :=
      funext (fun initial => (the_current_and_residual_reconstruct_both_band_amplitudes initial).2)
    change Measurable[pastInformation gaussianFilteredField observedDomain (1 / 2)]
      (fun initial : Fin 2 -> Real => initial 1)
    rw [coordinate]
    exact ((current.const_mul (4 / 5)).add (residual.const_mul 2)).measurable

theorem both_actual_cohorts_are_selected_by_the_observed_past :
    @MeasurableSet (Fin 2 -> Real)
      (pastInformation gaussianFilteredField observedDomain (1 / 2)) lowSurvivorCohort ∧
    @MeasurableSet (Fin 2 -> Real)
      (pastInformation gaussianFilteredField observedDomain (1 / 2)) highSurvivorCohort := by
  have reconstruction := the_two_band_past_measurably_reconstructs_the_entire_initial_sample
  exact ⟨reconstruction both_actual_survivor_cohorts_are_measurable.1,
    reconstruction both_actual_survivor_cohorts_are_measurable.2⟩

theorem both_actual_cohorts_have_positive_probability_among_continuous_survivors :
    0 < survivorLaw lowSurvivorCohort ∧ 0 < survivorLaw highSurvivorCohort := by
  have positive := both_actual_survivor_cohorts_have_positive_probability
  have inside := both_actual_cohorts_survive_the_entire_continuous_past
  constructor
  · rw [survivorLaw, cond_apply the_actual_continuous_survival_event_is_open_and_measurable.2 law,
      Set.inter_eq_right.mpr inside.1]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) positive.1.ne'
  · rw [survivorLaw, cond_apply the_actual_continuous_survival_event_is_open_and_measurable.2 law,
      Set.inter_eq_right.mpr inside.2]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) positive.2.ne'

theorem both_actual_crossing_indicators_are_known_from_the_two_band_past :
    StronglyMeasurable[pastInformation gaussianFilteredField observedDomain (1 / 2)]
        survivorEndpointIndicator ∧
      StronglyMeasurable[pastInformation gaussianFilteredField observedDomain (1 / 2)]
        survivorFirstPassageIndicator := by
  have reconstruction := the_two_band_past_measurably_reconstructs_the_entire_initial_sample
  have events := both_future_crossing_events_are_measurable
  exact ⟨((measurable_const.indicator events.1).comp reconstruction).stronglyMeasurable,
    ((measurable_const.indicator events.2).comp reconstruction).stronglyMeasurable⟩

theorem both_actual_crossing_indicators_are_integrable_under_survivor_conditioning :
    Integrable survivorEndpointIndicator survivorLaw ∧
      Integrable survivorFirstPassageIndicator survivorLaw := by
  letI := actual_continuous_survivors_have_a_normalized_initial_law
  have events := both_future_crossing_events_are_measurable
  exact ⟨(integrable_const 1).indicator events.1, (integrable_const 1).indicator events.2⟩

theorem both_actual_crossing_indicators_fail_almost_sure_current_reconstruction :
    NoAlmostSureCurrentRecovery survivorLaw (gaussianFilteredField (1 / 2)) survivorEndpointIndicator ∧
      NoAlmostSureCurrentRecovery survivorLaw (gaussianFilteredField (1 / 2)) survivorFirstPassageIndicator := by
  have measurable := both_actual_survivor_cohorts_are_measurable
  have positive := both_actual_survivor_cohorts_have_positive_probability
  have inside := both_actual_cohorts_survive_the_entire_continuous_past
  have same := both_cohorts_have_the_same_current_conditional_gaussian_law
  have outcomes := the_two_positive_cohorts_have_opposite_endpoint_and_first_passage_outcomes
  have obstructs (event : Set (Fin 2 -> Real))
      (low : ∀ initial ∈ lowSurvivorCohort, initial ∉ event)
      (high : ∀ initial ∈ highSurvivorCohort, initial ∈ event) :
      NoAlmostSureCurrentRecovery survivorLaw (gaussianFilteredField (1 / 2))
        (event.indicator (fun _ => (1 : Real))) := by
    exact two_positive_surviving_cohorts_with_identical_current_laws_and_opposite_outcomes_exclude_current_recovery
      law survivalEvent lowSurvivorCohort highSurvivorCohort
      the_actual_continuous_survival_event_is_open_and_measurable.2
      measurable.1 measurable.2 inside.1 inside.2 positive.1.ne' positive.2.ne'
      (gaussianFilteredField (1 / 2)) (event.indicator (fun _ => (1 : Real)))
      both_survivor_cohort_coordinates_are_measurable.1 (same.1.trans same.2.symm)
      (fun initial selected => Set.indicator_of_notMem (low initial selected) _)
      (fun initial selected => Set.indicator_of_mem (high initial selected) _)
  exact ⟨obstructs survivorEndpointEvent (fun initial selected => (outcomes.1 initial selected).1)
      (fun initial selected => (outcomes.2 initial selected).1),
    obstructs survivorFirstPassageEvent (fun initial selected => (outcomes.1 initial selected).2)
      (fun initial selected => (outcomes.2 initial selected).2)⟩

theorem the_actual_endpoint_and_first_passage_forecasts_both_require_the_surviving_history :
    ¬CurrentStatePredictsObservableAt gaussianFilteredField survivorLaw observedDomain (1 / 2)
        survivorEndpointIndicator ∧
      ¬CurrentStatePredictsObservableAt gaussianFilteredField survivorLaw observedDomain (1 / 2)
        survivorFirstPassageIndicator := by
  letI := actual_continuous_survivors_have_a_normalized_initial_law
  have integrable := both_actual_crossing_indicators_are_integrable_under_survivor_conditioning
  have known := both_actual_crossing_indicators_are_known_from_the_two_band_past
  have noRecovery := both_actual_crossing_indicators_fail_almost_sure_current_reconstruction
  exact ⟨a_past_known_observable_without_current_recovery_obstructs_prediction
      gaussianFilteredField survivorLaw observedDomain (1 / 2) survivorEndpointIndicator
      (fun resolution _ => by unfold gaussianFilteredField linearReadout; fun_prop)
      integrable.1 known.1 noRecovery.1,
    a_past_known_observable_without_current_recovery_obstructs_prediction
      gaussianFilteredField survivorLaw observedDomain (1 / 2) survivorFirstPassageIndicator
      (fun resolution _ => by unfold gaussianFilteredField linearReadout; fun_prop)
      integrable.2 known.2 noRecovery.2⟩

theorem the_actual_future_barrier_query_refutes_current_state_sufficiency :
    ¬CurrentStatePredictionAt gaussianFilteredField survivorLaw observedDomain (1 / 2) 1 := by
  intro predicts
  have queryMeasurable : Measurable endpointBarrierQuery :=
    measurable_const.indicator measurableSet_Ici
  have queryIntegrable : Integrable (endpointBarrierQuery ∘ gaussianFilteredField 1) survivorLaw := by
    rw [the_endpoint_indicator_is_an_actual_future_field_query]
    exact both_actual_crossing_indicators_are_integrable_under_survivor_conditioning.1
  have same := predicts endpointBarrierQuery queryMeasurable queryIntegrable
  rw [the_endpoint_indicator_is_an_actual_future_field_query] at same
  exact the_actual_endpoint_and_first_passage_forecasts_both_require_the_surviving_history.1 same


def ActualSurvivingCohortContrast : Prop :=
  MeasurableSet survivalEvent ∧ 0 < law survivalEvent ∧ IsProbabilityMeasure survivorLaw ∧
    lowSurvivorCohort ⊆ survivalEvent ∧ highSurvivorCohort ⊆ survivalEvent ∧
    0 < survivorLaw lowSurvivorCohort ∧ 0 < survivorLaw highSurvivorCohort ∧
    @MeasurableSet (Fin 2 -> Real)
      (pastInformation gaussianFilteredField observedDomain (1 / 2)) lowSurvivorCohort ∧
    @MeasurableSet (Fin 2 -> Real)
      (pastInformation gaussianFilteredField observedDomain (1 / 2)) highSurvivorCohort ∧
    (law[|lowSurvivorCohort]).map (gaussianFilteredField (1 / 2)) =
      (law[|highSurvivorCohort]).map (gaussianFilteredField (1 / 2)) ∧
    law[|lowSurvivorCohort] survivorEndpointEvent = 0 ∧
    law[|highSurvivorCohort] survivorEndpointEvent = 1 ∧
    law[|lowSurvivorCohort] survivorFirstPassageEvent = 0 ∧
    law[|highSurvivorCohort] survivorFirstPassageEvent = 1

theorem the_actual_gaussian_law_realizes_the_surviving_history_contrast :
    ActualSurvivingCohortContrast := by
  have inside := both_actual_cohorts_survive_the_entire_continuous_past
  have positive := both_actual_cohorts_have_positive_probability_among_continuous_survivors
  have past := both_actual_cohorts_are_selected_by_the_observed_past
  have current := both_cohorts_have_the_same_current_conditional_gaussian_law
  have endpoint := the_actual_conditional_endpoint_crossing_probabilities_are_zero_and_one
  have first := the_actual_conditional_first_passage_probabilities_are_zero_and_one
  exact ⟨the_actual_continuous_survival_event_is_open_and_measurable.2,
    an_actual_positive_gaussian_population_survives_every_intermediate_resolution,
    actual_continuous_survivors_have_a_normalized_initial_law,
    inside.1, inside.2, positive.1, positive.2, past.1, past.2,
    current.1.trans current.2.symm, endpoint.1, endpoint.2, first.1, first.2⟩

def SameSurvivingFirstPassageMeanForecasts : Prop :=
  (∫ initial, survivorLaw[survivorFirstPassageIndicator |
    pastInformation gaussianFilteredField observedDomain (1 / 2)] initial ∂survivorLaw) =
  ∫ initial, survivorLaw[survivorFirstPassageIndicator |
    currentInformation gaussianFilteredField (1 / 2)] initial ∂survivorLaw

theorem both_actual_first_passage_forecasts_have_the_same_surviving_ensemble_mean :
    SameSurvivingFirstPassageMeanForecasts := by
  letI := actual_continuous_survivors_have_a_normalized_initial_law
  unfold SameSurvivingFirstPassageMeanForecasts
  rw [integral_condExp (measurable_observations_give_a_valid_past_information_algebra
    gaussianFilteredField observedDomain (fun resolution _ => by
      unfold gaussianFilteredField linearReadout; fun_prop) (1 / 2))]
  exact (integral_condExp (show currentInformation gaussianFilteredField (1 / 2) ≤
      (inferInstance : MeasurableSpace (Fin 2 -> Real)) from
    both_survivor_cohort_coordinates_are_measurable.1.comap_le)).symm

def ActualCurrentAveragedFirstPassageForecastExists : Prop :=
  ∃ forecast : Real -> Real, Measurable forecast ∧
    survivorLaw[survivorFirstPassageIndicator | currentInformation gaussianFilteredField (1 / 2)] =
      forecast ∘ gaussianFilteredField (1 / 2) ∧
    ∀ᵐ initial ∂survivorLaw,
      0 ≤ forecast (gaussianFilteredField (1 / 2) initial) ∧
        forecast (gaussianFilteredField (1 / 2) initial) ≤ 1

theorem an_actual_bounded_current_averaged_first_passage_forecast_exists :
    ActualCurrentAveragedFirstPassageForecastExists := by
  letI := actual_continuous_survivors_have_a_normalized_initial_law
  obtain ⟨forecast, measurable, factors⟩ :=
    (stronglyMeasurable_condExp (μ := survivorLaw)
      (m := currentInformation gaussianFilteredField (1 / 2))
      (f := survivorFirstPassageIndicator)).exists_eq_measurable_comp
  refine ⟨forecast, measurable.measurable, factors, ?_⟩
  have bounded : ∀ initial, 0 ≤ survivorFirstPassageIndicator initial ∧
      survivorFirstPassageIndicator initial ≤ 1 := by
    intro initial
    by_cases selected : initial ∈ survivorFirstPassageEvent
    · simp [survivorFirstPassageIndicator, Set.indicator_of_mem selected]
    · simp [survivorFirstPassageIndicator, Set.indicator_of_notMem selected]
  have lower := condExp_nonneg (μ := survivorLaw)
    (m := currentInformation gaussianFilteredField (1 / 2))
    (Filter.Eventually.of_forall (fun initial => (bounded initial).1))
  have upper := condExp_mono (m := currentInformation gaussianFilteredField (1 / 2))
    both_actual_crossing_indicators_are_integrable_under_survivor_conditioning.2 (integrable_const (1 : Real))
    (Filter.Eventually.of_forall (fun initial => (bounded initial).2))
  rw [condExp_const (show currentInformation gaussianFilteredField (1 / 2) ≤
      (inferInstance : MeasurableSpace (Fin 2 -> Real)) from
    both_survivor_cohort_coordinates_are_measurable.1.comap_le) 1] at upper
  rw [factors] at lower upper
  filter_upwards [lower, upper] with initial nonnegative atMostOne
  exact ⟨nonnegative, atMostOne⟩

theorem an_existing_current_averaged_forecast_does_not_reproduce_the_full_surviving_history :
    ActualCurrentAveragedFirstPassageForecastExists ∧
      ¬CurrentStatePredictsObservableAt gaussianFilteredField survivorLaw observedDomain (1 / 2)
        survivorFirstPassageIndicator :=
  ⟨an_actual_bounded_current_averaged_first_passage_forecast_exists,
    the_actual_endpoint_and_first_passage_forecasts_both_require_the_surviving_history.2⟩


end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SurvivalHistory.SurvivalCohorts

/-!
## Realized Sharp-k Density and Mass Conventions

Original pp. 445-446, equations (3.1), (3.5), and (3.7)-(3.9).
The Gaussian density, its derivatives, and its integral are actual functions.
Path reflection and halo-mass identification remain separate explicit inputs.
The signed cumulative derivative, positive abundance, and literal printed
expressions are not silently equated.
-/

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SharpKDensity

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

def freeGaussianDensity (variance value : Real) : Real :=
  (Real.sqrt (2 * Real.pi * variance))⁻¹ * Real.exp (-(value ^ 2) / (2 * variance))

def gaussianFieldDerivative (variance value : Real) : Real :=
  (-value / variance) * freeGaussianDensity variance value

def gaussianFieldSecondDerivative (variance value : Real) : Real :=
  (value ^ 2 / variance ^ 2 - 1 / variance) * freeGaussianDensity variance value

def reflectedGaussianDensity (barrier variance value : Real) : Real :=
  freeGaussianDensity variance value - freeGaussianDensity variance (2 * barrier - value)

def reflectedFieldDerivative (barrier variance value : Real) : Real :=
  gaussianFieldDerivative variance value + gaussianFieldDerivative variance (2 * barrier - value)

def reflectedFieldSecondDerivative (barrier variance value : Real) : Real :=
  gaussianFieldSecondDerivative variance value - gaussianFieldSecondDerivative variance (2 * barrier - value)

def killedGaussianDensity (barrier variance value : Real) : Real :=
  if value < barrier then reflectedGaussianDensity barrier variance value else 0

theorem the_free_density_is_the_actual_gaussian_density
    (variance value : Real) (positive : 0 < variance) :
    freeGaussianDensity variance value = gaussianPDFReal 0 variance.toNNReal value := by
  simp [freeGaussianDensity, gaussianPDFReal, Real.toNNReal_of_nonneg positive.le]

theorem the_free_gaussian_density_is_strictly_positive
    (variance value : Real) (positive : 0 < variance) :
    0 < freeGaussianDensity variance value := by
  unfold freeGaussianDensity
  positivity

theorem the_free_density_has_its_actual_field_derivative
    (variance : Real) (positive : 0 < variance) (value : Real) :
    HasDerivAt (freeGaussianDensity variance) (gaussianFieldDerivative variance value) value := by
  have exponent : HasDerivAt (fun selected : Real => -(selected ^ 2) / (2 * variance))
      (-value / variance) value := by
    convert (((hasDerivAt_id value).pow 2).neg.div_const (2 * variance)) using 1
    simp only [id]
    field_simp [positive.ne']
    ring
  convert exponent.exp.const_mul (Real.sqrt (2 * Real.pi * variance))⁻¹ using 1
  unfold gaussianFieldDerivative freeGaussianDensity
  ring

theorem the_first_field_derivative_has_the_actual_second_derivative
    (variance : Real) (positive : 0 < variance) (value : Real) :
    HasDerivAt (gaussianFieldDerivative variance) (gaussianFieldSecondDerivative variance value) value := by
  have linear : HasDerivAt (fun selected : Real => -selected / variance) (-1 / variance) value := by
    simpa using (hasDerivAt_id value).neg.div_const variance
  convert linear.mul (the_free_density_has_its_actual_field_derivative variance positive value) using 1
  unfold gaussianFieldSecondDerivative gaussianFieldDerivative
  field_simp [positive.ne']
  ring

theorem the_free_density_second_derivative_is_not_an_assigned_readout
    (variance : Real) (positive : 0 < variance) (value : Real) :
    deriv (deriv (freeGaussianDensity variance)) value = gaussianFieldSecondDerivative variance value := by
  have first : deriv (freeGaussianDensity variance) = gaussianFieldDerivative variance :=
    funext (fun selected => (the_free_density_has_its_actual_field_derivative variance positive selected).deriv)
  rw [first]
  exact (the_first_field_derivative_has_the_actual_second_derivative variance positive value).deriv

theorem the_reflected_density_has_its_actual_field_derivative
    (barrier variance value : Real) (positive : 0 < variance) :
    HasDerivAt (reflectedGaussianDensity barrier variance)
      (reflectedFieldDerivative barrier variance value) value := by
  have reflectedArgument : HasDerivAt (fun selected : Real => 2 * barrier - selected) (-1) value := by
    simpa using (hasDerivAt_const value (2 * barrier)).sub (hasDerivAt_id value)
  have mirror := (the_free_density_has_its_actual_field_derivative variance positive
    (2 * barrier - value)).comp value reflectedArgument
  convert (the_free_density_has_its_actual_field_derivative variance positive value).sub mirror using 1
  unfold reflectedFieldDerivative
  ring

theorem the_reflected_field_derivative_has_the_actual_second_derivative
    (barrier variance value : Real) (positive : 0 < variance) :
    HasDerivAt (reflectedFieldDerivative barrier variance)
      (reflectedFieldSecondDerivative barrier variance value) value := by
  have reflectedArgument : HasDerivAt (fun selected : Real => 2 * barrier - selected) (-1) value := by
    simpa using (hasDerivAt_const value (2 * barrier)).sub (hasDerivAt_id value)
  have mirror := (the_first_field_derivative_has_the_actual_second_derivative variance positive
    (2 * barrier - value)).comp value reflectedArgument
  convert (the_first_field_derivative_has_the_actual_second_derivative variance positive value).add mirror using 1
  unfold reflectedFieldSecondDerivative
  ring

theorem the_reflected_second_derivative_is_the_derivative_of_the_same_density
    (barrier variance value : Real) (positive : 0 < variance) :
    deriv (deriv (reflectedGaussianDensity barrier variance)) value =
      reflectedFieldSecondDerivative barrier variance value := by
  have first : deriv (reflectedGaussianDensity barrier variance) = reflectedFieldDerivative barrier variance :=
    funext (fun selected => (the_reflected_density_has_its_actual_field_derivative barrier variance selected positive).deriv)
  rw [first]
  exact (the_reflected_field_derivative_has_the_actual_second_derivative barrier variance value positive).deriv

theorem the_reflection_image_vanishes_at_the_barrier (barrier variance : Real) :
    reflectedGaussianDensity barrier variance barrier = 0 := by
  have reflected : 2 * barrier - barrier = barrier := by ring
  simp [reflectedGaussianDensity, reflected]

theorem the_actual_barrier_derivative_has_the_negative_flux_sign
    (barrier variance : Real) (positive : 0 < variance) :
    HasDerivAt (reflectedGaussianDensity barrier variance)
      (-2 * barrier / variance * freeGaussianDensity variance barrier) barrier := by
  have reflected : 2 * barrier - barrier = barrier := by ring
  have derivative := the_reflected_density_has_its_actual_field_derivative barrier variance barrier positive
  convert derivative using 1
  unfold reflectedFieldDerivative gaussianFieldDerivative
  rw [reflected]
  ring

theorem the_actual_barrier_derivative_is_strictly_negative
    (barrier variance : Real) (barrierPositive : 0 < barrier) (variancePositive : 0 < variance) :
    deriv (reflectedGaussianDensity barrier variance) barrier < 0 := by
  rw [(the_actual_barrier_derivative_has_the_negative_flux_sign barrier variance variancePositive).deriv]
  have densityPositive := the_free_gaussian_density_is_strictly_positive variance barrier variancePositive
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) variancePositive) densityPositive

theorem the_reflected_density_is_positive_strictly_below_the_barrier
    (barrier variance value : Real) (barrierPositive : 0 < barrier)
    (variancePositive : 0 < variance) (below : value < barrier) :
    0 < reflectedGaussianDensity barrier variance value := by
  have square : value ^ 2 < (2 * barrier - value) ^ 2 := by
    nlinarith [mul_pos barrierPositive (sub_pos.mpr below)]
  have exponent : -((2 * barrier - value) ^ 2) / (2 * variance) < -(value ^ 2) / (2 * variance) :=
    (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
  have normalization : 0 < (Real.sqrt (2 * Real.pi * variance))⁻¹ := by positivity
  have difference : 0 < Real.exp (-(value ^ 2) / (2 * variance)) -
      Real.exp (-((2 * barrier - value) ^ 2) / (2 * variance)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr exponent)
  have product := mul_pos normalization difference
  unfold reflectedGaussianDensity freeGaussianDensity
  nlinarith [product]

theorem the_reflection_extension_changes_sign_across_the_barrier (barrier variance value : Real) :
    reflectedGaussianDensity barrier variance (2 * barrier - value) =
      -reflectedGaussianDensity barrier variance value := by
  have reflected : 2 * barrier - (2 * barrier - value) = value := by ring
  simp only [reflectedGaussianDensity, reflected]
  ring

theorem the_killed_density_is_nonnegative_and_absorbing
    (barrier variance : Real) (barrierPositive : 0 < barrier) (variancePositive : 0 < variance) :
    (∀ value, 0 ≤ killedGaussianDensity barrier variance value) ∧
      killedGaussianDensity barrier variance barrier = 0 := by
  constructor
  · intro value
    by_cases below : value < barrier
    · rw [killedGaussianDensity, if_pos below]
      exact (the_reflected_density_is_positive_strictly_below_the_barrier
        barrier variance value barrierPositive variancePositive below).le
    · simp [killedGaussianDensity, below]
  · simp [killedGaussianDensity]

theorem the_gaussian_normalization_has_its_actual_variance_derivative
    (variance : Real) (positive : 0 < variance) :
    HasDerivAt (fun selected : Real => (Real.sqrt (2 * Real.pi * selected))⁻¹)
      (-(Real.sqrt (2 * Real.pi * variance))⁻¹ / (2 * variance)) variance := by
  have rootPositive : 0 < Real.sqrt (2 * Real.pi * variance) := by positivity
  have calculation := (((hasDerivAt_id variance).const_mul (2 * Real.pi)).sqrt
    (by positivity)).inv rootPositive.ne'
  apply calculation.congr_deriv
  dsimp only [id]
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * variance)]
  field_simp [rootPositive.ne', positive.ne', Real.pi_ne_zero]

theorem the_free_density_has_its_actual_variance_derivative
    (variance value : Real) (positive : 0 < variance) :
    HasDerivAt (fun selected => freeGaussianDensity selected value)
      (gaussianFieldSecondDerivative variance value / 2) variance := by
  have exponent : HasDerivAt (fun selected : Real => -(value ^ 2) / (2 * selected))
      (value ^ 2 / (2 * variance ^ 2)) variance := by
    convert (hasDerivAt_const variance (-(value ^ 2))).div
      ((hasDerivAt_id variance).const_mul 2) (by positivity) using 1
    dsimp only [id]
    field_simp [positive.ne']
    ring
  convert (the_gaussian_normalization_has_its_actual_variance_derivative variance positive).mul
    exponent.exp using 1
  unfold gaussianFieldSecondDerivative freeGaussianDensity
  field_simp [positive.ne']
  ring

theorem the_reflected_density_has_its_actual_variance_derivative
    (barrier variance value : Real) (positive : 0 < variance) :
    HasDerivAt (fun selected => reflectedGaussianDensity barrier selected value)
      (reflectedFieldSecondDerivative barrier variance value / 2) variance := by
  convert (the_free_density_has_its_actual_variance_derivative variance value positive).sub
    (the_free_density_has_its_actual_variance_derivative variance (2 * barrier - value) positive) using 1
  unfold reflectedFieldSecondDerivative
  ring

theorem the_reflected_density_satisfies_the_actual_absorbing_heat_equation
    (barrier variance : Real) (positive : 0 < variance) :
    FirstPassage.ActualAbsorbingDiffusionAt (reflectedGaussianDensity barrier) variance barrier := by
  refine ⟨the_reflection_image_vanishes_at_the_barrier barrier variance, ?_⟩
  intro value _below
  rw [(the_reflected_density_has_its_actual_variance_derivative barrier variance value positive).deriv,
    the_reflected_second_derivative_is_the_derivative_of_the_same_density barrier variance value positive]
  ring

theorem the_killed_density_agrees_on_the_closed_surviving_region
    (barrier variance : Real) :
    Set.EqOn (killedGaussianDensity barrier variance)
      (reflectedGaussianDensity barrier variance) (Set.Iic barrier) := by
  intro value below
  rcases lt_or_eq_of_le (Set.mem_Iic.mp below) with below | rfl
  · simp only [killedGaussianDensity, if_pos below]
  · simp [killedGaussianDensity, the_reflection_image_vanishes_at_the_barrier]

theorem the_killed_density_has_the_actual_interior_field_derivative
    (barrier variance value : Real) (positive : 0 < variance) (below : value < barrier) :
    HasDerivAt (killedGaussianDensity barrier variance)
      (reflectedFieldDerivative barrier variance value) value := by
  apply (the_reflected_density_has_its_actual_field_derivative barrier variance value positive).congr_of_eventuallyEq
  filter_upwards [isOpen_Iio.mem_nhds below] with selected selectedBelow
  simp only [killedGaussianDensity, if_pos (Set.mem_Iio.mp selectedBelow)]

theorem the_killed_density_has_the_actual_interior_second_derivative
    (barrier variance value : Real) (positive : 0 < variance) (below : value < barrier) :
    HasDerivAt (deriv (killedGaussianDensity barrier variance))
      (reflectedFieldSecondDerivative barrier variance value) value := by
  apply (the_reflected_field_derivative_has_the_actual_second_derivative
    barrier variance value positive).congr_of_eventuallyEq
  filter_upwards [isOpen_Iio.mem_nhds below] with selected selectedBelow
  exact (the_killed_density_has_the_actual_interior_field_derivative
    barrier variance selected positive selectedBelow).deriv

theorem the_killed_density_has_the_actual_interior_variance_derivative
    (barrier variance value : Real) (positive : 0 < variance) (below : value < barrier) :
    HasDerivAt (fun selected => killedGaussianDensity barrier selected value)
      (reflectedFieldSecondDerivative barrier variance value / 2) variance := by
  simpa only [killedGaussianDensity, if_pos below] using
    the_reflected_density_has_its_actual_variance_derivative barrier variance value positive

theorem the_killed_density_satisfies_the_actual_absorbing_heat_equation
    (barrier variance : Real) (positive : 0 < variance) :
    FirstPassage.ActualAbsorbingDiffusionAt (killedGaussianDensity barrier) variance barrier := by
  refine ⟨by simp [killedGaussianDensity], ?_⟩
  intro value below
  rw [(the_killed_density_has_the_actual_interior_variance_derivative
      barrier variance value positive below).deriv,
    (the_killed_density_has_the_actual_interior_second_derivative
      barrier variance value positive below).deriv]
  ring

theorem the_killed_density_has_the_actual_left_boundary_flux
    (barrier variance : Real) (positive : 0 < variance) :
    HasDerivWithinAt (killedGaussianDensity barrier variance)
      (-2 * barrier / variance * freeGaussianDensity variance barrier) (Set.Iic barrier) barrier := by
  exact (the_actual_barrier_derivative_has_the_negative_flux_sign barrier variance positive).hasDerivWithinAt.congr_of_mem
    (the_killed_density_agrees_on_the_closed_surviving_region barrier variance) (by simp)

theorem the_killed_density_has_zero_right_boundary_derivative (barrier variance : Real) :
    HasDerivWithinAt (killedGaussianDensity barrier variance) 0 (Set.Ici barrier) barrier := by
  apply (hasDerivWithinAt_const barrier (Set.Ici barrier) (0 : Real)).congr_of_mem _ (by simp)
  intro value above
  simp only [killedGaussianDensity, if_neg (not_lt.mpr (Set.mem_Ici.mp above))]

theorem the_killed_density_is_not_two_sided_differentiable_at_the_barrier
    (barrier variance : Real) (barrierPositive : 0 < barrier) (variancePositive : 0 < variance) :
    ¬DifferentiableAt Real (killedGaussianDensity barrier variance) barrier := by
  intro differentiable
  have left := (the_killed_density_has_the_actual_left_boundary_flux barrier variance variancePositive).derivWithin
    (uniqueDiffWithinAt_Iic barrier)
  have right := (the_killed_density_has_zero_right_boundary_derivative barrier variance).derivWithin
    (uniqueDiffWithinAt_Ici barrier)
  rw [differentiable.derivWithin (uniqueDiffWithinAt_Iic barrier)] at left
  rw [differentiable.derivWithin (uniqueDiffWithinAt_Ici barrier)] at right
  have negative := the_actual_barrier_derivative_is_strictly_negative barrier variance barrierPositive variancePositive
  rw [(the_actual_barrier_derivative_has_the_negative_flux_sign barrier variance variancePositive).deriv,
    ← left, right] at negative
  exact (lt_irrefl 0) negative

theorem a_totalized_two_sided_derivative_cannot_replace_the_physical_boundary_flux
    (barrier variance : Real) (barrierPositive : 0 < barrier) (variancePositive : 0 < variance) :
    deriv (killedGaussianDensity barrier variance) barrier = 0 ∧
      derivWithin (killedGaussianDensity barrier variance) (Set.Iic barrier) barrier < 0 := by
  refine ⟨deriv_zero_of_not_differentiableAt
    (the_killed_density_is_not_two_sided_differentiable_at_the_barrier
      barrier variance barrierPositive variancePositive), ?_⟩
  rw [(the_killed_density_has_the_actual_left_boundary_flux barrier variance variancePositive).derivWithin
    (uniqueDiffWithinAt_Iic barrier)]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) variancePositive)
    (the_free_gaussian_density_is_strictly_positive variance barrier variancePositive)

theorem zero_variance_initial_data_is_a_dirac_law_not_the_zero_density :
    gaussianReal 0 0 = Measure.dirac 0 ∧
      gaussianPDFReal 0 0 = 0 ∧
        gaussianReal 0 0 ≠ (volume.withDensity (fun value => ENNReal.ofReal (gaussianPDFReal 0 0 value))) := by
  refine ⟨gaussianReal_zero_var 0, gaussianPDFReal_zero_var 0, ?_⟩
  intro equality
  have mass := congrArg (fun law : Measure Real => law Set.univ) equality
  simp [gaussianPDFReal_zero_var] at mass

theorem the_image_density_is_an_actual_shifted_gaussian
    (barrier variance value : Real) (positive : 0 < variance) :
    freeGaussianDensity variance (2 * barrier - value) =
      gaussianPDFReal (2 * barrier) variance.toNNReal value := by
  have square : (2 * barrier - value) ^ 2 = (value - 2 * barrier) ^ 2 := by ring
  simp only [freeGaussianDensity, gaussianPDFReal, Real.coe_toNNReal _ positive.le, square]

theorem the_reflected_density_is_integrable
    (barrier variance : Real) (positive : 0 < variance) :
    Integrable (reflectedGaussianDensity barrier variance) := by
  have formula : reflectedGaussianDensity barrier variance = fun value =>
      gaussianPDFReal 0 variance.toNNReal value - gaussianPDFReal (2 * barrier) variance.toNNReal value := by
    funext value
    rw [reflectedGaussianDensity,
      the_free_density_is_the_actual_gaussian_density variance value positive,
      the_image_density_is_an_actual_shifted_gaussian barrier variance value positive]
  rw [formula]
  exact (integrable_gaussianPDFReal 0 variance.toNNReal).sub
    (integrable_gaussianPDFReal (2 * barrier) variance.toNNReal)

theorem the_gaussian_density_integral_is_its_actual_event_probability
    (mean variance : Real) (positive : 0 < variance) (event : Set Real) :
    (∫ value in event, gaussianPDFReal mean variance.toNNReal value) =
      (gaussianReal mean variance.toNNReal).real event := by
  change _ = (gaussianReal mean variance.toNNReal event).toReal
  rw [gaussianReal_apply_eq_integral mean (Real.toNNReal_pos.mpr positive).ne',
    ENNReal.toReal_ofReal (integral_nonneg (fun value => gaussianPDFReal_nonneg mean variance.toNNReal value))]

theorem the_image_mass_below_the_barrier_is_the_actual_free_tail
    (barrier variance : Real) (positive : 0 < variance) :
    (gaussianReal (2 * barrier) variance.toNNReal).real (Set.Iio barrier) =
      GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance := by
  letI : NoAtoms (gaussianReal 0 variance.toNNReal) :=
    noAtoms_gaussianReal (Real.toNNReal_pos.mpr positive).ne'
  have pushed := gaussianReal_map_const_sub (μ := 0) (v := variance.toNNReal) (2 * barrier)
  simp only [sub_zero] at pushed
  have preimage : (fun value : Real => 2 * barrier - value) ⁻¹' Set.Iio barrier = Set.Ioi barrier := by
    ext value
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
    constructor <;> intro inequality <;> linarith
  unfold GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction
  change (gaussianReal (2 * barrier) variance.toNNReal (Set.Iio barrier)).toReal =
    (gaussianReal 0 variance.toNNReal (Set.Ici barrier)).toReal
  rw [← pushed, Measure.map_apply (by fun_prop) measurableSet_Iio, preimage,
    measure_congr Ioi_ae_eq_Ici]

theorem the_surviving_density_integral_is_one_minus_twice_the_actual_gaussian_tail
    (barrier variance : Real) (positive : 0 < variance) :
    (∫ value in Set.Iio barrier, reflectedGaussianDensity barrier variance value) =
      1 - 2 * GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance := by
  have free : Integrable (freeGaussianDensity variance) := by
    have same := funext (fun value => the_free_density_is_the_actual_gaussian_density variance value positive)
    rw [same]
    exact integrable_gaussianPDFReal 0 variance.toNNReal
  have mirror : Integrable (fun value => freeGaussianDensity variance (2 * barrier - value)) := by
    have same := funext (fun value => the_image_density_is_an_actual_shifted_gaussian barrier variance value positive)
    rw [same]
    exact integrable_gaussianPDFReal (2 * barrier) variance.toNNReal
  have complement := probReal_compl_eq_one_sub (μ := gaussianReal 0 variance.toNNReal)
    (s := Set.Ici barrier) measurableSet_Ici
  simp only [Set.compl_Ici] at complement
  simp only [reflectedGaussianDensity]
  rw [integral_sub free.integrableOn mirror.integrableOn]
  simp_rw [the_image_density_is_an_actual_shifted_gaussian barrier variance _ positive,
    the_free_density_is_the_actual_gaussian_density variance _ positive]
  rw [the_gaussian_density_integral_is_its_actual_event_probability 0 variance positive,
    the_gaussian_density_integral_is_its_actual_event_probability (2 * barrier) variance positive,
    the_image_mass_below_the_barrier_is_the_actual_free_tail barrier variance positive,
    complement]
  unfold GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction
  ring

theorem clipping_above_the_barrier_keeps_the_actual_survival_integral
    (barrier variance : Real) (positive : 0 < variance) :
    (∫ value in Set.Iio barrier, killedGaussianDensity barrier variance value) =
      1 - 2 * GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance := by
  rw [← the_surviving_density_integral_is_one_minus_twice_the_actual_gaussian_tail barrier variance positive]
  apply setIntegral_congr_fun measurableSet_Iio
  intro value below
  exact the_killed_density_agrees_on_the_closed_surviving_region barrier variance
    (Set.mem_Iic.mpr (Set.mem_Iio.mp below).le)

/-- The density, derivatives, and Gaussian integrals are realized; increment and force records remain scalar inputs. -/
def densityRealizedReadout (barrier variance : Real) : SharpKFirstPassageReadout :=
  { SharpKFirstPassageReadout.Countermodels.assignedSharpKFirstPassageReadout with
    collapseBarrierValue := barrier
    varianceValue := variance
    unrestrictedDensityValueAt := freeGaussianDensity variance
    survivingDensityValueAt := killedGaussianDensity barrier variance
    varianceDerivativeOfSurvivingDensityValueAt := fun value => reflectedFieldSecondDerivative barrier variance value / 2
    secondFieldDerivativeOfSurvivingDensityValueAt := reflectedFieldSecondDerivative barrier variance
    survivingDensityIntegralValue := ∫ value in Set.Iio barrier, killedGaussianDensity barrier variance value
    rawGaussianTailFractionValue := GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance
    reflectedPriorCrossingFractionValue := GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance
    absorbedFirstCrossingFractionValue := 2 * GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance }

theorem the_density_readout_has_derivatives_of_the_same_actual_surface
    (barrier variance : Real) (positive : 0 < variance) :
    FirstPassage.RealizesDiffusionReadoutAt (killedGaussianDensity barrier) (densityRealizedReadout barrier variance) := by
  refine ⟨rfl, ?_⟩
  intro value below
  exact ⟨(the_killed_density_has_the_actual_interior_field_derivative barrier variance value positive below).differentiableAt,
    the_killed_density_has_the_actual_interior_variance_derivative barrier variance value positive below,
    the_killed_density_has_the_actual_interior_second_derivative barrier variance value positive below⟩

theorem the_density_formula_table_uses_actual_derivatives_and_gaussian_integrals
    (barrier variance : Real) (barrierPositive : 0 < barrier) (variancePositive : 0 < variance) :
    (densityRealizedReadout barrier variance).SourceFormulaAt ∧
      FirstPassage.RealizesDiffusionReadoutAt (killedGaussianDensity barrier) (densityRealizedReadout barrier variance) := by
  have derivatives := the_density_readout_has_derivatives_of_the_same_actual_surface barrier variance variancePositive
  have integralFormula := clipping_above_the_barrier_keeps_the_actual_survival_integral barrier variance variancePositive
  have tailPositive := FirstPassage.nondegenerate_gaussian_tails_have_positive_actual_probability
    barrier variance.toNNReal (Real.toNNReal_pos.mpr variancePositive).ne'
  change 0 < GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance at tailPositive
  refine ⟨?_, derivatives⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [SharpKFirstPassageReadout.FormulaDomainAt, densityRealizedReadout,
      SharpKFirstPassageReadout.Countermodels.assignedSharpKFirstPassageReadout,
      barrierPositive, variancePositive, Real.pi_pos, Real.pi_ne_zero]
  · intro value
    simp only [densityRealizedReadout, freeGaussianDensity, one_div, neg_div]
  · intro value below
    change killedGaussianDensity barrier variance value = _
    rw [the_killed_density_agrees_on_the_closed_surviving_region barrier variance (Set.mem_Iic.mpr below)]
    simp only [densityRealizedReadout, reflectedGaussianDensity, freeGaussianDensity, one_div, neg_div]
    ring
  · norm_num [SharpKFirstPassageReadout.EquationThreeThreeIndependentGaussianIncrementAt,
      densityRealizedReadout, SharpKFirstPassageReadout.Countermodels.assignedSharpKFirstPassageReadout]
  · exact (FirstPassage.realized_diffusion_readouts_are_equivalent_to_the_actual_selected_pde
      (killedGaussianDensity barrier) (densityRealizedReadout barrier variance) derivatives).mpr
        (the_killed_density_satisfies_the_actual_absorbing_heat_equation barrier variance variancePositive)
  · norm_num [SharpKFirstPassageReadout.EquationThreeSixLangevinAndPowerAt,
      densityRealizedReadout, SharpKFirstPassageReadout.Countermodels.assignedSharpKFirstPassageReadout, Real.pi_ne_zero]
  · change 0 ≤ (∫ value in Set.Iio barrier, killedGaussianDensity barrier variance value) ∧
      (∫ value in Set.Iio barrier, killedGaussianDensity barrier variance value) ≤ 1 ∧
      2 * GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance =
        1 - (∫ value in Set.Iio barrier, killedGaussianDensity barrier variance value)
    refine ⟨integral_nonneg (the_killed_density_is_nonnegative_and_absorbing
      barrier variance barrierPositive variancePositive).1, ?_, ?_⟩
    · rw [integralFormula]
      linarith
    · rw [integralFormula]
      ring
  · change 0 < GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance ∧
      GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance =
        GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance ∧
      2 * GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance =
        GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance +
          GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance
    exact ⟨tailPositive, rfl, by ring⟩

theorem actual_path_reflections_realize_the_density_table_event_probabilities
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law) (field : Real -> Sample -> Real)
    (barrier variance : Real) (variancePositive : 0 < variance)
    (firstHit : Sample -> Real) (reflection : Sample -> Sample)
    (measurableCurrent : Measurable (field variance))
    (measurableCrossing : MeasurableSet (FirstPassage.crossedBy field (Set.Ici 0) barrier variance))
    (gaussian : HasLaw (field variance) (gaussianReal 0 variance.toNNReal) law)
    (reflects : ∀ᵐ initial ∂law, FirstPassage.ReflectsAfterFirstHitAt field (Set.Ici 0) barrier variance firstHit reflection initial)
    (preserves : MeasurePreserving reflection law law) :
    FirstPassage.RealizesFirstPassageReadoutAt field law (Set.Ici 0) variance (densityRealizedReadout barrier variance) := by
  have tail : law.real {initial | barrier ≤ field variance initial} =
      GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance := by
    unfold GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction
    change (law (field variance ⁻¹' Set.Ici barrier)).toReal = _
    rw [← Measure.map_apply measurableCurrent measurableSet_Ici, gaussian.map_eq]
    rfl
  have returned := FirstPassage.law_preserving_first_hit_reflection_gives_the_actual_returned_tail_probability
    field law (Set.Ici 0) barrier variance (Set.mem_Ici.mpr variancePositive.le) firstHit reflection
      measurableCurrent measurableCrossing reflects preserves
  have noAtom := FirstPassage.a_nondegenerate_gaussian_endpoint_has_no_barrier_atom field law variance barrier
    variance.toNNReal (Real.toNNReal_pos.mpr variancePositive).ne' measurableCurrent gaussian
  rw [noAtom.2] at returned
  have absorbed := FirstPassage.law_preserving_path_reflection_doubles_the_actual_gaussian_tail
    field law normalized (Set.Ici 0) barrier variance (Set.mem_Ici.mpr variancePositive.le) firstHit reflection
      measurableCurrent measurableCrossing variance.toNNReal (Real.toNNReal_pos.mpr variancePositive).ne'
        gaussian reflects preserves
  refine ⟨rfl, tail.symm, ?_, ?_⟩
  · change GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance = _
    rw [← tail]
    exact (congrArg ENNReal.toReal returned).symm
  · change 2 * GaussianCrossingRates.SharpKTwoTime.gaussianTailFraction barrier variance = _
    rw [← tail]
    exact absorbed.symm

theorem actual_free_gaussian_diffusion_does_not_supply_the_absorbing_boundary :
    (∀ value : Real,
      deriv (fun variance => freeGaussianDensity variance value) 1 =
        (1 / 2 : Real) * deriv (deriv (freeGaussianDensity 1)) value) ∧
      ¬FirstPassage.ActualAbsorbingDiffusionAt freeGaussianDensity 1 1 := by
  constructor
  · intro value
    rw [(the_free_density_has_its_actual_variance_derivative 1 value (by norm_num)).deriv,
      the_free_density_second_derivative_is_not_an_assigned_readout 1 (by norm_num) value]
    ring
  · intro absorbing
    exact (ne_of_gt (the_free_gaussian_density_is_strictly_positive 1 1 (by norm_num))) absorbing.1

theorem the_unit_reflected_density_has_a_strictly_negative_second_derivative_at_zero :
    deriv (deriv (reflectedGaussianDensity 1 1)) 0 < 0 := by
  rw [the_reflected_second_derivative_is_the_derivative_of_the_same_density 1 1 0 (by norm_num)]
  have atZero := the_free_gaussian_density_is_strictly_positive 1 0 (by norm_num)
  have atTwo := the_free_gaussian_density_is_strictly_positive 1 2 (by norm_num)
  norm_num [reflectedFieldSecondDerivative, gaussianFieldSecondDerivative]
  exact (neg_neg_of_pos atZero).trans (mul_pos (by norm_num : (0 : Real) < 3) atTwo)

theorem the_legacy_density_formula_is_the_same_reflection_extension :
    SharpKFirstPassageReadout.Countermodels.assignedSharpKFirstPassageReadout.survivingDensityValueAt =
      reflectedGaussianDensity 1 1 := by
  funext value
  simp only [SharpKFirstPassageReadout.Countermodels.assignedSharpKFirstPassageReadout,
    reflectedGaussianDensity, freeGaussianDensity, mul_one, one_div, neg_div]
  ring

theorem the_legacy_zero_second_derivative_cannot_realize_its_own_density :
    ¬∃ surface : Real -> Real -> Real,
      FirstPassage.RealizesDiffusionReadoutAt surface
        SharpKFirstPassageReadout.Countermodels.assignedSharpKFirstPassageReadout := by
  rintro ⟨surface, realizes⟩
  have derivative := (realizes.2 0 (by norm_num
    [SharpKFirstPassageReadout.Countermodels.assignedSharpKFirstPassageReadout])).2.2.deriv
  have same := congrArg (fun density : Real -> Real => deriv (deriv density) 0) realizes.1
  rw [the_legacy_density_formula_is_the_same_reflection_extension] at same
  have negative := the_unit_reflected_density_has_a_strictly_negative_second_derivative_at_zero
  norm_num [SharpKFirstPassageReadout.Countermodels.assignedSharpKFirstPassageReadout] at derivative same
  linarith

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SharpKDensity

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SharpKMassSpectrum

noncomputable section

open MeasureTheory ProbabilityTheory Filter SharpKDensity GaussianCrossingRates
open scoped Topology

def logarithmicMassDerivative (quantity : Real -> Real) (mass : Real) : Real :=
  mass * deriv quantity mass

def VarianceCalibrationAt (varianceAtMass : Real -> Real) (mass logarithmicSlope : Real) : Prop :=
  HasDerivAt varianceAtMass (varianceAtMass mass / mass * logarithmicSlope) mass

def firstPassageFractionAtMass {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field : Real -> Sample -> Real) (barrier : Real)
    (varianceAtMass : Real -> Real) (mass : Real) : Real :=
  SharpKReflection.absorbedFraction law field barrier (varianceAtMass mass)

def signedCumulativeFractionDerivative (barrier variance logarithmicSlope : Real) : Real :=
  logarithmicSlope * barrier * freeGaussianDensity variance barrier

def normalizedDifferentialAbundance (barrier variance logarithmicSlope : Real) : Real :=
  -signedCumulativeFractionDerivative barrier variance logarithmicSlope

def physicalBoundaryAbundance (barrier variance logarithmicSlope : Real) : Real :=
  logarithmicSlope * (variance / 2) *
    derivWithin (killedGaussianDensity barrier variance) (Set.Iic barrier) barrier

def literallyPrintedBoundaryDerivative (barrier variance logarithmicSlope : Real) : Real :=
  logarithmicSlope * (-variance / 2) *
    derivWithin (killedGaussianDensity barrier variance) (Set.Iic barrier) barrier

/-- Equation (3.8) literally prints an inner log-mass derivative and an additional variance slope. -/
def literallyPrintedEquationThreeEight (survivalFractionAtMass : Real -> Real)
    (mass logarithmicSlope : Real) : Real :=
  -logarithmicSlope * logarithmicMassDerivative survivalFractionAtMass mass

/-- Equation (3.7) identifies a mass assignment with a path probability; the identification is an input. -/
def CumulativeHaloMassIdentificationNear {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field : Real -> Sample -> Real) (barrier : Real)
    (varianceAtMass cumulativeHaloMassDensity : Real -> Real) (totalDensity mass : Real) : Prop :=
  cumulativeHaloMassDensity =ᶠ[nhds mass]
    fun selected => totalDensity * firstPassageFractionAtMass law field barrier varianceAtMass selected

theorem the_logarithmic_readout_is_an_actual_log_mass_coordinate_derivative
    (quantity : Real -> Real) (mass derivative : Real) (calculation : HasDerivAt quantity derivative mass) :
    HasDerivAt (fun logarithmicDisplacement => quantity (mass * Real.exp logarithmicDisplacement))
      (logarithmicMassDerivative quantity mass) 0 := by
  have coordinate : HasDerivAt (fun displacement : Real => mass * Real.exp displacement) mass 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul mass
  have atCoordinate : HasDerivAt quantity derivative (mass * Real.exp 0) := by
    simpa only [Real.exp_zero, mul_one] using calculation
  have composed := atCoordinate.comp 0 coordinate
  simpa only [Real.exp_zero, mul_one, logarithmicMassDerivative, calculation.deriv, mul_comm] using composed

theorem actual_reflection_and_mass_calibration_give_the_signed_cumulative_derivative
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (field : Real -> Sample -> Real) (barrier mass logarithmicSlope : Real)
    (varianceAtMass : Real -> Real) (massPositive : 0 < mass) (variancePositive : 0 < varianceAtMass mass)
    (calibration : VarianceCalibrationAt varianceAtMass mass logarithmicSlope)
    (family : SharpKReflection.ReflectedGaussianFamilyNear law field barrier (varianceAtMass mass))
    (calculation : SharpKTwoTime.GaussianTailDerivativeCalculation barrier (varianceAtMass mass)) :
    HasDerivAt (firstPassageFractionAtMass law field barrier varianceAtMass)
      (signedCumulativeFractionDerivative barrier (varianceAtMass mass) logarithmicSlope / mass) mass := by
  have varianceDerivative := SharpKReflection.reflection_doubling_and_gaussian_tail_calculus_give_the_actual_first_passage_rate
    law normalized field barrier (varianceAtMass mass) family calculation
  convert varianceDerivative.comp mass calibration using 1
  rw [← the_free_density_is_the_actual_gaussian_density (varianceAtMass mass) barrier variancePositive]
  unfold signedCumulativeFractionDerivative
  field_simp [massPositive.ne', variancePositive.ne']

theorem actual_first_passage_mass_readout_retains_the_signed_chain_rule
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (field : Real -> Sample -> Real) (barrier mass logarithmicSlope : Real)
    (varianceAtMass : Real -> Real) (massPositive : 0 < mass) (variancePositive : 0 < varianceAtMass mass)
    (calibration : VarianceCalibrationAt varianceAtMass mass logarithmicSlope)
    (family : SharpKReflection.ReflectedGaussianFamilyNear law field barrier (varianceAtMass mass))
    (calculation : SharpKTwoTime.GaussianTailDerivativeCalculation barrier (varianceAtMass mass)) :
    logarithmicMassDerivative (firstPassageFractionAtMass law field barrier varianceAtMass) mass =
      signedCumulativeFractionDerivative barrier (varianceAtMass mass) logarithmicSlope := by
  rw [logarithmicMassDerivative,
    (actual_reflection_and_mass_calibration_give_the_signed_cumulative_derivative law normalized field
      barrier mass logarithmicSlope varianceAtMass massPositive variancePositive calibration family calculation).deriv]
  field_simp [massPositive.ne']

theorem the_actual_left_boundary_gives_positive_abundance_with_the_positive_variance_factor
    (barrier variance logarithmicSlope : Real) (variancePositive : 0 < variance) :
    physicalBoundaryAbundance barrier variance logarithmicSlope =
      normalizedDifferentialAbundance barrier variance logarithmicSlope := by
  unfold physicalBoundaryAbundance normalizedDifferentialAbundance signedCumulativeFractionDerivative
  rw [(the_killed_density_has_the_actual_left_boundary_flux barrier variance variancePositive).derivWithin
    (uniqueDiffWithinAt_Iic barrier)]
  field_simp [variancePositive.ne']

theorem the_literal_negative_variance_factor_is_the_signed_cumulative_derivative
    (barrier variance logarithmicSlope : Real) (variancePositive : 0 < variance) :
    literallyPrintedBoundaryDerivative barrier variance logarithmicSlope =
      signedCumulativeFractionDerivative barrier variance logarithmicSlope := by
  unfold literallyPrintedBoundaryDerivative signedCumulativeFractionDerivative
  rw [(the_killed_density_has_the_actual_left_boundary_flux barrier variance variancePositive).derivWithin
    (uniqueDiffWithinAt_Iic barrier)]
  field_simp [variancePositive.ne']

theorem the_hierarchical_branch_separates_negative_cumulative_derivative_and_positive_abundance
    (barrier variance logarithmicSlope : Real) (barrierPositive : 0 < barrier)
    (variancePositive : 0 < variance) (decreasing : logarithmicSlope < 0) :
    signedCumulativeFractionDerivative barrier variance logarithmicSlope < 0 ∧
      0 < normalizedDifferentialAbundance barrier variance logarithmicSlope ∧
        literallyPrintedBoundaryDerivative barrier variance logarithmicSlope ≠
          normalizedDifferentialAbundance barrier variance logarithmicSlope := by
  have negative : signedCumulativeFractionDerivative barrier variance logarithmicSlope < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos decreasing barrierPositive)
      (the_free_gaussian_density_is_strictly_positive variance barrier variancePositive)
  have abundancePositive : 0 < normalizedDifferentialAbundance barrier variance logarithmicSlope := neg_pos.mpr negative
  refine ⟨negative, abundancePositive, ?_⟩
  rw [the_literal_negative_variance_factor_is_the_signed_cumulative_derivative barrier variance logarithmicSlope variancePositive]
  exact ne_of_lt (negative.trans abundancePositive)

theorem a_cumulative_halo_mass_identification_transports_both_signed_and_positive_readouts
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (field : Real -> Sample -> Real) (barrier mass logarithmicSlope totalDensity : Real)
    (varianceAtMass cumulativeHaloMassDensity : Real -> Real)
    (massPositive : 0 < mass) (variancePositive : 0 < varianceAtMass mass) (densityPositive : 0 < totalDensity)
    (calibration : VarianceCalibrationAt varianceAtMass mass logarithmicSlope)
    (family : SharpKReflection.ReflectedGaussianFamilyNear law field barrier (varianceAtMass mass))
    (calculation : SharpKTwoTime.GaussianTailDerivativeCalculation barrier (varianceAtMass mass))
    (identification : CumulativeHaloMassIdentificationNear law field barrier varianceAtMass
      cumulativeHaloMassDensity totalDensity mass) :
    logarithmicMassDerivative cumulativeHaloMassDensity mass / totalDensity =
      signedCumulativeFractionDerivative barrier (varianceAtMass mass) logarithmicSlope ∧
      -logarithmicMassDerivative cumulativeHaloMassDensity mass / totalDensity =
        normalizedDifferentialAbundance barrier (varianceAtMass mass) logarithmicSlope := by
  have derivative := ((actual_reflection_and_mass_calibration_give_the_signed_cumulative_derivative
    law normalized field barrier mass logarithmicSlope varianceAtMass massPositive variancePositive
    calibration family calculation).const_mul totalDensity).congr_of_eventuallyEq identification
  rw [logarithmicMassDerivative, derivative.deriv]
  unfold normalizedDifferentialAbundance
  constructor <;> field_simp [massPositive.ne', densityPositive.ne']

theorem the_literal_equation_three_eight_keeps_its_extra_log_mass_slope
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (field : Real -> Sample -> Real) (barrier mass logarithmicSlope : Real)
    (varianceAtMass : Real -> Real) (massPositive : 0 < mass) (variancePositive : 0 < varianceAtMass mass)
    (calibration : VarianceCalibrationAt varianceAtMass mass logarithmicSlope)
    (family : SharpKReflection.ReflectedGaussianFamilyNear law field barrier (varianceAtMass mass))
    (calculation : SharpKTwoTime.GaussianTailDerivativeCalculation barrier (varianceAtMass mass)) :
    literallyPrintedEquationThreeEight
      (fun selected => 1 - firstPassageFractionAtMass law field barrier varianceAtMass selected)
      mass logarithmicSlope =
        -logarithmicSlope * normalizedDifferentialAbundance barrier (varianceAtMass mass) logarithmicSlope := by
  have derivative := (hasDerivAt_const mass (1 : Real)).sub
    (actual_reflection_and_mass_calibration_give_the_signed_cumulative_derivative law normalized field
      barrier mass logarithmicSlope varianceAtMass massPositive variancePositive calibration family calculation)
  change HasDerivAt (fun selected => 1 - firstPassageFractionAtMass law field barrier varianceAtMass selected)
    (0 - signedCumulativeFractionDerivative barrier (varianceAtMass mass) logarithmicSlope / mass) mass at derivative
  unfold literallyPrintedEquationThreeEight logarithmicMassDerivative normalizedDifferentialAbundance
  rw [derivative.deriv]
  field_simp [massPositive.ne']
  ring

def inverseSquareMassVariance (mass : Real) : Real := (mass ^ 2)⁻¹

theorem the_inverse_square_mass_curve_has_actual_logarithmic_slope_minus_two
    (mass : Real) (massPositive : 0 < mass) :
    VarianceCalibrationAt inverseSquareMassVariance mass (-2) := by
  have derivative := ((hasDerivAt_id mass).pow 2).inv (pow_ne_zero 2 massPositive.ne')
  simp only [Pi.pow_apply, id, Nat.reduceSub, pow_one, mul_one] at derivative
  unfold VarianceCalibrationAt
  convert derivative using 1
  unfold inverseSquareMassVariance
  field_simp [massPositive.ne']
  ring

theorem a_constant_variance_curve_cannot_have_a_negative_logarithmic_mass_slope
    (mass variance logarithmicSlope : Real) (massPositive : 0 < mass) (variancePositive : 0 < variance)
    (decreasing : logarithmicSlope < 0) :
    ¬VarianceCalibrationAt (fun _ => variance) mass logarithmicSlope := by
  intro calibration
  have assigned := calibration.deriv
  simp only [deriv_const] at assigned
  have negative : variance / mass * logarithmicSlope < 0 :=
    mul_neg_of_pos_of_neg (div_pos variancePositive massPositive) decreasing
  rw [← assigned] at negative
  exact (lt_irrefl 0) negative

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SharpKMassSpectrum

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SharpKDensity

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem the_free_density_field_derivative_decays_at_both_infinite_endpoints
    (variance : Real) (positive : 0 < variance) :
    Tendsto (gaussianFieldDerivative variance) atTop (nhds 0) ∧
      Tendsto (gaussianFieldDerivative variance) atBot (nhds 0) := by
  have envelope : Tendsto (fun value : Real => Real.exp (-(1 / 2) * value)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : Real) < 0))
  have polynomial := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
    (by positivity : 0 < 1 / (2 * variance)) 1).tendsto_zero_of_tendsto envelope
  simp only [Real.rpow_one] at polynomial
  have upper : Tendsto (gaussianFieldDerivative variance) atTop (nhds 0) := by
    convert polynomial.const_mul ((-1 / variance) * (Real.sqrt (2 * Real.pi * variance))⁻¹) using 1
    · funext value
      unfold gaussianFieldDerivative freeGaussianDensity
      rw [show -(value ^ 2) / (2 * variance) = -(1 / (2 * variance)) * value ^ 2 by ring]
      ring
    · simp
  have odd : ∀ value, gaussianFieldDerivative variance (-value) = -gaussianFieldDerivative variance value := by
    intro value
    unfold gaussianFieldDerivative freeGaussianDensity
    simp only [neg_sq]
    ring
  refine ⟨upper, ?_⟩
  have reflected := (upper.comp tendsto_neg_atBot_atTop).neg
  simpa only [Function.comp_def, odd, neg_neg, neg_zero] using reflected

theorem the_reflected_density_has_zero_lower_boundary_derivative
    (barrier variance : Real) (positive : 0 < variance) :
    Tendsto (deriv (reflectedGaussianDensity barrier variance)) atBot (nhds 0) := by
  have free := the_free_density_field_derivative_decays_at_both_infinite_endpoints variance positive
  have mirror : Tendsto (fun value : Real => 2 * barrier - value) atBot atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_left atBot (2 * barrier) tendsto_neg_atBot_atTop
  have calculation := free.2.add (free.1.comp mirror)
  have derivative : deriv (reflectedGaussianDensity barrier variance) = reflectedFieldDerivative barrier variance :=
    funext (fun value => (the_reflected_density_has_its_actual_field_derivative barrier variance value positive).deriv)
  rw [derivative]
  simpa only [reflectedFieldDerivative, Function.comp_def, add_zero] using calculation

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SharpKDensity

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SharpKMassSpectrum

noncomputable section

open MeasureTheory ProbabilityTheory Filter SharpKDensity GaussianCrossingRates
open scoped Topology

def RealizesMassSpectrumDensityAt (readout : EquationThreeNineMassSpectrumReadout) : Prop :=
  ∀ mass, readout.massInSelectedDomainAt mass ->
    VarianceCalibrationAt readout.varianceValueAt mass (readout.logarithmicVarianceDerivativeValueAt mass) ∧
      HasDerivWithinAt (killedGaussianDensity readout.collapseBarrierValue (readout.varianceValueAt mass))
        (readout.absorbingBarrierDerivativeJumpValueAt mass) (Set.Iic readout.collapseBarrierValue) readout.collapseBarrierValue ∧
      Tendsto (deriv (reflectedGaussianDensity readout.collapseBarrierValue (readout.varianceValueAt mass))) atBot (nhds 0)

theorem the_normalized_abundance_has_the_linear_barrier_and_squared_exponent
    (barrier variance logarithmicSlope : Real) :
    normalizedDifferentialAbundance barrier variance logarithmicSlope =
      -(1 / Real.sqrt (2 * Real.pi)) * (barrier / Real.sqrt variance) *
        Real.exp (-(barrier ^ 2 / (2 * variance))) * logarithmicSlope := by
  unfold normalizedDifferentialAbundance signedCumulativeFractionDerivative freeGaussianDensity
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  simp only [mul_inv_rev, div_eq_mul_inv, neg_mul]
  ring

/-- Density and event readouts are computed from one path family and one actual mass calibration. -/
def pathRealizedMassReadout {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field : Real -> Sample -> Real)
    (template : EquationThreeNineMassSpectrumReadout) : EquationThreeNineMassSpectrumReadout :=
  { template with
    differentialMassDensityPerLogMassValueAt := fun mass =>
      template.totalMassDensityValue *
        -logarithmicMassDerivative (firstPassageFractionAtMass law field template.collapseBarrierValue template.varianceValueAt) mass
    absorbingBarrierDerivativeJumpValueAt := fun mass =>
      derivWithin (killedGaussianDensity template.collapseBarrierValue (template.varianceValueAt mass))
        (Set.Iic template.collapseBarrierValue) template.collapseBarrierValue
    literallyPrintedBoundaryMassDerivativeValueAt := fun mass =>
      literallyPrintedBoundaryDerivative template.collapseBarrierValue (template.varianceValueAt mass)
        (template.logarithmicVarianceDerivativeValueAt mass)
    literallyPrintedGaussianMassDerivativeValueAt := fun mass =>
      -(1 / Real.sqrt (2 * Real.pi)) * (template.collapseBarrierValue ^ 2 / Real.sqrt (template.varianceValueAt mass)) *
        Real.exp (-(template.collapseBarrierValue / (2 * template.varianceValueAt mass))) *
          template.logarithmicVarianceDerivativeValueAt mass }

theorem the_path_mass_readout_uses_actual_calibration_and_both_boundary_endpoints
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (field : Real -> Sample -> Real) (template : EquationThreeNineMassSpectrumReadout)
    (domain : template.FormulaDomainAt)
    (calibrations : ∀ mass, template.massInSelectedDomainAt mass ->
      VarianceCalibrationAt template.varianceValueAt mass (template.logarithmicVarianceDerivativeValueAt mass)) :
    RealizesMassSpectrumDensityAt (pathRealizedMassReadout law field template) := by
  intro mass selected
  have positive := domain.2.2.2.2.2.1 mass selected
  refine ⟨calibrations mass selected, ?_, the_reflected_density_has_zero_lower_boundary_derivative
    template.collapseBarrierValue (template.varianceValueAt mass) positive⟩
  exact (the_killed_density_has_the_actual_left_boundary_flux template.collapseBarrierValue
    (template.varianceValueAt mass) positive).differentiableWithinAt.hasDerivWithinAt

theorem actual_reflection_and_calibration_supply_the_mass_spectrum_formula_table
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (field : Real -> Sample -> Real) (template : EquationThreeNineMassSpectrumReadout)
    (domain : template.FormulaDomainAt)
    (calibrations : ∀ mass, template.massInSelectedDomainAt mass ->
      VarianceCalibrationAt template.varianceValueAt mass (template.logarithmicVarianceDerivativeValueAt mass))
    (families : ∀ mass, template.massInSelectedDomainAt mass ->
      SharpKReflection.ReflectedGaussianFamilyNear law field template.collapseBarrierValue (template.varianceValueAt mass))
    (calculations : ∀ mass, template.massInSelectedDomainAt mass ->
      SharpKTwoTime.GaussianTailDerivativeCalculation template.collapseBarrierValue (template.varianceValueAt mass)) :
    (pathRealizedMassReadout law field template).SourceFormulaAt ∧
      RealizesMassSpectrumDensityAt (pathRealizedMassReadout law field template) := by
  have actual : ∀ mass, template.massInSelectedDomainAt mass ->
      (pathRealizedMassReadout law field template).differentialMassDensityPerLogMassValueAt mass /
          template.totalMassDensityValue =
        normalizedDifferentialAbundance template.collapseBarrierValue (template.varianceValueAt mass)
          (template.logarithmicVarianceDerivativeValueAt mass) := by
    intro mass selected
    have derivative := actual_first_passage_mass_readout_retains_the_signed_chain_rule law normalized field
      template.collapseBarrierValue mass (template.logarithmicVarianceDerivativeValueAt mass) template.varianceValueAt
      (domain.2.2.1 mass selected) (domain.2.2.2.2.2.1 mass selected)
      (calibrations mass selected) (families mass selected) (calculations mass selected)
    change template.totalMassDensityValue * -logarithmicMassDerivative
      (firstPassageFractionAtMass law field template.collapseBarrierValue template.varianceValueAt) mass /
        template.totalMassDensityValue = _
    rw [derivative]
    unfold normalizedDifferentialAbundance
    field_simp [domain.2.2.2.1.ne']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    the_path_mass_readout_uses_actual_calibration_and_both_boundary_endpoints law field template domain calibrations⟩
  · exact domain
  · intro mass selected
    change (pathRealizedMassReadout law field template).differentialMassDensityPerLogMassValueAt mass /
      template.totalMassDensityValue = physicalBoundaryAbundance template.collapseBarrierValue
        (template.varianceValueAt mass) (template.logarithmicVarianceDerivativeValueAt mass)
    rw [actual mass selected]
    exact (the_actual_left_boundary_gives_positive_abundance_with_the_positive_variance_factor
      template.collapseBarrierValue (template.varianceValueAt mass)
      (template.logarithmicVarianceDerivativeValueAt mass) (domain.2.2.2.2.2.1 mass selected)).symm
  · intro mass selected
    exact (actual mass selected).trans (the_normalized_abundance_has_the_linear_barrier_and_squared_exponent
      template.collapseBarrierValue (template.varianceValueAt mass) (template.logarithmicVarianceDerivativeValueAt mass))
  · intro mass _selected
    rfl
  · intro mass _selected
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem the_nonunit_mass_control_has_an_actual_variance_curve_and_negative_boundary_derivative :
    RealizesMassSpectrumDensityAt EquationThreeNineMassSpectrumReadout.Countermodels.reflectionConsistentNonunitBarrierReadout := by
  intro mass selected
  change mass = 1 at selected
  subst mass
  refine ⟨?_, ?_, ?_⟩
  · exact the_inverse_square_mass_curve_has_actual_logarithmic_slope_minus_two 1 (by norm_num)
  · convert the_killed_density_has_the_actual_left_boundary_flux 2 1 (by norm_num) using 1 <;>
      norm_num [EquationThreeNineMassSpectrumReadout.Countermodels.reflectionConsistentNonunitBarrierReadout, freeGaussianDensity]
    ring
  · convert the_reflected_density_has_zero_lower_boundary_derivative 2 1 (by norm_num) using 1
    norm_num [EquationThreeNineMassSpectrumReadout.Countermodels.reflectionConsistentNonunitBarrierReadout]

open EquationThreeNineMassSpectrumReadout.Countermodels

theorem every_realized_hierarchical_mass_readout_separates_cumulative_sign_and_abundance
    (readout : EquationThreeNineMassSpectrumReadout) (source : readout.SourceFormulaAt)
    (realizes : RealizesMassSpectrumDensityAt readout) :
    readout.literallyPrintedBoundaryMassDerivativeValueAt readout.selectedMassValue ≠
      readout.differentialMassDensityPerLogMassValueAt readout.selectedMassValue / readout.totalMassDensityValue := by
  have selected := source.1.2.1
  have jump := (realizes readout.selectedMassValue selected).2.1.derivWithin
    (uniqueDiffWithinAt_Iic readout.collapseBarrierValue)
  have printed := source.2.2.2.1 readout.selectedMassValue selected
  have physical := source.2.1 readout.selectedMassValue selected
  rw [← jump] at printed physical
  change readout.literallyPrintedBoundaryMassDerivativeValueAt readout.selectedMassValue =
    literallyPrintedBoundaryDerivative readout.collapseBarrierValue (readout.varianceValueAt readout.selectedMassValue)
      (readout.logarithmicVarianceDerivativeValueAt readout.selectedMassValue) at printed
  change readout.differentialMassDensityPerLogMassValueAt readout.selectedMassValue / readout.totalMassDensityValue =
    physicalBoundaryAbundance readout.collapseBarrierValue (readout.varianceValueAt readout.selectedMassValue)
      (readout.logarithmicVarianceDerivativeValueAt readout.selectedMassValue) at physical
  rw [printed, physical, the_actual_left_boundary_gives_positive_abundance_with_the_positive_variance_factor
    _ _ _ (source.1.2.2.2.2.2.1 readout.selectedMassValue selected)]
  exact (the_hierarchical_branch_separates_negative_cumulative_derivative_and_positive_abundance
    _ _ _ source.1.2.2.2.2.1 (source.1.2.2.2.2.2.1 readout.selectedMassValue selected)
      (source.1.2.2.2.2.2.2 readout.selectedMassValue selected)).2.2

def ActualNonunitDensityAndMassControl : Prop :=
  reflectionConsistentNonunitBarrierReadout.SourceFormulaAt ∧
    RealizesMassSpectrumDensityAt reflectionConsistentNonunitBarrierReadout

theorem the_nonunit_density_and_mass_control_is_actually_realized : ActualNonunitDensityAndMassControl :=
  ⟨nonunit_barrier_realizes_reflection_consistent_and_printed_values,
    the_nonunit_mass_control_has_an_actual_variance_curve_and_negative_boundary_derivative⟩

theorem the_actual_nonunit_mass_control_rejects_the_literal_gaussian_expression :
    ActualNonunitDensityAndMassControl ∧
      ¬reflectionConsistentNonunitBarrierReadout.PrintedExpressionEqualsPhysicalMassSpectrumAt :=
  ⟨the_nonunit_density_and_mass_control_is_actually_realized,
    literal_printed_typography_does_not_equal_physical_first_passage_result.2⟩

theorem the_actual_nonunit_mass_control_rejects_the_squared_prefactor_hybrid :
    ActualNonunitDensityAndMassControl ∧
      ¬reflectionConsistentNonunitBarrierReadout.HybridSquaredPrefactorGaussianAt :=
  ⟨the_nonunit_density_and_mass_control_is_actually_realized,
    squared_prefactor_hybrid_does_not_equal_reflection_derived_spectrum.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem the_literal_boundary_expression_is_not_positive_abundance_in_the_actual_nonunit_control :
    ActualNonunitDensityAndMassControl ∧
      reflectionConsistentNonunitBarrierReadout.literallyPrintedBoundaryMassDerivativeValueAt 1 ≠
        reflectionConsistentNonunitBarrierReadout.differentialMassDensityPerLogMassValueAt 1 /
          reflectionConsistentNonunitBarrierReadout.totalMassDensityValue := by
  refine ⟨the_nonunit_density_and_mass_control_is_actually_realized, ?_⟩
  intro equality
  norm_num [reflectionConsistentNonunitBarrierReadout] at equality
  have positive : 0 < ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹) * Real.exp (-2 : Real) :=
    mul_pos (by positivity) (Real.exp_pos _)
  nlinarith

theorem the_nonunit_mass_curve_detects_a_spurious_second_logarithmic_slope :
    VarianceCalibrationAt inverseSquareMassVariance 1 (-2) ∧
      0 < physicalBoundaryAbundance 2 1 (-2) ∧
        -(-2 : Real) * physicalBoundaryAbundance 2 1 (-2) ≠ physicalBoundaryAbundance 2 1 (-2) := by
  have positive : 0 < physicalBoundaryAbundance 2 1 (-2) := by
    rw [the_actual_left_boundary_gives_positive_abundance_with_the_positive_variance_factor 2 1 (-2) (by norm_num)]
    exact (the_hierarchical_branch_separates_negative_cumulative_derivative_and_positive_abundance
      2 1 (-2) (by norm_num) (by norm_num) (by norm_num)).2.1
  refine ⟨the_inverse_square_mass_curve_has_actual_logarithmic_slope_minus_two 1 (by norm_num), positive, ?_⟩
  intro equality
  linarith

open PhysicsLogic.Framework.ThresholdedCollapseAbundanceContext.Countermodels

set_option backward.isDefEq.respectTransparency false in
theorem both_shared_abundance_controls_have_the_actual_negative_left_boundary_derivative :
    HasDerivWithinAt (killedGaussianDensity 1 1)
        physicalBond1991SharpKAbundanceReadout.absorbingBarrierDerivativeJumpValue (Set.Iic 1) 1 ∧
      HasDerivWithinAt (killedGaussianDensity 2 1)
        physicalBond1991NonunitBarrierAbundanceReadout.absorbingBarrierDerivativeJumpValue (Set.Iic 2) 2 := by
  constructor
  · convert the_killed_density_has_the_actual_left_boundary_flux 1 1 (by norm_num) using 1
    norm_num [physicalBond1991SharpKAbundanceReadout, physicalPressSchechter1974AbundanceReadout, freeGaussianDensity]
  · convert the_killed_density_has_the_actual_left_boundary_flux 2 1 (by norm_num) using 1
    norm_num [physicalBond1991NonunitBarrierAbundanceReadout, physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout, freeGaussianDensity]
    ring

end

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SharpKMassSpectrum
