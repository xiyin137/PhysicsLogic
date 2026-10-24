import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.ReductionAndOntologyPositions
import PhysicsLogic.Framework.CriticalCollapseScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Formal Logic of Choptuik 1993

This module parses Matthew Choptuik's *Universality and Scaling in
Gravitational Collapse of a Massless Scalar Field*. It separates the
scale-free Einstein-scalar setup, adaptive numerical reliability claim,
threshold search, black-hole mass fit, discrete-echo evidence, cross-family
universality evidence, and infinitesimal-mass interpretation.

The paper explicitly presents the echoing, universality, and mass-scaling
claims as conjectures supported by numerical evidence. They are not promoted
to mathematical theorems here. The finite-difference calculation, convergence
assessment, threshold search, profile comparison, and power-law fit are named
theorem hypotheses. The shared framework is used only for the repeated
threshold/outcome/mass-scaling inference.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Choptuik1993

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ReductionAndOntologyPositions

universe u

structure ChoptuikTypes where
  Family : Type u
  Parameter : Type u
  Evolution : Type u
  Mass : Type u
  Exponent : Type u
  Regime : Type u
  NumericalRun : Type u
  Profile : Type u
  Scale : Type u
  Theory : Type u
  World : Type u

abbrev SharedCriticalCollapseModel (T : ChoptuikTypes) :=
  CriticalCollapseScalingModel
    T.Family T.Parameter T.Evolution T.Mass T.Exponent T.Regime

/--
Choptuik's adaptive numerical threshold-and-mass-fit route. The token remains
distinct from the radiation-fluid route used by Evans and Coleman.
-/
inductive ChoptuikCriticalCollapseDerivation where
  | adaptiveScalarThresholdSearchAndMassFit
deriving DecidableEq, Repr

/--
Paper-local scalar readout for the load-bearing numerical formulas on
Physical Review Letters pp. 10-11. The threshold search and least-squares fit
remain imported numerical physics; the readout retains the printed horizon
mass relation, equation (12), and Table II exponent range as value logic.
-/
structure MassScalingFormulaReadout (T : ChoptuikTypes) where
  family : T.Family
  criticalParameter : T.Parameter
  supercriticalParameter : T.Parameter
  blackHoleMass : T.Mass
  exponent : T.Exponent
  regime : T.Regime
  criticalParameterValue : Real
  supercriticalParameterValue : Real
  blackHoleMassValue : Real
  printedHorizonMassValue : Real
  apparentHorizonRadiusValue : Real
  familyCoefficientValue : Real
  exponentValue : Real
  massFitToleranceValue : Real

namespace MassScalingFormulaReadout

variable {T : ChoptuikTypes}

/--
The numerical fit is read only on the supercritical side, with positive
family coefficient and exponent. The tolerance records that the source writes
an approximate fit, not an exact analytic equality.
-/
def FormulaDomainAt (readout : MassScalingFormulaReadout T) : Prop :=
  readout.criticalParameterValue < readout.supercriticalParameterValue /\
    0 < readout.apparentHorizonRadiusValue /\
      0 < readout.familyCoefficientValue /\
        0 < readout.exponentValue /\
          0 <= readout.massFitToleranceValue

/-- The apparent-horizon condition `2m/r = 1` when `m = M_BH`. -/
def ApparentHorizonThresholdAt
    (readout : MassScalingFormulaReadout T) : Prop :=
  2 * readout.blackHoleMassValue = readout.apparentHorizonRadiusValue

/--
Journal p. 10 prints `M_BH = 2 r_BH` immediately after `2m/r -> 1`.
This records the printed claim without identifying it with the preceding
apparent-horizon condition.
-/
def HorizonMassFormulaAt (readout : MassScalingFormulaReadout T) : Prop :=
  readout.blackHoleMassValue = 2 * readout.apparentHorizonRadiusValue

/-- The printed expression is retained as a distinct, source-recorded value. -/
def PrintedHorizonMassFormulaAt
    (readout : MassScalingFormulaReadout T) : Prop :=
  readout.printedHorizonMassValue =
    2 * readout.apparentHorizonRadiusValue

/-- A source transcription error is not identified with the physical mass. -/
def PrintedHorizonMassDiscrepancyAt
    (readout : MassScalingFormulaReadout T) : Prop :=
  readout.PrintedHorizonMassFormulaAt ∧
    readout.printedHorizonMassValue ≠ readout.blackHoleMassValue

/--
Journal p. 11, equation (12): the observed black-hole mass is numerically
described by `c_f |p - p*|^gamma`. The source's approximate-equality sign is
represented by an explicit nonnegative residual tolerance.
-/
def EquationTwelvePowerLawFitAt
    (readout : MassScalingFormulaReadout T) : Prop :=
  abs
      (readout.blackHoleMassValue -
        readout.familyCoefficientValue *
          Real.rpow
            (abs
              (readout.supercriticalParameterValue -
                readout.criticalParameterValue))
            readout.exponentValue) <=
    readout.massFitToleranceValue

/--
Journal p. 11, Table II: the least-squares estimates listed for the selected
families range from `0.366` to `0.380`, supporting the paper's
`gamma ≈ 0.37` statement without making `0.37` or `1/e` exact.
-/
def TableTwoExponentRangeAt
    (readout : MassScalingFormulaReadout T) : Prop :=
  (0.366 : Real) <= readout.exponentValue /\
    readout.exponentValue <= (0.380 : Real)

def SourceFormulaAt (readout : MassScalingFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.ApparentHorizonThresholdAt /\
      readout.PrintedHorizonMassDiscrepancyAt /\
        readout.EquationTwelvePowerLawFitAt /\
          readout.TableTwoExponentRangeAt

theorem apparent_horizon_threshold_gives_half_radius
    (readout : MassScalingFormulaReadout T)
    (threshold : readout.ApparentHorizonThresholdAt) :
    readout.blackHoleMassValue =
      readout.apparentHorizonRadiusValue / 2 := by
  change 2 * readout.blackHoleMassValue =
    readout.apparentHorizonRadiusValue at threshold
  linarith

theorem positive_radius_horizon_threshold_excludes_printed_mass_formula
    (readout : MassScalingFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (threshold : readout.ApparentHorizonThresholdAt) :
    ¬readout.HorizonMassFormulaAt := by
  intro printed
  change 2 * readout.blackHoleMassValue =
    readout.apparentHorizonRadiusValue at threshold
  change readout.blackHoleMassValue =
    2 * readout.apparentHorizonRadiusValue at printed
  nlinarith [domain.2.1]

theorem apparent_horizon_threshold_gives_positive_mass
    (readout : MassScalingFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (threshold : readout.ApparentHorizonThresholdAt) :
    0 < readout.blackHoleMassValue := by
  change 2 * readout.blackHoleMassValue =
    readout.apparentHorizonRadiusValue at threshold
  nlinarith [domain.2.1]

theorem source_formula_retains_physical_mass_and_classified_print_discrepancy
    (readout : MassScalingFormulaReadout T)
    (source : readout.SourceFormulaAt) :
    readout.blackHoleMassValue =
        readout.apparentHorizonRadiusValue / 2 ∧
      readout.printedHorizonMassValue =
          2 * readout.apparentHorizonRadiusValue ∧
        readout.printedHorizonMassValue ≠ readout.blackHoleMassValue := by
  exact
    ⟨apparent_horizon_threshold_gives_half_radius readout source.2.1,
      source.2.2.1.1, source.2.2.1.2⟩

theorem exact_equation_twelve_fit_gives_positive_mass
    (readout : MassScalingFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (fit : readout.EquationTwelvePowerLawFitAt)
    (zeroTolerance : readout.massFitToleranceValue = 0) :
    0 < readout.blackHoleMassValue := by
  have parameterGapPositive :
      0 <
        abs
          (readout.supercriticalParameterValue -
            readout.criticalParameterValue) := by
    apply abs_pos.mpr
    exact ne_of_gt (sub_pos.mpr domain.1)
  have fittedPowerPositive :
      0 <
        Real.rpow
          (abs
            (readout.supercriticalParameterValue -
              readout.criticalParameterValue))
          readout.exponentValue :=
    Real.rpow_pos_of_pos parameterGapPositive _
  have fittedMassPositive :
      0 <
        readout.familyCoefficientValue *
          Real.rpow
            (abs
              (readout.supercriticalParameterValue -
                readout.criticalParameterValue))
            readout.exponentValue :=
    mul_pos domain.2.2.1 fittedPowerPositive
  have residualZero :
      abs
          (readout.blackHoleMassValue -
            readout.familyCoefficientValue *
              Real.rpow
                (abs
                  (readout.supercriticalParameterValue -
                    readout.criticalParameterValue))
                readout.exponentValue) = 0 := by
    apply le_antisymm
    · simpa [EquationTwelvePowerLawFitAt, zeroTolerance] using fit
    · exact abs_nonneg _
  have exactFit :
      readout.blackHoleMassValue =
        readout.familyCoefficientValue *
          Real.rpow
            (abs
              (readout.supercriticalParameterValue -
                readout.criticalParameterValue))
            readout.exponentValue := by
    apply sub_eq_zero.mp
    exact abs_eq_zero.mp residualZero
  rw [exactFit]
  exact fittedMassPositive

theorem table_two_range_keeps_positive_fitted_exponent
    (readout : MassScalingFormulaReadout T)
    (range : readout.TableTwoExponentRangeAt) :
    0 < readout.exponentValue := by
  nlinarith [range.1]

namespace Countermodels

def formulaTestTypes : ChoptuikTypes where
  Family := Unit
  Parameter := Unit
  Evolution := Unit
  Mass := Unit
  Exponent := Unit
  Regime := Unit
  NumericalRun := Unit
  Profile := Unit
  Scale := Unit
  Theory := Unit
  World := Unit

noncomputable def wrongNamedMassScalingFormulaReadout :
    MassScalingFormulaReadout formulaTestTypes where
  family := ()
  criticalParameter := ()
  supercriticalParameter := ()
  blackHoleMass := ()
  exponent := ()
  regime := ()
  criticalParameterValue := 0
  supercriticalParameterValue := 1
  blackHoleMassValue := 2
  printedHorizonMassValue := 8
  apparentHorizonRadiusValue := 4
  familyCoefficientValue := 1
  exponentValue := 37 / 100
  massFitToleranceValue := 0

noncomputable def physicallyNormalizedHorizonReadout :
    MassScalingFormulaReadout formulaTestTypes where
  family := ()
  criticalParameter := ()
  supercriticalParameter := ()
  blackHoleMass := ()
  exponent := ()
  regime := ()
  criticalParameterValue := 0
  supercriticalParameterValue := 1
  blackHoleMassValue := 1
  printedHorizonMassValue := 4
  apparentHorizonRadiusValue := 2
  familyCoefficientValue := 1
  exponentValue := 37 / 100
  massFitToleranceValue := 0

theorem physically_normalized_horizon_retains_scaling_but_refutes_printed_mass :
    physicallyNormalizedHorizonReadout.FormulaDomainAt ∧
      physicallyNormalizedHorizonReadout.ApparentHorizonThresholdAt ∧
      physicallyNormalizedHorizonReadout.EquationTwelvePowerLawFitAt ∧
      physicallyNormalizedHorizonReadout.TableTwoExponentRangeAt ∧
      ¬physicallyNormalizedHorizonReadout.HorizonMassFormulaAt := by
  have domain : physicallyNormalizedHorizonReadout.FormulaDomainAt := by
    norm_num [FormulaDomainAt, physicallyNormalizedHorizonReadout]
  have threshold :
      physicallyNormalizedHorizonReadout.ApparentHorizonThresholdAt := by
    norm_num [ApparentHorizonThresholdAt, physicallyNormalizedHorizonReadout]
  refine ⟨domain, threshold, ?_, ?_, ?_⟩
  · norm_num [EquationTwelvePowerLawFitAt,
      physicallyNormalizedHorizonReadout]
  · norm_num [TableTwoExponentRangeAt, physicallyNormalizedHorizonReadout]
  · exact positive_radius_horizon_threshold_excludes_printed_mass_formula
      physicallyNormalizedHorizonReadout domain threshold

theorem physically_normalized_horizon_realizes_source_formula_and_print_discrepancy :
    physicallyNormalizedHorizonReadout.SourceFormulaAt ∧
      physicallyNormalizedHorizonReadout.PrintedHorizonMassDiscrepancyAt ∧
        ¬physicallyNormalizedHorizonReadout.HorizonMassFormulaAt := by
  have physical :=
    physically_normalized_horizon_retains_scaling_but_refutes_printed_mass
  have discrepancy :
      physicallyNormalizedHorizonReadout.PrintedHorizonMassDiscrepancyAt := by
    norm_num [PrintedHorizonMassDiscrepancyAt,
      PrintedHorizonMassFormulaAt, physicallyNormalizedHorizonReadout]
  exact
    ⟨⟨physical.1, physical.2.1, discrepancy,
      physical.2.2.1, physical.2.2.2.1⟩,
      discrepancy, physical.2.2.2.2⟩

def NamedPowerLawFitOutputAt
    (readout : MassScalingFormulaReadout formulaTestTypes) : Prop :=
  readout.FormulaDomainAt /\
    readout.ApparentHorizonThresholdAt /\
      readout.PrintedHorizonMassDiscrepancyAt /\
        readout.TableTwoExponentRangeAt

/--
A named numerical power-law fit does not supply Choptuik's printed
equation-(12) value relation.
-/
theorem named_power_law_fit_does_not_supply_equation_twelve_formula :
    NamedPowerLawFitOutputAt wrongNamedMassScalingFormulaReadout /\
      Not wrongNamedMassScalingFormulaReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedPowerLawFitOutputAt, FormulaDomainAt,
      ApparentHorizonThresholdAt, PrintedHorizonMassDiscrepancyAt,
      PrintedHorizonMassFormulaAt, TableTwoExponentRangeAt,
      wrongNamedMassScalingFormulaReadout]
  · intro formulas
    have fit := formulas.2.2.2.1
    norm_num [wrongNamedMassScalingFormulaReadout,
      EquationTwelvePowerLawFitAt] at fit
    exact (one_ne_zero : (1 : Real) ≠ 0) fit

end Countermodels

end MassScalingFormulaReadout

open Filter Topology

noncomputable section

/--
One family has one coefficient and exponent. The argument is the positive
parameter gap from its selected threshold, not an independently chosen mass.
-/
abbrev ThresholdMassCurve := CriticalThresholdMassCurve

namespace ThresholdMassCurve

abbrev positiveGapApproach := CriticalThresholdMassCurve.positiveGapApproach

abbrev fittedMass (curve : ThresholdMassCurve) (gap : Real) : Real :=
  CriticalThresholdMassCurve.fittedMass curve gap

abbrev AbsoluteFitOn (curve : ThresholdMassCurve) (gaps : Set Real)
    (tolerance : Real -> Real) : Prop :=
  CriticalThresholdMassCurve.AbsoluteFitOn curve gaps tolerance

abbrev ControlledRelativeFit (curve : ThresholdMassCurve) : Prop :=
  CriticalThresholdMassCurve.ControlledRelativeFit curve

abbrev VanishesAtThreshold (curve : ThresholdMassCurve) : Prop :=
  CriticalThresholdMassCurve.VanishesAtThreshold curve

abbrev HasPositiveMassFloor (curve : ThresholdMassCurve) : Prop :=
  CriticalThresholdMassCurve.HasPositiveMassFloor curve

abbrev ArbitrarilySmallPositiveMass (curve : ThresholdMassCurve) : Prop :=
  CriticalThresholdMassCurve.ArbitrarilySmallPositiveMass curve

theorem positive_gaps_eventually_lie_below_radius
    (radius : Real) (positive : 0 < radius) :
    ∀ᶠ gap in positiveGapApproach, 0 < gap /\ gap < radius :=
  CriticalThresholdMassCurve.positive_gaps_eventually_lie_below_radius radius positive

theorem positive_power_profile_tends_to_zero
    (curve : ThresholdMassCurve) (positive : 0 < curve.exponent) :
    Tendsto curve.fittedMass positiveGapApproach (nhds 0) :=
  CriticalThresholdMassCurve.positive_power_profile_tends_to_zero curve positive

theorem controlled_relative_fit_forces_zero_threshold_mass
    (curve : ThresholdMassCurve) (positive : 0 < curve.exponent)
    (control : curve.ControlledRelativeFit) : curve.VanishesAtThreshold :=
  CriticalThresholdMassCurve.controlled_relative_fit_forces_zero_threshold_mass curve positive control

theorem vanishing_mass_excludes_a_positive_mass_floor
    (curve : ThresholdMassCurve) (limit : curve.VanishesAtThreshold) :
    ¬curve.HasPositiveMassFloor :=
  CriticalThresholdMassCurve.vanishing_mass_excludes_a_positive_mass_floor curve limit

theorem vanishing_mass_supplies_small_positive_gaps
    (curve : ThresholdMassCurve) (limit : curve.VanishesAtThreshold)
    (radius epsilon : Real) (radiusPositive : 0 < radius)
    (epsilonPositive : 0 < epsilon) :
    exists gap : Real, 0 < gap /\ gap < radius /\ |curve.massAtGap gap| < epsilon :=
  CriticalThresholdMassCurve.vanishing_mass_supplies_small_positive_gaps
    curve limit radius epsilon radiusPositive epsilonPositive

namespace Countermodels

/-- A continuous, positive-mass interpolation, not an Einstein-scalar solution. -/
def finiteSampleCurve (samples : Finset Real) : ThresholdMassCurve where
  massAtGap := fun gap => |gap| ^ (37 / 100 : Real) +
    ∏ sample ∈ samples, ((gap - sample) / sample) ^ 2
  familyCoefficient := 1
  exponent := 37 / 100

theorem finite_sample_curve_fits_every_selected_mass (samples : Finset Real) :
    (finiteSampleCurve samples).AbsoluteFitOn (samples : Set Real) (fun _ => 0) := by
  intro gap selected
  have productZero : (∏ sample ∈ samples, ((gap - sample) / sample) ^ 2) = 0 := by
    apply Finset.prod_eq_zero selected
    simp
  simp [finiteSampleCurve, CriticalThresholdMassCurve.fittedMass, productZero]

theorem finite_sample_curve_has_positive_supercritical_mass
    (samples : Finset Real) (gap : Real) (positive : 0 < gap) :
    0 < (finiteSampleCurve samples).massAtGap gap := by
  have power := Real.rpow_pos_of_pos (abs_pos.mpr positive.ne') (37 / 100 : Real)
  have nonnegative : 0 ≤ ∏ sample ∈ samples, ((gap - sample) / sample) ^ 2 := by
    exact Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  exact add_pos_of_pos_of_nonneg power nonnegative

theorem finite_sample_curve_is_continuous (samples : Finset Real) :
    Continuous (finiteSampleCurve samples).massAtGap := by
  apply Continuous.add
  · exact continuous_abs.rpow_const (fun _ => Or.inr (by norm_num))
  · fun_prop

theorem finite_sample_curve_has_nonzero_threshold_value
    (samples : Finset Real) (positive : ∀ sample ∈ samples, 0 < sample) :
    (finiteSampleCurve samples).massAtGap 0 = 1 := by
  have productOne : (∏ sample ∈ samples, ((0 - sample) / sample) ^ 2) = (1 : Real) := by
    apply Finset.prod_eq_one
    intro sample selected
    have nonzero := (positive sample selected).ne'
    simp [nonzero]
  change |(0 : Real)| ^ (37 / 100 : Real) +
    (∏ sample ∈ samples, ((0 - sample) / sample) ^ 2) = 1
  rw [productOne]
  norm_num

theorem continuous_finite_sample_fit_does_not_force_zero_threshold_mass
    (samples : Finset Real) (positive : ∀ sample ∈ samples, 0 < sample) :
    (finiteSampleCurve samples).AbsoluteFitOn (samples : Set Real) (fun _ => 0) /\
      (forall gap : Real, 0 < gap -> 0 < (finiteSampleCurve samples).massAtGap gap) /\
      Continuous (finiteSampleCurve samples).massAtGap /\
      ¬(finiteSampleCurve samples).VanishesAtThreshold := by
  refine ⟨finite_sample_curve_fits_every_selected_mass samples,
    finite_sample_curve_has_positive_supercritical_mass samples,
    finite_sample_curve_is_continuous samples, ?_⟩
  have other : Tendsto (finiteSampleCurve samples).massAtGap positiveGapApproach
      (nhds ((finiteSampleCurve samples).massAtGap 0)) :=
    ((finite_sample_curve_is_continuous samples).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [finite_sample_curve_has_nonzero_threshold_value samples positive] at other
  intro limit
  haveI : positiveGapApproach.NeBot := by
    unfold positiveGapApproach CriticalThresholdMassCurve.positiveGapApproach
    infer_instance
  have impossible := tendsto_nhds_unique other limit
  norm_num at impossible

def fixedToleranceCurve (tolerance : Real) : ThresholdMassCurve where
  massAtGap := fun gap => |gap| ^ (37 / 100 : Real) + tolerance
  familyCoefficient := 1
  exponent := 37 / 100

theorem fixed_absolute_tolerance_fit_holds_on_the_entire_positive_domain
    (tolerance : Real) (nonnegative : 0 ≤ tolerance) :
    (fixedToleranceCurve tolerance).AbsoluteFitOn (Set.Ioi 0) (fun _ => tolerance) := by
  intro gap _positive
  simp [fixedToleranceCurve, CriticalThresholdMassCurve.fittedMass, abs_of_nonneg nonnegative]

theorem fixed_absolute_tolerance_does_not_force_zero_threshold_mass
    (tolerance : Real) (positive : 0 < tolerance) :
    (fixedToleranceCurve tolerance).AbsoluteFitOn (Set.Ioi 0) (fun _ => tolerance) /\
      (fixedToleranceCurve tolerance).HasPositiveMassFloor /\
      ¬(fixedToleranceCurve tolerance).VanishesAtThreshold := by
  have floor : (fixedToleranceCurve tolerance).HasPositiveMassFloor := by
    refine ⟨tolerance, positive, Filter.Eventually.of_forall ?_⟩
    intro gap
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg gap) _)
  exact ⟨fixed_absolute_tolerance_fit_holds_on_the_entire_positive_domain tolerance positive.le,
    floor, fun limit => vanishing_mass_excludes_a_positive_mass_floor _ limit floor⟩

def zeroExponentCurve : ThresholdMassCurve where
  massAtGap := fun _ => 1
  familyCoefficient := 1
  exponent := 0

theorem zero_exponent_exact_fit_does_not_force_zero_threshold_mass :
    zeroExponentCurve.ControlledRelativeFit /\
      zeroExponentCurve.HasPositiveMassFloor /\
      ¬zeroExponentCurve.VanishesAtThreshold := by
  have control : zeroExponentCurve.ControlledRelativeFit := by
    refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    intro gap _positive _small
    simp [zeroExponentCurve, CriticalThresholdMassCurve.fittedMass]
  have floor : zeroExponentCurve.HasPositiveMassFloor :=
    ⟨1, by norm_num, Filter.Eventually.of_forall (fun _ => le_refl _)⟩
  exact ⟨control, floor, fun limit => vanishing_mass_excludes_a_positive_mass_floor _ limit floor⟩

def varyingCoefficientCurve : ThresholdMassCurve where
  massAtGap := fun _ => 1
  familyCoefficient := 1
  exponent := 37 / 100

theorem gap_dependent_coefficient_does_not_supply_a_family_constant_fit :
    (forall gap : Real, 0 < gap ->
      varyingCoefficientCurve.massAtGap gap =
        (|gap| ^ varyingCoefficientCurve.exponent)⁻¹ *
          |gap| ^ varyingCoefficientCurve.exponent) /\
      ¬varyingCoefficientCurve.ControlledRelativeFit := by
  constructor
  · intro gap positive
    exact (inv_mul_cancel₀ (Real.rpow_pos_of_pos (abs_pos.mpr positive.ne') _).ne').symm
  · intro control
    have limit := varyingCoefficientCurve.controlled_relative_fit_forces_zero_threshold_mass
      (by norm_num [varyingCoefficientCurve]) control
    exact vanishing_mass_excludes_a_positive_mass_floor _ limit
      ⟨1, by norm_num, Filter.Eventually.of_forall (fun _ => le_refl _)⟩

def offsetThresholdCurve (offset : Real) : ThresholdMassCurve where
  massAtGap := fun gap => |gap + offset| ^ (37 / 100 : Real)
  familyCoefficient := 1
  exponent := 37 / 100

theorem an_exact_power_law_vanishes_at_its_own_threshold :
    (offsetThresholdCurve 0).VanishesAtThreshold := by
  apply controlled_relative_fit_forces_zero_threshold_mass
  · norm_num [offsetThresholdCurve]
  · refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    intro gap _positive _small
    simp [offsetThresholdCurve, CriticalThresholdMassCurve.fittedMass]

theorem changing_the_threshold_changes_the_argument_of_the_same_mass_curve
    (offset gap : Real) :
    (offsetThresholdCurve offset).massAtGap gap =
      (offsetThresholdCurve 0).massAtGap (gap + offset) := by
  simp [offsetThresholdCurve]

theorem a_positive_threshold_offset_gives_a_positive_mass_limit
    (offset : Real) (positive : 0 < offset) :
    Tendsto (offsetThresholdCurve offset).massAtGap positiveGapApproach
        (nhds (offset ^ (37 / 100 : Real))) /\
      ¬(offsetThresholdCurve offset).VanishesAtThreshold := by
  have continuous : Continuous (offsetThresholdCurve offset).massAtGap := by
    apply Continuous.rpow_const
    · fun_prop
    · intro _gap
      exact Or.inr (by norm_num)
  have limit : Tendsto (offsetThresholdCurve offset).massAtGap positiveGapApproach
      (nhds (offset ^ (37 / 100 : Real))) := by
    simpa [offsetThresholdCurve, abs_of_pos positive] using
      (continuous.tendsto 0).mono_left
        (show positiveGapApproach ≤ nhds 0 from nhdsWithin_le_nhds)
  refine ⟨limit, ?_⟩
  intro zeroLimit
  haveI : positiveGapApproach.NeBot := by
    unfold positiveGapApproach CriticalThresholdMassCurve.positiveGapApproach
    infer_instance
  have equalsZero := tendsto_nhds_unique limit zeroLimit
  exact (Real.rpow_pos_of_pos positive _).ne' equalsZero

theorem arbitrarily_small_fixed_threshold_error_does_not_identify_the_zero_limit
    (tolerance : Real) (positive : 0 < tolerance) :
    (offsetThresholdCurve 0).VanishesAtThreshold /\
      exists offset : Real, 0 < offset /\ |offset - 0| < tolerance /\
        ¬(offsetThresholdCurve offset).VanishesAtThreshold := by
  refine ⟨an_exact_power_law_vanishes_at_its_own_threshold, tolerance / 2,
    by positivity, ?_, (a_positive_threshold_offset_gives_a_positive_mass_limit
      (tolerance / 2) (by positivity)).2⟩
  rw [sub_zero, abs_of_pos (by positivity : 0 < tolerance / 2)]
  linarith

def zeroMassCurve : ThresholdMassCurve where
  massAtGap := fun _ => 0
  familyCoefficient := 1
  exponent := 37 / 100

theorem a_zero_mass_limit_does_not_supply_positive_mass_objects :
    zeroMassCurve.ControlledRelativeFit /\ zeroMassCurve.VanishesAtThreshold /\
      ¬zeroMassCurve.ArbitrarilySmallPositiveMass := by
  have control : zeroMassCurve.ControlledRelativeFit := by
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro gap _positive _small
    simp [zeroMassCurve, CriticalThresholdMassCurve.fittedMass]
  refine ⟨control, controlled_relative_fit_forces_zero_threshold_mass _
    (by norm_num [zeroMassCurve]) control, ?_⟩
  intro objects
  obtain ⟨gap, _positive, positiveMass, _small⟩ := objects 1 (by norm_num)
  norm_num [zeroMassCurve] at positiveMass

def twoPositiveSampleGaps : Finset Real := {1 / 100, 1 / 50}

theorem two_positive_sample_gaps_are_inhabited_and_distinct :
    twoPositiveSampleGaps.card = 2 /\
      ∀ gap ∈ twoPositiveSampleGaps, 0 < gap := by
  norm_num [twoPositiveSampleGaps]

theorem a_nonempty_exact_continuous_mass_fit_does_not_control_the_threshold :
    (twoPositiveSampleGaps.card = 2 /\
      (finiteSampleCurve twoPositiveSampleGaps).AbsoluteFitOn
        (twoPositiveSampleGaps : Set Real) (fun _ => 0) /\
      (forall gap : Real, 0 < gap ->
        0 < (finiteSampleCurve twoPositiveSampleGaps).massAtGap gap) /\
      Continuous (finiteSampleCurve twoPositiveSampleGaps).massAtGap) /\
      ¬(finiteSampleCurve twoPositiveSampleGaps).VanishesAtThreshold := by
  have sample := two_positive_sample_gaps_are_inhabited_and_distinct
  have witness := continuous_finite_sample_fit_does_not_force_zero_threshold_mass
    twoPositiveSampleGaps sample.2
  exact ⟨⟨sample.1, witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩

theorem a_controlled_threshold_offset_changes_the_limit_of_the_same_mass_curve :
    ((offsetThresholdCurve 0).VanishesAtThreshold /\
      |(1 / 2000 : Real) - 0| < 1 / 1000 /\
      (forall gap : Real, (offsetThresholdCurve (1 / 2000)).massAtGap gap =
        (offsetThresholdCurve 0).massAtGap (gap + 1 / 2000))) /\
      ¬(offsetThresholdCurve (1 / 2000)).VanishesAtThreshold := by
  exact ⟨⟨an_exact_power_law_vanishes_at_its_own_threshold, by norm_num,
    changing_the_threshold_changes_the_argument_of_the_same_mass_curve _⟩,
    (a_positive_threshold_offset_gives_a_positive_mass_limit (1 / 2000) (by norm_num)).2⟩

end Countermodels
end ThresholdMassCurve
end

/-- Paper-local objects and proposition-valued physical semantics. -/
structure ScalarCollapseContext (T : ChoptuikTypes) where
  selectedFamily : T.Family
  comparisonFamily : T.Family
  criticalParameter : T.Parameter
  subcriticalParameter : T.Parameter
  supercriticalParameter : T.Parameter
  subcriticalEvolution : T.Evolution
  supercriticalEvolution : T.Evolution
  selectedBlackHoleMass : T.Mass
  scalingExponent : T.Exponent
  nearCriticalRegime : T.Regime
  selectedRun : T.NumericalRun
  firstProfile : T.Profile
  echoProfile : T.Profile
  firstScale : T.Scale
  echoScale : T.Scale
  selectedTheory : T.Theory
  selectedWorld : T.World
  massScalingFormulaReadout : MassScalingFormulaReadout T

  parameterValueAt : T.Parameter -> Real
  blackHoleMassValueAt : T.Mass -> Real
  exponentValueAt : T.Exponent -> Real
  familyScalingCoefficientValueAt : T.Family -> Real
  apparentHorizonRadiusValueAt : T.Evolution -> Real
  blackHoleMassCurveAt : T.Family -> T.Regime -> Real -> Real

  masslessScalarEinsteinSystemAt : T.Family -> T.Regime -> Prop
  sphericallySymmetricAt : T.Family -> T.Regime -> Prop
  validModelAt : T.Family -> T.Regime -> Prop
  scaleInvariantAt : T.Family -> T.Regime -> Prop
  evolutionAt : T.Evolution -> T.Family -> T.Parameter -> Prop
  belowThreshold : T.Parameter -> T.Parameter -> Prop
  aboveThreshold : T.Parameter -> T.Parameter -> Prop
  dispersesAt : T.Evolution -> T.Regime -> Prop
  formsBlackHoleAt : T.Evolution -> T.Regime -> Prop
  blackHoleMassAt : T.Evolution -> T.Mass -> T.Regime -> Prop
  thresholdSearchValidatedAt : T.Family -> T.Parameter -> T.Regime -> Prop
  adaptiveMeshRunAt : T.NumericalRun -> T.Family -> T.Regime -> Prop
  numericalArtifactExcludedByEvidenceAt :
    T.NumericalRun -> T.Family -> T.Regime -> Prop
  powerLawFitAt : T.Family -> T.Parameter -> T.Exponent -> T.Regime -> Prop
  massScalingConjectureSupportedAt :
    T.Family -> T.Exponent -> T.Regime -> Prop
  massScalingMathematicallyEstablishedAt :
    T.Family -> T.Exponent -> T.Regime -> Prop

  profileAt : T.Profile -> T.Evolution -> T.Scale -> T.Regime -> Prop
  profilesAgreeAfterRescalingAt :
    T.Profile -> T.Profile -> T.Scale -> T.Scale -> T.Regime -> Prop
  discreteEchoingSupportedAt : T.Family -> T.Regime -> Prop
  discreteEchoingMathematicallyEstablishedAt :
    T.Family -> T.Regime -> Prop
  crossFamilyProfileAgreementAt :
    T.Family -> T.Family -> T.Regime -> Prop
  exponentAgreementAcrossFamiliesAt :
    T.Family -> T.Family -> T.Exponent -> T.Regime -> Prop
  universalityConjectureSupportedAt : T.Exponent -> T.Regime -> Prop
  universalityMathematicallyEstablishedAt : T.Exponent -> T.Regime -> Prop
  infinitesimalMassOnsetInterpretedAt : T.Family -> T.Regime -> Prop
  exactExponentValueEstablishedAt : T.Exponent -> Prop

  theoryUsesCriticalCollapseModelAt :
    T.Theory -> SharedCriticalCollapseModel T -> Prop
  criticalCollapseModelRepresentsWorldAt :
    SharedCriticalCollapseModel T -> T.World -> Prop
  theorySharedClaimAt :
    T.Theory -> SharedCriticalCollapseModel T ->
      CriticalCollapseScalingClaim -> Prop
  physicalSharedClaimAt :
    T.World -> SharedCriticalCollapseModel T ->
      CriticalCollapseScalingClaim -> Prop

variable {T : ChoptuikTypes}

namespace ScalarCollapseContext

def positiveExponent (context : ScalarCollapseContext T) (exponent : T.Exponent) : Prop :=
  0 < context.exponentValueAt exponent

noncomputable def selectedThresholdMassCurve
    (context : ScalarCollapseContext T) : ThresholdMassCurve where
  massAtGap := fun gap => context.blackHoleMassCurveAt
    context.selectedFamily context.nearCriticalRegime
      (context.parameterValueAt context.criticalParameter + gap)
  familyCoefficient := context.familyScalingCoefficientValueAt context.selectedFamily
  exponent := context.exponentValueAt context.scalingExponent

def vanishingMassAtThreshold (context : ScalarCollapseContext T)
    (family : T.Family) (threshold : T.Parameter) (regime : T.Regime) : Prop :=
  Filter.Tendsto
    (fun gap => context.blackHoleMassCurveAt family regime
      (context.parameterValueAt threshold + gap))
    ThresholdMassCurve.positiveGapApproach (nhds 0)

noncomputable def selectedPhysicalMassFamily
    (context : ScalarCollapseContext T) :
    CriticalCollapseMassFamily T.Parameter T.Evolution T.Mass where
  curve := context.selectedThresholdMassCurve
  criticalValue := context.parameterValueAt context.criticalParameter
  parameterValue := context.parameterValueAt
  evolutionAt := fun evolution parameter =>
    context.evolutionAt evolution context.selectedFamily parameter
  aboveThreshold := fun parameter => context.aboveThreshold parameter context.criticalParameter
  formsBlackHole := fun evolution => context.formsBlackHoleAt evolution context.nearCriticalRegime
  blackHoleMassAt := fun evolution mass =>
    context.blackHoleMassAt evolution mass context.nearCriticalRegime
  massValue := context.blackHoleMassValueAt
  apparentHorizonRadius := context.apparentHorizonRadiusValueAt

/--
Continuation and physical identification at every sufficiently small positive
gap are separate inputs. A scalar interpolation or one detected horizon
does not supply this family of evolutions, masses, and horizon readouts.
-/
def NearThresholdBlackHoleFamily (context : ScalarCollapseContext T) : Prop :=
  exists radius : Real, 0 < radius /\
    forall gap : Real, 0 < gap -> gap < radius ->
      exists parameter : T.Parameter, exists evolution : T.Evolution, exists mass : T.Mass,
        context.parameterValueAt parameter =
            context.parameterValueAt context.criticalParameter + gap /\
          context.evolutionAt evolution context.selectedFamily parameter /\
          context.aboveThreshold parameter context.criticalParameter /\
          context.formsBlackHoleAt evolution context.nearCriticalRegime /\
          context.blackHoleMassAt evolution mass context.nearCriticalRegime /\
          context.blackHoleMassValueAt mass = context.selectedThresholdMassCurve.massAtGap gap /\
          2 * context.blackHoleMassValueAt mass = context.apparentHorizonRadiusValueAt evolution /\
          0 < context.blackHoleMassValueAt mass

/-- Arbitrarily small positive physical masses in this selected family only. -/
def ArbitrarilySmallBlackHoles (context : ScalarCollapseContext T) : Prop :=
  forall epsilon : Real, 0 < epsilon ->
    exists parameter : T.Parameter, exists evolution : T.Evolution, exists mass : T.Mass,
      context.parameterValueAt context.criticalParameter < context.parameterValueAt parameter /\
        context.evolutionAt evolution context.selectedFamily parameter /\
        context.aboveThreshold parameter context.criticalParameter /\
        context.formsBlackHoleAt evolution context.nearCriticalRegime /\
        context.blackHoleMassAt evolution mass context.nearCriticalRegime /\
        2 * context.blackHoleMassValueAt mass = context.apparentHorizonRadiusValueAt evolution /\
        0 < context.blackHoleMassValueAt mass /\ context.blackHoleMassValueAt mass < epsilon

def FieldEquationSetup (context : ScalarCollapseContext T) : Prop :=
  context.masslessScalarEinsteinSystemAt
      context.selectedFamily context.nearCriticalRegime /\
    context.sphericallySymmetricAt
        context.selectedFamily context.nearCriticalRegime /\
      context.validModelAt context.selectedFamily context.nearCriticalRegime /\
        context.scaleInvariantAt
          context.selectedFamily context.nearCriticalRegime

def NumericalReliabilityScope (context : ScalarCollapseContext T) : Prop :=
  context.adaptiveMeshRunAt
      context.selectedRun context.selectedFamily context.nearCriticalRegime /\
    context.numericalArtifactExcludedByEvidenceAt
      context.selectedRun context.selectedFamily context.nearCriticalRegime

def ThresholdSetup (context : ScalarCollapseContext T) : Prop :=
  context.FieldEquationSetup /\
    context.NumericalReliabilityScope /\
      context.evolutionAt context.subcriticalEvolution context.selectedFamily
          context.subcriticalParameter /\
        context.belowThreshold context.subcriticalParameter
            context.criticalParameter /\
          context.evolutionAt context.supercriticalEvolution
              context.selectedFamily context.supercriticalParameter /\
            context.aboveThreshold context.supercriticalParameter
                context.criticalParameter /\
              context.thresholdSearchValidatedAt context.selectedFamily
                context.criticalParameter context.nearCriticalRegime

def ThresholdOutcomeCalculation (context : ScalarCollapseContext T) : Prop :=
  context.ThresholdSetup ->
    context.dispersesAt context.subcriticalEvolution
        context.nearCriticalRegime /\
      context.formsBlackHoleAt context.supercriticalEvolution
        context.nearCriticalRegime

/--
The numerical formula readout is attached to the selected family, threshold,
supercritical parameter and evolution, fitted black-hole mass, exponent, and
near-critical regime used by this paper-local route.
-/
def MassScalingFormulaReadoutRepresentsSelectedPhysicsAt
    (context : ScalarCollapseContext T) : Prop :=
  let readout := context.massScalingFormulaReadout
  readout.family = context.selectedFamily /\
    readout.criticalParameter = context.criticalParameter /\
      readout.supercriticalParameter = context.supercriticalParameter /\
        readout.blackHoleMass = context.selectedBlackHoleMass /\
          readout.exponent = context.scalingExponent /\
            readout.regime = context.nearCriticalRegime /\
              readout.criticalParameterValue =
                context.parameterValueAt context.criticalParameter /\
                readout.supercriticalParameterValue =
                  context.parameterValueAt context.supercriticalParameter /\
                  readout.blackHoleMassValue =
                    context.blackHoleMassValueAt
                      context.selectedBlackHoleMass /\
                    readout.exponentValue =
                      context.exponentValueAt context.scalingExponent /\
                      readout.familyCoefficientValue =
                        context.familyScalingCoefficientValueAt
                          context.selectedFamily /\
                        readout.apparentHorizonRadiusValue =
                          context.apparentHorizonRadiusValueAt
                            context.supercriticalEvolution /\
                          context.blackHoleMassCurveAt context.selectedFamily
                              context.nearCriticalRegime
                              (context.parameterValueAt context.supercriticalParameter) =
                            context.blackHoleMassValueAt context.selectedBlackHoleMass

def SelectedMassScalingFormulaPackageAt
    (context : ScalarCollapseContext T) : Prop :=
  context.MassScalingFormulaReadoutRepresentsSelectedPhysicsAt /\
    context.massScalingFormulaReadout.SourceFormulaAt

def MassScalingCalculation (context : ScalarCollapseContext T) : Prop :=
  context.ThresholdSetup ->
    context.blackHoleMassAt context.supercriticalEvolution
        context.selectedBlackHoleMass context.nearCriticalRegime /\
      context.powerLawFitAt context.selectedFamily context.criticalParameter
          context.scalingExponent context.nearCriticalRegime /\
        context.positiveExponent context.scalingExponent /\
          ¬context.exactExponentValueEstablishedAt context.scalingExponent /\
            context.SelectedMassScalingFormulaPackageAt

/--
The selected numerical calculation retains the physically normalized horizon
mass, separately classified printed discrepancy, equation-(12) tolerance-
bounded power law, and Table-II exponent interval.
-/
theorem mass_scaling_calculation_retains_equation_twelve_formula_package
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (calculation : context.MassScalingCalculation) :
    context.SelectedMassScalingFormulaPackageAt := by
  rcases calculation setup with
    ⟨_mass, _fit, _positiveExponent, _notExact, formulaPackage⟩
  exact formulaPackage

theorem mass_scaling_calculation_retains_physical_horizon_mass_and_print_discrepancy
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (calculation : context.MassScalingCalculation) :
    context.massScalingFormulaReadout.blackHoleMassValue =
        context.massScalingFormulaReadout.apparentHorizonRadiusValue / 2 ∧
      context.massScalingFormulaReadout.printedHorizonMassValue =
          2 * context.massScalingFormulaReadout.apparentHorizonRadiusValue ∧
        context.massScalingFormulaReadout.printedHorizonMassValue ≠
          context.massScalingFormulaReadout.blackHoleMassValue :=
  MassScalingFormulaReadout.source_formula_retains_physical_mass_and_classified_print_discrepancy
    context.massScalingFormulaReadout
      (context.mass_scaling_calculation_retains_equation_twelve_formula_package
        setup calculation).2

def MassScalingConjectureAssessment
    (context : ScalarCollapseContext T) : Prop :=
  context.powerLawFitAt context.selectedFamily context.criticalParameter
      context.scalingExponent context.nearCriticalRegime ->
    context.massScalingConjectureSupportedAt context.selectedFamily
        context.scalingExponent context.nearCriticalRegime /\
      ¬context.massScalingMathematicallyEstablishedAt context.selectedFamily
        context.scalingExponent context.nearCriticalRegime

theorem mass_scaling_fit_retains_conjectural_status
    (context : ScalarCollapseContext T)
    (thresholdSetup : context.ThresholdSetup)
    (massCalculation : context.MassScalingCalculation)
    (assessment : context.MassScalingConjectureAssessment) :
    context.massScalingConjectureSupportedAt context.selectedFamily
        context.scalingExponent context.nearCriticalRegime /\
      ¬context.massScalingMathematicallyEstablishedAt context.selectedFamily
        context.scalingExponent context.nearCriticalRegime :=
  assessment (massCalculation thresholdSetup).2.1

def VanishingMassBridge (context : ScalarCollapseContext T) : Prop :=
  context.selectedThresholdMassCurve.ControlledRelativeFit /\
    context.NearThresholdBlackHoleFamily

theorem relative_extrapolation_derives_the_actual_threshold_mass_limit
    (context : ScalarCollapseContext T)
    (positive : context.positiveExponent context.scalingExponent)
    (control : context.selectedThresholdMassCurve.ControlledRelativeFit) :
    context.vanishingMassAtThreshold context.selectedFamily
      context.criticalParameter context.nearCriticalRegime :=
  context.selectedThresholdMassCurve.controlled_relative_fit_forces_zero_threshold_mass
    positive control

theorem physical_family_and_mass_limit_give_arbitrarily_small_black_holes
    (context : ScalarCollapseContext T)
    (family : context.NearThresholdBlackHoleFamily)
    (limit : context.vanishingMassAtThreshold context.selectedFamily
      context.criticalParameter context.nearCriticalRegime) :
    context.ArbitrarilySmallBlackHoles :=
  context.selectedPhysicalMassFamily.physical_family_and_mass_limit_give_arbitrarily_small_black_holes
    family limit

theorem continuum_extrapolation_and_realization_exclude_a_positive_mass_gap
    (context : ScalarCollapseContext T)
    (positive : context.positiveExponent context.scalingExponent)
    (extrapolation : context.VanishingMassBridge) :
    context.ArbitrarilySmallBlackHoles /\
      ¬context.selectedThresholdMassCurve.HasPositiveMassFloor := by
  have limit := context.relative_extrapolation_derives_the_actual_threshold_mass_limit
    positive extrapolation.1
  exact ⟨context.physical_family_and_mass_limit_give_arbitrarily_small_black_holes
    extrapolation.2 limit,
    context.selectedThresholdMassCurve.vanishing_mass_excludes_a_positive_mass_floor limit⟩

theorem scalar_source_inputs_exhibit_nonvacuous_threshold_mass_scaling
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (calculation : context.MassScalingCalculation)
    (extrapolation : context.VanishingMassBridge) :
    context.selectedPhysicalMassFamily.NonvacuousThresholdMassScalingAt := by
  have package := context.mass_scaling_calculation_retains_equation_twelve_formula_package
    setup calculation
  rcases package.1 with ⟨_family, _threshold, _parameter, _mass, _exponent, _regime,
    _criticalValue, _parameterValue, _massValue, _exponentValue, coefficient, _rest⟩
  have coefficientPositive : 0 < context.familyScalingCoefficientValueAt context.selectedFamily := by
    rw [← coefficient]
    exact package.2.1.2.2.1
  exact context.selectedPhysicalMassFamily.controlled_scaling_and_realization_give_nonvacuous_threshold_masses
    coefficientPositive (calculation setup).2.2.1 extrapolation.1 extrapolation.2

/-- Exact raw premises realizing Choptuik's typed shared derivation. -/
def ChoptuikCriticalCollapseDerivationObtains
    (context : ScalarCollapseContext T) :
    ChoptuikCriticalCollapseDerivation -> Prop
  | .adaptiveScalarThresholdSearchAndMassFit =>
      context.ThresholdSetup /\
        context.ThresholdOutcomeCalculation /\
          context.MassScalingCalculation /\
            context.VanishingMassBridge

def EchoingEvidenceSetup (context : ScalarCollapseContext T) : Prop :=
  context.profileAt context.firstProfile context.subcriticalEvolution
      context.firstScale context.nearCriticalRegime /\
    context.profileAt context.echoProfile context.subcriticalEvolution
      context.echoScale context.nearCriticalRegime

def EchoingEvidenceCalculation (context : ScalarCollapseContext T) : Prop :=
  context.EchoingEvidenceSetup ->
    context.profilesAgreeAfterRescalingAt
        context.firstProfile context.echoProfile
          context.firstScale context.echoScale context.nearCriticalRegime /\
      context.discreteEchoingSupportedAt
          context.selectedFamily context.nearCriticalRegime /\
        ¬context.discreteEchoingMathematicallyEstablishedAt
          context.selectedFamily context.nearCriticalRegime

def UniversalityEvidenceSetup (context : ScalarCollapseContext T) : Prop :=
  context.selectedFamily ≠ context.comparisonFamily /\
    context.crossFamilyProfileAgreementAt context.selectedFamily
        context.comparisonFamily context.nearCriticalRegime /\
      context.exponentAgreementAcrossFamiliesAt context.selectedFamily
        context.comparisonFamily context.scalingExponent
          context.nearCriticalRegime

def UniversalityEvidenceCalculation
    (context : ScalarCollapseContext T) : Prop :=
  context.UniversalityEvidenceSetup ->
    context.universalityConjectureSupportedAt
        context.scalingExponent context.nearCriticalRegime /\
      ¬context.universalityMathematicallyEstablishedAt
        context.scalingExponent context.nearCriticalRegime

def toCriticalFamilyAgreementContext
    (context : ScalarCollapseContext T) :
    CrossRealizerAgreementContext T.Family T.Exponent T.Regime where
  inScopeAt := fun _ regime => regime = context.nearCriticalRegime
  agreesOnAt := context.exponentAgreementAcrossFamiliesAt

def toEstablishedCriticalUniversalityRealizationContext
    (context : ScalarCollapseContext T) :
    RealizationContext T.Family T.Exponent Unit where
  realizes := fun family exponent =>
    exponent = context.scalingExponent ∧
      ((family = context.selectedFamily ∧
          context.powerLawFitAt context.selectedFamily
            context.criticalParameter context.scalingExponent
              context.nearCriticalRegime) ∨
        (family = context.comparisonFamily ∧
          context.exponentAgreementAcrossFamiliesAt
            context.selectedFamily context.comparisonFamily
              context.scalingExponent context.nearCriticalRegime))
  microSupports := fun family _ =>
    (family = context.selectedFamily ∧
        context.powerLawFitAt context.selectedFamily
          context.criticalParameter context.scalingExponent
            context.nearCriticalRegime) ∨
      (family = context.comparisonFamily ∧
        context.exponentAgreementAcrossFamiliesAt
          context.selectedFamily context.comparisonFamily
            context.scalingExponent context.nearCriticalRegime)
  macroExhibits := fun exponent _ =>
    context.universalityMathematicallyEstablishedAt
      exponent context.nearCriticalRegime

theorem cross_family_evidence_does_not_establish_autonomous_emergence
    (context : ScalarCollapseContext T)
    (thresholdSetup : context.ThresholdSetup)
    (massCalculation : context.MassScalingCalculation)
    (universalitySetup : context.UniversalityEvidenceSetup)
    (universalityCalculation : context.UniversalityEvidenceCalculation) :
    context.toEstablishedCriticalUniversalityRealizationContext.MultipleRealization
        context.scalingExponent ∧
      context.universalityConjectureSupportedAt
          context.scalingExponent context.nearCriticalRegime ∧
        ¬AutonomousEmergenceAt
          context.toEstablishedCriticalUniversalityRealizationContext
          context.scalingExponent () := by
  have mass := massCalculation thresholdSetup
  have status := universalityCalculation universalitySetup
  have multiple :
      context.toEstablishedCriticalUniversalityRealizationContext
        |>.MultipleRealization context.scalingExponent := by
    exact
      ⟨context.selectedFamily, context.comparisonFamily,
        ⟨rfl, Or.inl ⟨rfl, mass.2.1⟩⟩,
        ⟨rfl, Or.inr ⟨rfl, universalitySetup.2.2⟩⟩,
        universalitySetup.1⟩
  refine ⟨multiple, status.1, ?_⟩
  intro autonomous
  exact status.2 autonomous.2.2.1

theorem universality_route_realizes_selected_cross_family_agreement
    (context : ScalarCollapseContext T)
    (setup : context.UniversalityEvidenceSetup) :
    context.toCriticalFamilyAgreementContext.SelectedAgreementAt
      context.selectedFamily context.comparisonFamily
        context.scalingExponent context.nearCriticalRegime := by
  exact ⟨setup.1, rfl, rfl, setup.2.2⟩

def InfinitesimalOnsetInterpretationBridge
    (context : ScalarCollapseContext T) : Prop :=
  context.vanishingMassAtThreshold context.selectedFamily
      context.criticalParameter context.nearCriticalRegime ->
    context.discreteEchoingSupportedAt context.selectedFamily context.nearCriticalRegime ->
      context.infinitesimalMassOnsetInterpretedAt
        context.selectedFamily context.nearCriticalRegime

/-- The exact shared model selected by Choptuik's scalar-collapse route. -/
def toSharedCriticalCollapseContext
    (context : ScalarCollapseContext T) :
    CriticalCollapseScalingContext
      T.Family T.Parameter T.Evolution T.Mass T.Exponent T.Regime where
  selectedFamily := context.selectedFamily
  selectedThreshold := context.criticalParameter
  selectedSubcriticalParameter := context.subcriticalParameter
  selectedSupercriticalParameter := context.supercriticalParameter
  selectedSubcriticalEvolution := context.subcriticalEvolution
  selectedSupercriticalEvolution := context.supercriticalEvolution
  selectedFittedBlackHoleMass := context.selectedBlackHoleMass
  selectedExponent := context.scalingExponent
  selectedRegime := context.nearCriticalRegime
  evolutionAt := context.evolutionAt
  validAt := context.validModelAt
  scaleFreeAt := context.scaleInvariantAt
  belowThreshold := context.belowThreshold
  aboveThreshold := context.aboveThreshold
  dispersesAt := context.dispersesAt
  formsBlackHoleAt := context.formsBlackHoleAt
  blackHoleMassAt := context.blackHoleMassAt
  thresholdSearchValidatedAt := context.thresholdSearchValidatedAt
  powerLawFitAt := context.powerLawFitAt
  positiveExponent := context.positiveExponent
  vanishingMassAtThreshold := context.vanishingMassAtThreshold

def selectedCriticalCollapseModel
    (context : ScalarCollapseContext T) : SharedCriticalCollapseModel T :=
  context.toSharedCriticalCollapseContext.modelAt

def QualifiedCriticalScaling (context : ScalarCollapseContext T) : Prop :=
  (context.toSharedCriticalCollapseContext
      |>.EstablishedCriticalCollapseScalingAt
        context.selectedCriticalCollapseModel) /\
    context.massScalingConjectureSupportedAt context.selectedFamily
        context.scalingExponent context.nearCriticalRegime /\
      ¬context.massScalingMathematicallyEstablishedAt context.selectedFamily
        context.scalingExponent context.nearCriticalRegime /\
        context.SelectedMassScalingFormulaPackageAt /\
          context.ArbitrarilySmallBlackHoles

theorem critical_collapse_model_retains_paper_semantics
    (context : ScalarCollapseContext T) :
    context.toSharedCriticalCollapseContext
      |>.SelectedCriticalCollapseScalingSemanticsAt
        context.selectedCriticalCollapseModel :=
  rfl

def toSharedCriticalCollapseInterpretation
    (context : ScalarCollapseContext T) :
    CriticalCollapseScalingInterpretation
      T.Theory T.World T.Family T.Parameter T.Evolution T.Mass
        T.Exponent T.Regime where
  theoryUsesCriticalCollapseModel :=
    context.theoryUsesCriticalCollapseModelAt
  criticalCollapseModelRepresentsWorld :=
    context.criticalCollapseModelRepresentsWorldAt
  theoryClaim := context.theorySharedClaimAt
  physicalClaim := context.physicalSharedClaimAt

theorem paper_inputs_make_shared_threshold_setup
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup) :
    context.toSharedCriticalCollapseContext.ThresholdSetupAt
      context.selectedCriticalCollapseModel := by
  rcases setup with
    ⟨fieldSetup, numerical, subEvolution, below, superEvolution,
      above, threshold⟩
  exact
    ⟨rfl, fieldSetup.2.2.1, fieldSetup.2.2.2,
      subEvolution, below, superEvolution, above, threshold⟩

theorem paper_outcome_calculation_realizes_shared_calculation
    (context : ScalarCollapseContext T)
    (fieldSetup : context.FieldEquationSetup)
    (numerical : context.NumericalReliabilityScope)
    (calculation : context.ThresholdOutcomeCalculation) :
    context.toSharedCriticalCollapseContext.ThresholdOutcomeCalculationAt
      context.selectedCriticalCollapseModel := by
  intro sharedSetup
  apply calculation
  exact
    ⟨fieldSetup, numerical,
      sharedSetup.2.2.1,
      sharedSetup.2.2.2.1,
      sharedSetup.2.2.2.2.1,
      sharedSetup.2.2.2.2.2.1,
      sharedSetup.2.2.2.2.2.2⟩

theorem paper_mass_fit_realizes_shared_calculation
    (context : ScalarCollapseContext T)
    (fieldSetup : context.FieldEquationSetup)
    (numerical : context.NumericalReliabilityScope)
    (calculation : context.MassScalingCalculation) :
    context.toSharedCriticalCollapseContext.MassScalingCalculationAt
      context.selectedCriticalCollapseModel := by
  intro sharedSetup
  have paperSetup : context.ThresholdSetup :=
    ⟨fieldSetup, numerical,
      sharedSetup.2.2.1,
      sharedSetup.2.2.2.1,
      sharedSetup.2.2.2.2.1,
      sharedSetup.2.2.2.2.2.1,
      sharedSetup.2.2.2.2.2.2⟩
  have outputs := calculation paperSetup
  exact ⟨outputs.1, outputs.2.1, outputs.2.2.1⟩

theorem paper_limit_bridge_realizes_shared_bridge
    (context : ScalarCollapseContext T)
    (bridge : context.VanishingMassBridge) :
    context.toSharedCriticalCollapseContext.VanishingMassBridgeAt
      context.selectedCriticalCollapseModel := by
  intro _fit positive
  exact context.relative_extrapolation_derives_the_actual_threshold_mass_limit positive bridge.1

theorem scalar_threshold_and_mass_fit_make_shared_route_applicable
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge) :
    context.toSharedCriticalCollapseContext
      |>.CriticalCollapseScalingRouteApplicableAt
        context.selectedCriticalCollapseModel := by
  apply
    context.toSharedCriticalCollapseContext
      |>.inputs_make_critical_collapse_scaling_route_applicable
  · exact context.paper_inputs_make_shared_threshold_setup setup
  · exact
      context.paper_outcome_calculation_realizes_shared_calculation
        setup.1 setup.2.1 outcomeCalculation
  · exact
      context.paper_mass_fit_realizes_shared_calculation
        setup.1 setup.2.1 massCalculation
  · exact context.paper_limit_bridge_realizes_shared_bridge limitBridge

/--
Choptuik's original adaptive scalar-field calculation realizes the shared
route explanation directly from its raw numerical premises.
-/
theorem choptuik_source_inputs_realize_structural_critical_collapse_scaling_explanation
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge) :
    context.toSharedCriticalCollapseContext
      |>.RouteStructuralCriticalCollapseScalingExplanationAt
        context.selectedCriticalCollapseModel := by
  exact
    context.toSharedCriticalCollapseContext
      |>.applicable_route_realizes_structural_critical_collapse_scaling_explanation
        (context.scalar_threshold_and_mass_fit_make_shared_route_applicable
          setup outcomeCalculation massCalculation limitBridge)

/--
The same raw premises realize the source-sensitive explanation with
Choptuik's distinct adaptive scalar-collapse derivation token.
-/
theorem
    choptuik_source_inputs_realize_source_structural_critical_collapse_scaling_explanation
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge) :
    context.toSharedCriticalCollapseContext
      |>.SourceStructuralCriticalCollapseScalingExplanationAt
        context.selectedCriticalCollapseModel
          .adaptiveScalarThresholdSearchAndMassFit
            context.ChoptuikCriticalCollapseDerivationObtains := by
  have route :=
    context.scalar_threshold_and_mass_fit_make_shared_route_applicable
      setup outcomeCalculation massCalculation limitBridge
  exact
    context.toSharedCriticalCollapseContext
      |>.source_derivation_and_applicable_route_realize_structural_critical_collapse_scaling_explanation
        .adaptiveScalarThresholdSearchAndMassFit
          context.ChoptuikCriticalCollapseDerivationObtains
            ⟨setup, outcomeCalculation, massCalculation, limitBridge⟩ route

theorem scalar_threshold_and_mass_fit_establish_shared_scaling
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge) :
    context.toSharedCriticalCollapseContext
      |>.EstablishedCriticalCollapseScalingAt
        context.selectedCriticalCollapseModel :=
  context.toSharedCriticalCollapseContext
    |>.applicable_route_establishes_critical_collapse_scaling
      (context.scalar_threshold_and_mass_fit_make_shared_route_applicable
        setup outcomeCalculation massCalculation limitBridge)

theorem threshold_fit_and_status_establish_qualified_critical_scaling
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (massAssessment : context.MassScalingConjectureAssessment)
    (limitBridge : context.VanishingMassBridge) :
    context.QualifiedCriticalScaling := by
  have shared :=
    context.scalar_threshold_and_mass_fit_establish_shared_scaling
      setup outcomeCalculation massCalculation limitBridge
  have status :=
    context.mass_scaling_fit_retains_conjectural_status
      setup massCalculation massAssessment
  have formulaPackage :=
    context.mass_scaling_calculation_retains_equation_twelve_formula_package
      setup massCalculation
  have smallBlackHoles :=
    (context.scalar_source_inputs_exhibit_nonvacuous_threshold_mass_scaling
      setup massCalculation limitBridge).2.2.2.1
  exact ⟨shared, status.1, status.2, formulaPackage, smallBlackHoles⟩

theorem
    scalar_threshold_and_mass_fit_exhibit_nonvacuous_shared_critical_collapse_scaling
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge) :
    context.selectedCriticalCollapseModel
      |>.NonvacuousCriticalCollapseScalingAt :=
  context.toSharedCriticalCollapseContext
    |>.established_scaling_exhibits_nonvacuous_critical_collapse_scaling
      (context.scalar_threshold_and_mass_fit_establish_shared_scaling
        setup outcomeCalculation massCalculation limitBridge)

theorem established_scalar_scaling_realizes_every_shared_claim
    (context : ScalarCollapseContext T)
    (established :
      context.toSharedCriticalCollapseContext
        |>.EstablishedCriticalCollapseScalingAt
          context.selectedCriticalCollapseModel) :
    forall claim,
      context.toSharedCriticalCollapseContext
        |>.ClaimHoldsAt context.selectedCriticalCollapseModel claim :=
  context.toSharedCriticalCollapseContext
    |>.established_scaling_realizes_every_shared_claim established

theorem choptuik_model_inputs_establish_theory_model_grounding
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (theoryUse :
      context.theoryUsesCriticalCollapseModelAt context.selectedTheory
        context.selectedCriticalCollapseModel)
    (worldRepresentation :
      context.criticalCollapseModelRepresentsWorldAt
        context.selectedCriticalCollapseModel context.selectedWorld)
    (theoryTransfer :
      forall claim,
        context.toSharedCriticalCollapseContext
            |>.ClaimHoldsAt context.selectedCriticalCollapseModel claim ->
          context.theorySharedClaimAt context.selectedTheory
            context.selectedCriticalCollapseModel claim)
    (worldTransfer :
      forall claim,
        context.toSharedCriticalCollapseContext
            |>.ClaimHoldsAt context.selectedCriticalCollapseModel claim ->
          context.physicalSharedClaimAt context.selectedWorld
            context.selectedCriticalCollapseModel claim) :
    context.toSharedCriticalCollapseContext.TheoryModelGroundingAt
      context.toSharedCriticalCollapseInterpretation
      context.selectedTheory context.selectedWorld
      context.selectedCriticalCollapseModel := by
  apply
    context.toSharedCriticalCollapseContext
      |>.theory_model_inputs_establish_grounding
        context.toSharedCriticalCollapseInterpretation
  · exact context.critical_collapse_model_retains_paper_semantics
  · exact context.paper_inputs_make_shared_threshold_setup setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem scalar_threshold_and_mass_fit_establish_grounded_shared_scaling
    (context : ScalarCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge)
    (grounding :
      context.toSharedCriticalCollapseContext.TheoryModelGroundingAt
        context.toSharedCriticalCollapseInterpretation
        context.selectedTheory context.selectedWorld
        context.selectedCriticalCollapseModel) :
    context.toSharedCriticalCollapseContext
      |>.TheoryModelGroundedCriticalCollapseScalingAt
        context.toSharedCriticalCollapseInterpretation
        context.selectedTheory context.selectedWorld
        context.selectedCriticalCollapseModel :=
  context.toSharedCriticalCollapseContext
    |>.established_scaling_and_grounding_establish_grounded_result
      (context.scalar_threshold_and_mass_fit_establish_shared_scaling
        setup outcomeCalculation massCalculation limitBridge)
      grounding

theorem grounded_scalar_scaling_transfers_every_shared_claim
    (context : ScalarCollapseContext T)
    (grounded :
      context.toSharedCriticalCollapseContext
        |>.TheoryModelGroundedCriticalCollapseScalingAt
          context.toSharedCriticalCollapseInterpretation
          context.selectedTheory context.selectedWorld
          context.selectedCriticalCollapseModel) :
    forall claim,
      (context.toSharedCriticalCollapseContext
        |>.toTheoryModelContext context.toSharedCriticalCollapseInterpretation
        |>.theoryEntails
          (CriticalCollapseScalingContext.criticalCollapseTheoryAt
            context.selectedTheory context.selectedCriticalCollapseModel)
          claim ()) /\
        (context.toSharedCriticalCollapseContext
          |>.toTheoryModelContext
            context.toSharedCriticalCollapseInterpretation
          |>.trueIn
            (CriticalCollapseScalingContext.criticalCollapseWorldAt
              context.selectedWorld context.selectedCriticalCollapseModel)
            claim ()) :=
  context.toSharedCriticalCollapseContext
    |>.grounded_scaling_transfers_all_claims_to_theory_and_world grounded

theorem echoing_evidence_retains_conjectural_status
    (context : ScalarCollapseContext T)
    (setup : context.EchoingEvidenceSetup)
    (calculation : context.EchoingEvidenceCalculation) :
    context.profilesAgreeAfterRescalingAt
        context.firstProfile context.echoProfile
          context.firstScale context.echoScale context.nearCriticalRegime /\
      context.discreteEchoingSupportedAt
          context.selectedFamily context.nearCriticalRegime /\
        ¬context.discreteEchoingMathematicallyEstablishedAt
          context.selectedFamily context.nearCriticalRegime :=
  calculation setup

theorem universality_evidence_retains_conjectural_status
    (context : ScalarCollapseContext T)
    (setup : context.UniversalityEvidenceSetup)
    (calculation : context.UniversalityEvidenceCalculation) :
    context.universalityConjectureSupportedAt
        context.scalingExponent context.nearCriticalRegime /\
      ¬context.universalityMathematicallyEstablishedAt
        context.scalingExponent context.nearCriticalRegime :=
  calculation setup

theorem selected_cross_family_agreement_retains_conjectural_status
    (context : ScalarCollapseContext T)
    (setup : context.UniversalityEvidenceSetup)
    (calculation : context.UniversalityEvidenceCalculation) :
    context.toCriticalFamilyAgreementContext.SelectedAgreementAt
          context.selectedFamily context.comparisonFamily
            context.scalingExponent context.nearCriticalRegime /\
      context.universalityConjectureSupportedAt
          context.scalingExponent context.nearCriticalRegime /\
        ¬context.universalityMathematicallyEstablishedAt
          context.scalingExponent context.nearCriticalRegime := by
  have status :=
    context.universality_evidence_retains_conjectural_status
      setup calculation
  exact
    ⟨context
        |>.universality_route_realizes_selected_cross_family_agreement setup,
      status.1, status.2⟩

theorem shared_vanishing_mass_supports_infinitesimal_onset_interpretation
    (context : ScalarCollapseContext T)
    (established :
      context.toSharedCriticalCollapseContext
        |>.EstablishedCriticalCollapseScalingAt
          context.selectedCriticalCollapseModel)
    (echoing : context.discreteEchoingSupportedAt context.selectedFamily context.nearCriticalRegime)
    (interpretation : context.InfinitesimalOnsetInterpretationBridge) :
    context.infinitesimalMassOnsetInterpretedAt
      context.selectedFamily context.nearCriticalRegime :=
  interpretation
    (context.toSharedCriticalCollapseContext
      |>.established_scaling_exposes_vanishing_mass_prediction established) echoing

structure PaperConclusions (context : ScalarCollapseContext T) : Prop where
  sharedScaling :
    context.toSharedCriticalCollapseContext
      |>.EstablishedCriticalCollapseScalingAt
        context.selectedCriticalCollapseModel
  massScalingFormulaPackage :
    context.SelectedMassScalingFormulaPackageAt
  arbitrarilySmallBlackHoles : context.ArbitrarilySmallBlackHoles
  exactExponentNotEstablished :
    ¬context.exactExponentValueEstablishedAt context.scalingExponent
  massScalingSupported :
    context.massScalingConjectureSupportedAt context.selectedFamily
      context.scalingExponent context.nearCriticalRegime
  massScalingNotProved :
    ¬context.massScalingMathematicallyEstablishedAt context.selectedFamily
      context.scalingExponent context.nearCriticalRegime
  rescaledProfilesAgree :
    context.profilesAgreeAfterRescalingAt
      context.firstProfile context.echoProfile
        context.firstScale context.echoScale context.nearCriticalRegime
  echoingSupported :
    context.discreteEchoingSupportedAt
      context.selectedFamily context.nearCriticalRegime
  echoingNotProved :
    ¬context.discreteEchoingMathematicallyEstablishedAt
      context.selectedFamily context.nearCriticalRegime
  universalitySupported :
    context.universalityConjectureSupportedAt
      context.scalingExponent context.nearCriticalRegime
  universalityNotProved :
    ¬context.universalityMathematicallyEstablishedAt
      context.scalingExponent context.nearCriticalRegime
  crossFamilyProfileAgreement :
    context.crossFamilyProfileAgreementAt context.selectedFamily
      context.comparisonFamily context.nearCriticalRegime
  crossFamilyExponentAgreement :
    context.exponentAgreementAcrossFamiliesAt context.selectedFamily
      context.comparisonFamily context.scalingExponent
        context.nearCriticalRegime
  infinitesimalOnsetInterpretation :
    context.infinitesimalMassOnsetInterpretedAt
      context.selectedFamily context.nearCriticalRegime

theorem paper_conclusions_from_independent_routes
    (context : ScalarCollapseContext T)
    (thresholdSetup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (massAssessment : context.MassScalingConjectureAssessment)
    (limitBridge : context.VanishingMassBridge)
    (echoSetup : context.EchoingEvidenceSetup)
    (echoCalculation : context.EchoingEvidenceCalculation)
    (universalitySetup : context.UniversalityEvidenceSetup)
    (universalityCalculation : context.UniversalityEvidenceCalculation)
    (onsetInterpretation : context.InfinitesimalOnsetInterpretationBridge) :
    PaperConclusions context := by
  have qualified :=
    context.threshold_fit_and_status_establish_qualified_critical_scaling
      thresholdSetup outcomeCalculation massCalculation massAssessment
        limitBridge
  have echo := context.echoing_evidence_retains_conjectural_status
    echoSetup echoCalculation
  have universal := context.universality_evidence_retains_conjectural_status
    universalitySetup universalityCalculation
  have massOutputs := massCalculation thresholdSetup
  exact
    { sharedScaling := qualified.1
      massScalingFormulaPackage := qualified.2.2.2.1
      arbitrarilySmallBlackHoles := qualified.2.2.2.2
      exactExponentNotEstablished := massOutputs.2.2.2.1
      massScalingSupported := qualified.2.1
      massScalingNotProved := qualified.2.2.1
      rescaledProfilesAgree := echo.1
      echoingSupported := echo.2.1
      echoingNotProved := echo.2.2
      universalitySupported := universal.1
      universalityNotProved := universal.2
      crossFamilyProfileAgreement := universalitySetup.2.1
      crossFamilyExponentAgreement := universalitySetup.2.2
      infinitesimalOnsetInterpretation :=
        context.shared_vanishing_mass_supports_infinitesimal_onset_interpretation
          qualified.1 echo.2.1 onsetInterpretation }

end ScalarCollapseContext

namespace Countermodels

/-- Source-sized echo, mass-fit, family, and threshold-visibility data. -/
structure ReducedScalarCriticalEvidenceReadout where
  selectedEchoScale : Real
  measuredEchoPeriod : Real
  echoAgreementTolerance : Real
  echoProfileResidualAt : Real → Real
  selectedFamily : Nat
  comparisonFamily : Nat
  fittedExponentAt : Nat → Real
  massFitResidualAt : Nat → Real
  massFitTolerance : Real
  horizonRadius : Real
  selectedBlackHoleMass : Real
  thresholdMassAtGap : Real → Real
  outgoingVisibilityResidual : Real

def HasSelectedNumericalEchoEvidence
    (readout : ReducedScalarCriticalEvidenceReadout) : Prop :=
  0 < readout.selectedEchoScale ∧
    readout.measuredEchoPeriod = 86 / 25 ∧
    0 ≤ readout.echoAgreementTolerance ∧
    |readout.echoProfileResidualAt readout.selectedEchoScale| ≤
      readout.echoAgreementTolerance

def HasMathematicalDiscreteEchoing
    (readout : ReducedScalarCriticalEvidenceReadout) : Prop :=
  ∀ scale : Real, 0 < scale → readout.echoProfileResidualAt scale = 0

def HasSelectedNumericalMassScaling
    (readout : ReducedScalarCriticalEvidenceReadout) : Prop :=
  0 < readout.horizonRadius ∧
    2 * readout.selectedBlackHoleMass = readout.horizonRadius ∧
    (183 / 500 : Real) ≤ readout.fittedExponentAt readout.selectedFamily ∧
    readout.fittedExponentAt readout.selectedFamily ≤ (19 / 50 : Real) ∧
    0 ≤ readout.massFitTolerance ∧
    |readout.massFitResidualAt readout.selectedFamily| ≤
      readout.massFitTolerance

def HasMathematicalMassScalingLaw
    (readout : ReducedScalarCriticalEvidenceReadout) : Prop :=
  ∀ family : Nat, readout.massFitResidualAt family = 0

def HasCrossFamilyExponentAgreement
    (readout : ReducedScalarCriticalEvidenceReadout) : Prop :=
  readout.selectedFamily ≠ readout.comparisonFamily ∧
    readout.fittedExponentAt readout.selectedFamily =
      readout.fittedExponentAt readout.comparisonFamily

def HasUniversalCriticalExponent
    (readout : ReducedScalarCriticalEvidenceReadout) : Prop :=
  ∀ family : Nat,
    readout.fittedExponentAt family =
      readout.fittedExponentAt readout.selectedFamily

def HasVanishingThresholdMass
    (readout : ReducedScalarCriticalEvidenceReadout) : Prop :=
  Filter.Tendsto readout.thresholdMassAtGap
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

def HasEstablishedNakedSingularity
    (readout : ReducedScalarCriticalEvidenceReadout) : Prop :=
  readout.outgoingVisibilityResidual = 0

noncomputable def selectedScalarCriticalEvidence :
    ReducedScalarCriticalEvidenceReadout where
  selectedEchoScale := 1
  measuredEchoPeriod := 86 / 25
  echoAgreementTolerance := 0
  echoProfileResidualAt := fun scale => scale - 1
  selectedFamily := 0
  comparisonFamily := 1
  fittedExponentAt := fun family => if family = 0 then 37 / 100 else 1 / 2
  massFitResidualAt := fun family => (family : Real)
  massFitTolerance := 0
  horizonRadius := 2
  selectedBlackHoleMass := 1
  thresholdMassAtGap := fun gap => gap
  outgoingVisibilityResidual := 1

theorem numerical_echoing_evidence_does_not_become_mathematical_proof :
    HasSelectedNumericalEchoEvidence selectedScalarCriticalEvidence ∧
      ¬HasMathematicalDiscreteEchoing selectedScalarCriticalEvidence := by
  constructor
  · norm_num [HasSelectedNumericalEchoEvidence,
      selectedScalarCriticalEvidence]
    rfl
  · intro echoing
    have secondScale := echoing 2 (by norm_num)
    change (2 : Real) - 1 = 0 at secondScale
    linarith

theorem numerical_mass_scaling_evidence_does_not_become_mathematical_proof :
    HasSelectedNumericalMassScaling selectedScalarCriticalEvidence ∧
      ¬HasMathematicalMassScalingLaw selectedScalarCriticalEvidence := by
  constructor
  · norm_num [HasSelectedNumericalMassScaling,
      selectedScalarCriticalEvidence]
  · intro massLaw
    have otherFamily := massLaw 1
    norm_num [selectedScalarCriticalEvidence] at otherFamily

theorem one_family_power_law_does_not_establish_universality :
    HasSelectedNumericalMassScaling selectedScalarCriticalEvidence ∧
      ¬HasCrossFamilyExponentAgreement selectedScalarCriticalEvidence ∧
      ¬HasUniversalCriticalExponent selectedScalarCriticalEvidence := by
  refine ⟨numerical_mass_scaling_evidence_does_not_become_mathematical_proof.1,
    ?_, ?_⟩
  · intro agreement
    norm_num [HasCrossFamilyExponentAgreement,
      selectedScalarCriticalEvidence] at agreement
  · intro universal
    have otherFamily := universal 1
    norm_num [selectedScalarCriticalEvidence] at otherFamily

theorem vanishing_black_hole_mass_does_not_prove_a_naked_singularity :
    HasVanishingThresholdMass selectedScalarCriticalEvidence ∧
      ¬HasEstablishedNakedSingularity selectedScalarCriticalEvidence := by
  constructor
  · change Filter.Tendsto id (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
    exact Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  · norm_num [HasEstablishedNakedSingularity, selectedScalarCriticalEvidence]

end Countermodels

end PhysicsLogic.Papers.Choptuik1993
