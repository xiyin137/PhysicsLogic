import PhysicsLogic.Framework.RenormalizedPrediction
import PhysicsLogic.Framework.LargeScatteringLengthResummation
import PhysicsLogic.Framework.ThreeBodyPairwiseInputInsufficiency
import PhysicsLogic.Framework.PostCalibrationPrediction
import PhysicsLogic.Philosophy.DescriptiveCompleteness
import PhysicsLogic.Philosophy.Explanation
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Formal Logic of Bedaque-Hammer-van Kolck 1998

This module parses the argument of *Renormalization of the Three-Body System
with Short-Range Interactions*. It separates the large-scattering-length
resummation, the cutoff-sensitive three-body integral equation, the running
leading-order three-body force, restoration of low-momentum prediction
invariance, the one-datum predictive consequence, numerical checks, and the
qualified shallow-bound-state result.

Integral equations, asymptotic solutions, numerical calculations, and
phenomenological estimates remain explicit proposition-valued hypotheses.
The equation-(12) limit-cycle running law is retained as a literal real-valued
sine ratio with its positive-logarithm branch and pole condition explicit.
Lean checks their logical use.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BedaqueHammerVanKolck1998

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.DescriptiveCompleteness
open PhysicsLogic.Philosophy.Explanation
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.RenormalizationGroup

universe
  uRegime uMomentum uCutoff uCoupling uDatum uBoundState
  uObservable uParameterValue uPredictionValue
  uTwoBodyDescription uTwoBodyAmplitude

structure ThreeBodyTypes where
  Regime : Type uRegime
  Momentum : Type uMomentum
  Cutoff : Type uCutoff
  Coupling : Type uCoupling
  Datum : Type uDatum
  BoundState : Type uBoundState
  Observable : Type uObservable
  ParameterValue : Type uParameterValue
  PredictionValue : Type uPredictionValue
  TwoBodyDescription : Type uTwoBodyDescription
  TwoBodyAmplitude : Type uTwoBodyAmplitude

/-- Exchange statistics of the constituent field used in the paper's model. -/
inductive ConstituentStatistics where
  | bosonic
  | fermionic
deriving DecidableEq, Repr

/-- The concrete three-body process analyzed by the cutoff equation. -/
inductive ThreeBodyScatteringProcess where
  | particleBoundState
  | homogeneousBoundState
deriving DecidableEq, Repr

/-- Typed name for BHvK's pairwise-resummed cutoff-obstruction derivation. -/
inductive BHvKPairwiseInputDerivation where
  | pairwiseResummedCutoffObstruction
deriving DecidableEq, Repr

/-- Typed name for BHvK's opening dressed-dibaryon derivation. -/
inductive BHvKLargeLengthResummationDerivation where
  | dressedDibaryonSelfEnergyAndEffectiveRangeRecovery
deriving DecidableEq, Repr

/-- Typed name for BHvK's one-datum post-calibration prediction route. -/
inductive BHvKPostCalibrationPredictionDerivation where
  | oneDatumLimitCycleScaleAndCutoffInsensitiveEnergyDependence
deriving DecidableEq, Repr

/-- Typed name for BHvK's running-counterterm prediction route. -/
inductive BHvKRenormalizedPredictionDerivation where
  | runningCountertermOnShellSelectionAndAllScaleMatching
deriving DecidableEq, Repr

/-- Typed name for the dressed-two-body to running-three-body handoff. -/
inductive BHvKResummedPredictionHandoffDerivation where
  | dressedTwoBosonInputCutoffSensitiveThreeBodyEquationAndRunningForce
deriving DecidableEq, Repr

/--
The low-energy three-body problem selected by the shared RG and pairwise-input
routes.  These data retain that the paper computes three-boson
particle-bound-state scattering, rather than an arbitrary process sharing the
same external momentum.
-/
structure ThreeBodyPredictionSystem (T : ThreeBodyTypes) where
  particleCount : Nat
  statistics : ConstituentStatistics
  process : ThreeBodyScatteringProcess
  momentum : T.Momentum

/--
The two-boson sector whose bubble dressing produces the paper's leading
two-body amplitude before that input is used in the three-body equation.
-/
structure ShortRangeTwoBodySystem where
  particleCount : Nat
  statistics : ConstituentStatistics

/-- Cartesian total momentum of the two-body system. -/
abbrev TwoBodySpatialMomentum := Fin 3 -> Real

/-- Literal leading-order two-body data from the published-version author
TeX, equation `Dprop`. The auxiliary propagator and normalized physical
amplitude are separate complex-valued outputs. -/
structure DressedTwoBodyFormulaReadout (Momentum : Type uMomentum) where
  mass : Real
  scatteringLength : Real
  auxiliaryScale : Real
  coupling : Real
  momentumValueAt : Momentum -> Real
  regulatedPropagatorValueAt : Real -> TwoBodySpatialMomentum -> Real -> Complex
  onShellPropagatorValueAt : Momentum -> Complex
  reducedAmplitudeValueAt : Momentum -> Complex

namespace DressedTwoBodyFormulaReadout

open Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {Momentum : Type uMomentum}

def PhysicalParametersAt
    (readout : DressedTwoBodyFormulaReadout Momentum) : Prop :=
  0 < readout.mass ∧ 0 < readout.scatteringLength ∧
    readout.coupling ≠ 0 ∧ readout.auxiliaryScale ≠ 0 ∧
      readout.coupling ^ 2 / readout.auxiliaryScale =
        4 * Real.pi * readout.scatteringLength / readout.mass

def loopCoefficient (readout : DressedTwoBodyFormulaReadout Momentum) : Real :=
  readout.mass * readout.coupling ^ 2 / (4 * Real.pi)

def totalMomentumSquared (momentum : TwoBodySpatialMomentum) : Real :=
  ∑ axis : Fin 3, momentum axis ^ 2

theorem total_momentum_squared_nonnegative (momentum : TwoBodySpatialMomentum) :
    0 ≤ totalMomentumSquared momentum :=
  Finset.sum_nonneg (fun axis _ => sq_nonneg (momentum axis))

@[simp] theorem total_momentum_squared_zero :
    totalMomentumSquared (0 : TwoBodySpatialMomentum) = 0 := by
  simp [totalMomentumSquared]

def regulatedDenominator (readout : DressedTwoBodyFormulaReadout Momentum)
    (energy : Real) (totalMomentum : TwoBodySpatialMomentum) (epsilon : Real) : Complex :=
  -(readout.auxiliaryScale : Complex) +
    (readout.loopCoefficient : Complex) *
      Complex.sqrt ((-readout.mass * energy + totalMomentumSquared totalMomentum / 4 : Real) -
        Complex.I * (epsilon : Complex)) + Complex.I * (epsilon : Complex)

/-- The printed quotient is used only off its pole, with the specified
positive regulator. No value assigned by totalized division at a pole is
asserted to be a physical propagator. -/
def RegulatedDressedPropagatorAt
    (readout : DressedTwoBodyFormulaReadout Momentum) : Prop :=
  ∀ energy totalMomentum epsilon, 0 < epsilon →
    readout.regulatedDenominator energy totalMomentum epsilon ≠ 0 →
      readout.regulatedPropagatorValueAt energy totalMomentum epsilon =
        (readout.regulatedDenominator energy totalMomentum epsilon)⁻¹

def onShellEnergy (readout : DressedTwoBodyFormulaReadout Momentum)
    (momentum : Momentum) : Real :=
  readout.momentumValueAt momentum ^ 2 / readout.mass

def OnShellPropagatorLimitAt
    (readout : DressedTwoBodyFormulaReadout Momentum)
    (momentum : Momentum) : Prop :=
  Tendsto (fun epsilon => readout.regulatedPropagatorValueAt
      (readout.onShellEnergy momentum) 0 epsilon)
    (𝓝[>] (0 : Real)) (𝓝 (readout.onShellPropagatorValueAt momentum))

def DressedPropagatorAt (readout : DressedTwoBodyFormulaReadout Momentum)
    (momentum : Momentum) : Prop :=
  readout.PhysicalParametersAt ∧ 0 < readout.momentumValueAt momentum ∧
    readout.RegulatedDressedPropagatorAt ∧
      readout.OnShellPropagatorLimitAt momentum

/-- External lines remove the arbitrary auxiliary-field normalization.
This is the reduced partial-wave amplitude, not an identification of the
bare dibaryon propagator with a physical scattering amplitude. -/
def ExternalLineAttachmentAt
    (readout : DressedTwoBodyFormulaReadout Momentum)
    (momentum : Momentum) : Prop :=
  readout.reducedAmplitudeValueAt momentum =
    (readout.loopCoefficient : Complex) *
      readout.onShellPropagatorValueAt momentum

def LeadingEffectiveRangeRecoveredAt
    (readout : DressedTwoBodyFormulaReadout Momentum)
    (momentum : Momentum) : Prop :=
  readout.ExternalLineAttachmentAt momentum ∧
    PhysicsLogic.Framework.ElasticSWave.NonvacuousElasticSWaveAt
      (-readout.scatteringLength⁻¹) (readout.momentumValueAt momentum)
      (readout.reducedAmplitudeValueAt momentum)

/-- The source's leading recovered amplitude and a supplied phase remainder
give a quantitative comparison on a positive-momentum band. This does not
derive the omitted effective-range terms or their smallness. -/
theorem recovered_leading_amplitude_with_phase_control_bounds_the_target_error
    (readout : DressedTwoBodyFormulaReadout Momentum) (momentum : Momentum)
    (recovered : readout.LeadingEffectiveRangeRecoveredAt momentum)
    (targetPhase error lowerMomentum : Real)
    (lowerPositive : 0 < lowerMomentum)
    (inBand : lowerMomentum ≤ readout.momentumValueAt momentum)
    (controlled : |-readout.scatteringLength⁻¹ - targetPhase| ≤ error) :
    PhysicsLogic.Framework.ElasticSWave.NonvacuousElasticSWaveAt
      targetPhase (readout.momentumValueAt momentum)
      (PhysicsLogic.Framework.ElasticSWave.reducedAmplitude
        targetPhase (readout.momentumValueAt momentum)) ∧
    ‖readout.reducedAmplitudeValueAt momentum -
      PhysicsLogic.Framework.ElasticSWave.reducedAmplitude
        targetPhase (readout.momentumValueAt momentum)‖ ≤ error / lowerMomentum ^ 2 := by
  refine ⟨PhysicsLogic.Framework.ElasticSWave.real_effective_range_function_realizes_elastic_scattering
    _ _ recovered.2.1, ?_⟩
  rw [recovered.2.2]
  exact PhysicsLogic.Framework.ElasticSWave.controlled_phase_error_bounds_amplitude_error
    _ _ _ _ _ lowerPositive inBand controlled

def onShellDenominator (readout : DressedTwoBodyFormulaReadout Momentum)
    (momentum : Momentum) : Complex :=
  -(readout.auxiliaryScale : Complex) -
    (readout.loopCoefficient : Complex) * Complex.I *
      (readout.momentumValueAt momentum : Complex)

theorem physical_parameters_fix_auxiliary_scale
    (readout : DressedTwoBodyFormulaReadout Momentum)
    (physical : readout.PhysicalParametersAt) :
    readout.auxiliaryScale = readout.loopCoefficient / readout.scatteringLength := by
  have calibration := (div_eq_div_iff physical.2.2.2.1
    (ne_of_gt physical.1)).mp physical.2.2.2.2
  unfold loopCoefficient
  apply (eq_div_iff (ne_of_gt physical.2.1)).2
  apply (eq_div_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)).2
  nlinarith [calibration]

theorem physical_loop_coefficient_positive
    (readout : DressedTwoBodyFormulaReadout Momentum)
    (physical : readout.PhysicalParametersAt) : 0 < readout.loopCoefficient := by
  exact div_pos (mul_pos physical.1 (sq_pos_of_ne_zero physical.2.2.1))
    (mul_pos (by norm_num) Real.pi_pos)

theorem on_shell_denominator_retains_scattering_length
    (readout : DressedTwoBodyFormulaReadout Momentum)
    (physical : readout.PhysicalParametersAt) (momentum : Momentum) :
    readout.onShellDenominator momentum =
      (readout.loopCoefficient : Complex) *
        PhysicsLogic.Framework.ElasticSWave.denominator
          (-readout.scatteringLength⁻¹) (readout.momentumValueAt momentum) := by
  unfold onShellDenominator PhysicsLogic.Framework.ElasticSWave.denominator
  rw [readout.physical_parameters_fix_auxiliary_scale physical]
  push_cast
  ring

theorem on_shell_denominator_ne_zero
    (readout : DressedTwoBodyFormulaReadout Momentum)
    (physical : readout.PhysicalParametersAt) (momentum : Momentum)
    (positive : 0 < readout.momentumValueAt momentum) :
    readout.onShellDenominator momentum ≠ 0 := by
  rw [readout.on_shell_denominator_retains_scattering_length physical momentum]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (readout.physical_loop_coefficient_positive physical)))
    (PhysicsLogic.Framework.ElasticSWave.denominator_ne_zero_of_positive_momentum
      _ _ positive)

/-- The lower-side limit, rather than the principal square root evaluated
on the negative real axis, implements the paper's `-i epsilon`. -/
theorem retarded_square_root_boundary (momentum : Real) (positive : 0 < momentum) :
    Tendsto (fun epsilon : Real =>
      Complex.sqrt (-(momentum : Complex) ^ 2 - Complex.I * (epsilon : Complex)))
      (𝓝[>] (0 : Real)) (𝓝 (-Complex.I * (momentum : Complex))) := by
  let radicand := fun epsilon : Real =>
    -(momentum : Complex) ^ 2 - Complex.I * (epsilon : Complex)
  let lowerRoot := fun epsilon : Real =>
    (Real.sqrt ((‖radicand epsilon‖ - momentum ^ 2) / 2) : Complex) -
      (Real.sqrt ((‖radicand epsilon‖ + momentum ^ 2) / 2) : Complex) * Complex.I
  have continuous : Continuous lowerRoot := by
    dsimp [lowerRoot, radicand]
    fun_prop
  have value : lowerRoot 0 = -Complex.I * (momentum : Complex) := by
    have normZero : ‖radicand 0‖ = momentum ^ 2 := by
      simp [radicand, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos positive]
    have twice : (momentum ^ 2 + momentum ^ 2) / 2 = momentum ^ 2 := by ring
    dsimp only [lowerRoot]
    rw [normZero, sub_self, zero_div, Real.sqrt_zero, twice,
      Real.sqrt_sq positive.le]
    push_cast
    ring
  have limit : Tendsto lowerRoot (𝓝[>] (0 : Real))
      (𝓝 (-Complex.I * (momentum : Complex))) := by
    rw [← value]
    exact continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon positiveEpsilon
  change 0 < epsilon at positiveEpsilon
  have negativeImaginary : ¬0 ≤ (radicand epsilon).im := by
    simpa [radicand, ← Complex.ofReal_pow] using
      (not_le.mpr (neg_neg_of_pos positiveEpsilon))
  change lowerRoot epsilon = (radicand epsilon).sqrt
  rw [Complex.sqrt_eq_real_add_ite, if_neg negativeImaginary]
  have realPart : (radicand epsilon).re = -(momentum ^ 2) := by
    simp [radicand, ← Complex.ofReal_pow]
  rw [realPart]
  simp only [lowerRoot, sub_neg_eq_add, ← sub_eq_add_neg, neg_one_mul]
  ring

theorem regulated_on_shell_denominator_tends_to_physical_branch
    (readout : DressedTwoBodyFormulaReadout Momentum)
    (physical : readout.PhysicalParametersAt) (momentum : Momentum)
    (positive : 0 < readout.momentumValueAt momentum) :
    Tendsto (fun epsilon => readout.regulatedDenominator
      (readout.onShellEnergy momentum) 0 epsilon)
      (𝓝[>] (0 : Real)) (𝓝 (readout.onShellDenominator momentum)) := by
  have energy : -readout.mass * readout.onShellEnergy momentum =
      -(readout.momentumValueAt momentum ^ 2) := by
    unfold onShellEnergy
    field_simp [ne_of_gt physical.1]
  have regulator : Tendsto (fun epsilon : Real => (epsilon : Complex))
      (𝓝[>] (0 : Real)) (𝓝 (0 : Complex)) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      nhdsWithin_le_nhds
  have root := retarded_square_root_boundary
    (readout.momentumValueAt momentum) positive
  have rootOnShell : Tendsto (fun epsilon : Real =>
      Complex.sqrt ((-readout.mass * readout.onShellEnergy momentum + 0 / 4 : Real) -
        Complex.I * (epsilon : Complex)))
      (𝓝[>] (0 : Real))
      (𝓝 (-Complex.I * (readout.momentumValueAt momentum : Complex))) := by
    simpa only [zero_div, add_zero, energy, Complex.ofReal_neg,
      Complex.ofReal_pow] using root
  have limit : Tendsto (fun epsilon : Real =>
      -(readout.auxiliaryScale : Complex) +
        (readout.loopCoefficient : Complex) *
          Complex.sqrt ((-readout.mass * readout.onShellEnergy momentum + 0 / 4 : Real) -
            Complex.I * (epsilon : Complex)) + Complex.I * (epsilon : Complex))
      (𝓝[>] (0 : Real))
      (𝓝 (-(readout.auxiliaryScale : Complex) +
        (readout.loopCoefficient : Complex) *
          (-Complex.I * (readout.momentumValueAt momentum : Complex)) + Complex.I * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul rootOnShell)).add
      (tendsto_const_nhds.mul regulator)
  simpa [regulatedDenominator, onShellDenominator, mul_assoc] using limit

theorem regulated_dressed_propagator_has_unique_on_shell_value
    (readout : DressedTwoBodyFormulaReadout Momentum)
    (momentum : Momentum) (dressed : readout.DressedPropagatorAt momentum) :
    readout.onShellPropagatorValueAt momentum =
      (readout.onShellDenominator momentum)⁻¹ := by
  have denominatorLimit := readout.regulated_on_shell_denominator_tends_to_physical_branch
    dressed.1 momentum dressed.2.1
  have nonpole := readout.on_shell_denominator_ne_zero dressed.1 momentum dressed.2.1
  have eventuallyNonpole := denominatorLimit.eventually (eventually_ne_nhds nonpole)
  have formulaLimit := denominatorLimit.inv₀ nonpole
  have actualLimit : Tendsto (fun epsilon => readout.regulatedPropagatorValueAt
      (readout.onShellEnergy momentum) 0 epsilon)
      (𝓝[>] (0 : Real)) (𝓝 ((readout.onShellDenominator momentum)⁻¹)) := by
    apply formulaLimit.congr'
    filter_upwards [self_mem_nhdsWithin, eventuallyNonpole] with epsilon hp hn
    exact (dressed.2.2.1 _ _ _ hp hn).symm
  exact tendsto_nhds_unique dressed.2.2.2 actualLimit

theorem external_lines_recover_unitary_scattering_length_amplitude
    (readout : DressedTwoBodyFormulaReadout Momentum)
    (momentum : Momentum) (dressed : readout.DressedPropagatorAt momentum)
    (attachment : readout.ExternalLineAttachmentAt momentum) :
    readout.LeadingEffectiveRangeRecoveredAt momentum := by
  have nonzero : (readout.loopCoefficient : Complex) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (ne_of_gt (readout.physical_loop_coefficient_positive dressed.1))
  have amplitude : readout.reducedAmplitudeValueAt momentum =
      PhysicsLogic.Framework.ElasticSWave.reducedAmplitude
        (-readout.scatteringLength⁻¹) (readout.momentumValueAt momentum) := by
    rw [attachment, readout.regulated_dressed_propagator_has_unique_on_shell_value
      momentum dressed, readout.on_shell_denominator_retains_scattering_length
      dressed.1 momentum]
    unfold PhysicsLogic.Framework.ElasticSWave.reducedAmplitude
    rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ nonzero, mul_one]
  exact ⟨attachment, dressed.2.1, amplitude⟩

namespace Countermodels

def dressedControlSeed (coupling : Real) : DressedTwoBodyFormulaReadout Unit where
  mass := 4 * Real.pi
  scatteringLength := 1
  auxiliaryScale := coupling ^ 2
  coupling := coupling
  momentumValueAt := fun _ => 1
  regulatedPropagatorValueAt := fun _ _ _ => 0
  onShellPropagatorValueAt := fun _ => 0
  reducedAmplitudeValueAt := fun _ => 0

def dressedControl (coupling : Real) : DressedTwoBodyFormulaReadout Unit :=
  { dressedControlSeed coupling with
    regulatedPropagatorValueAt := fun energy momentumSquared epsilon =>
      ((dressedControlSeed coupling).regulatedDenominator
        energy momentumSquared epsilon)⁻¹
    onShellPropagatorValueAt := fun momentum =>
      ((dressedControlSeed coupling).onShellDenominator momentum)⁻¹
    reducedAmplitudeValueAt := fun momentum =>
      ((dressedControlSeed coupling).loopCoefficient : Complex) *
        ((dressedControlSeed coupling).onShellDenominator momentum)⁻¹ }

theorem dressed_control_physical_parameters (coupling : Real) (nonzero : coupling ≠ 0) :
    (dressedControl coupling).PhysicalParametersAt := by
  refine ⟨mul_pos (by norm_num) Real.pi_pos, by norm_num [dressedControl,
    dressedControlSeed], nonzero, pow_ne_zero 2 nonzero, ?_⟩
  change coupling ^ 2 / coupling ^ 2 = 4 * Real.pi * 1 / (4 * Real.pi)
  rw [div_self (pow_ne_zero 2 nonzero), mul_one,
    div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero)]

theorem dressed_control_has_actual_regulated_limit
    (coupling : Real) (nonzero : coupling ≠ 0) :
    (dressedControl coupling).DressedPropagatorAt () := by
  have physical := dressed_control_physical_parameters coupling nonzero
  have positive : 0 < (dressedControl coupling).momentumValueAt () := by
    norm_num [dressedControl, dressedControlSeed]
  refine ⟨physical, positive, ?_, ?_⟩
  · intro energy momentumSquared epsilon _positive _nonpole
    rfl
  · exact ((dressedControlSeed coupling).regulated_on_shell_denominator_tends_to_physical_branch
      physical () positive).inv₀
      ((dressedControlSeed coupling).on_shell_denominator_ne_zero physical () positive)

theorem dressed_control_realizes_leading_elastic_scattering
    (coupling : Real) (nonzero : coupling ≠ 0) :
    (dressedControl coupling).DressedPropagatorAt () ∧
      (dressedControl coupling).LeadingEffectiveRangeRecoveredAt () := by
  have dressed := dressed_control_has_actual_regulated_limit coupling nonzero
  exact ⟨dressed,
    (dressedControl coupling).external_lines_recover_unitary_scattering_length_amplitude
      () dressed rfl⟩

theorem auxiliary_field_rescaling_preserves_the_physical_amplitude :
    (dressedControl 1).LeadingEffectiveRangeRecoveredAt () ∧
      (dressedControl 2).LeadingEffectiveRangeRecoveredAt () ∧
        (dressedControl 1).onShellPropagatorValueAt () ≠
          (dressedControl 2).onShellPropagatorValueAt () ∧
        (dressedControl 1).reducedAmplitudeValueAt () =
          (dressedControl 2).reducedAmplitudeValueAt () := by
  have one := (dressed_control_realizes_leading_elastic_scattering 1 (by norm_num)).2
  have two := (dressed_control_realizes_leading_elastic_scattering 2 (by norm_num)).2
  refine ⟨one, two, ?_, one.2.2.trans two.2.2.symm⟩
  intro equal
  change ((dressedControlSeed 1).onShellDenominator ())⁻¹ =
    ((dressedControlSeed 2).onShellDenominator ())⁻¹ at equal
  have realPart := congrArg Complex.re (inv_injective equal)
  norm_num [onShellDenominator, dressedControlSeed] at realPart

def unnormalizedDressedControl : DressedTwoBodyFormulaReadout Unit :=
  { dressedControl 2 with
    reducedAmplitudeValueAt := (dressedControl 2).onShellPropagatorValueAt }

theorem auxiliary_propagator_alone_is_not_the_physical_amplitude :
    unnormalizedDressedControl.DressedPropagatorAt () ∧
      ¬unnormalizedDressedControl.LeadingEffectiveRangeRecoveredAt () := by
  refine ⟨dressed_control_has_actual_regulated_limit 2 (by norm_num), ?_⟩
  intro recovered
  have attachment := recovered.1
  have coefficient : (dressedControl 2).loopCoefficient = 4 := by
    norm_num [dressedControl, dressedControlSeed, loopCoefficient, Real.pi_ne_zero]
  have nonpole := (dressedControl 2).on_shell_denominator_ne_zero
    (dressed_control_physical_parameters 2 (by norm_num)) () (by
      norm_num [dressedControl, dressedControlSeed])
  have propagatorNonzero : (dressedControl 2).onShellPropagatorValueAt () ≠ 0 :=
    inv_ne_zero nonpole
  change (dressedControl 2).onShellPropagatorValueAt () =
    ((dressedControl 2).loopCoefficient : Complex) *
      (dressedControl 2).onShellPropagatorValueAt () at attachment
  rw [coefficient] at attachment
  change (dressedControl 2).onShellPropagatorValueAt () =
    (4 : Complex) * (dressedControl 2).onShellPropagatorValueAt () at attachment
  have impossible : (3 : Complex) * (dressedControl 2).onShellPropagatorValueAt () = 0 := by
    linear_combination -attachment
  exact mul_ne_zero (by norm_num) propagatorNonzero impossible

def RetardedUnitMomentumBoundaryAt : Prop :=
    Complex.sqrt (-1) = Complex.I ∧
      Tendsto (fun epsilon : Real => Complex.sqrt (-1 - Complex.I * (epsilon : Complex)))
        (𝓝[>] (0 : Real)) (𝓝 (-Complex.I))

def PrincipalCutValueHasRetardedSign : Prop :=
  Complex.sqrt (-1) = -Complex.I

theorem principal_square_root_on_the_cut_is_not_the_retarded_boundary :
    RetardedUnitMomentumBoundaryAt ∧ ¬PrincipalCutValueHasRetardedSign := by
  refine ⟨⟨Complex.sqrt_neg_one, ?_⟩, ?_⟩
  · simpa using retarded_square_root_boundary 1 (by norm_num)
  · unfold PrincipalCutValueHasRetardedSign
    rw [Complex.sqrt_neg_one]
    intro equal
    have imaginary := congrArg Complex.im equal
    norm_num at imaginary

end Countermodels

end

end DressedTwoBodyFormulaReadout

/-- Source-valued channel, calibration, prediction, and helium data from the
published-version author TeX, including independently rounded observations. -/
structure OriginalThreeBodySourceReadout where
  calculatedConstituentStatistics : ConstituentStatistics
  nuclearComparisonConstituentStatistics : ConstituentStatistics
  bosonicStatisticsWeightValue : Real
  spinThreeHalfStatisticsWeightValue : Real
  criticalStatisticsWeightValue : Real
  reportedCriticalStatisticsWeightValue : Real
  criticalWeightReportingToleranceValue : Real
  reportedPositiveImaginaryExponentValue : Real
  reportedNegativeImaginaryExponentValue : Real
  imaginaryExponentReportingToleranceValue : Real
  bosonicIntegralEquationCount : Nat
  spinOneHalfIntegralEquationCount : Nat
  quartetLeadingThreeBodyForceRequired : Bool
  twoBodyScatteringLengthValue : Real
  interactionRangeValue : Real
  particleMassValue : Real
  fittedThreeBodyDatumCount : Nat
  calibratedAtomDimerScatteringLengthValue : Real
  predictedAtomDimerEffectiveRangeValue : Real
  predictedShallowBindingEnergyValue : Real
  controlledShallowBoundStateCount : Nat
  candidateBoundStateCount : Nat
  heliumTwoBodyScatteringLengthAngstromValue : Real
  heliumAtomDimerScatteringLengthAngstromValue : Real
  heliumFittedRatioRoundingResidualAngstromValue : Real
  heliumEffectiveRangeAngstromValue : Real
  heliumEffectiveRangeRoundingResidualAngstromValue : Real
  heliumShallowBindingMilliKelvinValue : Real
  tritonEstimateDirectlyDerivedFromBosonEquation : Bool

namespace OriginalThreeBodySourceReadout

def FormulaDomainAt (readout : OriginalThreeBodySourceReadout) : Prop :=
  0 < readout.interactionRangeValue ∧
    readout.interactionRangeValue < readout.twoBodyScatteringLengthValue ∧
      0 < readout.particleMassValue ∧
        0 < readout.criticalWeightReportingToleranceValue ∧
          0 < readout.imaginaryExponentReportingToleranceValue

/-- The asymptotic characteristic equation changes behavior at the exact
`lambda_c = 3 sqrt(3) / (4 pi)`, reported approximately as `0.4135`. -/
def OriginalCriticalStatisticsThresholdAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.criticalStatisticsWeightValue =
      3 * Real.sqrt 3 / (4 * Real.pi) ∧
    readout.reportedCriticalStatisticsWeightValue = (827 / 2000 : Real) ∧
      readout.criticalWeightReportingToleranceValue = (1 / 100 : Real) ∧
        |readout.criticalStatisticsWeightValue -
            readout.reportedCriticalStatisticsWeightValue| <
          readout.criticalWeightReportingToleranceValue

/-- The actual calculation uses identical bosons. The nucleon doublet is a
two-equation analogy; the quartet has weight `-1/2` and is below threshold. -/
def OriginalChannelClassificationAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.calculatedConstituentStatistics = .bosonic ∧
    readout.nuclearComparisonConstituentStatistics = .fermionic ∧
      readout.bosonicStatisticsWeightValue = 1 ∧
        readout.spinThreeHalfStatisticsWeightValue = -(1 / 2 : Real) ∧
          readout.bosonicIntegralEquationCount = 1 ∧
            readout.spinOneHalfIntegralEquationCount = 2 ∧
              readout.quartetLeadingThreeBodyForceRequired = false ∧
                readout.spinThreeHalfStatisticsWeightValue <
                    readout.criticalStatisticsWeightValue ∧
                  readout.criticalStatisticsWeightValue <
                    readout.bosonicStatisticsWeightValue

/-- The quoted `s_0 ~= 1.0064` is an approximation to the exact positive
root, not an exact substitution into the transcendental equation. -/
def OriginalReportedImaginaryScalingPairAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.reportedPositiveImaginaryExponentValue = (629 / 625 : Real) ∧
    readout.reportedNegativeImaginaryExponentValue =
        -readout.reportedPositiveImaginaryExponentValue ∧
      readout.imaginaryExponentReportingToleranceValue = (1 / 1000 : Real)

/-- Substituting `s = i s_0` into the printed characteristic equation gives
the real hyperbolic equation; its root calculation remains a source premise. -/
noncomputable def imaginaryScalingCharacteristicResidual
    (statisticsWeight exponent : Real) : Real :=
  1 - (8 * statisticsWeight / Real.sqrt 3) *
    (Real.sinh (Real.pi * exponent / 6) /
      (exponent * Real.cosh (Real.pi * exponent / 2)))

def ExactBosonicImaginaryRootEquationAt
    (readout : OriginalThreeBodySourceReadout)
    (exactExponent : Real) : Prop :=
  0 < exactExponent ∧
    |exactExponent - readout.reportedPositiveImaginaryExponentValue| <
        readout.imaginaryExponentReportingToleranceValue ∧
      imaginaryScalingCharacteristicResidual
        readout.bosonicStatisticsWeightValue exactExponent = 0

/-- The paper fits one independent atom-dimer scattering length, choosing
`a_3 = 1.56 a_2` for its displayed numerical comparison. -/
def OriginalOneDatumCalibrationAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.fittedThreeBodyDatumCount = 1 ∧
    readout.calibratedAtomDimerScatteringLengthValue =
      (39 / 25 : Real) * readout.twoBodyScatteringLengthValue

/-- Once that datum is fixed, the atom-dimer effective range is a distinct
prediction: `r_3 = 0.57 a_2`. -/
def OriginalPredictedEffectiveRangeAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.predictedAtomDimerEffectiveRangeValue =
    (57 / 100 : Real) * readout.twoBodyScatteringLengthValue

/-- The homogeneous equation predicts `B_3 = 1.5 / (M a_2^2)`, but only
the shallowest state is unequivocally within the controlled EFT domain. -/
def OriginalShallowBoundStateAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.predictedShallowBindingEnergyValue =
      (3 / 2 : Real) /
        (readout.particleMassValue * readout.twoBodyScatteringLengthValue ^ 2) ∧
    readout.controlledShallowBoundStateCount = 1 ∧
      readout.controlledShallowBoundStateCount < readout.candidateBoundStateCount

/-- The source's helium values are rounded independently. Their fitted
scattering-length residual is `0.468 A`, and the range residual is `0.079 A`.
The `1.2 mK` trimer estimate is not a direct triton calculation. -/
def OriginalHeliumApplicationAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.heliumTwoBodyScatteringLengthAngstromValue = (1247 / 10 : Real) ∧
    readout.heliumAtomDimerScatteringLengthAngstromValue = 195 ∧
      readout.heliumFittedRatioRoundingResidualAngstromValue =
          (117 / 250 : Real) ∧
        readout.heliumAtomDimerScatteringLengthAngstromValue =
            (39 / 25 : Real) *
                readout.heliumTwoBodyScatteringLengthAngstromValue +
              readout.heliumFittedRatioRoundingResidualAngstromValue ∧
          readout.heliumEffectiveRangeAngstromValue = 71 ∧
            readout.heliumEffectiveRangeRoundingResidualAngstromValue =
                (79 / 1000 : Real) ∧
              (57 / 100 : Real) *
                  readout.heliumTwoBodyScatteringLengthAngstromValue =
                readout.heliumEffectiveRangeAngstromValue +
                  readout.heliumEffectiveRangeRoundingResidualAngstromValue ∧
                readout.heliumShallowBindingMilliKelvinValue =
                    (6 / 5 : Real) ∧
                  readout.tritonEstimateDirectlyDerivedFromBosonEquation = false

def SourceFormulaAt (readout : OriginalThreeBodySourceReadout) : Prop :=
  FormulaDomainAt readout ∧
    OriginalCriticalStatisticsThresholdAt readout ∧
      OriginalChannelClassificationAt readout ∧
        OriginalReportedImaginaryScalingPairAt readout ∧
          OriginalOneDatumCalibrationAt readout ∧
            OriginalPredictedEffectiveRangeAt readout ∧
              OriginalShallowBoundStateAt readout ∧
                OriginalHeliumApplicationAt readout

theorem source_boson_and_fermion_channels_lie_on_opposite_sides_of_threshold
    (readout : OriginalThreeBodySourceReadout)
    (source : readout.SourceFormulaAt) :
    readout.spinThreeHalfStatisticsWeightValue <
        readout.criticalStatisticsWeightValue ∧
      readout.criticalStatisticsWeightValue <
          readout.bosonicStatisticsWeightValue ∧
        readout.quartetLeadingThreeBodyForceRequired = false := by
  obtain ⟨_, _, _, _, _, _, quartet, below, above⟩ := source.2.2.1
  exact ⟨below, above, quartet⟩

theorem source_nuclear_doublet_is_not_the_single_bosonic_equation
    (readout : OriginalThreeBodySourceReadout)
    (source : readout.SourceFormulaAt) :
    readout.bosonicIntegralEquationCount = 1 ∧
      readout.spinOneHalfIntegralEquationCount = 2 ∧
        readout.bosonicIntegralEquationCount ≠
          readout.spinOneHalfIntegralEquationCount := by
  obtain ⟨_, _, _, _, bosonic, fermionic, _⟩ := source.2.2.1
  exact ⟨bosonic, fermionic, by omega⟩

theorem source_one_datum_does_not_identify_calibration_with_predicted_range
    (readout : OriginalThreeBodySourceReadout)
    (source : readout.SourceFormulaAt) :
    readout.fittedThreeBodyDatumCount = 1 ∧
      readout.calibratedAtomDimerScatteringLengthValue ≠
        readout.predictedAtomDimerEffectiveRangeValue := by
  obtain ⟨_, rangeBelowLength, _, _⟩ := source.1
  have lengthPositive : 0 < readout.twoBodyScatteringLengthValue :=
    lt_trans source.1.1 rangeBelowLength
  obtain ⟨datum, calibrated⟩ := source.2.2.2.2.1
  have predicted := source.2.2.2.2.2.1
  refine ⟨datum, ?_⟩
  rw [calibrated, predicted]
  intro equality
  have factorDistinct : (39 / 25 : Real) ≠ 57 / 100 := by norm_num
  exact factorDistinct (mul_right_cancel₀ lengthPositive.ne' equality)

theorem source_only_shallow_bound_state_has_controlled_eft_scope
    (readout : OriginalThreeBodySourceReadout)
    (source : readout.SourceFormulaAt) :
    readout.controlledShallowBoundStateCount = 1 ∧
      readout.controlledShallowBoundStateCount <
        readout.candidateBoundStateCount := by
  obtain ⟨_, controlled, incomplete⟩ := source.2.2.2.2.2.2.1
  exact ⟨controlled, incomplete⟩

theorem source_helium_scattering_lengths_do_not_exactly_realize_fitted_ratio
    (readout : OriginalThreeBodySourceReadout)
    (source : readout.SourceFormulaAt) :
    readout.heliumAtomDimerScatteringLengthAngstromValue ≠
        (39 / 25 : Real) *
          readout.heliumTwoBodyScatteringLengthAngstromValue ∧
      readout.heliumFittedRatioRoundingResidualAngstromValue =
        (117 / 250 : Real) := by
  obtain ⟨twoBody, atomDimer, residual, _, _⟩ := source.2.2.2.2.2.2.2
  refine ⟨?_, residual⟩
  rw [twoBody, atomDimer]
  intro equality
  field_simp at equality
  norm_num at equality

theorem source_helium_effective_range_is_independently_rounded
    (readout : OriginalThreeBodySourceReadout)
    (source : readout.SourceFormulaAt) :
    (57 / 100 : Real) * readout.heliumTwoBodyScatteringLengthAngstromValue ≠
        readout.heliumEffectiveRangeAngstromValue ∧
      readout.heliumEffectiveRangeRoundingResidualAngstromValue =
        (79 / 1000 : Real) := by
  obtain ⟨twoBody, _, _, _, range, residual, _⟩ :=
    source.2.2.2.2.2.2.2
  refine ⟨?_, residual⟩
  rw [twoBody, range]
  intro equality
  field_simp at equality
  norm_num at equality

noncomputable def runningPhaseShift (exponent : Real) : Real :=
  Real.arctan (1 / exponent)

noncomputable def runningForceAtPhase (exponent phase : Real) : Real :=
  -Real.sin (phase - runningPhaseShift exponent) /
    Real.sin (phase + runningPhaseShift exponent)

noncomputable def discreteCutoffMultiplier (exponent : Real) : Real :=
  Real.exp (Real.pi / exponent)

noncomputable def runningForceAtCutoff
    (exponent cutoff referenceScale : Real) : Real :=
  runningForceAtPhase exponent (exponent * Real.log (cutoff / referenceScale))

theorem running_force_is_pi_periodic_in_logarithmic_phase
    (exponent phase : Real) :
    runningForceAtPhase exponent (phase + Real.pi) =
      runningForceAtPhase exponent phase := by
  have numerator : phase + Real.pi - runningPhaseShift exponent =
      (phase - runningPhaseShift exponent) + Real.pi := by ring
  have denominator : phase + Real.pi + runningPhaseShift exponent =
      (phase + runningPhaseShift exponent) + Real.pi := by ring
  simp [runningForceAtPhase, numerator, denominator, Real.sin_add_pi,
    div_neg, neg_div]

theorem positive_exponent_gives_nontrivial_discrete_cutoff_multiplier
    (exponent : Real) (positive : 0 < exponent) :
    1 < discreteCutoffMultiplier exponent := by
  rw [discreteCutoffMultiplier, ← Real.exp_zero, Real.exp_lt_exp]
  exact div_pos Real.pi_pos positive

theorem discrete_cutoff_rescaling_advances_running_phase_by_pi
    (exponent cutoff referenceScale : Real)
    (exponentPositive : 0 < exponent)
    (cutoffPositive : 0 < cutoff)
    (referencePositive : 0 < referenceScale) :
    exponent * Real.log
        (cutoff * discreteCutoffMultiplier exponent / referenceScale) =
      exponent * Real.log (cutoff / referenceScale) + Real.pi := by
  have factorization :
      cutoff * discreteCutoffMultiplier exponent / referenceScale =
        cutoff / referenceScale * discreteCutoffMultiplier exponent := by
    ring
  rw [factorization, discreteCutoffMultiplier,
    Real.log_mul (div_ne_zero cutoffPositive.ne' referencePositive.ne')
      (Real.exp_ne_zero _), Real.log_exp]
  field_simp

theorem running_force_is_invariant_under_one_discrete_cutoff_cycle
    (exponent cutoff referenceScale : Real)
    (exponentPositive : 0 < exponent)
    (cutoffPositive : 0 < cutoff)
    (referencePositive : 0 < referenceScale) :
    runningForceAtCutoff exponent
        (cutoff * discreteCutoffMultiplier exponent) referenceScale =
      runningForceAtCutoff exponent cutoff referenceScale := by
  simp only [runningForceAtCutoff]
  rw [discrete_cutoff_rescaling_advances_running_phase_by_pi
    exponent cutoff referenceScale exponentPositive cutoffPositive
      referencePositive]
  exact running_force_is_pi_periodic_in_logarithmic_phase exponent _

/-- The limit cycle returns after `pi` in logarithmic phase without freezing:
its force is one at phase zero and zero at the admissible arctangent phase. -/
theorem positive_exponent_limit_cycle_returns_without_becoming_constant
    (exponent : Real) (positive : 0 < exponent) :
    runningForceAtPhase exponent 0 = 1 ∧
      runningForceAtPhase exponent (runningPhaseShift exponent) = 0 ∧
        runningForceAtPhase exponent Real.pi = 1 := by
  have shiftPositive : 0 < runningPhaseShift exponent := by
    apply Real.arctan_pos.mpr
    exact one_div_pos.mpr positive
  have shiftBelowPi : runningPhaseShift exponent < Real.pi := by
    have bound := Real.arctan_lt_pi_div_two (1 / exponent)
    unfold runningPhaseShift
    linarith [Real.pi_pos]
  have shiftSineNonzero : Real.sin (runningPhaseShift exponent) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi shiftPositive shiftBelowPi).ne'
  have atZero : runningForceAtPhase exponent 0 = 1 := by
    simp [runningForceAtPhase, Real.sin_neg, shiftSineNonzero]
  refine ⟨atZero, ?_, ?_⟩
  · simp [runningForceAtPhase]
  · simpa using
      (running_force_is_pi_periodic_in_logarithmic_phase exponent 0).trans atZero

namespace Countermodels

noncomputable def originalBosonicHeliumSourceReadout :
    OriginalThreeBodySourceReadout where
  calculatedConstituentStatistics := .bosonic
  nuclearComparisonConstituentStatistics := .fermionic
  bosonicStatisticsWeightValue := 1
  spinThreeHalfStatisticsWeightValue := -(1 / 2 : Real)
  criticalStatisticsWeightValue := 3 * Real.sqrt 3 / (4 * Real.pi)
  reportedCriticalStatisticsWeightValue := 827 / 2000
  criticalWeightReportingToleranceValue := 1 / 100
  reportedPositiveImaginaryExponentValue := 629 / 625
  reportedNegativeImaginaryExponentValue := -(629 / 625 : Real)
  imaginaryExponentReportingToleranceValue := 1 / 1000
  bosonicIntegralEquationCount := 1
  spinOneHalfIntegralEquationCount := 2
  quartetLeadingThreeBodyForceRequired := false
  twoBodyScatteringLengthValue := 1
  interactionRangeValue := 1 / 16
  particleMassValue := 1
  fittedThreeBodyDatumCount := 1
  calibratedAtomDimerScatteringLengthValue := 39 / 25
  predictedAtomDimerEffectiveRangeValue := 57 / 100
  predictedShallowBindingEnergyValue := 3 / 2
  controlledShallowBoundStateCount := 1
  candidateBoundStateCount := 2
  heliumTwoBodyScatteringLengthAngstromValue := 1247 / 10
  heliumAtomDimerScatteringLengthAngstromValue := 195
  heliumFittedRatioRoundingResidualAngstromValue := 117 / 250
  heliumEffectiveRangeAngstromValue := 71
  heliumEffectiveRangeRoundingResidualAngstromValue := 79 / 1000
  heliumShallowBindingMilliKelvinValue := 6 / 5
  tritonEstimateDirectlyDerivedFromBosonEquation := false

theorem original_critical_threshold_agrees_with_reported_approximation :
    |3 * Real.sqrt 3 / (4 * Real.pi) - (827 / 2000 : Real)| <
      (1 / 100 : Real) := by
  have square : (Real.sqrt (3 : Real)) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  have nonnegative : 0 ≤ Real.sqrt (3 : Real) := Real.sqrt_nonneg _
  have lowerRoot : (17 / 10 : Real) < Real.sqrt 3 := by
    nlinarith
  have upperRoot : Real.sqrt 3 < (7 / 4 : Real) := by
    nlinarith
  have lowerPi : (314 / 100 : Real) < Real.pi := by
    convert Real.pi_gt_d2 using 1
    norm_num
  have upperPi : Real.pi < (315 / 100 : Real) := by
    convert Real.pi_lt_d2 using 1
    norm_num
  have denominatorPositive : 0 < (4 : Real) * Real.pi :=
    mul_pos (by norm_num) Real.pi_pos
  have lower : (807 / 2000 : Real) < 3 * Real.sqrt 3 / (4 * Real.pi) := by
    apply (lt_div_iff₀ denominatorPositive).2
    nlinarith
  have upper : 3 * Real.sqrt 3 / (4 * Real.pi) < (847 / 2000 : Real) := by
    apply (div_lt_iff₀ denominatorPositive).2
    nlinarith
  rw [abs_lt]
  constructor <;> linarith

theorem original_bosonic_helium_source_is_nonvacuously_realized :
    originalBosonicHeliumSourceReadout.SourceFormulaAt := by
  have positiveCritical : 0 < 3 * Real.sqrt 3 / (4 * Real.pi) := by
    positivity
  have criticalBelowOne : 3 * Real.sqrt 3 / (4 * Real.pi) < (1 : Real) := by
    have square : (Real.sqrt (3 : Real)) ^ 2 = 3 :=
      Real.sq_sqrt (by norm_num)
    have rootBelowTwo : Real.sqrt (3 : Real) < 2 := by
      nlinarith [Real.sqrt_nonneg (3 : Real)]
    apply (div_lt_iff₀ (by positivity : 0 < (4 : Real) * Real.pi)).2
    nlinarith [Real.pi_gt_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt, originalBosonicHeliumSourceReadout]
  · refine ⟨rfl, rfl, rfl, ?_⟩
    exact original_critical_threshold_agrees_with_reported_approximation
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · change -(1 / 2 : Real) < 3 * Real.sqrt 3 / (4 * Real.pi)
      linarith
    · exact criticalBelowOne
  · norm_num [OriginalReportedImaginaryScalingPairAt,
      originalBosonicHeliumSourceReadout]
  · norm_num [OriginalOneDatumCalibrationAt,
      originalBosonicHeliumSourceReadout]
  · norm_num [OriginalPredictedEffectiveRangeAt,
      originalBosonicHeliumSourceReadout]
  · norm_num [OriginalShallowBoundStateAt,
      originalBosonicHeliumSourceReadout]
  · dsimp [OriginalHeliumApplicationAt, originalBosonicHeliumSourceReadout]
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
    · field_simp
      norm_num
    · field_simp
      norm_num

def ReportedPositiveExponentRetainedAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.reportedPositiveImaginaryExponentValue = (629 / 625 : Real)

def ReportedCriticalThresholdRetainedAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.reportedCriticalStatisticsWeightValue = (827 / 2000 : Real)

def BosonicStatisticsWeightsRetainedAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.bosonicStatisticsWeightValue = 1 ∧
    readout.spinThreeHalfStatisticsWeightValue = -(1 / 2 : Real)

def PositiveTwoBodyScatteringLengthRetainedAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  0 < readout.twoBodyScatteringLengthValue

def OneIndependentThreeBodyDatumRetainedAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.fittedThreeBodyDatumCount = 1

def ReportedHeliumScatteringLengthsRetainedAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.heliumTwoBodyScatteringLengthAngstromValue = (1247 / 10 : Real) ∧
    readout.heliumAtomDimerScatteringLengthAngstromValue = 195

def ReportedHeliumEffectiveRangeRetainedAt
    (readout : OriginalThreeBodySourceReadout) : Prop :=
  readout.heliumEffectiveRangeAngstromValue = 71

noncomputable def zeroExactThresholdWithReportedApproximationReadout :=
  { originalBosonicHeliumSourceReadout with
    criticalStatisticsWeightValue := 0 }

noncomputable def fermionicCalculationMistakenForBosonicSourceReadout :=
  { originalBosonicHeliumSourceReadout with
    calculatedConstituentStatistics := .fermionic }

noncomputable def protectedQuartetAssignedLeadingForceReadout :=
  { originalBosonicHeliumSourceReadout with
    quartetLeadingThreeBodyForceRequired := true }

noncomputable def nuclearDoubletCollapsedToSingleBosonicEquationReadout :=
  { originalBosonicHeliumSourceReadout with
    spinOneHalfIntegralEquationCount := 1 }

noncomputable def missingIndependentThreeBodyDatumReadout :=
  { originalBosonicHeliumSourceReadout with
    fittedThreeBodyDatumCount := 0 }

noncomputable def calibratedDatumMistakenForPredictedEffectiveRangeReadout :=
  { originalBosonicHeliumSourceReadout with
    predictedAtomDimerEffectiveRangeValue := 39 / 25 }

noncomputable def wrongSignedShallowBindingEnergyReadout :=
  { originalBosonicHeliumSourceReadout with
    predictedShallowBindingEnergyValue := -(3 / 2 : Real) }

noncomputable def allCandidateBoundStatesClaimedControlledReadout :=
  { originalBosonicHeliumSourceReadout with
    controlledShallowBoundStateCount := 2 }

noncomputable def heliumFittedRatioResidualErasedReadout :=
  { originalBosonicHeliumSourceReadout with
    heliumFittedRatioRoundingResidualAngstromValue := 0 }

noncomputable def heliumEffectiveRangeResidualErasedReadout :=
  { originalBosonicHeliumSourceReadout with
    heliumEffectiveRangeRoundingResidualAngstromValue := 0 }

noncomputable def tritonDirectlyDerivedFromBosonicEquationReadout :=
  { originalBosonicHeliumSourceReadout with
    tritonEstimateDirectlyDerivedFromBosonEquation := true }

theorem reported_threshold_does_not_supply_exact_critical_statistics_formula :
    ReportedCriticalThresholdRetainedAt
        zeroExactThresholdWithReportedApproximationReadout ∧
      ¬OriginalCriticalStatisticsThresholdAt
        zeroExactThresholdWithReportedApproximationReadout := by
  constructor
  · rfl
  · intro threshold
    have positive : 0 < (3 : Real) * Real.sqrt 3 / (4 * Real.pi) := by
      positivity
    have exactFormula := threshold.1
    change (0 : Real) = 3 * Real.sqrt 3 / (4 * Real.pi) at exactFormula
    linarith

theorem reported_imaginary_exponent_does_not_identify_bosonic_calculation :
    ReportedPositiveExponentRetainedAt
        fermionicCalculationMistakenForBosonicSourceReadout ∧
      ¬OriginalChannelClassificationAt
        fermionicCalculationMistakenForBosonicSourceReadout := by
  simp [ReportedPositiveExponentRetainedAt, OriginalChannelClassificationAt,
    fermionicCalculationMistakenForBosonicSourceReadout,
    originalBosonicHeliumSourceReadout]

theorem bosonic_statistics_do_not_require_leading_force_in_protected_quartet :
    BosonicStatisticsWeightsRetainedAt
        protectedQuartetAssignedLeadingForceReadout ∧
      ¬OriginalChannelClassificationAt
        protectedQuartetAssignedLeadingForceReadout := by
  simp [BosonicStatisticsWeightsRetainedAt, OriginalChannelClassificationAt,
    protectedQuartetAssignedLeadingForceReadout,
    originalBosonicHeliumSourceReadout]

theorem bosonic_equation_does_not_equal_coupled_nuclear_doublet_equations :
    BosonicStatisticsWeightsRetainedAt
        nuclearDoubletCollapsedToSingleBosonicEquationReadout ∧
      ¬OriginalChannelClassificationAt
        nuclearDoubletCollapsedToSingleBosonicEquationReadout := by
  simp [BosonicStatisticsWeightsRetainedAt, OriginalChannelClassificationAt,
    nuclearDoubletCollapsedToSingleBosonicEquationReadout,
    originalBosonicHeliumSourceReadout]

theorem large_two_body_scattering_length_does_not_fix_three_body_datum :
    PositiveTwoBodyScatteringLengthRetainedAt
        missingIndependentThreeBodyDatumReadout ∧
      ¬OriginalOneDatumCalibrationAt missingIndependentThreeBodyDatumReadout := by
  norm_num [PositiveTwoBodyScatteringLengthRetainedAt,
    OriginalOneDatumCalibrationAt, missingIndependentThreeBodyDatumReadout,
    originalBosonicHeliumSourceReadout]

theorem fitted_three_body_datum_does_not_equal_predicted_effective_range :
    OneIndependentThreeBodyDatumRetainedAt
        calibratedDatumMistakenForPredictedEffectiveRangeReadout ∧
      ¬OriginalPredictedEffectiveRangeAt
        calibratedDatumMistakenForPredictedEffectiveRangeReadout := by
  norm_num [OneIndependentThreeBodyDatumRetainedAt,
    OriginalPredictedEffectiveRangeAt,
    calibratedDatumMistakenForPredictedEffectiveRangeReadout,
    originalBosonicHeliumSourceReadout]

theorem positive_scattering_length_does_not_allow_negative_shallow_binding :
    PositiveTwoBodyScatteringLengthRetainedAt
        wrongSignedShallowBindingEnergyReadout ∧
      ¬OriginalShallowBoundStateAt wrongSignedShallowBindingEnergyReadout := by
  norm_num [PositiveTwoBodyScatteringLengthRetainedAt,
    OriginalShallowBoundStateAt, wrongSignedShallowBindingEnergyReadout,
    originalBosonicHeliumSourceReadout]

theorem one_fitted_datum_does_not_control_every_candidate_bound_state :
    OneIndependentThreeBodyDatumRetainedAt
        allCandidateBoundStatesClaimedControlledReadout ∧
      ¬OriginalShallowBoundStateAt
        allCandidateBoundStatesClaimedControlledReadout := by
  norm_num [OneIndependentThreeBodyDatumRetainedAt,
    OriginalShallowBoundStateAt, allCandidateBoundStatesClaimedControlledReadout,
    originalBosonicHeliumSourceReadout]

theorem printed_helium_scattering_lengths_require_nonzero_rounding_residual :
    ReportedHeliumScatteringLengthsRetainedAt
        heliumFittedRatioResidualErasedReadout ∧
      ¬OriginalHeliumApplicationAt heliumFittedRatioResidualErasedReadout := by
  norm_num [ReportedHeliumScatteringLengthsRetainedAt,
    OriginalHeliumApplicationAt, heliumFittedRatioResidualErasedReadout,
    originalBosonicHeliumSourceReadout]

theorem printed_helium_effective_range_requires_nonzero_rounding_residual :
    ReportedHeliumEffectiveRangeRetainedAt
        heliumEffectiveRangeResidualErasedReadout ∧
      ¬OriginalHeliumApplicationAt heliumEffectiveRangeResidualErasedReadout := by
  norm_num [ReportedHeliumEffectiveRangeRetainedAt,
    OriginalHeliumApplicationAt, heliumEffectiveRangeResidualErasedReadout,
    originalBosonicHeliumSourceReadout]

theorem helium_application_does_not_directly_derive_triton_binding :
    ReportedHeliumEffectiveRangeRetainedAt
        tritonDirectlyDerivedFromBosonicEquationReadout ∧
      ¬OriginalHeliumApplicationAt
        tritonDirectlyDerivedFromBosonicEquationReadout := by
  norm_num [ReportedHeliumEffectiveRangeRetainedAt,
    OriginalHeliumApplicationAt,
    tritonDirectlyDerivedFromBosonicEquationReadout,
    originalBosonicHeliumSourceReadout]

structure ReducedPeriodicForceReadout where
  exponentValue : Real
  forceValueAt : Real → Real

def ReducedPeriodicForceReadout.HasPositivePiPeriodicForce
    (readout : ReducedPeriodicForceReadout) : Prop :=
  0 < readout.exponentValue ∧
    ∀ phase, readout.forceValueAt (phase + Real.pi) =
      readout.forceValueAt phase

def ReducedPeriodicForceReadout.HasNonconstantOriginalForce
    (readout : ReducedPeriodicForceReadout) : Prop :=
  readout.forceValueAt 0 = 1 ∧
    readout.forceValueAt (runningPhaseShift readout.exponentValue) = 0

noncomputable def frozenButPeriodicForceReadout :
    ReducedPeriodicForceReadout where
  exponentValue := 629 / 625
  forceValueAt := fun _ => 1

theorem discrete_periodicity_alone_does_not_supply_nonconstant_running :
    frozenButPeriodicForceReadout.HasPositivePiPeriodicForce ∧
      ¬frozenButPeriodicForceReadout.HasNonconstantOriginalForce := by
  constructor
  · refine ⟨by norm_num [frozenButPeriodicForceReadout], ?_⟩
    intro phase
    rfl
  · norm_num [ReducedPeriodicForceReadout.HasNonconstantOriginalForce,
      frozenButPeriodicForceReadout]

structure ReducedLimitCyclePoleReadout where
  exponentValue : Real
  phaseValue : Real
  totalizedForceValue : Real

def ReducedLimitCyclePoleReadout.HasTotalizedSineRatioValue
    (readout : ReducedLimitCyclePoleReadout) : Prop :=
  0 < readout.exponentValue ∧
    readout.totalizedForceValue =
      runningForceAtPhase readout.exponentValue readout.phaseValue

def ReducedLimitCyclePoleReadout.IsAdmissibleNonpole
    (readout : ReducedLimitCyclePoleReadout) : Prop :=
  Real.sin
    (readout.phaseValue + runningPhaseShift readout.exponentValue) ≠ 0

noncomputable def totalizedRunningForceAtPoleReadout :
    ReducedLimitCyclePoleReadout where
  exponentValue := 1
  phaseValue := -runningPhaseShift 1
  totalizedForceValue := 0

theorem totalized_running_force_at_pole_is_not_physically_admissible :
    totalizedRunningForceAtPoleReadout.HasTotalizedSineRatioValue ∧
      ¬totalizedRunningForceAtPoleReadout.IsAdmissibleNonpole := by
  constructor
  · simp [ReducedLimitCyclePoleReadout.HasTotalizedSineRatioValue,
      totalizedRunningForceAtPoleReadout, runningForceAtPhase]
  · simp [ReducedLimitCyclePoleReadout.IsAdmissibleNonpole,
      totalizedRunningForceAtPoleReadout]

structure ReducedReportedRootReadout where
  source : OriginalThreeBodySourceReadout
  candidateExponentValue : Real

def ReducedReportedRootReadout.RetainsReportedImaginaryPair
    (readout : ReducedReportedRootReadout) : Prop :=
  readout.source.OriginalReportedImaginaryScalingPairAt

def ReducedReportedRootReadout.HasExactPositiveCharacteristicRoot
    (readout : ReducedReportedRootReadout) : Prop :=
  readout.source.ExactBosonicImaginaryRootEquationAt
    readout.candidateExponentValue

noncomputable def reportedPairWithZeroCandidateRootReadout :
    ReducedReportedRootReadout where
  source := originalBosonicHeliumSourceReadout
  candidateExponentValue := 0

theorem reported_imaginary_pair_does_not_supply_exact_characteristic_root :
    reportedPairWithZeroCandidateRootReadout.RetainsReportedImaginaryPair ∧
      ¬ReducedReportedRootReadout.HasExactPositiveCharacteristicRoot
        reportedPairWithZeroCandidateRootReadout := by
  constructor
  · exact original_bosonic_helium_source_is_nonvacuously_realized.2.2.2.1
  · intro root
    have positive := root.1
    change (0 : Real) < 0 at positive
    exact (lt_irrefl 0) positive

end Countermodels

end OriginalThreeBodySourceReadout

/--
Paper-local physical vocabulary. The structure stores physical data and
proposition-valued relations, not proofs of the paper's conclusions.
-/
structure ThreeBodyRenormalizationFramework (T : ThreeBodyTypes) where
  lowEnergyRegime : T.Regime
  onShellMomentum : T.Momentum
  asymptoticMomentum : T.Momentum
  selectedLimitCycleScale : T.Cutoff
  threeBodyForce : T.Coupling
  renormalizationDatum : T.Datum
  shallowBoundState : T.BoundState
  dressedDibaryonDescription : T.TwoBodyDescription
  leadingEffectiveRangeAmplitude : T.TwoBodyAmplitude
  onShellAmplitudeObservable : T.Observable
  energyDependenceObservable : T.Observable
  effectiveRangeObservable : T.Observable
  shallowBindingEnergyObservable : T.Observable

  parameterValueAt : T.Coupling → T.Cutoff → T.ParameterValue
  runningFormulaValueAt : T.Cutoff → T.ParameterValue
  cutoffRealValueAt : T.Cutoff → Real
  parameterRealValueAt : T.ParameterValue → Real
  imaginaryScalingExponentValue : Real
  originalFewBodySourceReadout : OriginalThreeBodySourceReadout
  twoBodyScatteringLengthRealValue : Real
  particleMassRealValue : Real
  twoBodyFormulaReadout : DressedTwoBodyFormulaReadout T.Momentum
  twoBodyMomentumRealValueAt : T.Momentum -> Real
  dressedDescriptionComplexValueAt : T.TwoBodyDescription -> T.Momentum -> Complex
  leadingTwoBodyAmplitudeComplexValueAt : T.TwoBodyAmplitude -> T.Momentum -> Complex
  datumRealValueAt : T.Datum → Real
  observableRealValueAt : T.Observable → Real
  predictionValueAt : T.Cutoff → T.Observable → T.PredictionValue
  targetPredictionValue : T.Observable → T.PredictionValue

  shortRangeThreeBodySystemAt : T.Regime → Prop
  momentumBelowInverseRangeAt : T.Momentum → T.Regime → Prop
  largeTwoBodyScatteringLengthAt : T.Regime → Prop
  momentumOfInverseScatteringLengthOrderAt :
    T.Momentum → T.Regime → Prop
  asymptoticMomentumInIntermediateWindowAt :
    T.Momentum → T.Regime → Prop

  finiteGraphExpansionAdequateAt : T.Momentum → T.Regime → Prop
  infiniteTwoBodyResummationRequiredAt : T.Momentum → T.Regime → Prop

  threeBodyIntegralEquationObtainedAt : T.Momentum → T.Regime → Prop
  pairwiseOnlyThreeBodyEquationAt : T.Momentum → T.Regime → Prop
  eachResummedThreeBodyDiagramUVFiniteAt : T.Momentum → T.Regime → Prop
  asymptoticEquationValidAt : T.Momentum → T.Regime → Prop
  imaginaryScalingRootPairObtainedAt : T.Momentum → T.Regime → Prop
  imaginaryScalingRootPairUsesExponentAt :
    Real → T.Momentum → T.Regime → Prop
  asymptoticPhaseUnderdeterminedAt : T.Momentum → T.Regime → Prop
  infiniteCutoffSolutionUniqueAt : T.Momentum → T.Regime → Prop
  amplitudeCutoffSensitiveWithoutThreeBodyForceAt :
    T.Momentum → T.Regime → Prop
  finiteLoopTruncationDetectsCutoffDependenceAt :
    T.Momentum → T.Regime → Prop

  couplingIsLeadingOrderAt : T.Coupling → T.Regime → Prop
  couplingIsOneParameterCountertermAt : T.Coupling → T.Regime → Prop
  countertermChangesAsymptoticPhaseAt :
    T.Coupling → T.Momentum → T.Regime → Prop
  countertermLocksAsymptoticPhaseToReferenceScaleAt :
    T.Coupling → T.Cutoff → T.Cutoff → T.Momentum → T.Regime → Prop
  lowMomentumSolutionsAgreeAcrossCutoffsAt :
    T.Coupling → T.Cutoff → T.Cutoff → T.Momentum → T.Regime → Prop
  selectedLowEnergyObservable : T.Observable → Prop
  predictionRepresentsAmplitudeUpToCutoffCorrectionsAt :
    T.Cutoff → T.Observable → T.Regime → Prop

  datumFixesRunningParameter : T.Datum → T.Coupling → Prop
  datumFixesLimitCycleScale : T.Datum → T.Cutoff → Prop
  energyDependenceOutsideCalibrationAt :
    T.Datum → T.Observable → T.Regime → Prop
  noAdditionalThreeBodyDatumRequiredAt :
    T.Datum → T.Observable → T.Regime → Prop
  energyDependencePredictedFromDatumAt :
    T.Datum → T.Observable → T.Regime → Prop
  numericalRunningAgreesWithFormulaAt :
    T.Coupling → T.Regime → Prop
  phaseShiftPredictionCutoffInsensitiveAt :
    T.Observable → T.Regime → Prop
  effectiveRangePredictionObtainedAt :
    T.Observable → T.Regime → Prop

  homogeneousBoundStateEquationUsesSameRunningAt :
    T.BoundState → T.Coupling → T.Regime → Prop
  boundStateWithinEFTAt : T.BoundState → T.Regime → Prop
  bindingEnergyCutoffIndependentAt :
    T.BoundState → T.Observable → T.Regime → Prop
  deeperBoundStatesUnequivocallyWithinEFTAt : T.Regime → Prop
  heliumInterpretationSupportedByInputAt :
    T.Datum → T.Regime → Prop
  fermionicThreeBodyIntegralEquationsSimilarAt : T.Regime → Prop
  tritonEstimateReasonableAt : T.Regime → Prop

namespace ThreeBodyRenormalizationFramework

variable {T : ThreeBodyTypes}

def DressedTwoBodyReadoutRepresentsSelectedPhysicsAt
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.twoBodyFormulaReadout.mass = framework.particleMassRealValue ∧
    framework.twoBodyFormulaReadout.scatteringLength =
        framework.twoBodyScatteringLengthRealValue ∧
      framework.twoBodyFormulaReadout.momentumValueAt =
          framework.twoBodyMomentumRealValueAt ∧
        framework.twoBodyFormulaReadout.onShellPropagatorValueAt =
            framework.dressedDescriptionComplexValueAt
              framework.dressedDibaryonDescription ∧
          framework.twoBodyFormulaReadout.reducedAmplitudeValueAt =
            framework.leadingTwoBodyAmplitudeComplexValueAt
              framework.leadingEffectiveRangeAmplitude

def dressedTwoBodyPropagatorObtainedAt
    (framework : ThreeBodyRenormalizationFramework T)
    (momentum : T.Momentum) (regime : T.Regime) : Prop :=
  regime = framework.lowEnergyRegime ∧
    framework.DressedTwoBodyReadoutRepresentsSelectedPhysicsAt ∧
      framework.twoBodyFormulaReadout.DressedPropagatorAt momentum

def effectiveRangeAmplitudeRecoveredAt
    (framework : ThreeBodyRenormalizationFramework T)
    (momentum : T.Momentum) (regime : T.Regime) : Prop :=
  regime = framework.lowEnergyRegime ∧
    framework.DressedTwoBodyReadoutRepresentsSelectedPhysicsAt ∧
      framework.twoBodyFormulaReadout.LeadingEffectiveRangeRecoveredAt momentum

/-- Source pp. 2-3: the selected bosonic channel, exact critical threshold,
distinct nuclear analogy, reported exponent, and exact imaginary-root
equation all belong to the asymptotic cutoff-obstruction calculation. -/
def SelectedOriginalAsymptoticChannelFormulaAt
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  let readout := framework.originalFewBodySourceReadout
  readout.FormulaDomainAt ∧
    readout.OriginalCriticalStatisticsThresholdAt ∧
      readout.OriginalChannelClassificationAt ∧
        readout.OriginalReportedImaginaryScalingPairAt ∧
          readout.ExactBosonicImaginaryRootEquationAt
              framework.imaginaryScalingExponentValue ∧
            readout.twoBodyScatteringLengthValue =
                framework.twoBodyScatteringLengthRealValue ∧
              readout.particleMassValue = framework.particleMassRealValue

/-- Source p. 4: the independently fitted atom-dimer datum belongs to the
selected renormalization datum; it is not the later effective-range output. -/
def SelectedOriginalOneDatumCalibrationFormulaAt
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  let readout := framework.originalFewBodySourceReadout
  readout.OriginalOneDatumCalibrationAt ∧
    readout.twoBodyScatteringLengthValue =
        framework.twoBodyScatteringLengthRealValue ∧
      readout.calibratedAtomDimerScatteringLengthValue =
        framework.datumRealValueAt framework.renormalizationDatum

/-- The post-calibration `r_3 = 0.57 a_2` output is attached to the actual
effective-range observable selected by the prediction route. -/
def SelectedOriginalEffectiveRangePredictionFormulaAt
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  let readout := framework.originalFewBodySourceReadout
  readout.OriginalPredictedEffectiveRangeAt ∧
    readout.predictedAtomDimerEffectiveRangeValue =
      framework.observableRealValueAt framework.effectiveRangeObservable

/-- The shallow-state route retains its actual `1.5/(M a_2^2)` observable
and does not extend EFT control to all deeper candidate states. -/
def SelectedOriginalShallowBoundStateFormulaAt
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  let readout := framework.originalFewBodySourceReadout
  readout.OriginalShallowBoundStateAt ∧
    readout.predictedShallowBindingEnergyValue =
      framework.observableRealValueAt framework.shallowBindingEnergyObservable

/-- Helium evidence is a separate application input with its original
scattering lengths, effective range, trimer energy, and rounding residuals. -/
def HeliumApplicationInput
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.heliumInterpretationSupportedByInputAt
      framework.renormalizationDatum framework.lowEnergyRegime ∧
    framework.originalFewBodySourceReadout.OriginalHeliumApplicationAt

/-- A nuclear-doublet analogy requires its own two coupled fermionic
equations and does not become a direct bosonic triton derivation. -/
def SelectedOriginalTritonQualificationAt
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  let readout := framework.originalFewBodySourceReadout
  readout.calculatedConstituentStatistics = .bosonic ∧
    readout.nuclearComparisonConstituentStatistics = .fermionic ∧
      readout.spinOneHalfIntegralEquationCount = 2 ∧
        readout.tritonEstimateDirectlyDerivedFromBosonEquation = false

def selectedThreeBodyPredictionSystem
    (framework : ThreeBodyRenormalizationFramework T) :
    ThreeBodyPredictionSystem T :=
  { particleCount := 3
    statistics := .bosonic
    process := .particleBoundState
    momentum := framework.onShellMomentum }

def selectedShortRangeTwoBodySystem : ShortRangeTwoBodySystem :=
  { particleCount := 2
    statistics := .bosonic }

def LargeLengthSetup
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.shortRangeThreeBodySystemAt framework.lowEnergyRegime ∧
    framework.momentumBelowInverseRangeAt
        framework.onShellMomentum framework.lowEnergyRegime ∧
      framework.largeTwoBodyScatteringLengthAt framework.lowEnergyRegime ∧
        framework.momentumOfInverseScatteringLengthOrderAt
          framework.onShellMomentum framework.lowEnergyRegime

/-- The large length makes every leading two-body insertion unsuppressed. -/
def ResummationRequirementCalculation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.LargeLengthSetup →
    ¬framework.finiteGraphExpansionAdequateAt
        framework.onShellMomentum framework.lowEnergyRegime ∧
      framework.infiniteTwoBodyResummationRequiredAt
        framework.onShellMomentum framework.lowEnergyRegime

/-- Resumming the required insertions produces the dressed dibaryon. -/
def DressedPropagatorCalculation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.LargeLengthSetup →
    framework.infiniteTwoBodyResummationRequiredAt
        framework.onShellMomentum framework.lowEnergyRegime →
      framework.dressedTwoBodyPropagatorObtainedAt
        framework.onShellMomentum framework.lowEnergyRegime

/-- Attaching external lines recovers the leading effective-range term. -/
def EffectiveRangeRecoveryCalculation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.dressedTwoBodyPropagatorObtainedAt
      framework.onShellMomentum framework.lowEnergyRegime →
    framework.twoBodyFormulaReadout.ExternalLineAttachmentAt
      framework.onShellMomentum

theorem dressed_propagator_and_external_lines_recover_actual_effective_range_amplitude
    (framework : ThreeBodyRenormalizationFramework T)
    (dressed : framework.dressedTwoBodyPropagatorObtainedAt
      framework.onShellMomentum framework.lowEnergyRegime)
    (calculation : framework.EffectiveRangeRecoveryCalculation) :
    framework.effectiveRangeAmplitudeRecoveredAt
      framework.onShellMomentum framework.lowEnergyRegime :=
  ⟨dressed.1, dressed.2.1,
    framework.twoBodyFormulaReadout.external_lines_recover_unitary_scattering_length_amplitude
      framework.onShellMomentum dressed.2.2 (calculation dressed)⟩

/-- The paper's opening calculation consists of the three ordered stages. -/
def LargeLengthResummationCalculation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.ResummationRequirementCalculation ∧
    framework.DressedPropagatorCalculation ∧
      framework.EffectiveRangeRecoveryCalculation

/--
Raw paper-local inputs constituting BHvK's opening two-body resummation. The
token retains the large-length setup, nonperturbative self-energy requirement,
dressed-dibaryon calculation, and effective-range recovery. It contains none
of the later three-body cutoff obstruction or running-force remedy.
-/
def BHvKLargeLengthResummationDerivationObtains
    (framework : ThreeBodyRenormalizationFramework T) :
    BHvKLargeLengthResummationDerivation -> Prop
  | .dressedDibaryonSelfEnergyAndEffectiveRangeRecovery =>
      framework.LargeLengthSetup ∧
        framework.ResummationRequirementCalculation ∧
          framework.DressedPropagatorCalculation ∧
            framework.EffectiveRangeRecoveryCalculation

def EstablishedLargeLengthResummation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.LargeLengthSetup ∧
    ¬framework.finiteGraphExpansionAdequateAt
        framework.onShellMomentum framework.lowEnergyRegime ∧
      framework.infiniteTwoBodyResummationRequiredAt
          framework.onShellMomentum framework.lowEnergyRegime ∧
        framework.dressedTwoBodyPropagatorObtainedAt
            framework.onShellMomentum framework.lowEnergyRegime ∧
          framework.effectiveRangeAmplitudeRecoveredAt
            framework.onShellMomentum framework.lowEnergyRegime

theorem large_scattering_length_forces_nonperturbative_resummation
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup)
    (calculation : framework.LargeLengthResummationCalculation) :
    framework.EstablishedLargeLengthResummation := by
  have requirement := calculation.1 setup
  have dressed := calculation.2.1 setup requirement.2
  have recovered := framework.dressed_propagator_and_external_lines_recover_actual_effective_range_amplitude
    dressed calculation.2.2
  exact ⟨setup, requirement.1, requirement.2, dressed, recovered⟩

theorem established_resummation_retains_actual_elastic_two_body_amplitude
    (framework : ThreeBodyRenormalizationFramework T)
    (established : framework.EstablishedLargeLengthResummation) :
    framework.twoBodyFormulaReadout.DressedPropagatorAt framework.onShellMomentum ∧
      PhysicsLogic.Framework.ElasticSWave.NonvacuousElasticSWaveAt
        (-framework.twoBodyFormulaReadout.scatteringLength⁻¹)
        (framework.twoBodyFormulaReadout.momentumValueAt framework.onShellMomentum)
        (framework.twoBodyFormulaReadout.reducedAmplitudeValueAt framework.onShellMomentum) :=
  ⟨established.2.2.2.1.2.2, established.2.2.2.2.2.2.2⟩

/--
Shared view of the paper's opening two-body resummation.  The stronger local
claim that finite graphs are inadequate remains in
`EstablishedLargeLengthResummation`; the shared route retains the common
all-orders requirement, dressed description, and leading amplitude recovery.
-/
def toLargeScatteringLengthResummationContext
    (framework : ThreeBodyRenormalizationFramework T) :
    PhysicsLogic.Framework.LargeScatteringLengthResummationContext
      ShortRangeTwoBodySystem T.Momentum T.Regime
        T.TwoBodyDescription T.TwoBodyAmplitude where
  selectedSystem := selectedShortRangeTwoBodySystem
  selectedMomentum := framework.onShellMomentum
  selectedRegime := framework.lowEnergyRegime
  selectedResummedDescription := framework.dressedDibaryonDescription
  selectedLowEnergyTarget := framework.leadingEffectiveRangeAmplitude
  validity :=
    { validAt := fun systemMomentum regime =>
        systemMomentum.1 = selectedShortRangeTwoBodySystem ∧
          regime = framework.lowEnergyRegime ∧
            framework.shortRangeThreeBodySystemAt regime ∧
              framework.momentumBelowInverseRangeAt systemMomentum.2 regime ∧
                framework.momentumOfInverseScatteringLengthOrderAt
                  systemMomentum.2 regime }
  largeTwoBodyScatteringLengthAt := fun system regime =>
    system = selectedShortRangeTwoBodySystem ∧
      framework.largeTwoBodyScatteringLengthAt regime
  allOrderTwoBodyResummationRequiredAt :=
    fun description system momentum regime =>
      system = selectedShortRangeTwoBodySystem ∧
        description = framework.dressedDibaryonDescription ∧
          framework.infiniteTwoBodyResummationRequiredAt momentum regime
  resummedDescriptionObtainedAt := fun description system momentum regime =>
    system = selectedShortRangeTwoBodySystem ∧
      description = framework.dressedDibaryonDescription ∧
        framework.dressedTwoBodyPropagatorObtainedAt momentum regime
  lowEnergyTargetRecoveredByAt :=
    fun target description system momentum regime =>
      system = selectedShortRangeTwoBodySystem ∧
        target = framework.leadingEffectiveRangeAmplitude ∧
          description = framework.dressedDibaryonDescription ∧
            framework.effectiveRangeAmplitudeRecoveredAt momentum regime

theorem large_length_setup_realizes_shared_resummation_setup
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup) :
    framework.toLargeScatteringLengthResummationContext
      |>.LargeLengthSetupAt
        selectedShortRangeTwoBodySystem
          framework.onShellMomentum framework.lowEnergyRegime :=
  ⟨⟨rfl, rfl, setup.1, setup.2.1, setup.2.2.2⟩,
    rfl, setup.2.2.1⟩

theorem large_length_calculation_realizes_shared_resummation_requirement
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup)
    (calculation : framework.LargeLengthResummationCalculation) :
    framework.toLargeScatteringLengthResummationContext
      |>.ResummationRequirementCalculationAt
        selectedShortRangeTwoBodySystem
          framework.onShellMomentum framework.lowEnergyRegime
          framework.dressedDibaryonDescription := by
  intro _sharedSetup
  exact ⟨rfl, rfl, (calculation.1 setup).2⟩

theorem dressed_propagator_realizes_shared_all_order_resummation
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup)
    (calculation : framework.LargeLengthResummationCalculation) :
    framework.toLargeScatteringLengthResummationContext
      |>.AllOrderResummationCalculationAt
        selectedShortRangeTwoBodySystem
          framework.onShellMomentum framework.lowEnergyRegime
          framework.dressedDibaryonDescription := by
  intro _sharedSetup required
  exact ⟨rfl, rfl, calculation.2.1 setup required.2.2⟩

theorem effective_range_result_realizes_shared_low_energy_recovery
    (framework : ThreeBodyRenormalizationFramework T)
    (calculation : framework.LargeLengthResummationCalculation) :
    framework.toLargeScatteringLengthResummationContext
      |>.LowEnergyRecoveryCalculationAt
        selectedShortRangeTwoBodySystem
          framework.onShellMomentum framework.lowEnergyRegime
          framework.dressedDibaryonDescription
            framework.leadingEffectiveRangeAmplitude := by
  intro obtained
  exact ⟨rfl, rfl, obtained.2.1,
    framework.dressed_propagator_and_external_lines_recover_actual_effective_range_amplitude
      obtained.2.2 calculation.2.2⟩

theorem large_length_inputs_make_shared_resummation_route_applicable
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup)
    (calculation : framework.LargeLengthResummationCalculation) :
    framework.toLargeScatteringLengthResummationContext
      |>.LargeLengthResummationRouteApplicableAt
        selectedShortRangeTwoBodySystem
          framework.onShellMomentum framework.lowEnergyRegime
          framework.dressedDibaryonDescription
            framework.leadingEffectiveRangeAmplitude :=
  framework.toLargeScatteringLengthResummationContext
    |>.setup_and_calculations_make_route_applicable
      rfl
      (framework.large_length_setup_realizes_shared_resummation_setup setup)
      (framework
        |>.large_length_calculation_realizes_shared_resummation_requirement
          setup calculation)
      (framework.dressed_propagator_realizes_shared_all_order_resummation
        setup calculation)
      (framework
        |>.effective_range_result_realizes_shared_low_energy_recovery
          calculation)

/--
The all-orders dressed-dibaryon calculation and effective-range recovery
realize the shared derivational reduction without using the established
resummation result or the later three-body renormalization route.
-/
theorem
    dressed_dibaryon_route_realizes_large_length_resummation_derivational_reduction
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup)
    (calculation : framework.LargeLengthResummationCalculation) :
    framework.toLargeScatteringLengthResummationContext
      |>.LargeLengthResummationDerivationalReductionAt
        selectedShortRangeTwoBodySystem
          framework.onShellMomentum framework.lowEnergyRegime
          framework.dressedDibaryonDescription
            framework.leadingEffectiveRangeAmplitude := by
  apply framework.toLargeScatteringLengthResummationContext
    |>.applicable_route_realizes_large_length_resummation_derivational_reduction
  exact
    framework.large_length_inputs_make_shared_resummation_route_applicable
      setup calculation

/--
BHvK's raw large-length setup and dressed-dibaryon calculation realize the
ordinary structural explanation of the selected recovered two-body behavior
without consuming an established endpoint or derivational-reduction result.
-/
theorem
    dressed_dibaryon_inputs_realize_structural_large_length_resummation_explanation
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup)
    (calculation : framework.LargeLengthResummationCalculation) :
    framework.toLargeScatteringLengthResummationContext
      |>.DirectStructuralLargeLengthResummationExplanationAt
        framework.toLargeScatteringLengthResummationContext.selectedModel := by
  apply
    framework.toLargeScatteringLengthResummationContext
      |>.selected_applicable_route_realizes_structural_large_length_resummation_explanation
        framework.toLargeScatteringLengthResummationContext.selectedModel
  exact
    framework.large_length_inputs_make_shared_resummation_route_applicable
      setup calculation

theorem large_length_two_body_sector_realizes_shared_resummation
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup)
    (calculation : framework.LargeLengthResummationCalculation) :
    framework.toLargeScatteringLengthResummationContext
      |>.EstablishedLargeScatteringLengthResummationAt
        selectedShortRangeTwoBodySystem
          framework.onShellMomentum framework.lowEnergyRegime
          framework.dressedDibaryonDescription
            framework.leadingEffectiveRangeAmplitude :=
  framework.toLargeScatteringLengthResummationContext
    |>.applicable_route_establishes_large_length_resummation
      (framework
        |>.large_length_inputs_make_shared_resummation_route_applicable
          setup calculation)

inductive LargeLengthResummationTheory where
  | leadingShortRangeEFT

inductive LargeLengthResummationWorld where
  | selectedLargeLengthSystem

def largeLengthResummationCalculationModel
    (framework : ThreeBodyRenormalizationFramework T) :
    PhysicsLogic.Framework.LargeScatteringLengthResummationCalculationModel
      ShortRangeTwoBodySystem T.Momentum T.Regime
        T.TwoBodyDescription T.TwoBodyAmplitude :=
  framework.toLargeScatteringLengthResummationContext.selectedModel

theorem large_length_resummation_model_retains_paper_semantics
    (framework : ThreeBodyRenormalizationFramework T) :
    framework.toLargeScatteringLengthResummationContext
      |>.SelectedLargeScatteringLengthResummationSemanticsAt
        framework.largeLengthResummationCalculationModel :=
  rfl

/--
BHvK's typed dressed-dibaryon derivation reconstructs the model-native raw
resummation route without storing an established endpoint or ordinary
explanation.
-/
theorem
    dressed_dibaryon_source_derivation_makes_shared_large_length_route_applicable
    (framework : ThreeBodyRenormalizationFramework T)
    (source :
      framework.BHvKLargeLengthResummationDerivationObtains
        .dressedDibaryonSelfEnergyAndEffectiveRangeRecovery) :
    framework.toLargeScatteringLengthResummationContext
      |>.SelectedLargeLengthResummationRouteApplicableAt
        framework.largeLengthResummationCalculationModel := by
  rcases source with ⟨setup, requirement, dressed, recovery⟩
  let calculation : framework.LargeLengthResummationCalculation :=
    ⟨requirement, dressed, recovery⟩
  exact
    framework.large_length_inputs_make_shared_resummation_route_applicable
      setup calculation

/--
BHvK's typed dressed-dibaryon derivation realizes the source-sensitive
structural explanation while remaining distinct from KSW's PDS loop-and-
bubble route and from the later three-body cutoff argument.
-/
theorem
    dressed_dibaryon_source_inputs_realize_source_structural_large_length_resummation_explanation
    (framework : ThreeBodyRenormalizationFramework T)
    (source :
      framework.BHvKLargeLengthResummationDerivationObtains
        .dressedDibaryonSelfEnergyAndEffectiveRangeRecovery) :
    framework.toLargeScatteringLengthResummationContext
      |>.DirectSourceStructuralLargeLengthResummationExplanationAt
        framework.largeLengthResummationCalculationModel
        .dressedDibaryonSelfEnergyAndEffectiveRangeRecovery
          framework.BHvKLargeLengthResummationDerivationObtains := by
  apply
    framework.toLargeScatteringLengthResummationContext
      |>.source_derivation_and_selected_applicable_route_realize_source_structural_large_length_resummation_explanation
        framework.largeLengthResummationCalculationModel
        .dressedDibaryonSelfEnergyAndEffectiveRangeRecovery
          framework.BHvKLargeLengthResummationDerivationObtains
  · exact source
  · exact
      framework
        |>.dressed_dibaryon_source_derivation_makes_shared_large_length_route_applicable
          source

/--
BHvK's raw two-body inputs realize a source-sensitive large-length
derivational reduction without identifying the dressed-dibaryon self-energy
route with KSW's PDS loop-and-bubble construction or with the paper's later
three-body renormalization argument.

Primary-source anchors: original arXiv v2 pp. 1-2, especially eqs. (1)-(3)
and the surrounding derivation of the resummed dibaryon propagator and the
leading effective-range amplitude.
-/
theorem
    dressed_dibaryon_source_inputs_realize_source_large_length_resummation_derivational_reduction
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup)
    (requirement : framework.ResummationRequirementCalculation)
    (dressed : framework.DressedPropagatorCalculation)
    (recovery : framework.EffectiveRangeRecoveryCalculation) :
    framework.largeLengthResummationCalculationModel
      |>.DirectSourceLargeLengthResummationDerivationalReductionAt
        .dressedDibaryonSelfEnergyAndEffectiveRangeRecovery
          framework.BHvKLargeLengthResummationDerivationObtains := by
  let calculation : framework.LargeLengthResummationCalculation :=
    ⟨requirement, dressed, recovery⟩
  have route :=
    framework.large_length_inputs_make_shared_resummation_route_applicable
      setup calculation
  exact
    framework.toLargeScatteringLengthResummationContext
      |>.source_derivation_and_applicable_route_realize_source_large_length_resummation_derivational_reduction
        .dressedDibaryonSelfEnergyAndEffectiveRangeRecovery
          framework.BHvKLargeLengthResummationDerivationObtains
            ⟨setup, requirement, dressed, recovery⟩ route

theorem
    large_length_two_body_sector_exhibits_nonvacuous_shared_resummation
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup)
    (calculation : framework.LargeLengthResummationCalculation) :
    framework.largeLengthResummationCalculationModel
      |>.NonvacuousLargeScatteringLengthResummationAt := by
  apply
    framework.toLargeScatteringLengthResummationContext
      |>.established_resummation_and_selected_model_exhibit_nonvacuous_large_scattering_length_resummation
  · exact
      framework.large_length_resummation_model_retains_paper_semantics
  · exact
      framework.large_length_two_body_sector_realizes_shared_resummation
        setup calculation

theorem large_length_resummation_model_retains_two_boson_system
    (framework : ThreeBodyRenormalizationFramework T) :
    framework.largeLengthResummationCalculationModel.system.particleCount = 2 ∧
      framework.largeLengthResummationCalculationModel.system.statistics =
          .bosonic ∧
        framework.largeLengthResummationCalculationModel.momentum =
            framework.onShellMomentum ∧
          framework.largeLengthResummationCalculationModel.regime =
            framework.lowEnergyRegime :=
  ⟨rfl, rfl, rfl, rfl⟩

def toLargeScatteringLengthResummationInterpretation
    (framework : ThreeBodyRenormalizationFramework T) :
    PhysicsLogic.Framework.LargeScatteringLengthResummationInterpretation
      LargeLengthResummationTheory LargeLengthResummationWorld
        ShortRangeTwoBodySystem T.Momentum T.Regime
          T.TwoBodyDescription T.TwoBodyAmplitude where
  theoryUsesResummationModel := fun theory model =>
    theory = .leadingShortRangeEFT ∧
      model = framework.largeLengthResummationCalculationModel ∧
      model.system = selectedShortRangeTwoBodySystem ∧
        framework.shortRangeThreeBodySystemAt framework.lowEnergyRegime
  resummationModelRepresentsWorld := fun model world =>
    model = framework.largeLengthResummationCalculationModel ∧
      model.system = selectedShortRangeTwoBodySystem ∧
        world = .selectedLargeLengthSystem ∧
          framework.momentumBelowInverseRangeAt
              framework.onShellMomentum framework.lowEnergyRegime ∧
            framework.largeTwoBodyScatteringLengthAt framework.lowEnergyRegime ∧
              framework.momentumOfInverseScatteringLengthOrderAt
                framework.onShellMomentum framework.lowEnergyRegime
  theoryClaim := fun _ model claim =>
    framework.toLargeScatteringLengthResummationContext
      |>.ResummationClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toLargeScatteringLengthResummationContext
      |>.ResummationClaimHoldsAt model claim

theorem large_length_resummation_model_inputs_establish_theory_model_grounding
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup) :
    framework.toLargeScatteringLengthResummationContext
      |>.TheoryModelGroundingAt
        framework.toLargeScatteringLengthResummationInterpretation
          .leadingShortRangeEFT .selectedLargeLengthSystem
            framework.largeLengthResummationCalculationModel := by
  apply
    framework.toLargeScatteringLengthResummationContext
      |>.theory_model_inputs_establish_grounding
        framework.toLargeScatteringLengthResummationInterpretation
  · exact
      ⟨framework.large_length_resummation_model_retains_paper_semantics,
        framework.large_length_setup_realizes_shared_resummation_setup setup⟩
  · exact ⟨rfl, rfl, rfl, setup.1⟩
  · exact ⟨rfl, rfl, rfl, setup.2.1, setup.2.2.1, setup.2.2.2⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem large_length_two_body_sector_establishes_grounded_resummation
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.LargeLengthSetup)
    (calculation : framework.LargeLengthResummationCalculation) :
    framework.toLargeScatteringLengthResummationContext
      |>.TheoryModelGroundedLargeScatteringLengthResummationAt
        framework.toLargeScatteringLengthResummationInterpretation
          .leadingShortRangeEFT .selectedLargeLengthSystem
            framework.largeLengthResummationCalculationModel := by
  have established :=
    framework.large_length_two_body_sector_realizes_shared_resummation
      setup calculation
  exact
    framework.toLargeScatteringLengthResummationContext
      |>.established_resummation_and_grounding_establish_grounded_resummation
        established
        (framework
          |>.large_length_resummation_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_large_length_two_body_resummation_transfers_every_shared_claim
    (framework : ThreeBodyRenormalizationFramework T)
    (grounded :
      framework.toLargeScatteringLengthResummationContext
        |>.TheoryModelGroundedLargeScatteringLengthResummationAt
          framework.toLargeScatteringLengthResummationInterpretation
          .leadingShortRangeEFT .selectedLargeLengthSystem
          framework.largeLengthResummationCalculationModel) :
    ∀ claim,
      (framework.toLargeScatteringLengthResummationContext
        |>.toTheoryModelContext
          framework.toLargeScatteringLengthResummationInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.LargeScatteringLengthResummationContext.resummationTheoryAt
            LargeLengthResummationTheory.leadingShortRangeEFT
            framework.largeLengthResummationCalculationModel)
          claim ()) ∧
        (framework.toLargeScatteringLengthResummationContext
          |>.toTheoryModelContext
            framework.toLargeScatteringLengthResummationInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.LargeScatteringLengthResummationContext.resummationWorldAt
              LargeLengthResummationWorld.selectedLargeLengthSystem
              framework.largeLengthResummationCalculationModel)
            claim ()) :=
  framework.toLargeScatteringLengthResummationContext
    |>.grounded_resummation_transfers_all_claims grounded

/--
The all-diagram resummation is represented by the paper's three-body integral
equation. Each constituent diagram may be UV finite even though their summed
solution retains cutoff sensitivity.
-/
def ThreeBodyEquationCalculation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.EstablishedLargeLengthResummation →
    framework.threeBodyIntegralEquationObtainedAt
        framework.onShellMomentum framework.lowEnergyRegime ∧
      framework.pairwiseOnlyThreeBodyEquationAt
          framework.onShellMomentum framework.lowEnergyRegime ∧
        framework.eachResummedThreeBodyDiagramUVFiniteAt
          framework.onShellMomentum framework.lowEnergyRegime

/--
The asymptotic analysis produces the imaginary scaling pair, leaves the phase
undetermined, and makes the infinite-cutoff solution nonunique. A finite loop
truncation misses this effect.
-/
def AsymptoticCutoffCalculation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.threeBodyIntegralEquationObtainedAt
      framework.onShellMomentum framework.lowEnergyRegime →
    framework.asymptoticMomentumInIntermediateWindowAt
        framework.asymptoticMomentum framework.lowEnergyRegime ∧
      framework.asymptoticEquationValidAt
          framework.asymptoticMomentum framework.lowEnergyRegime ∧
        framework.imaginaryScalingRootPairObtainedAt
            framework.asymptoticMomentum framework.lowEnergyRegime ∧
          framework.imaginaryScalingRootPairUsesExponentAt
              framework.imaginaryScalingExponentValue
                framework.asymptoticMomentum framework.lowEnergyRegime ∧
            framework.asymptoticPhaseUnderdeterminedAt
                framework.asymptoticMomentum framework.lowEnergyRegime ∧
              ¬framework.infiniteCutoffSolutionUniqueAt
                  framework.onShellMomentum framework.lowEnergyRegime ∧
                framework.amplitudeCutoffSensitiveWithoutThreeBodyForceAt
                    framework.onShellMomentum framework.lowEnergyRegime ∧
                  ¬framework.finiteLoopTruncationDetectsCutoffDependenceAt
                    framework.onShellMomentum framework.lowEnergyRegime ∧
                    framework.SelectedOriginalAsymptoticChannelFormulaAt

def EstablishedThreeBodyCutoffObstruction
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.EstablishedLargeLengthResummation ∧
    framework.threeBodyIntegralEquationObtainedAt
        framework.onShellMomentum framework.lowEnergyRegime ∧
      framework.pairwiseOnlyThreeBodyEquationAt
          framework.onShellMomentum framework.lowEnergyRegime ∧
        framework.eachResummedThreeBodyDiagramUVFiniteAt
            framework.onShellMomentum framework.lowEnergyRegime ∧
          framework.asymptoticMomentumInIntermediateWindowAt
              framework.asymptoticMomentum framework.lowEnergyRegime ∧
            framework.asymptoticEquationValidAt
                framework.asymptoticMomentum framework.lowEnergyRegime ∧
              framework.imaginaryScalingRootPairObtainedAt
                  framework.asymptoticMomentum framework.lowEnergyRegime ∧
                framework.imaginaryScalingRootPairUsesExponentAt
                    framework.imaginaryScalingExponentValue
                      framework.asymptoticMomentum framework.lowEnergyRegime ∧
                  framework.asymptoticPhaseUnderdeterminedAt
                      framework.asymptoticMomentum framework.lowEnergyRegime ∧
                    ¬framework.infiniteCutoffSolutionUniqueAt
                        framework.onShellMomentum framework.lowEnergyRegime ∧
                      framework.amplitudeCutoffSensitiveWithoutThreeBodyForceAt
                          framework.onShellMomentum framework.lowEnergyRegime ∧
                        ¬framework.finiteLoopTruncationDetectsCutoffDependenceAt
                          framework.onShellMomentum framework.lowEnergyRegime ∧
                          framework.SelectedOriginalAsymptoticChannelFormulaAt

theorem resummed_three_body_equation_exposes_cutoff_obstruction
    (framework : ThreeBodyRenormalizationFramework T)
    (resummation : framework.EstablishedLargeLengthResummation)
    (equation : framework.ThreeBodyEquationCalculation)
    (asymptotic : framework.AsymptoticCutoffCalculation) :
    framework.EstablishedThreeBodyCutoffObstruction := by
  have equationOutput := equation resummation
  have asymptoticOutput := asymptotic equationOutput.1
  exact
    ⟨resummation, equationOutput.1, equationOutput.2.1,
      equationOutput.2.2,
      asymptoticOutput⟩

theorem cutoff_obstruction_retains_distinct_momentum_roles
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction) :
    framework.asymptoticMomentumInIntermediateWindowAt
        framework.asymptoticMomentum framework.lowEnergyRegime ∧
      framework.asymptoticEquationValidAt
          framework.asymptoticMomentum framework.lowEnergyRegime ∧
        framework.amplitudeCutoffSensitiveWithoutThreeBodyForceAt
          framework.onShellMomentum framework.lowEnergyRegime := by
  rcases obstruction with
    ⟨resummation, equation, pairwiseOnly, eachFinite,
      asymptoticWindow, asymptoticEquation, roots, rootExponent, phase,
      nonunique, sensitive, finiteLoop⟩
  exact ⟨asymptoticWindow, asymptoticEquation, sensitive⟩

theorem cutoff_obstruction_retains_original_channel_and_exact_imaginary_root
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction) :
    framework.originalFewBodySourceReadout.OriginalChannelClassificationAt ∧
      OriginalThreeBodySourceReadout.ExactBosonicImaginaryRootEquationAt
        framework.originalFewBodySourceReadout
          framework.imaginaryScalingExponentValue := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, original⟩ := obstruction
  exact ⟨original.2.2.1, original.2.2.2.2.1⟩

def PairwiseInputSufficientForStableThreeBodyAmplitude
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.infiniteCutoffSolutionUniqueAt
      framework.onShellMomentum framework.lowEnergyRegime ∧
    ¬framework.amplitudeCutoffSensitiveWithoutThreeBodyForceAt
      framework.onShellMomentum framework.lowEnergyRegime

/--
The complete source-native input boundary for the shared pairwise-input test.
The two-body sector has been resummed and calibrated, and the selected
three-body integral equation has been obtained using pairwise input only.
Nonuniqueness and cutoff sensitivity are not included.
-/
def SelectedPairwiseInputSetup
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.EstablishedLargeLengthResummation ∧
    framework.threeBodyIntegralEquationObtainedAt
        framework.onShellMomentum framework.lowEnergyRegime ∧
      framework.pairwiseOnlyThreeBodyEquationAt
        framework.onShellMomentum framework.lowEnergyRegime

def toThreeBodyPairwiseInputContext
    (framework : ThreeBodyRenormalizationFramework T) :
    ThreeBodyPairwiseInputContext
      (ThreeBodyPredictionSystem T)
        T.TwoBodyDescription T.Observable T.Regime where
  selectedSystem := framework.selectedThreeBodyPredictionSystem
  selectedPairwiseInput := framework.dressedDibaryonDescription
  selectedObservable := framework.onShellAmplitudeObservable
  selectedRegime := framework.lowEnergyRegime
  validity :=
    { validAt := fun system regime =>
        system = framework.selectedThreeBodyPredictionSystem ∧
          regime = framework.lowEnergyRegime }
  pairwiseInputCalibratedAt := fun system pairwiseInput regime =>
    system = framework.selectedThreeBodyPredictionSystem ∧
      pairwiseInput = framework.dressedDibaryonDescription ∧
        regime = framework.lowEnergyRegime ∧
          framework.EstablishedLargeLengthResummation
  threeBodyConstructionUsesOnlyPairwiseInputAt :=
    fun system pairwiseInput observable regime =>
      system = framework.selectedThreeBodyPredictionSystem ∧
        pairwiseInput = framework.dressedDibaryonDescription ∧
          observable = framework.onShellAmplitudeObservable ∧
            regime = framework.lowEnergyRegime ∧
              framework.threeBodyIntegralEquationObtainedAt
                  framework.onShellMomentum regime ∧
                framework.pairwiseOnlyThreeBodyEquationAt
                  framework.onShellMomentum regime
  pairwiseInputSufficientForAt :=
    fun system pairwiseInput observable regime =>
      system = framework.selectedThreeBodyPredictionSystem ∧
        pairwiseInput = framework.dressedDibaryonDescription ∧
          observable = framework.onShellAmplitudeObservable ∧
            regime = framework.lowEnergyRegime ∧
              framework.PairwiseInputSufficientForStableThreeBodyAmplitude
  stableThreeBodyPredictionAt :=
    fun system pairwiseInput observable regime =>
      system = framework.selectedThreeBodyPredictionSystem ∧
        pairwiseInput = framework.dressedDibaryonDescription ∧
          observable = framework.onShellAmplitudeObservable ∧
            regime = framework.lowEnergyRegime ∧
              framework.infiniteCutoffSolutionUniqueAt
                  framework.onShellMomentum regime ∧
                ¬framework.amplitudeCutoffSensitiveWithoutThreeBodyForceAt
                  framework.onShellMomentum regime
  shortDistanceInstabilityAt :=
    fun system pairwiseInput observable regime =>
      system = framework.selectedThreeBodyPredictionSystem ∧
        pairwiseInput = framework.dressedDibaryonDescription ∧
          observable = framework.onShellAmplitudeObservable ∧
            regime = framework.lowEnergyRegime ∧
              ¬framework.infiniteCutoffSolutionUniqueAt
                  framework.onShellMomentum regime ∧
                framework.amplitudeCutoffSensitiveWithoutThreeBodyForceAt
                  framework.onShellMomentum regime

def pairwiseInputCalculationModel
    (framework : ThreeBodyRenormalizationFramework T) :
    ThreeBodyPairwiseInputModel
      (ThreeBodyPredictionSystem T)
        T.TwoBodyDescription T.Observable T.Regime :=
  framework.toThreeBodyPairwiseInputContext.selectedModel

theorem pairwise_input_model_retains_paper_semantics
    (framework : ThreeBodyRenormalizationFramework T) :
    framework.toThreeBodyPairwiseInputContext
      |>.SelectedThreeBodyPairwiseInputSemanticsAt
        framework.pairwiseInputCalculationModel :=
  rfl

theorem pairwise_input_model_retains_three_body_system_data
    (framework : ThreeBodyRenormalizationFramework T) :
    framework.pairwiseInputCalculationModel.system.particleCount = 3 ∧
      framework.pairwiseInputCalculationModel.system.statistics = .bosonic ∧
        framework.pairwiseInputCalculationModel.system.process =
            .particleBoundState ∧
          framework.pairwiseInputCalculationModel.system.momentum =
            framework.onShellMomentum :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cutoff_obstruction_exposes_selected_pairwise_input_setup
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction) :
    framework.SelectedPairwiseInputSetup :=
  ⟨obstruction.1, obstruction.2.1, obstruction.2.2.1⟩

theorem selected_pairwise_input_setup_realizes_shared_pairwise_setup
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.SelectedPairwiseInputSetup) :
    framework.toThreeBodyPairwiseInputContext
      |>.PairwiseThreeBodySetupAt
        framework.pairwiseInputCalculationModel :=
  ⟨⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, setup.1⟩,
    ⟨rfl, rfl, rfl, rfl, setup.2.1, setup.2.2⟩⟩

theorem selected_pairwise_input_setup_realizes_shared_selected_setup
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.SelectedPairwiseInputSetup) :
    framework.toThreeBodyPairwiseInputContext
      |>.SelectedPairwiseThreeBodySetupAt
        framework.pairwiseInputCalculationModel :=
  ⟨framework.pairwise_input_model_retains_paper_semantics,
    framework.selected_pairwise_input_setup_realizes_shared_pairwise_setup
      setup⟩

theorem cutoff_obstruction_realizes_shared_pairwise_setup
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction) :
    framework.toThreeBodyPairwiseInputContext
      |>.PairwiseThreeBodySetupAt
        framework.pairwiseInputCalculationModel :=
  framework.selected_pairwise_input_setup_realizes_shared_pairwise_setup
    (framework.cutoff_obstruction_exposes_selected_pairwise_input_setup
      obstruction)

theorem shared_pairwise_setup_replays_selected_pairwise_input_setup
    (framework : ThreeBodyRenormalizationFramework T)
    (sharedSetup :
      framework.toThreeBodyPairwiseInputContext
        |>.PairwiseThreeBodySetupAt
          framework.pairwiseInputCalculationModel) :
    framework.SelectedPairwiseInputSetup := by
  rcases sharedSetup with
    ⟨_valid,
      ⟨_system, _input, _regime, resummation⟩,
      ⟨_constructionSystem, _constructionInput, _observable,
        _constructionRegime, equation, pairwiseOnly⟩⟩
  exact ⟨resummation, equation, pairwiseOnly⟩

theorem cutoff_obstruction_realizes_shared_instability_calculation
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction) :
    framework.toThreeBodyPairwiseInputContext
      |>.ShortDistanceInstabilityCalculationAt
        framework.pairwiseInputCalculationModel := by
  rcases obstruction with
    ⟨resummation, equation, pairwiseOnly, eachFinite,
      asymptoticWindow, asymptotic, roots, rootExponent, phase,
      nonunique, sensitive, finiteLoop⟩
  intro _setup
  exact ⟨rfl, rfl, rfl, rfl, nonunique, sensitive⟩

theorem pairwise_sufficiency_realizes_shared_stability_bridge
    (framework : ThreeBodyRenormalizationFramework T) :
    framework.toThreeBodyPairwiseInputContext
      |>.PairwiseSufficiencyStabilityBridgeAt
        framework.pairwiseInputCalculationModel := by
  intro _setup sufficient
  exact ⟨rfl, rfl, rfl, rfl, sufficient.2.2.2.2.1,
    sufficient.2.2.2.2.2⟩

theorem cutoff_instability_realizes_shared_exclusion_bridge
    (framework : ThreeBodyRenormalizationFramework T) :
    framework.toThreeBodyPairwiseInputContext
      |>.InstabilityExcludesStabilityAt
        framework.pairwiseInputCalculationModel := by
  intro instability stable
  exact instability.2.2.2.2.1 stable.2.2.2.2.1

theorem cutoff_obstruction_makes_shared_pairwise_route_applicable
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction) :
    framework.toThreeBodyPairwiseInputContext
      |>.PairwiseInputInsufficiencyRouteApplicableAt
        framework.pairwiseInputCalculationModel :=
  framework.toThreeBodyPairwiseInputContext
    |>.setup_calculation_and_bridges_make_route_applicable
      framework.pairwise_input_model_retains_paper_semantics
      (framework
        |>.cutoff_obstruction_realizes_shared_pairwise_setup obstruction)
      (framework
        |>.cutoff_obstruction_realizes_shared_instability_calculation
          obstruction)
      framework.pairwise_sufficiency_realizes_shared_stability_bridge
      framework.cutoff_instability_realizes_shared_exclusion_bridge

/--
The typed BHvK derivation starts from the resummed two-body sector, obtains
the pairwise-only three-body equation, and performs the asymptotic cutoff
analysis. It does not contain the later running-force remedy.
-/
def bhvkPairwiseInputDerivationObtains
    (framework : ThreeBodyRenormalizationFramework T) :
    BHvKPairwiseInputDerivation → Prop
  | .pairwiseResummedCutoffObstruction =>
      framework.EstablishedLargeLengthResummation ∧
        framework.ThreeBodyEquationCalculation ∧
          framework.AsymptoticCutoffCalculation

/-- The granular paper inputs realize the shared pairwise-input route. -/
theorem source_inputs_make_shared_pairwise_input_route_applicable
    (framework : ThreeBodyRenormalizationFramework T)
    (resummation : framework.EstablishedLargeLengthResummation)
    (equation : framework.ThreeBodyEquationCalculation)
    (asymptotic : framework.AsymptoticCutoffCalculation) :
    framework.toThreeBodyPairwiseInputContext
      |>.PairwiseInputInsufficiencyRouteApplicableAt
        framework.pairwiseInputCalculationModel := by
  have obstruction :=
    framework.resummed_three_body_equation_exposes_cutoff_obstruction
      resummation equation asymptotic
  exact
    framework.cutoff_obstruction_makes_shared_pairwise_route_applicable
      obstruction

/--
arXiv v2 pp. 2-3: the resummed pairwise equation and its asymptotic
nonuniqueness and cutoff sensitivity realize the ordinary structural
explanation of the unstable three-body amplitude and pairwise-input
insufficiency. The running three-body force and established shared endpoint
are not premises.
-/
theorem
    pairwise_resummed_source_inputs_realize_structural_pairwise_input_insufficiency
    (framework : ThreeBodyRenormalizationFramework T)
    (resummation : framework.EstablishedLargeLengthResummation)
    (equation : framework.ThreeBodyEquationCalculation)
    (asymptotic : framework.AsymptoticCutoffCalculation) :
    framework.toThreeBodyPairwiseInputContext
      |>.DirectStructuralPairwiseInputInsufficiencyExplanationAt
        framework.pairwiseInputCalculationModel := by
  exact
    framework.toThreeBodyPairwiseInputContext
      |>.applicable_route_realizes_structural_pairwise_input_insufficiency
        framework.pairwiseInputCalculationModel
        (framework.source_inputs_make_shared_pairwise_input_route_applicable
          resummation equation asymptotic)

/--
The typed BHvK resummation-and-cutoff derivation refines the ordinary
explanation without identifying it with Thomas's singular-boundary route.
-/
theorem
    pairwise_resummed_source_inputs_realize_source_structural_pairwise_input_insufficiency
    (framework : ThreeBodyRenormalizationFramework T)
    (resummation : framework.EstablishedLargeLengthResummation)
    (equation : framework.ThreeBodyEquationCalculation)
    (asymptotic : framework.AsymptoticCutoffCalculation) :
    framework.toThreeBodyPairwiseInputContext
      |>.DirectSourceStructuralPairwiseInputInsufficiencyExplanationAt
        framework.pairwiseInputCalculationModel
        .pairwiseResummedCutoffObstruction
        framework.bhvkPairwiseInputDerivationObtains := by
  exact
    framework.toThreeBodyPairwiseInputContext
      |>.source_derivation_and_applicable_route_realize_source_structural_pairwise_input_insufficiency
        framework.pairwiseInputCalculationModel
        BHvKPairwiseInputDerivation.pairwiseResummedCutoffObstruction
        framework.bhvkPairwiseInputDerivationObtains
        ⟨resummation, equation, asymptotic⟩
        (framework.source_inputs_make_shared_pairwise_input_route_applicable
          resummation equation asymptotic)

theorem cutoff_obstruction_realizes_shared_pairwise_input_insufficiency
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction) :
    framework.toThreeBodyPairwiseInputContext
      |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
        framework.pairwiseInputCalculationModel := by
  have sharedSetup :=
    framework.cutoff_obstruction_realizes_shared_pairwise_setup obstruction
  have instability :=
    framework.cutoff_obstruction_realizes_shared_instability_calculation
      obstruction sharedSetup
  have notStable :=
    framework.cutoff_instability_realizes_shared_exclusion_bridge instability
  have insufficient :
      ¬framework.pairwiseInputCalculationModel.pairwiseInputSufficientForAt
        framework.pairwiseInputCalculationModel.system
          framework.pairwiseInputCalculationModel.pairwiseInput
            framework.pairwiseInputCalculationModel.observable
              framework.pairwiseInputCalculationModel.regime := by
    intro sufficient
    exact notStable
      (framework.pairwise_sufficiency_realizes_shared_stability_bridge
        sharedSetup sufficient)
  exact
    ⟨framework.pairwise_input_model_retains_paper_semantics,
      sharedSetup.1, sharedSetup.2.1, sharedSetup.2.2,
      instability, notStable, insufficient⟩

theorem established_shared_insufficiency_exposes_selected_source_setup
    (framework : ThreeBodyRenormalizationFramework T)
    (established :
      framework.toThreeBodyPairwiseInputContext
        |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
          framework.pairwiseInputCalculationModel) :
    framework.SelectedPairwiseInputSetup :=
  framework.shared_pairwise_setup_replays_selected_pairwise_input_setup
    (framework.toThreeBodyPairwiseInputContext
      |>.established_insufficiency_exposes_setup established)

/--
arXiv v2 pp. 2-3: the pairwise-resummed three-body equation, nonunique
infinite-cutoff solution, and cutoff-sensitive amplitude jointly exhibit one
direct shared model with calibrated pairwise input but no stable,
pairwise-sufficient three-body prediction.
-/
theorem cutoff_obstruction_exhibits_nonvacuous_shared_pairwise_input_insufficiency
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction) :
    framework.pairwiseInputCalculationModel
      |>.NonvacuousThreeBodyPairwiseInputInsufficiencyAt :=
  framework.toThreeBodyPairwiseInputContext
    |>.established_insufficiency_exhibits_nonvacuous_pairwise_input_obstruction
      (framework
        |>.cutoff_obstruction_realizes_shared_pairwise_input_insufficiency
          obstruction)

/--
The pairwise-only cutoff-dependent amplitude supplies no admissible stable full
model at the selected pairwise input. This refutes substantive stable-
prediction determination without identifying the paper's cutoff family with
Thomas's unbounded-energy family or importing the running-force remedy.
-/
theorem cutoff_obstruction_refutes_stable_prediction_determination
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction) :
    framework.pairwiseInputCalculationModel
      |>.DirectStablePredictionDeterminationFailureAt :=
  framework.pairwiseInputCalculationModel
    |>.nonvacuous_pairwise_obstruction_refutes_stable_prediction_determination
      (framework
        |>.cutoff_obstruction_exhibits_nonvacuous_shared_pairwise_input_insufficiency
          obstruction)

inductive PairwiseInputTheory where
  | leadingShortRangeThreeBodyEFT

inductive PairwiseInputWorld where
  | selectedLowEnergyThreeBodySystem

def toThreeBodyPairwiseInputInterpretation
    (framework : ThreeBodyRenormalizationFramework T) :
    ThreeBodyPairwiseInputInterpretation
      PairwiseInputTheory PairwiseInputWorld
        (ThreeBodyPredictionSystem T)
          T.TwoBodyDescription T.Observable T.Regime where
  theoryUsesPairwiseInputModel := fun theory model =>
    theory = .leadingShortRangeThreeBodyEFT ∧
      model.system = framework.selectedThreeBodyPredictionSystem ∧
        model.pairwiseInput = framework.dressedDibaryonDescription ∧
          model.observable = framework.onShellAmplitudeObservable ∧
            model.regime = framework.lowEnergyRegime ∧
              framework.SelectedPairwiseInputSetup
  pairwiseInputModelRepresentsWorld := fun model world =>
    model.system = framework.selectedThreeBodyPredictionSystem ∧
      model.pairwiseInput = framework.dressedDibaryonDescription ∧
        model.observable = framework.onShellAmplitudeObservable ∧
          model.regime = framework.lowEnergyRegime ∧
            world = .selectedLowEnergyThreeBodySystem ∧
              framework.SelectedPairwiseInputSetup
  theoryClaim := fun _ model claim =>
    framework.toThreeBodyPairwiseInputContext
      |>.PairwiseInputClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toThreeBodyPairwiseInputContext
      |>.PairwiseInputClaimHoldsAt model claim

/--
The selected model is grounded by the short-range, low-momentum,
large-scattering-length regime together with the calibrated two-body
resummation and the pairwise-only three-body equation. These are fixed before
the asymptotic nonuniqueness and cutoff-sensitivity calculation, so grounding
consumes no obstruction output.
-/
theorem pairwise_model_inputs_establish_theory_model_grounding
    (framework : ThreeBodyRenormalizationFramework T)
    (setup : framework.SelectedPairwiseInputSetup) :
    framework.toThreeBodyPairwiseInputContext
      |>.TheoryModelGroundingAt
        framework.toThreeBodyPairwiseInputInterpretation
          .leadingShortRangeThreeBodyEFT
            .selectedLowEnergyThreeBodySystem
              framework.pairwiseInputCalculationModel := by
  have theoryUse :
      framework.toThreeBodyPairwiseInputInterpretation
        |>.theoryUsesPairwiseInputModel
          .leadingShortRangeThreeBodyEFT
            framework.pairwiseInputCalculationModel :=
    ⟨rfl, rfl, rfl, rfl, rfl, setup⟩
  have worldRepresentation :
      framework.toThreeBodyPairwiseInputInterpretation
        |>.pairwiseInputModelRepresentsWorld
          framework.pairwiseInputCalculationModel
            .selectedLowEnergyThreeBodySystem :=
    ⟨rfl, rfl, rfl, rfl, rfl, setup⟩
  exact
    framework.toThreeBodyPairwiseInputContext
      |>.theory_model_inputs_establish_grounding
        framework.toThreeBodyPairwiseInputInterpretation
          .leadingShortRangeThreeBodyEFT
            .selectedLowEnergyThreeBodySystem
              framework.pairwiseInputCalculationModel
                (framework
                  |>.selected_pairwise_input_setup_realizes_shared_selected_setup
                    setup)
                  theoryUse worldRepresentation
                  (fun _claim conclusion => conclusion)
                  (fun _claim conclusion => conclusion)

theorem cutoff_obstruction_establishes_grounded_pairwise_input_insufficiency
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction) :
    framework.toThreeBodyPairwiseInputContext
      |>.TheoryModelGroundedThreeBodyPairwiseInputInsufficiencyAt
        framework.toThreeBodyPairwiseInputInterpretation
          .leadingShortRangeThreeBodyEFT
            .selectedLowEnergyThreeBodySystem
              framework.pairwiseInputCalculationModel := by
  have established :=
    framework
      |>.cutoff_obstruction_realizes_shared_pairwise_input_insufficiency
        obstruction
  exact
    framework.toThreeBodyPairwiseInputContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toThreeBodyPairwiseInputInterpretation
          .leadingShortRangeThreeBodyEFT
            .selectedLowEnergyThreeBodySystem
              framework.pairwiseInputCalculationModel established
                (framework
                  |>.pairwise_model_inputs_establish_theory_model_grounding
                    (framework
                      |>.cutoff_obstruction_exposes_selected_pairwise_input_setup
                        obstruction))

theorem grounded_cutoff_insufficiency_transfers_every_shared_claim
    (framework : ThreeBodyRenormalizationFramework T)
    (grounded :
      framework.toThreeBodyPairwiseInputContext
        |>.TheoryModelGroundedThreeBodyPairwiseInputInsufficiencyAt
          framework.toThreeBodyPairwiseInputInterpretation
            .leadingShortRangeThreeBodyEFT
              .selectedLowEnergyThreeBodySystem
                framework.pairwiseInputCalculationModel) :
    ∀ claim : ThreeBodyPairwiseInputClaim,
      (framework.toThreeBodyPairwiseInputContext.toTheoryModelContext
        framework.toThreeBodyPairwiseInputInterpretation
        |>.theoryEntails
          (ThreeBodyPairwiseInputContext.pairwiseTheoryAt
            PairwiseInputTheory.leadingShortRangeThreeBodyEFT
              framework.pairwiseInputCalculationModel)
          claim ()) ∧
        (framework.toThreeBodyPairwiseInputContext.toTheoryModelContext
          framework.toThreeBodyPairwiseInputInterpretation
          |>.trueIn
            (ThreeBodyPairwiseInputContext.pairwiseWorldAt
              PairwiseInputWorld.selectedLowEnergyThreeBodySystem
                framework.pairwiseInputCalculationModel)
            claim ()) :=
  framework.toThreeBodyPairwiseInputContext
    |>.grounded_insufficiency_transfers_all_claims_to_theory_and_world
      grounded

def RunningThreeBodyForce
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  ∃ leftCutoff rightCutoff,
    framework.parameterValueAt framework.threeBodyForce leftCutoff ≠
      framework.parameterValueAt framework.threeBodyForce rightCutoff

/--
The selected counterterm follows the paper's explicit running law at a
cutoff. This is a value equality, not an uninterpreted running label.
-/
def CouplingMatchesRunningFormulaAt
    (framework : ThreeBodyRenormalizationFramework T)
    (coupling : T.Coupling) (cutoff : T.Cutoff) : Prop :=
  framework.parameterValueAt coupling cutoff =
    framework.runningFormulaValueAt cutoff

/--
The logarithmic phase in arXiv v2 equation (12), written as a real value of
the cutoff ratio relative to the selected Lambda-star scale.
-/
noncomputable def EquationHLogPhaseValueAt
    (framework : ThreeBodyRenormalizationFramework T)
    (cutoff : T.Cutoff) : Real :=
  framework.imaginaryScalingExponentValue *
    Real.log
      (framework.cutoffRealValueAt cutoff /
        framework.cutoffRealValueAt framework.selectedLimitCycleScale)

/-- The arctangent shift arctg(1/s_0) in equation (12). -/
noncomputable def EquationHArctangentShiftValue
    (framework : ThreeBodyRenormalizationFramework T) : Real :=
  Real.arctan (1 / framework.imaginaryScalingExponentValue)

/--
The literal right-hand side of arXiv v2 equation (12). The denominator is
kept separate in the proposition below because the paper's running law has
limit-cycle poles rather than a total finite value at every cutoff.
-/
noncomputable def EquationHRunningForceRealValueAt
    (framework : ThreeBodyRenormalizationFramework T)
    (cutoff : T.Cutoff) : Real :=
  -Real.sin
      (framework.EquationHLogPhaseValueAt cutoff -
        framework.EquationHArctangentShiftValue) /
    Real.sin
      (framework.EquationHLogPhaseValueAt cutoff +
        framework.EquationHArctangentShiftValue)

/--
ArXiv v2 p. 4, equation (12): the dimensionless running formula H(Lambda)
is the sine ratio fixed by s_0 and Lambda-star. Positive cutoff values select
the real logarithmic branch; denominator zeros are explicitly excluded as the
poles of the limit cycle.
-/
def EquationHRunningFormulaAt
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.imaginaryScalingRootPairUsesExponentAt
      framework.imaginaryScalingExponentValue
        framework.asymptoticMomentum framework.lowEnergyRegime ∧
    0 < framework.imaginaryScalingExponentValue ∧
      0 <
        framework.cutoffRealValueAt framework.selectedLimitCycleScale ∧
        ∀ cutoff,
          0 < framework.cutoffRealValueAt cutoff →
            Real.sin
                (framework.EquationHLogPhaseValueAt cutoff +
                  framework.EquationHArctangentShiftValue) ≠ 0 →
              framework.parameterRealValueAt
                  (framework.runningFormulaValueAt cutoff) =
                framework.EquationHRunningForceRealValueAt cutoff

/--
The same equation-(12) value after the selected three-body force is matched
to the paper's running-formula value at every cutoff.
-/
def ThreeBodyForceEquationHValueAt
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.imaginaryScalingRootPairUsesExponentAt
      framework.imaginaryScalingExponentValue
        framework.asymptoticMomentum framework.lowEnergyRegime ∧
    0 < framework.imaginaryScalingExponentValue ∧
      0 <
        framework.cutoffRealValueAt framework.selectedLimitCycleScale ∧
        ∀ cutoff,
          0 < framework.cutoffRealValueAt cutoff →
            Real.sin
                (framework.EquationHLogPhaseValueAt cutoff +
                  framework.EquationHArctangentShiftValue) ≠ 0 →
              framework.parameterRealValueAt
                  (framework.parameterValueAt framework.threeBodyForce cutoff) =
                framework.EquationHRunningForceRealValueAt cutoff

/--
Equation (9) keeps the asymptotic phase tied to the same selected
Lambda-star scale while the regulator cutoff changes.
-/
def AsymptoticPhaseLockedToSelectedScale
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  ∀ cutoff,
    framework.countertermLocksAsymptoticPhaseToReferenceScaleAt
      framework.threeBodyForce cutoff framework.selectedLimitCycleScale
        framework.asymptoticMomentum framework.lowEnergyRegime

/--
The two-cutoff comparison preceding equation (12) retains that the running
force makes the low-momentum solutions agree before the on-shell prediction
is identified with one cutoff-independent target.
-/
def TwoCutoffLowMomentumAgreement
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  ∀ leftCutoff rightCutoff,
    framework.lowMomentumSolutionsAgreeAcrossCutoffsAt
      framework.threeBodyForce leftCutoff rightCutoff
        framework.onShellMomentum framework.lowEnergyRegime

/--
The leading one-parameter three-body force changes the asymptotic phase,
locks it to the selected Lambda-star scale, makes the two-cutoff
low-momentum solutions agree, obeys the paper's cutoff-running formula, and
runs nontrivially.
-/
def RunningCountertermCalculation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.EstablishedThreeBodyCutoffObstruction →
    framework.couplingIsLeadingOrderAt
        framework.threeBodyForce framework.lowEnergyRegime ∧
      framework.couplingIsOneParameterCountertermAt
          framework.threeBodyForce framework.lowEnergyRegime ∧
        framework.countertermChangesAsymptoticPhaseAt
            framework.threeBodyForce framework.asymptoticMomentum
              framework.lowEnergyRegime ∧
          framework.AsymptoticPhaseLockedToSelectedScale ∧
            framework.TwoCutoffLowMomentumAgreement ∧
              (∀ cutoff,
                framework.CouplingMatchesRunningFormulaAt
                  framework.threeBodyForce cutoff) ∧
                framework.RunningThreeBodyForce ∧
                  framework.EquationHRunningFormulaAt

def EstablishedRunningCounterterm
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.EstablishedThreeBodyCutoffObstruction ∧
    framework.couplingIsLeadingOrderAt
        framework.threeBodyForce framework.lowEnergyRegime ∧
      framework.couplingIsOneParameterCountertermAt
          framework.threeBodyForce framework.lowEnergyRegime ∧
        framework.countertermChangesAsymptoticPhaseAt
            framework.threeBodyForce framework.asymptoticMomentum
              framework.lowEnergyRegime ∧
          framework.AsymptoticPhaseLockedToSelectedScale ∧
            framework.TwoCutoffLowMomentumAgreement ∧
              (∀ cutoff,
                framework.CouplingMatchesRunningFormulaAt
                  framework.threeBodyForce cutoff) ∧
                framework.RunningThreeBodyForce ∧
                  framework.EquationHRunningFormulaAt

/--
The running-counterterm calculation retains the literal equation-(12) sine
ratio before the counterterm result is assembled.
-/
theorem running_counterterm_calculation_retains_equation_h_formula
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction)
    (calculation : framework.RunningCountertermCalculation) :
    framework.EquationHRunningFormulaAt :=
  (calculation obstruction).2.2.2.2.2.2.2

theorem cutoff_obstruction_requires_running_leading_three_body_force
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction)
    (calculation : framework.RunningCountertermCalculation)
    (formula : framework.EquationHRunningFormulaAt) :
    framework.EstablishedRunningCounterterm := by
  have outputs := calculation obstruction
  exact
    ⟨obstruction, outputs.1, outputs.2.1, outputs.2.2.1,
      outputs.2.2.2.1, outputs.2.2.2.2.1,
      outputs.2.2.2.2.2.1, outputs.2.2.2.2.2.2.1, formula⟩

theorem established_counterterm_matches_running_formula
    (framework : ThreeBodyRenormalizationFramework T)
    (established : framework.EstablishedRunningCounterterm) :
    ∀ cutoff,
      framework.parameterValueAt framework.threeBodyForce cutoff =
        framework.runningFormulaValueAt cutoff := by
  rcases established with
    ⟨obstruction, leading, oneParameter, changesPhase,
      phaseLock, twoCutoffAgreement, matchesFormula, running, equationH⟩
  exact matchesFormula

theorem established_counterterm_retains_phase_lock_and_two_cutoff_agreement
    (framework : ThreeBodyRenormalizationFramework T)
    (established : framework.EstablishedRunningCounterterm) :
    framework.AsymptoticPhaseLockedToSelectedScale ∧
      framework.TwoCutoffLowMomentumAgreement := by
  rcases established with
    ⟨obstruction, leading, oneParameter, changesPhase,
      phaseLock, twoCutoffAgreement, matchesFormula, running, equationH⟩
  exact ⟨phaseLock, twoCutoffAgreement⟩

theorem established_counterterm_retains_equation_h_formula
    (framework : ThreeBodyRenormalizationFramework T)
    (established : framework.EstablishedRunningCounterterm) :
    framework.EquationHRunningFormulaAt := by
  rcases established with
    ⟨obstruction, leading, oneParameter, changesPhase,
      phaseLock, twoCutoffAgreement, matchesFormula, running, equationH⟩
  exact equationH

/--
Matching the selected counterterm to the checked running formula transports
the literal equation-(12) value from the formula object to the physical
three-body force.
-/
theorem established_counterterm_has_equation_h_value
    (framework : ThreeBodyRenormalizationFramework T)
    (established : framework.EstablishedRunningCounterterm) :
    framework.ThreeBodyForceEquationHValueAt := by
  have formula :=
    framework.established_counterterm_retains_equation_h_formula established
  rcases formula with
    ⟨rootExponent, positiveExponent, positiveScale, formulaAt⟩
  refine ⟨rootExponent, positiveExponent, positiveScale, ?_⟩
  intro cutoff positiveCutoff denominatorNonzero
  rw [framework.established_counterterm_matches_running_formula
    established cutoff]
  exact formulaAt cutoff positiveCutoff denominatorNonzero

/-- The printed running force is genuinely log-periodic: increasing a
positive cutoff by `exp(pi/s_0)` advances its phase by `pi`. -/
theorem equation_h_running_force_is_invariant_under_discrete_cutoff_rescaling
    (framework : ThreeBodyRenormalizationFramework T)
    (leftCutoff rightCutoff : T.Cutoff)
    (exponentPositive : 0 < framework.imaginaryScalingExponentValue)
    (leftPositive : 0 < framework.cutoffRealValueAt leftCutoff)
    (referencePositive :
      0 < framework.cutoffRealValueAt framework.selectedLimitCycleScale)
    (rightIsNextCycle :
      framework.cutoffRealValueAt rightCutoff =
        framework.cutoffRealValueAt leftCutoff *
          OriginalThreeBodySourceReadout.discreteCutoffMultiplier
            framework.imaginaryScalingExponentValue) :
    framework.EquationHRunningForceRealValueAt rightCutoff =
      framework.EquationHRunningForceRealValueAt leftCutoff := by
  have phaseAdvance :
      framework.EquationHLogPhaseValueAt rightCutoff =
        framework.EquationHLogPhaseValueAt leftCutoff + Real.pi := by
    unfold EquationHLogPhaseValueAt
    rw [rightIsNextCycle]
    exact
      OriginalThreeBodySourceReadout.discrete_cutoff_rescaling_advances_running_phase_by_pi
          framework.imaginaryScalingExponentValue
          (framework.cutoffRealValueAt leftCutoff)
          (framework.cutoffRealValueAt framework.selectedLimitCycleScale)
          exponentPositive leftPositive referencePositive
  unfold EquationHRunningForceRealValueAt
  rw [phaseAdvance]
  simpa [OriginalThreeBodySourceReadout.runningForceAtPhase,
    OriginalThreeBodySourceReadout.runningPhaseShift,
    EquationHArctangentShiftValue] using
    OriginalThreeBodySourceReadout.running_force_is_pi_periodic_in_logarithmic_phase
      framework.imaginaryScalingExponentValue
        (framework.EquationHLogPhaseValueAt leftCutoff)

/-- At admissible nonpole cutoffs separated by one discrete cycle, the
physical running three-body coupling returns to the same value. -/
theorem established_counterterm_returns_after_one_discrete_cutoff_cycle
    (framework : ThreeBodyRenormalizationFramework T)
    (established : framework.EstablishedRunningCounterterm)
    (leftCutoff rightCutoff : T.Cutoff)
    (leftPositive : 0 < framework.cutoffRealValueAt leftCutoff)
    (leftDenominatorNonzero :
      Real.sin
        (framework.EquationHLogPhaseValueAt leftCutoff +
          framework.EquationHArctangentShiftValue) ≠ 0)
    (rightIsNextCycle :
      framework.cutoffRealValueAt rightCutoff =
        framework.cutoffRealValueAt leftCutoff *
          OriginalThreeBodySourceReadout.discreteCutoffMultiplier
            framework.imaginaryScalingExponentValue) :
    framework.parameterRealValueAt
          (framework.parameterValueAt framework.threeBodyForce rightCutoff) =
      framework.parameterRealValueAt
        (framework.parameterValueAt framework.threeBodyForce leftCutoff) := by
  obtain ⟨_, exponentPositive, referencePositive, forceFormula⟩ :=
    framework.established_counterterm_has_equation_h_value established
  have rightPositive : 0 < framework.cutoffRealValueAt rightCutoff := by
    rw [rightIsNextCycle]
    exact mul_pos leftPositive (Real.exp_pos _)
  have phaseAdvance :
      framework.EquationHLogPhaseValueAt rightCutoff =
        framework.EquationHLogPhaseValueAt leftCutoff + Real.pi := by
    unfold EquationHLogPhaseValueAt
    rw [rightIsNextCycle]
    exact
      OriginalThreeBodySourceReadout.discrete_cutoff_rescaling_advances_running_phase_by_pi
          framework.imaginaryScalingExponentValue
          (framework.cutoffRealValueAt leftCutoff)
          (framework.cutoffRealValueAt framework.selectedLimitCycleScale)
          exponentPositive leftPositive referencePositive
  have rightDenominatorNonzero :
      Real.sin
        (framework.EquationHLogPhaseValueAt rightCutoff +
          framework.EquationHArctangentShiftValue) ≠ 0 := by
    rw [phaseAdvance]
    have arrangement :
        framework.EquationHLogPhaseValueAt leftCutoff + Real.pi +
            framework.EquationHArctangentShiftValue =
          (framework.EquationHLogPhaseValueAt leftCutoff +
            framework.EquationHArctangentShiftValue) + Real.pi := by ring
    rw [arrangement, Real.sin_add_pi]
    exact neg_ne_zero.mpr leftDenominatorNonzero
  rw [forceFormula rightCutoff rightPositive rightDenominatorNonzero,
    forceFormula leftCutoff leftPositive leftDenominatorNonzero]
  exact
    framework.equation_h_running_force_is_invariant_under_discrete_cutoff_rescaling
      leftCutoff rightCutoff exponentPositive leftPositive referencePositive
        rightIsNextCycle

def AllSelectedPredictionsMatchTarget
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  ∀ cutoff observable,
    framework.selectedLowEnergyObservable observable →
      framework.predictionValueAt cutoff observable =
        framework.targetPredictionValue observable

/--
With the running force inserted, the selected low-energy predictions match
one target prediction at every cutoff. The separate representation predicate
retains the paper's `p / Lambda` qualification.
-/
def CutoffCancellationCalculation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.EstablishedRunningCounterterm →
    framework.selectedLowEnergyObservable
        framework.onShellAmplitudeObservable ∧
      framework.AllSelectedPredictionsMatchTarget ∧
        ∀ cutoff observable,
          framework.selectedLowEnergyObservable observable →
            framework.predictionRepresentsAmplitudeUpToCutoffCorrectionsAt
              cutoff observable framework.lowEnergyRegime

def EstablishedCutoffIndependentPredictions
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.EstablishedRunningCounterterm ∧
    framework.selectedLowEnergyObservable
        framework.onShellAmplitudeObservable ∧
      framework.AllSelectedPredictionsMatchTarget ∧
        ∀ cutoff observable,
          framework.selectedLowEnergyObservable observable →
            framework.predictionRepresentsAmplitudeUpToCutoffCorrectionsAt
              cutoff observable framework.lowEnergyRegime

/--
The selected running three-body interaction is an explanatory mechanism for
the paper's explicitly selected low-energy observables. Its admissibility is
the established cutoff obstruction; applicability retains the actual running
counterterm rather than treating any interaction as a successful remedy.
-/
def toRunningCountertermSolutionContext
    (framework : ThreeBodyRenormalizationFramework T) :
    MechanismSolutionContext
      (ThreeBodyRenormalizationFramework T) Unit T.Observable T.Coupling where
  admissible := fun candidate _ =>
    candidate = framework ∧ candidate.EstablishedThreeBodyCutoffObstruction
  mechanismApplies := fun coupling candidate _ =>
    candidate = framework ∧ coupling = candidate.threeBodyForce ∧
      candidate.EstablishedRunningCounterterm
  mechanismProduces := fun _ candidate _ observable =>
    ∀ cutoff,
      candidate.predictionValueAt cutoff observable =
        candidate.targetPredictionValue observable

/--
The selected three-body EFT represents exactly its declared low-energy
observable sector with cutoff-independent target values. High-energy
channels, deeply bound states, and unselected observables remain outside its
descriptive-completeness claim.
-/
def toSelectedObservableCompletenessContext
    (framework : ThreeBodyRenormalizationFramework T) :
    CompletenessContext
      (ThreeBodyRenormalizationFramework T) T.Observable T.Regime where
  physicallyAdmissible := fun observable regime =>
    regime = framework.lowEnergyRegime ∧
      framework.selectedLowEnergyObservable observable
  representedBy := fun candidate observable regime =>
    candidate = framework ∧ regime = framework.lowEnergyRegime ∧
      framework.selectedLowEnergyObservable observable ∧
        ∀ cutoff,
          framework.predictionValueAt cutoff observable =
            framework.targetPredictionValue observable

/-- A nonempty cutoff-independent low-energy sector is descriptively complete. -/
theorem cutoff_independent_predictions_realize_scoped_descriptive_completeness
    (framework : ThreeBodyRenormalizationFramework T)
    (predictions : framework.EstablishedCutoffIndependentPredictions) :
    framework.toSelectedObservableCompletenessContext.CompleteAt
      framework framework.lowEnergyRegime := by
  refine ⟨⟨framework.onShellAmplitudeObservable, rfl, predictions.2.1⟩, ?_⟩
  intro observable admissible
  exact
    ⟨rfl, rfl, admissible.2,
      fun cutoff => predictions.2.2.1 cutoff observable admissible.2⟩

/--
Cutoff-independent predictions establish explanatory success for every
selected low-energy observable without claiming that the counterterm solves
unselected high-energy, deep-bound-state, or cosmological problems.
-/
theorem cutoff_independent_predictions_realize_scoped_explanatory_success
    (framework : ThreeBodyRenormalizationFramework T)
    (predictions : framework.EstablishedCutoffIndependentPredictions) :
    framework.toRunningCountertermSolutionContext.SolvesAt
      framework.threeBodyForce framework ()
        framework.selectedLowEnergyObservable := by
  refine ⟨⟨rfl, predictions.1.1⟩, ⟨rfl, rfl, predictions.1⟩,
    ⟨framework.onShellAmplitudeObservable, predictions.2.1⟩, ?_⟩
  intro observable selected cutoff
  exact predictions.2.2.1 cutoff observable selected

theorem running_force_restores_low_energy_cutoff_independence
    (framework : ThreeBodyRenormalizationFramework T)
    (running : framework.EstablishedRunningCounterterm)
    (calculation : framework.CutoffCancellationCalculation) :
    framework.EstablishedCutoffIndependentPredictions :=
  ⟨running, calculation running⟩

theorem on_shell_amplitude_matches_target_at_every_cutoff
    (framework : ThreeBodyRenormalizationFramework T)
    (established : framework.EstablishedCutoffIndependentPredictions) :
    ∀ cutoff,
      framework.predictionValueAt
          cutoff framework.onShellAmplitudeObservable =
        framework.targetPredictionValue
          framework.onShellAmplitudeObservable := by
  rcases established with
    ⟨running, onShellSelected, allSelectedMatch, representsAmplitude⟩
  intro cutoff
  exact
    allSelectedMatch cutoff framework.onShellAmplitudeObservable
      onShellSelected

def amplitudeScaleMatchingContext
    (framework : ThreeBodyRenormalizationFramework T) :
    ScaleMatchingContext
      Unit T.Cutoff T.Cutoff T.Regime T.Observable T.PredictionValue
        (T.Coupling → T.ParameterValue) where
  effectiveAt := id
  parameterAt := fun cutoff coupling =>
    framework.parameterValueAt coupling cutoff
  observableIn := fun _ regime => regime = framework.lowEnergyRegime
  targetPredicts := fun _ observable value =>
    value = framework.targetPredictionValue observable
  effectivePredicts := fun cutoff observable value =>
    value = framework.predictionValueAt cutoff observable

theorem selected_on_shell_amplitude_makes_target_prediction_active
    (framework : ThreeBodyRenormalizationFramework T)
    (onShellSelected :
      framework.selectedLowEnergyObservable
        framework.onShellAmplitudeObservable) :
    framework.amplitudeScaleMatchingContext
      |>.TargetPredictionActiveAt
        () framework.lowEnergyRegime framework.selectedLowEnergyObservable :=
  ⟨framework.onShellAmplitudeObservable,
    framework.targetPredictionValue framework.onShellAmplitudeObservable,
    onShellSelected, rfl, rfl⟩

def toRenormalizedPredictionContext
    (framework : ThreeBodyRenormalizationFramework T) :
    RenormalizedPredictionContext
      (ThreeBodyPredictionSystem T)
        Unit T.Cutoff T.Cutoff T.Regime T.Observable T.PredictionValue
        (T.Coupling → T.ParameterValue) where
  selectedSystem := framework.selectedThreeBodyPredictionSystem
  selectedTargetDescription := ()
  selectedRegimeValue := framework.lowEnergyRegime
  selectedObservableSector := framework.selectedLowEnergyObservable
  foundation := framework.amplitudeScaleMatchingContext
  selectedPhysicalSystem := fun system =>
    system = framework.selectedThreeBodyPredictionSystem
  selectedTarget := fun _ _ => True
  selectedRegime := fun _ regime => regime = framework.lowEnergyRegime
  selectedSector := fun _ sector =>
    sector = framework.selectedLowEnergyObservable
  parameterFlowCalculation := fun _ =>
    framework.EstablishedRunningCounterterm
  allScaleMatchingCalculation := fun _ =>
    framework.AllSelectedPredictionsMatchTarget

def runningCountertermRenormalizationModel
    (framework : ThreeBodyRenormalizationFramework T) :
    RenormalizedPredictionCalculationModel
      (ThreeBodyPredictionSystem T)
        Unit T.Cutoff T.Cutoff T.Regime T.Observable T.PredictionValue
        (T.Coupling → T.ParameterValue) :=
  framework.toRenormalizedPredictionContext.calculationModel

theorem running_counterterm_renormalization_model_retains_paper_semantics
    (framework : ThreeBodyRenormalizationFramework T) :
    framework.toRenormalizedPredictionContext
      |>.SelectedRenormalizedPredictionSemanticsAt
        framework.runningCountertermRenormalizationModel :=
  rfl

def SharedRenormalizedPredictionSetup
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.toRenormalizedPredictionContext
    |>.SelectedRenormalizedPredictionSetupAt
      framework.runningCountertermRenormalizationModel

theorem running_counterterm_inputs_select_shared_renormalized_prediction_setup
    (framework : ThreeBodyRenormalizationFramework T) :
    framework.SharedRenormalizedPredictionSetup :=
  ⟨framework.running_counterterm_renormalization_model_retains_paper_semantics,
    ⟨rfl, trivial, rfl, rfl⟩⟩

theorem selected_three_body_prediction_system_retains_physical_data_and_regime
    (framework : ThreeBodyRenormalizationFramework T) :
    framework.runningCountertermRenormalizationModel.system.particleCount = 3 ∧
      framework.runningCountertermRenormalizationModel.system.statistics =
          .bosonic ∧
        framework.runningCountertermRenormalizationModel.system.process =
            .particleBoundState ∧
          framework.runningCountertermRenormalizationModel.system.momentum =
              framework.onShellMomentum ∧
            framework.runningCountertermRenormalizationModel.regime =
              framework.lowEnergyRegime :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/--
BHvK's typed source relation keeps the running three-body counterterm,
selected on-shell target, and all-cutoff matching relation distinct from the
later shared renormalized-prediction endpoint.
-/
def bhvkRenormalizedPredictionDerivationObtains
    (framework : ThreeBodyRenormalizationFramework T) :
    BHvKRenormalizedPredictionDerivation -> Prop
  | .runningCountertermOnShellSelectionAndAllScaleMatching =>
      framework.EstablishedRunningCounterterm /\
        framework.selectedLowEnergyObservable
          framework.onShellAmplitudeObservable /\
          framework.AllSelectedPredictionsMatchTarget

theorem established_running_counterterm_realizes_shared_parameter_flow
    (framework : ThreeBodyRenormalizationFramework T)
    (running : framework.EstablishedRunningCounterterm) :
    framework.amplitudeScaleMatchingContext.ParametersRun := by
  rcases running with
    ⟨obstruction, leading, oneParameter, changesPhase,
      phaseLock, twoCutoffAgreement, matchesFormula,
      nontrivialRunning, equationH⟩
  have runningForce : framework.RunningThreeBodyForce :=
    nontrivialRunning
  rcases runningForce with
    ⟨leftCutoff, rightCutoff, valuesDiffer⟩
  refine ⟨leftCutoff, rightCutoff, ?_⟩
  intro parameterFunctionsEqual
  exact valuesDiffer
    (congrFun parameterFunctionsEqual framework.threeBodyForce)

theorem all_selected_predictions_realize_shared_matching_at_every_scale
    (framework : ThreeBodyRenormalizationFramework T)
    (matching : framework.AllSelectedPredictionsMatchTarget) :
    ∀ cutoff,
      framework.amplitudeScaleMatchingContext.MatchedAt
        () cutoff framework.lowEnergyRegime
          framework.selectedLowEnergyObservable := by
  intro cutoff observable inSector _observableIn value
  change
    (value = framework.predictionValueAt cutoff observable) ↔
      value = framework.targetPredictionValue observable
  rw [matching cutoff observable inSector]

theorem running_counterterm_inputs_make_shared_renormalization_route_applicable
    (framework : ThreeBodyRenormalizationFramework T)
    (running : framework.EstablishedRunningCounterterm)
    (onShellSelected :
      framework.selectedLowEnergyObservable
        framework.onShellAmplitudeObservable)
    (matching : framework.AllSelectedPredictionsMatchTarget) :
    framework.toRenormalizedPredictionContext
      |>.RenormalizationRouteApplicableAt
        framework.runningCountertermRenormalizationModel :=
  framework.toRenormalizedPredictionContext
    |>.setup_calculations_and_bridges_make_route_applicable
      (framework
        |>.running_counterterm_inputs_select_shared_renormalized_prediction_setup)
      running
      matching
      framework.established_running_counterterm_realizes_shared_parameter_flow
      framework.all_selected_predictions_realize_shared_matching_at_every_scale
      (framework
        |>.selected_on_shell_amplitude_makes_target_prediction_active
          onShellSelected)

theorem
    running_counterterm_inputs_realize_structural_renormalized_prediction_explanation
    (framework : ThreeBodyRenormalizationFramework T)
    (running : framework.EstablishedRunningCounterterm)
    (onShellSelected :
      framework.selectedLowEnergyObservable
        framework.onShellAmplitudeObservable)
    (matching : framework.AllSelectedPredictionsMatchTarget) :
    framework.toRenormalizedPredictionContext
      |>.DirectStructuralRenormalizedPredictionExplanationAt
        framework.runningCountertermRenormalizationModel :=
  framework.toRenormalizedPredictionContext
    |>.applicable_route_realizes_structural_renormalized_prediction_explanation
      (framework
        |>.running_counterterm_inputs_make_shared_renormalization_route_applicable
          running onShellSelected matching)

theorem
    running_counterterm_source_derivation_makes_shared_renormalization_route_applicable
    (framework : ThreeBodyRenormalizationFramework T)
    (derivation : BHvKRenormalizedPredictionDerivation)
    (source :
      framework.bhvkRenormalizedPredictionDerivationObtains derivation) :
    framework.toRenormalizedPredictionContext
      |>.RenormalizationRouteApplicableAt
        framework.runningCountertermRenormalizationModel := by
  cases derivation
  rcases source with ⟨running, onShellSelected, matching⟩
  exact
    framework
      |>.running_counterterm_inputs_make_shared_renormalization_route_applicable
        running onShellSelected matching

/--
The original running-counterterm and all-cutoff matching route realizes a
source-sensitive shared explanation without consuming the established shared
prediction.

Primary-source anchors: arXiv v2 pp. 3-4, especially the running three-body
force and cutoff-independent low-energy amplitude discussion.
-/
theorem
    running_counterterm_on_shell_selection_and_all_scale_matching_realize_source_structural_renormalized_prediction_explanation
    (framework : ThreeBodyRenormalizationFramework T)
    (running : framework.EstablishedRunningCounterterm)
    (onShellSelected :
      framework.selectedLowEnergyObservable
        framework.onShellAmplitudeObservable)
    (matching : framework.AllSelectedPredictionsMatchTarget) :
    framework.toRenormalizedPredictionContext
      |>.DirectSourceStructuralRenormalizedPredictionExplanationAt
        framework.runningCountertermRenormalizationModel
        BHvKRenormalizedPredictionDerivation.runningCountertermOnShellSelectionAndAllScaleMatching
        framework.bhvkRenormalizedPredictionDerivationObtains := by
  let source :
      framework.bhvkRenormalizedPredictionDerivationObtains
        .runningCountertermOnShellSelectionAndAllScaleMatching :=
    ⟨running, onShellSelected, matching⟩
  apply
    framework.toRenormalizedPredictionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_renormalized_prediction_explanation
        .runningCountertermOnShellSelectionAndAllScaleMatching
        framework.bhvkRenormalizedPredictionDerivationObtains
  · exact source
  · exact
      framework
        |>.running_counterterm_source_derivation_makes_shared_renormalization_route_applicable
          .runningCountertermOnShellSelectionAndAllScaleMatching source

/--
The direct shared endpoint is about selected low-momentum prediction values.
Their representation of the physical amplitude only up to suppressed
`p / Lambda` corrections remains an independent paper-local empirical premise.
-/
theorem running_counterterm_realizes_shared_renormalized_prediction
    (framework : ThreeBodyRenormalizationFramework T)
    (running : framework.EstablishedRunningCounterterm)
    (onShellSelected :
      framework.selectedLowEnergyObservable
        framework.onShellAmplitudeObservable)
    (matching : framework.AllSelectedPredictionsMatchTarget) :
    framework.toRenormalizedPredictionContext
      |>.EstablishedRenormalizedPredictionAt
        framework.runningCountertermRenormalizationModel := by
  have selectedSetup :=
    framework
      |>.running_counterterm_inputs_select_shared_renormalized_prediction_setup
  have parametersRun :=
    framework.established_running_counterterm_realizes_shared_parameter_flow
      running
  have matched :=
    framework.all_selected_predictions_realize_shared_matching_at_every_scale
      matching
  have targetActive :=
    framework.selected_on_shell_amplitude_makes_target_prediction_active
      onShellSelected
  have distinctScales :
      ∃ leftScale rightScale : T.Cutoff, leftScale ≠ rightScale := by
    obtain ⟨leftScale, rightScale, parametersDiffer⟩ := parametersRun
    refine ⟨leftScale, rightScale, ?_⟩
    intro scalesEqual
    subst rightScale
    exact parametersDiffer rfl
  have nonvacuousPrediction :=
    all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
      framework.amplitudeScaleMatchingContext () framework.lowEnergyRegime
      framework.selectedLowEnergyObservable distinctScales targetActive matched
  have agreement :=
    matching_at_every_scale_implies_prediction_agreement_across_scales
      framework.amplitudeScaleMatchingContext () framework.lowEnergyRegime
      framework.selectedLowEnergyObservable matched
  exact
    ⟨selectedSetup.1,
      ⟨selectedSetup.2.1, selectedSetup.2.2.1,
        selectedSetup.2.2.2.1, selectedSetup.2.2.2.2,
        running, matching, targetActive, parametersRun,
        matched, nonvacuousPrediction⟩,
      agreement⟩

theorem running_counterterm_exhibits_nonvacuous_shared_renormalized_prediction
    (framework : ThreeBodyRenormalizationFramework T)
    (running : framework.EstablishedRunningCounterterm)
    (onShellSelected :
      framework.selectedLowEnergyObservable
        framework.onShellAmplitudeObservable)
    (matching : framework.AllSelectedPredictionsMatchTarget) :
    framework.runningCountertermRenormalizationModel
      |>.NonvacuousRenormalizedPredictionAt :=
  (framework.running_counterterm_realizes_shared_renormalized_prediction
    running onShellSelected matching).2.1

/--
BHvK's dressed two-boson sector feeds a distinct three-boson prediction.
The handoff retains the integral equation, UV finiteness of each resummed
diagram, cutoff sensitivity of their sum, and the independently running
one-parameter three-body counterterm.
-/
def selectedResummedRenormalizationHandoff
    (framework : ThreeBodyRenormalizationFramework T) :
    ResummedSectorRenormalizedPredictionHandoff
      ShortRangeTwoBodySystem T.Momentum T.Regime T.TwoBodyDescription
        T.TwoBodyAmplitude (ThreeBodyPredictionSystem T) Unit T.Cutoff
          T.Cutoff T.Regime T.Observable T.PredictionValue
            (T.Coupling -> T.ParameterValue) where
  resummationModel := framework.largeLengthResummationCalculationModel
  predictionModel := framework.runningCountertermRenormalizationModel
  resummedSectorMatchesPredictionSystemAt :=
    fun twoBody momentum sourceRegime threeBody predictionRegime sector =>
      twoBody.particleCount = 2 ∧ twoBody.statistics = .bosonic ∧
        threeBody.particleCount = 3 ∧ threeBody.statistics = .bosonic ∧
          threeBody.process = .particleBoundState ∧
            threeBody.momentum = momentum ∧
              sourceRegime = framework.lowEnergyRegime ∧
                predictionRegime = framework.lowEnergyRegime ∧
                  sector framework.onShellAmplitudeObservable
  resummedInputSupportsRenormalizationAt :=
    fun dressed leadingAmplitude twoBody momentum sourceRegime threeBody
        target predictionRegime sector =>
      dressed = framework.dressedDibaryonDescription ∧
        leadingAmplitude = framework.leadingEffectiveRangeAmplitude ∧
          twoBody = selectedShortRangeTwoBodySystem ∧
            momentum = framework.onShellMomentum ∧
              sourceRegime = framework.lowEnergyRegime ∧
                threeBody = framework.selectedThreeBodyPredictionSystem ∧
                  target = () ∧
                    predictionRegime = framework.lowEnergyRegime ∧
                      sector framework.onShellAmplitudeObservable ∧
                        framework.dressedTwoBodyPropagatorObtainedAt
                            momentum sourceRegime ∧
                          framework.effectiveRangeAmplitudeRecoveredAt
                              momentum sourceRegime ∧
                            framework.threeBodyIntegralEquationObtainedAt
                                momentum predictionRegime ∧
                              framework.eachResummedThreeBodyDiagramUVFiniteAt
                                  momentum predictionRegime ∧
                                framework.amplitudeCutoffSensitiveWithoutThreeBodyForceAt
                                    momentum predictionRegime ∧
                                  framework.couplingIsOneParameterCountertermAt
                                      framework.threeBodyForce
                                        predictionRegime ∧
                                    framework.RunningThreeBodyForce

/--
The separate joining derivation keeps finite individual three-body diagrams
distinct from their cutoff-sensitive resummed sum. It additionally retains
the dressed two-boson input, one independent three-body datum, all-cutoff
matching to the running-force formula, and the original equation-(12)
limit-cycle sine ratio.
-/
def bhvkResummedPredictionHandoffDerivationObtains
    (framework : ThreeBodyRenormalizationFramework T) :
    BHvKResummedPredictionHandoffDerivation -> Prop
  | .dressedTwoBosonInputCutoffSensitiveThreeBodyEquationAndRunningForce =>
      framework.LargeLengthSetup ∧
        framework.ResummationRequirementCalculation ∧
          framework.DressedPropagatorCalculation ∧
            framework.EffectiveRangeRecoveryCalculation ∧
              framework.dressedTwoBodyPropagatorObtainedAt
                  framework.onShellMomentum framework.lowEnergyRegime ∧
                framework.effectiveRangeAmplitudeRecoveredAt
                    framework.onShellMomentum framework.lowEnergyRegime ∧
                  framework.threeBodyIntegralEquationObtainedAt
                      framework.onShellMomentum framework.lowEnergyRegime ∧
                    framework.eachResummedThreeBodyDiagramUVFiniteAt
                        framework.onShellMomentum framework.lowEnergyRegime ∧
                      framework.amplitudeCutoffSensitiveWithoutThreeBodyForceAt
                          framework.onShellMomentum framework.lowEnergyRegime ∧
                        framework.couplingIsOneParameterCountertermAt
                            framework.threeBodyForce framework.lowEnergyRegime ∧
                          (∀ cutoff,
                            framework.CouplingMatchesRunningFormulaAt
                              framework.threeBodyForce cutoff) ∧
                            framework.RunningThreeBodyForce ∧
                              framework.EquationHRunningFormulaAt ∧
                                framework.EstablishedRunningCounterterm ∧
                                  framework.selectedLowEnergyObservable
                                      framework.onShellAmplitudeObservable ∧
                                    framework.AllSelectedPredictionsMatchTarget

/--
Author TeX eqs. (2)-(12) compose the dressed two-body input with the
cutoff-sensitive three-body equation and its running-force remedy. The
individually UV-finite diagrams are not confused with a cutoff-independent
three-body sum.
-/
theorem
    dressed_two_body_cutoff_obstruction_realizes_composed_renormalized_prediction
    (framework : ThreeBodyRenormalizationFramework T)
    (running : framework.EstablishedRunningCounterterm)
    (onShellSelected :
      framework.selectedLowEnergyObservable
        framework.onShellAmplitudeObservable)
    (matching : framework.AllSelectedPredictionsMatchTarget) :
    framework.selectedResummedRenormalizationHandoff
      |>.NonvacuousResummationGroundedRenormalizedPredictionAt := by
  have prediction :=
    framework.running_counterterm_exhibits_nonvacuous_shared_renormalized_prediction
      running onShellSelected matching
  rcases running with
    ⟨⟨resummed, threeBodyEquation, _pairwiseOnly, individualUVFinite,
        _window, _asymptotic, _roots, _exponent, _phase,
        _nonunique, cutoffSensitive, _finiteLoopBlind⟩,
      _leadingForce, oneParameter, _phaseChange, _locked,
      _agreement, _formula, runningForce, _equationH⟩
  rcases resummed with
    ⟨largeSetup, finiteInadequate, resummationRequired,
      dressedPropagator, recoveredAmplitude⟩
  have calculation : framework.LargeLengthResummationCalculation :=
    ⟨fun _ => ⟨finiteInadequate, resummationRequired⟩,
      fun _ _ => dressedPropagator,
      fun _ => recoveredAmplitude.2.2.1⟩
  have resummation :=
    framework.large_length_two_body_sector_exhibits_nonvacuous_shared_resummation
      largeSetup calculation
  apply
    framework.selectedResummedRenormalizationHandoff
      |>.resummation_handoff_and_renormalized_prediction_realize_composition
        resummation _ prediction
  refine ⟨?_, ?_⟩
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, onShellSelected⟩
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, onShellSelected,
        dressedPropagator, recoveredAmplitude, threeBodyEquation,
        individualUVFinite, cutoffSensitive, oneParameter, runningForce⟩

/--
The opening dressed-dibaryon derivation, three-body renormalization route,
and joining cutoff-obstruction argument remain independently visible. The
third source explicitly preserves the UV-finite individual diagrams, their
cutoff-sensitive sum, the single running counterterm, and the literal
equation-(12) limit-cycle law.
-/
theorem
    dressed_two_body_cutoff_obstruction_realizes_source_sensitive_renormalized_prediction
    (framework : ThreeBodyRenormalizationFramework T)
    (running : framework.EstablishedRunningCounterterm)
    (onShellSelected :
      framework.selectedLowEnergyObservable
        framework.onShellAmplitudeObservable)
    (matching : framework.AllSelectedPredictionsMatchTarget) :
    framework.selectedResummedRenormalizationHandoff
      |>.SourceSensitiveResummationGroundedRenormalizedPredictionAt
        framework.toLargeScatteringLengthResummationContext
        framework.toRenormalizedPredictionContext
        .dressedDibaryonSelfEnergyAndEffectiveRangeRecovery
        framework.BHvKLargeLengthResummationDerivationObtains
        .runningCountertermOnShellSelectionAndAllScaleMatching
        framework.bhvkRenormalizedPredictionDerivationObtains
        .dressedTwoBosonInputCutoffSensitiveThreeBodyEquationAndRunningForce
        framework.bhvkResummedPredictionHandoffDerivationObtains := by
  have composed :=
    framework
      |>.dressed_two_body_cutoff_obstruction_realizes_composed_renormalized_prediction
        running onShellSelected matching
  have runningSource := running
  rcases runningSource with
    ⟨⟨resummed, threeBodyEquation, _pairwiseOnly, individualUVFinite,
        _window, _asymptotic, _roots, _exponent, _phase,
        _nonunique, cutoffSensitive, _finiteLoopBlind⟩,
      _leadingForce, oneParameter, _phaseChange, _locked,
      _agreement, formulaMatching, runningForce, equationH⟩
  rcases resummed with
    ⟨largeSetup, finiteInadequate, resummationRequired,
      dressedPropagator, recoveredAmplitude⟩
  have requirement : framework.ResummationRequirementCalculation :=
    fun _ => ⟨finiteInadequate, resummationRequired⟩
  have dressed : framework.DressedPropagatorCalculation :=
    fun _ _ => dressedPropagator
  have recovery : framework.EffectiveRangeRecoveryCalculation :=
    fun _ => recoveredAmplitude.2.2.1
  have resummationSource :
      framework.BHvKLargeLengthResummationDerivationObtains
        .dressedDibaryonSelfEnergyAndEffectiveRangeRecovery :=
    ⟨largeSetup, requirement, dressed, recovery⟩
  exact
    framework.selectedResummedRenormalizationHandoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_resummed_prediction_composition
        framework.toLargeScatteringLengthResummationContext
        framework.toRenormalizedPredictionContext
        BHvKLargeLengthResummationDerivation.dressedDibaryonSelfEnergyAndEffectiveRangeRecovery
        framework.BHvKLargeLengthResummationDerivationObtains
        BHvKRenormalizedPredictionDerivation.runningCountertermOnShellSelectionAndAllScaleMatching
        framework.bhvkRenormalizedPredictionDerivationObtains
        BHvKResummedPredictionHandoffDerivation.dressedTwoBosonInputCutoffSensitiveThreeBodyEquationAndRunningForce
        framework.bhvkResummedPredictionHandoffDerivationObtains
        composed framework.large_length_resummation_model_retains_paper_semantics
        framework.running_counterterm_renormalization_model_retains_paper_semantics
        (framework
          |>.dressed_dibaryon_source_inputs_realize_source_structural_large_length_resummation_explanation
            resummationSource)
        (framework
          |>.running_counterterm_on_shell_selection_and_all_scale_matching_realize_source_structural_renormalized_prediction_explanation
            running onShellSelected matching)
        ⟨largeSetup, requirement, dressed, recovery, dressedPropagator,
          recoveredAmplitude, threeBodyEquation, individualUVFinite,
          cutoffSensitive, oneParameter, formulaMatching, runningForce,
          equationH, running, onShellSelected, matching⟩

/--
The paper's target value supplies the physical outcome relation, while a
cutoff-indexed calculation describes the selected system only when the
paper's explicit p/Lambda representation predicate holds throughout the
selected low-energy sector.
-/
def toAmplitudeEmpiricalInterpretation
    (framework : ThreeBodyRenormalizationFramework T) :
    RenormalizedPredictionInterpretation
      (ThreeBodyPredictionSystem T)
        Unit T.Cutoff T.Regime T.Observable T.PredictionValue where
  targetDescribes := fun _ system regime =>
    system = framework.selectedThreeBodyPredictionSystem /\
      regime = framework.lowEnergyRegime /\
        ∀ cutoff observable,
          framework.selectedLowEnergyObservable observable →
            framework.predictionRepresentsAmplitudeUpToCutoffCorrectionsAt
              cutoff observable regime
  effectiveDescribes := fun cutoff system regime =>
    system = framework.selectedThreeBodyPredictionSystem /\
      regime = framework.lowEnergyRegime /\
        ∀ observable,
          framework.selectedLowEnergyObservable observable →
            framework.predictionRepresentsAmplitudeUpToCutoffCorrectionsAt
              cutoff observable regime
  physicalObtains := fun _ observable value =>
    value = framework.targetPredictionValue observable

inductive ThreeBodyRenormalizationTheory where
  | leadingOrderShortRangeThreeBodyEFT

inductive ThreeBodyRenormalizationWorld where
  | selectedLowEnergyThreeBodySystem

def toRenormalizedPredictionTheoryModelInterpretation
    (framework : ThreeBodyRenormalizationFramework T) :
    RenormalizedPredictionTheoryModelInterpretation
      ThreeBodyRenormalizationTheory ThreeBodyRenormalizationWorld
      (ThreeBodyPredictionSystem T)
        Unit T.Cutoff T.Cutoff T.Regime T.Observable T.PredictionValue
        (T.Coupling → T.ParameterValue) where
  empiricalInterpretation := framework.toAmplitudeEmpiricalInterpretation
  theoryUsesRenormalizedPredictionModel := fun theory model =>
    theory = .leadingOrderShortRangeThreeBodyEFT ∧
      model = framework.runningCountertermRenormalizationModel ∧
        ∀ cutoff observable,
          framework.selectedLowEnergyObservable observable →
            framework.predictionRepresentsAmplitudeUpToCutoffCorrectionsAt
              cutoff observable framework.lowEnergyRegime
  renormalizedPredictionModelRepresentsWorld := fun model world =>
    model = framework.runningCountertermRenormalizationModel ∧
      world = .selectedLowEnergyThreeBodySystem ∧
        ∀ cutoff observable,
          framework.selectedLowEnergyObservable observable →
            framework.predictionRepresentsAmplitudeUpToCutoffCorrectionsAt
              cutoff observable framework.lowEnergyRegime
  theoryClaim := fun _ model claim =>
    framework.toRenormalizedPredictionContext
      |>.RenormalizedPredictionClaimHoldsAt
        framework.toAmplitudeEmpiricalInterpretation model claim
  physicalClaim := fun _ model claim =>
    framework.toRenormalizedPredictionContext
      |>.RenormalizedPredictionClaimHoldsAt
        framework.toAmplitudeEmpiricalInterpretation model claim

theorem cutoff_independent_predictions_make_shared_empirical_grounding_route_applicable
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions) :
    framework.toRenormalizedPredictionContext
      |>.EmpiricalGroundingRouteApplicableAt
        framework.toAmplitudeEmpiricalInterpretation
        framework.runningCountertermRenormalizationModel := by
  apply
    framework.toRenormalizedPredictionContext
      |>.setup_target_adequacy_and_effective_representation_make_empirical_route_applicable
        framework.toAmplitudeEmpiricalInterpretation
  · exact
      framework
        |>.running_counterterm_inputs_select_shared_renormalized_prediction_setup
  · refine ⟨?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, fun cutoff observable selected =>
          renormalized.2.2.2 cutoff observable selected⟩
    · exact
        ⟨framework.onShellAmplitudeObservable,
          framework.targetPredictionValue framework.onShellAmplitudeObservable,
          renormalized.2.1, rfl, rfl⟩
    · intro observable inSector observableIn value
      rfl
  · intro cutoff
    exact
      ⟨rfl, rfl, fun observable selected =>
        renormalized.2.2.2 cutoff observable selected⟩

theorem running_counterterm_establishes_empirically_grounded_renormalized_prediction
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions) :
    framework.toRenormalizedPredictionContext
      |>.EmpiricallyGroundedRenormalizedPredictionAt
        framework.toAmplitudeEmpiricalInterpretation
        framework.runningCountertermRenormalizationModel :=
  framework.toRenormalizedPredictionContext
    |>.applicable_routes_establish_empirically_grounded_prediction
      framework.toAmplitudeEmpiricalInterpretation
      (framework
        |>.running_counterterm_inputs_make_shared_renormalization_route_applicable
          renormalized.1 renormalized.2.1 renormalized.2.2.1)
      (framework
        |>.cutoff_independent_predictions_make_shared_empirical_grounding_route_applicable
          renormalized)

theorem running_counterterm_realizes_every_shared_renormalized_prediction_claim
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions) :
    ∀ claim,
      framework.toRenormalizedPredictionContext
        |>.RenormalizedPredictionClaimHoldsAt
          framework.toAmplitudeEmpiricalInterpretation
          framework.runningCountertermRenormalizationModel
          claim :=
  framework.toRenormalizedPredictionContext
    |>.empirically_grounded_prediction_realizes_every_shared_claim
      framework.toAmplitudeEmpiricalInterpretation
      (framework
        |>.running_counterterm_establishes_empirically_grounded_renormalized_prediction
          renormalized)

theorem three_body_prediction_model_inputs_establish_theory_model_grounding
    (framework : ThreeBodyRenormalizationFramework T)
    (representation :
      ∀ cutoff observable,
        framework.selectedLowEnergyObservable observable →
          framework.predictionRepresentsAmplitudeUpToCutoffCorrectionsAt
            cutoff observable framework.lowEnergyRegime) :
    framework.toRenormalizedPredictionContext
      |>.TheoryModelGroundingAt
        framework.toRenormalizedPredictionTheoryModelInterpretation
        .leadingOrderShortRangeThreeBodyEFT
        .selectedLowEnergyThreeBodySystem
        framework.runningCountertermRenormalizationModel := by
  let interpretation :=
    framework.toRenormalizedPredictionTheoryModelInterpretation
  let model := framework.runningCountertermRenormalizationModel
  have theoryUse :
      interpretation.theoryUsesRenormalizedPredictionModel
        .leadingOrderShortRangeThreeBodyEFT model :=
    ⟨rfl, rfl, representation⟩
  have worldRepresentation :
      interpretation.renormalizedPredictionModelRepresentsWorld
        model .selectedLowEnergyThreeBodySystem :=
    ⟨rfl, rfl, representation⟩
  apply
    framework.toRenormalizedPredictionContext
      |>.theory_model_inputs_establish_grounding
        interpretation
        .leadingOrderShortRangeThreeBodyEFT
        .selectedLowEnergyThreeBodySystem
        model
  · exact
      framework
        |>.running_counterterm_inputs_select_shared_renormalized_prediction_setup
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem running_counterterm_establishes_theory_model_grounded_prediction
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions) :
    framework.toRenormalizedPredictionContext
      |>.TheoryModelGroundedRenormalizedPredictionAt
        framework.toRenormalizedPredictionTheoryModelInterpretation
        .leadingOrderShortRangeThreeBodyEFT
        .selectedLowEnergyThreeBodySystem
        framework.runningCountertermRenormalizationModel :=
  framework.toRenormalizedPredictionContext
    |>.empirically_grounded_prediction_and_theory_model_grounding_establish_grounded_prediction
      (framework
        |>.running_counterterm_establishes_empirically_grounded_renormalized_prediction
          renormalized)
      (framework
        |>.three_body_prediction_model_inputs_establish_theory_model_grounding
          renormalized.2.2.2)

theorem grounded_running_counterterm_transfers_every_shared_claim
    (framework : ThreeBodyRenormalizationFramework T)
    (grounded :
      framework.toRenormalizedPredictionContext
        |>.TheoryModelGroundedRenormalizedPredictionAt
          framework.toRenormalizedPredictionTheoryModelInterpretation
          .leadingOrderShortRangeThreeBodyEFT
          .selectedLowEnergyThreeBodySystem
          framework.runningCountertermRenormalizationModel) :
    ∀ claim,
      (framework.toRenormalizedPredictionContext
        |>.toTheoryModelContext
          framework.toRenormalizedPredictionTheoryModelInterpretation
        |>.theoryEntails
          (framework.toRenormalizedPredictionContext
            |>.renormalizedPredictionTheoryAt
              ThreeBodyRenormalizationTheory.leadingOrderShortRangeThreeBodyEFT
              framework.runningCountertermRenormalizationModel)
          claim ()) ∧
        (framework.toRenormalizedPredictionContext
          |>.toTheoryModelContext
            framework.toRenormalizedPredictionTheoryModelInterpretation
          |>.trueIn
            (framework.toRenormalizedPredictionContext
              |>.renormalizedPredictionWorldAt
                ThreeBodyRenormalizationWorld.selectedLowEnergyThreeBodySystem
                framework.runningCountertermRenormalizationModel)
            claim ()) :=
  framework.toRenormalizedPredictionContext
    |>.theory_model_grounded_prediction_transfers_all_claims grounded

/--
After one three-body datum fixes the running parameter, the calculation
identifies the energy dependence as outside that calibration, requires no
second three-body datum, and predicts it. The separate effective-range result
is retained as a stronger paper-local output.
-/
def DatumFixesRunningParameterAndScale
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.datumFixesRunningParameter
      framework.renormalizationDatum framework.threeBodyForce ∧
    framework.datumFixesLimitCycleScale
        framework.renormalizationDatum framework.selectedLimitCycleScale ∧
      framework.SelectedOriginalOneDatumCalibrationFormulaAt

theorem fitted_datum_retains_selected_limit_cycle_scale
    (framework : ThreeBodyRenormalizationFramework T)
    (datum : framework.DatumFixesRunningParameterAndScale) :
    framework.datumFixesLimitCycleScale
      framework.renormalizationDatum framework.selectedLimitCycleScale :=
  datum.2.1

def OneDatumPredictionCalculation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.EstablishedCutoffIndependentPredictions →
    framework.DatumFixesRunningParameterAndScale →
      framework.energyDependenceOutsideCalibrationAt
          framework.renormalizationDatum
            framework.energyDependenceObservable framework.lowEnergyRegime ∧
        framework.noAdditionalThreeBodyDatumRequiredAt
            framework.renormalizationDatum
              framework.energyDependenceObservable
                framework.lowEnergyRegime ∧
          framework.energyDependencePredictedFromDatumAt
              framework.renormalizationDatum
                framework.energyDependenceObservable
                  framework.lowEnergyRegime ∧
            framework.phaseShiftPredictionCutoffInsensitiveAt
                framework.energyDependenceObservable
                  framework.lowEnergyRegime ∧
              framework.effectiveRangePredictionObtainedAt
                  framework.effectiveRangeObservable framework.lowEnergyRegime ∧
                framework.SelectedOriginalEffectiveRangePredictionFormulaAt

def NumericalRunningCheck
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.EstablishedRunningCounterterm →
    framework.numericalRunningAgreesWithFormulaAt
      framework.threeBodyForce framework.lowEnergyRegime

theorem one_three_body_datum_leaves_energy_dependence_predictive
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation)
    (numerical : framework.NumericalRunningCheck) :
    framework.energyDependenceOutsideCalibrationAt
        framework.renormalizationDatum
          framework.energyDependenceObservable framework.lowEnergyRegime ∧
      framework.noAdditionalThreeBodyDatumRequiredAt
          framework.renormalizationDatum
            framework.energyDependenceObservable
              framework.lowEnergyRegime ∧
        framework.energyDependencePredictedFromDatumAt
            framework.renormalizationDatum
              framework.energyDependenceObservable
                framework.lowEnergyRegime ∧
          framework.phaseShiftPredictionCutoffInsensitiveAt
              framework.energyDependenceObservable
                framework.lowEnergyRegime ∧
            framework.effectiveRangePredictionObtainedAt
                framework.effectiveRangeObservable
                  framework.lowEnergyRegime ∧
              framework.SelectedOriginalEffectiveRangePredictionFormulaAt ∧
                framework.numericalRunningAgreesWithFormulaAt
                  framework.threeBodyForce framework.lowEnergyRegime := by
  have predicted := prediction renormalized datum
  exact
    ⟨predicted.1, predicted.2.1, predicted.2.2.1,
      predicted.2.2.2.1, predicted.2.2.2.2.1,
      predicted.2.2.2.2.2,
      numerical renormalized.1⟩

theorem one_datum_prediction_retains_distinct_source_calibration_and_range
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation) :
    framework.originalFewBodySourceReadout.fittedThreeBodyDatumCount = 1 ∧
      framework.datumRealValueAt framework.renormalizationDatum =
          (39 / 25 : Real) * framework.twoBodyScatteringLengthRealValue ∧
        framework.observableRealValueAt framework.effectiveRangeObservable =
          (57 / 100 : Real) * framework.twoBodyScatteringLengthRealValue := by
  obtain ⟨calibration, length, datumValue⟩ := datum.2.2
  obtain ⟨datumCount, calibratedValue⟩ := calibration
  obtain ⟨range, rangeValue⟩ :=
    (prediction renormalized datum).2.2.2.2.2
  refine ⟨datumCount, ?_, ?_⟩
  · rw [← datumValue, calibratedValue, length]
  · rw [← rangeValue, range, length]

def toPostCalibrationPredictionContext
    (framework : ThreeBodyRenormalizationFramework T) :
    PostCalibrationPredictionContext
      T.Coupling T.Datum T.Observable T.Regime where
  selectedDescription := framework.threeBodyForce
  selectedCalibration := framework.renormalizationDatum
  selectedTarget := framework.energyDependenceObservable
  selectedRegime := framework.lowEnergyRegime
  descriptionValidAt := fun coupling regime =>
    framework.shortRangeThreeBodySystemAt regime ∧
      framework.couplingIsLeadingOrderAt coupling regime ∧
        framework.couplingIsOneParameterCountertermAt coupling regime
  calibrationFixesSelectedInputAt := fun datum coupling _regime =>
    framework.datumFixesRunningParameter datum coupling
  targetOutsideCalibrationAt := fun datum _coupling target regime =>
    framework.energyDependenceOutsideCalibrationAt datum target regime
  noAdditionalCalibrationRequiredAt :=
    fun datum _coupling target regime =>
      framework.noAdditionalThreeBodyDatumRequiredAt datum target regime
  targetPredictedAt := fun _coupling datum target regime =>
    framework.energyDependencePredictedFromDatumAt datum target regime ∧
      framework.phaseShiftPredictionCutoffInsensitiveAt target regime

def postCalibrationPredictionModel
    (framework : ThreeBodyRenormalizationFramework T) :
    PostCalibrationPredictionModel
      T.Coupling T.Datum T.Observable T.Regime :=
  framework.toPostCalibrationPredictionContext.selectedModel

theorem post_calibration_prediction_model_retains_paper_semantics
    (framework : ThreeBodyRenormalizationFramework T) :
    framework.toPostCalibrationPredictionContext
      |>.SelectedPostCalibrationPredictionSemanticsAt
        framework.postCalibrationPredictionModel :=
  rfl

def toPostCalibrationPredictionInterpretation
    (framework : ThreeBodyRenormalizationFramework T) :
    PostCalibrationPredictionInterpretation
      ThreeBodyRenormalizationTheory ThreeBodyRenormalizationWorld
      T.Coupling T.Datum T.Observable T.Regime where
  theoryUsesPredictionModel := fun theory model =>
    theory = .leadingOrderShortRangeThreeBodyEFT ∧
      model = framework.postCalibrationPredictionModel ∧
        (framework.toPostCalibrationPredictionContext).descriptionValidAt
          model.description model.regime
  predictionModelRepresentsWorld := fun model world =>
    world = .selectedLowEnergyThreeBodySystem ∧
      model = framework.postCalibrationPredictionModel ∧
        (framework.toPostCalibrationPredictionContext).descriptionValidAt
          model.description model.regime
  theoryClaim := fun _ model claim =>
    framework.toPostCalibrationPredictionContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toPostCalibrationPredictionContext.ClaimHoldsAt model claim

theorem one_datum_inputs_realize_shared_post_calibration_setup
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation) :
    framework.toPostCalibrationPredictionContext
      |>.PredictionSetupAt
        framework.postCalibrationPredictionModel := by
  have predicted := prediction renormalized datum
  exact
    ⟨⟨renormalized.1.1.1.1.1,
        renormalized.1.2.1, renormalized.1.2.2.1⟩,
      datum.1, predicted.1, predicted.2.1⟩

theorem one_datum_calculation_realizes_shared_target_prediction
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation) :
    framework.toPostCalibrationPredictionContext
      |>.TargetPredictionCalculationAt
        framework.postCalibrationPredictionModel := by
  intro _setup
  have predicted := prediction renormalized datum
  exact ⟨predicted.2.2.1, predicted.2.2.2.1⟩

theorem one_datum_inputs_make_shared_post_calibration_route_applicable
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation) :
    framework.toPostCalibrationPredictionContext
      |>.PostCalibrationPredictionRouteApplicableAt
        framework.postCalibrationPredictionModel :=
  framework.toPostCalibrationPredictionContext
    |>.setup_and_calculation_make_route_applicable
      framework.post_calibration_prediction_model_retains_paper_semantics
      (framework
        |>.one_datum_inputs_realize_shared_post_calibration_setup
          renormalized datum prediction)
      (framework
        |>.one_datum_calculation_realizes_shared_target_prediction
          renormalized datum prediction)

theorem one_datum_prediction_realizes_shared_post_calibration_prediction
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation) :
    framework.toPostCalibrationPredictionContext
      |>.EstablishedPostCalibrationPredictionAt
        framework.postCalibrationPredictionModel := by
  exact
    framework.toPostCalibrationPredictionContext
      |>.applicable_route_establishes_post_calibration_prediction
        (framework
          |>.one_datum_inputs_make_shared_post_calibration_route_applicable
            renormalized datum prediction)

/--
The selected one-datum route directly realizes the shared post-calibration
prediction at its named model: the leading short-range three-body force,
fitted datum, excluded energy-dependence target, no-second-datum claim, and
cutoff-insensitive prediction hold together.

Primary-source anchors: arXiv v2 pp. 3-4, where Lambda-star is fixed by one
experimental datum, the energy dependence is then predicted, and Fig. 4 plus
the effective-range statement exhibit the cutoff-insensitive output.
-/
theorem one_datum_prediction_exhibits_nonvacuous_shared_post_calibration_prediction
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation) :
    framework.postCalibrationPredictionModel
      |>.NonvacuousPostCalibrationPredictionAt :=
  framework.toPostCalibrationPredictionContext
    |>.established_prediction_exhibits_nonvacuous_post_calibration_route
      (framework
        |>.one_datum_prediction_realizes_shared_post_calibration_prediction
          renormalized datum prediction)

/--
The raw one-datum route structurally explains the selected shared energy-
dependence prediction without consuming the established endpoint.
-/
theorem
    one_datum_inputs_realize_structural_post_calibration_prediction_explanation
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation) :
    framework.toPostCalibrationPredictionContext
      |>.DirectStructuralPostCalibrationPredictionExplanationAt
        framework.postCalibrationPredictionModel :=
  framework.toPostCalibrationPredictionContext
    |>.applicable_route_realizes_structural_post_calibration_prediction_explanation
      (framework
        |>.one_datum_inputs_make_shared_post_calibration_route_applicable
          renormalized datum prediction)

/-!
BHvK's source-sensitive relation preserves the route in arXiv v2 pp. 3-4:
the running counterterm yields cutoff-independent low-momentum predictions,
one experimental datum fixes the running parameter and limit-cycle scale,
and the remaining energy dependence is predicted without a second datum and
is checked to be cutoff insensitive. It stores no shared established
prediction.
-/
def bhvkPostCalibrationPredictionDerivationObtains
    (framework : ThreeBodyRenormalizationFramework T) :
    BHvKPostCalibrationPredictionDerivation → Prop
  | .oneDatumLimitCycleScaleAndCutoffInsensitiveEnergyDependence =>
      framework.EstablishedCutoffIndependentPredictions ∧
        framework.DatumFixesRunningParameterAndScale ∧
          framework.OneDatumPredictionCalculation

/--
BHvK's typed source derivation reconstructs the raw shared route rather than
storing an established post-calibration prediction.
-/
theorem
    bhvk_post_calibration_source_derivation_makes_shared_route_applicable
    (framework : ThreeBodyRenormalizationFramework T)
    (source :
      framework.bhvkPostCalibrationPredictionDerivationObtains
        .oneDatumLimitCycleScaleAndCutoffInsensitiveEnergyDependence) :
    framework.toPostCalibrationPredictionContext
      |>.PostCalibrationPredictionRouteApplicableAt
        framework.postCalibrationPredictionModel := by
  rcases source with ⟨renormalized, datum, prediction⟩
  exact
    framework.one_datum_inputs_make_shared_post_calibration_route_applicable
      renormalized datum prediction

/--
The original one-datum limit-cycle-scale and energy-dependence route realizes
the source-sensitive shared explanation without consuming the established
endpoint or ordinary explanation.
-/
theorem
    one_datum_limit_cycle_scale_and_cutoff_insensitive_energy_dependence_realize_source_structural_post_calibration_prediction_explanation
    (framework : ThreeBodyRenormalizationFramework T)
    (source :
      framework.bhvkPostCalibrationPredictionDerivationObtains
        .oneDatumLimitCycleScaleAndCutoffInsensitiveEnergyDependence) :
    framework.toPostCalibrationPredictionContext
      |>.DirectSourceStructuralPostCalibrationPredictionExplanationAt
        framework.postCalibrationPredictionModel
        BHvKPostCalibrationPredictionDerivation.oneDatumLimitCycleScaleAndCutoffInsensitiveEnergyDependence
        framework.bhvkPostCalibrationPredictionDerivationObtains :=
  framework.toPostCalibrationPredictionContext
    |>.source_derivation_and_applicable_route_realize_source_structural_post_calibration_prediction_explanation
      .oneDatumLimitCycleScaleAndCutoffInsensitiveEnergyDependence
      framework.bhvkPostCalibrationPredictionDerivationObtains
      source
      (framework
        |>.bhvk_post_calibration_source_derivation_makes_shared_route_applicable
          source)

/-- The one-datum target forms an active neutral prediction sector. -/
theorem one_datum_prediction_realizes_active_prediction_sector
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation) :
    framework.postCalibrationPredictionModel
      |>.DirectActivePostCalibrationPredictionAt :=
  framework.toPostCalibrationPredictionContext
    |>.established_prediction_realizes_active_prediction_sector
      (framework
        |>.one_datum_prediction_realizes_shared_post_calibration_prediction
          renormalized datum prediction)

/--
The v2 abstract and opening EFT setup select a low-energy short-range
three-body system and one leading counterterm before that counterterm is fit
or the energy dependence is predicted. Those three description-validity facts
ground the model independently of the one-datum prediction route.
-/
theorem three_body_model_inputs_establish_theory_model_grounding
    (framework : ThreeBodyRenormalizationFramework T)
    (shortRange :
      framework.shortRangeThreeBodySystemAt framework.lowEnergyRegime)
    (leadingOrder :
      framework.couplingIsLeadingOrderAt
        framework.threeBodyForce framework.lowEnergyRegime)
    (oneParameter :
      framework.couplingIsOneParameterCountertermAt
        framework.threeBodyForce framework.lowEnergyRegime) :
    framework.toPostCalibrationPredictionContext
      |>.TheoryModelGroundingAt
        framework.toPostCalibrationPredictionInterpretation
        .leadingOrderShortRangeThreeBodyEFT
        .selectedLowEnergyThreeBodySystem
        framework.postCalibrationPredictionModel := by
  have valid :
      framework.toPostCalibrationPredictionContext.descriptionValidAt
        framework.postCalibrationPredictionModel.description
          framework.postCalibrationPredictionModel.regime :=
    ⟨shortRange, leadingOrder, oneParameter⟩
  have theoryUse :
      framework.toPostCalibrationPredictionInterpretation
        |>.theoryUsesPredictionModel
          .leadingOrderShortRangeThreeBodyEFT
            framework.postCalibrationPredictionModel :=
    ⟨rfl, rfl, valid⟩
  have worldRepresentation :
      framework.toPostCalibrationPredictionInterpretation
        |>.predictionModelRepresentsWorld
          framework.postCalibrationPredictionModel
            .selectedLowEnergyThreeBodySystem :=
    ⟨rfl, rfl, valid⟩
  apply
    framework.toPostCalibrationPredictionContext
      |>.theory_model_inputs_establish_grounding
  · exact
      ⟨framework.post_calibration_prediction_model_retains_paper_semantics,
        valid⟩
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem one_datum_prediction_establishes_grounded_shared_prediction
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation) :
    framework.toPostCalibrationPredictionContext
      |>.TheoryModelGroundedPostCalibrationPredictionAt
        framework.toPostCalibrationPredictionInterpretation
        .leadingOrderShortRangeThreeBodyEFT
        .selectedLowEnergyThreeBodySystem
        framework.postCalibrationPredictionModel := by
  have established :=
    framework
      |>.one_datum_prediction_realizes_shared_post_calibration_prediction
        renormalized datum prediction
  exact
    framework.toPostCalibrationPredictionContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toPostCalibrationPredictionInterpretation
        established
        (framework
          |>.three_body_model_inputs_establish_theory_model_grounding
            renormalized.1.1.1.1.1
            renormalized.1.2.1
            renormalized.1.2.2.1)

theorem grounded_one_datum_prediction_transfers_every_shared_claim
    (framework : ThreeBodyRenormalizationFramework T)
    (grounded :
      framework.toPostCalibrationPredictionContext
        |>.TheoryModelGroundedPostCalibrationPredictionAt
          framework.toPostCalibrationPredictionInterpretation
          .leadingOrderShortRangeThreeBodyEFT
          .selectedLowEnergyThreeBodySystem
          framework.postCalibrationPredictionModel) :
    ∀ claim,
      (framework.toPostCalibrationPredictionContext
        |>.toTheoryModelContext
          framework.toPostCalibrationPredictionInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.PostCalibrationPredictionContext.predictionTheoryAt
            ThreeBodyRenormalizationTheory.leadingOrderShortRangeThreeBodyEFT
            framework.postCalibrationPredictionModel)
          claim ()) ∧
        (framework.toPostCalibrationPredictionContext
          |>.toTheoryModelContext
            framework.toPostCalibrationPredictionInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.PostCalibrationPredictionContext.predictionWorldAt
              ThreeBodyRenormalizationWorld.selectedLowEnergyThreeBodySystem
              framework.postCalibrationPredictionModel)
            claim ()) :=
  framework.toPostCalibrationPredictionContext
    |>.grounded_prediction_transfers_all_claims_to_theory_and_world grounded

/--
The same running force renormalizes the homogeneous bound-state equation.
Only the shallow state is asserted to lie unequivocally inside the EFT.
-/
def BoundStateCalculation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.EstablishedCutoffIndependentPredictions →
    framework.homogeneousBoundStateEquationUsesSameRunningAt
        framework.shallowBoundState framework.threeBodyForce
          framework.lowEnergyRegime ∧
      framework.boundStateWithinEFTAt
          framework.shallowBoundState framework.lowEnergyRegime ∧
        framework.bindingEnergyCutoffIndependentAt
            framework.shallowBoundState
              framework.shallowBindingEnergyObservable
                framework.lowEnergyRegime ∧
          ¬framework.deeperBoundStatesUnequivocallyWithinEFTAt
              framework.lowEnergyRegime ∧
            framework.SelectedOriginalShallowBoundStateFormulaAt

def EstablishedQualifiedBoundStateResult
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.homogeneousBoundStateEquationUsesSameRunningAt
      framework.shallowBoundState framework.threeBodyForce
        framework.lowEnergyRegime ∧
    framework.boundStateWithinEFTAt
        framework.shallowBoundState framework.lowEnergyRegime ∧
      framework.bindingEnergyCutoffIndependentAt
          framework.shallowBoundState
            framework.shallowBindingEnergyObservable
              framework.lowEnergyRegime ∧
        ¬framework.deeperBoundStatesUnequivocallyWithinEFTAt
            framework.lowEnergyRegime ∧
          framework.SelectedOriginalShallowBoundStateFormulaAt

def FermionicEquationSimilarity
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.fermionicThreeBodyIntegralEquationsSimilarAt
    framework.lowEnergyRegime

theorem shallow_bound_state_retains_qualified_eft_scope
    (framework : ThreeBodyRenormalizationFramework T)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (calculation : framework.BoundStateCalculation) :
    framework.EstablishedQualifiedBoundStateResult :=
  calculation renormalized

theorem shallow_bound_state_retains_original_binding_formula_and_scope
    (framework : ThreeBodyRenormalizationFramework T)
    (bound : framework.EstablishedQualifiedBoundStateResult) :
    framework.observableRealValueAt framework.shallowBindingEnergyObservable =
        (3 / 2 : Real) /
          (framework.originalFewBodySourceReadout.particleMassValue *
            framework.originalFewBodySourceReadout.twoBodyScatteringLengthValue ^ 2) ∧
      framework.originalFewBodySourceReadout.controlledShallowBoundStateCount =
          1 ∧
        framework.originalFewBodySourceReadout.controlledShallowBoundStateCount <
          framework.originalFewBodySourceReadout.candidateBoundStateCount := by
  obtain ⟨_, _, _, _, original⟩ := bound
  obtain ⟨formula, observable⟩ := original
  obtain ⟨binding, controlled, incomplete⟩ := formula
  exact ⟨observable.symm.trans binding, controlled, incomplete⟩

/-- Assembling the separate asymptotic, fitted-datum, prediction,
shallow-bound-state, and helium routes reconstructs the complete original
source formula without moving later physical outputs into earlier stages. -/
theorem independent_nuclear_routes_reconstruct_complete_original_source_formula
    (framework : ThreeBodyRenormalizationFramework T)
    (obstruction : framework.EstablishedThreeBodyCutoffObstruction)
    (renormalized : framework.EstablishedCutoffIndependentPredictions)
    (datum : framework.DatumFixesRunningParameterAndScale)
    (prediction : framework.OneDatumPredictionCalculation)
    (bound : framework.EstablishedQualifiedBoundStateResult)
    (helium : framework.HeliumApplicationInput) :
    framework.originalFewBodySourceReadout.SourceFormulaAt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, channel⟩ := obstruction
  obtain ⟨domain, threshold, statistics, pair, _⟩ := channel
  have calibration := datum.2.2.1
  have range := (prediction renormalized datum).2.2.2.2.2.1
  have binding := bound.2.2.2.2.1
  exact ⟨domain, threshold, statistics, pair, calibration, range, binding,
    helium.2⟩

/--
The helium input motivates the atom-dimer interpretation separately. The
triton extension uses the qualified shallow bound-state result together with
the similarity of the three-fermion integral equations.
-/
def NuclearAndMolecularScopeInterpretation
    (framework : ThreeBodyRenormalizationFramework T) : Prop :=
  framework.FermionicEquationSimilarity →
    framework.EstablishedQualifiedBoundStateResult →
      framework.tritonEstimateReasonableAt framework.lowEnergyRegime ∧
        framework.SelectedOriginalTritonQualificationAt

theorem shallow_bound_state_supports_only_qualified_triton_extension
    (framework : ThreeBodyRenormalizationFramework T)
    (similarity : framework.FermionicEquationSimilarity)
    (bound : framework.EstablishedQualifiedBoundStateResult)
    (interpretation : framework.NuclearAndMolecularScopeInterpretation) :
    framework.tritonEstimateReasonableAt framework.lowEnergyRegime ∧
      framework.SelectedOriginalTritonQualificationAt :=
  interpretation similarity bound

namespace Countermodels

structure MomentumWindowReadout where
  inverseScatteringLengthValue : Real
  onShellMomentumValue : Real
  cutoffValue : Real

def MomentumWindowReadout.AtInverseScatteringLengthOrder
    (readout : MomentumWindowReadout) : Prop :=
  0 < readout.inverseScatteringLengthValue ∧
    readout.onShellMomentumValue = readout.inverseScatteringLengthValue ∧
      readout.onShellMomentumValue < readout.cutoffValue

def MomentumWindowReadout.InIntermediateAsymptoticWindow
    (readout : MomentumWindowReadout) : Prop :=
  readout.inverseScatteringLengthValue < readout.onShellMomentumValue ∧
    readout.onShellMomentumValue < readout.cutoffValue

def inverseScaleWithoutAsymptoticWindow : MomentumWindowReadout where
  inverseScatteringLengthValue := 1
  onShellMomentumValue := 1
  cutoffValue := 10

theorem inverse_scattering_length_momentum_does_not_supply_asymptotic_window :
    inverseScaleWithoutAsymptoticWindow.AtInverseScatteringLengthOrder ∧
      ¬inverseScaleWithoutAsymptoticWindow.InIntermediateAsymptoticWindow := by
  norm_num [MomentumWindowReadout.AtInverseScatteringLengthOrder,
    MomentumWindowReadout.InIntermediateAsymptoticWindow,
    inverseScaleWithoutAsymptoticWindow]

structure TwoCutoffRunningReadout where
  lowMomentumValue : Real
  firstCutoffValue : Real
  secondCutoffValue : Real
  firstCountertermValue : Real
  secondCountertermValue : Real
  firstRunningFormulaValue : Real
  secondRunningFormulaValue : Real
  firstLowMomentumAmplitudeValue : Real
  secondLowMomentumAmplitudeValue : Real

def TwoCutoffRunningReadout.RunningFormulaMatching
    (readout : TwoCutoffRunningReadout) : Prop :=
  0 < readout.lowMomentumValue ∧
    readout.lowMomentumValue < readout.firstCutoffValue ∧
      readout.firstCutoffValue < readout.secondCutoffValue ∧
        readout.firstCountertermValue =
          readout.firstRunningFormulaValue ∧
          readout.secondCountertermValue =
            readout.secondRunningFormulaValue

def TwoCutoffRunningReadout.PhaseLockedTwoCutoffAgreement
    (readout : TwoCutoffRunningReadout) : Prop :=
  readout.firstLowMomentumAmplitudeValue =
    readout.secondLowMomentumAmplitudeValue

def formulaWithoutPhaseLock : TwoCutoffRunningReadout where
  lowMomentumValue := 1
  firstCutoffValue := 10
  secondCutoffValue := 20
  firstCountertermValue := -1
  secondCountertermValue := 1
  firstRunningFormulaValue := -1
  secondRunningFormulaValue := 1
  firstLowMomentumAmplitudeValue := 0
  secondLowMomentumAmplitudeValue := 1

theorem running_formula_matching_does_not_supply_phase_locked_two_cutoff_agreement :
    formulaWithoutPhaseLock.RunningFormulaMatching ∧
      ¬formulaWithoutPhaseLock.PhaseLockedTwoCutoffAgreement := by
  norm_num [TwoCutoffRunningReadout.RunningFormulaMatching,
    TwoCutoffRunningReadout.PhaseLockedTwoCutoffAgreement,
    formulaWithoutPhaseLock]

noncomputable def bedaqueCountertermWithoutPhaseLockReadout :
    PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout Unit Unit Unit Unit where
  system := ()
  pairwiseInput := ()
  observable := ()
  regime := ()
  twoBodyCalibrationResidualValue := 0
  shortDistanceScaleValue :=
    formulaWithoutPhaseLock.lowMomentumValue
  instabilityMagnitudeValue := 1
  pairwisePredictionResidualValue := 1
  candidateRemedyCount := 1
  finiteRangeRevisionCount := 0
  repulsiveInteractionRevisionCount := 0
  symmetryRevisionCount := 0
  runningCountertermCount := 1
  selectedRemedyCount := 1
  firstCutoffValue := formulaWithoutPhaseLock.firstCutoffValue
  secondCutoffValue := formulaWithoutPhaseLock.secondCutoffValue
  firstPredictionValue :=
    formulaWithoutPhaseLock.firstLowMomentumAmplitudeValue
  secondPredictionValue :=
    formulaWithoutPhaseLock.secondLowMomentumAmplitudeValue
  remedyResidualValue := 1

/--
Bedaque-Hammer-van Kolck's leading running counterterm can be selected and
match its running formula at two cutoffs without supplying the separate
phase-locking and low-momentum agreement needed to repair the prediction.
-/
theorem bedaque_realizes_shared_three_body_remedy_boundary :
    bedaqueCountertermWithoutPhaseLockReadout.HasCalibratedPairwiseObstructionAt ∧
      bedaqueCountertermWithoutPhaseLockReadout.HasUniqueSelectedRemedyAt ∧
        formulaWithoutPhaseLock.RunningFormulaMatching ∧
          ¬bedaqueCountertermWithoutPhaseLockReadout.HasRunningCountertermControlAt ∧
            ¬formulaWithoutPhaseLock.PhaseLockedTwoCutoffAgreement := by
  refine ⟨?_, ?_,
    running_formula_matching_does_not_supply_phase_locked_two_cutoff_agreement.1,
    ?_,
    running_formula_matching_does_not_supply_phase_locked_two_cutoff_agreement.2⟩
  · norm_num [PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout.HasCalibratedPairwiseObstructionAt,
      bedaqueCountertermWithoutPhaseLockReadout, formulaWithoutPhaseLock]
  · norm_num [PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout.HasUniqueSelectedRemedyAt,
      PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout.HasCandidateRemediesAt,
      PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout.HasCalibratedPairwiseObstructionAt,
      bedaqueCountertermWithoutPhaseLockReadout, formulaWithoutPhaseLock]
  · norm_num [PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout.HasRunningCountertermControlAt,
      bedaqueCountertermWithoutPhaseLockReadout, formulaWithoutPhaseLock]

structure ReducedEquationHModel where
  scalingExponentValue : Real
  cutoffValue : Real
  referenceScaleValue : Real
  runningFormulaValue : Real

noncomputable def reducedEquationHLogPhase
    (model : ReducedEquationHModel) : Real :=
  model.scalingExponentValue *
    Real.log (model.cutoffValue / model.referenceScaleValue)

noncomputable def reducedEquationHArctangentShift
    (model : ReducedEquationHModel) : Real :=
  Real.arctan (1 / model.scalingExponentValue)

noncomputable def reducedEquationHSineRatio
    (model : ReducedEquationHModel) : Real :=
  -Real.sin
      (reducedEquationHLogPhase model -
        reducedEquationHArctangentShift model) /
    Real.sin
      (reducedEquationHLogPhase model +
        reducedEquationHArctangentShift model)

def hasNamedRunningFormula (model : ReducedEquationHModel) : Prop :=
  0 < model.scalingExponentValue ∧
    0 < model.cutoffValue ∧
      0 < model.referenceScaleValue ∧
        Real.sin
            (reducedEquationHLogPhase model +
              reducedEquationHArctangentShift model) ≠ 0

def retainsEquationHSineRatio
    (model : ReducedEquationHModel) : Prop :=
  model.runningFormulaValue = reducedEquationHSineRatio model

def wrongEquationHModel : ReducedEquationHModel :=
  { scalingExponentValue := 1
    cutoffValue := 1
    referenceScaleValue := 1
    runningFormulaValue := 0 }

theorem named_running_formula_does_not_supply_equation_h_sine_ratio :
    hasNamedRunningFormula wrongEquationHModel ∧
      ¬retainsEquationHSineRatio wrongEquationHModel := by
  constructor
  · norm_num [hasNamedRunningFormula, reducedEquationHLogPhase,
      reducedEquationHArctangentShift, wrongEquationHModel,
      Real.arctan_one, Real.sin_pi_div_four]
  · intro equality
    norm_num [retainsEquationHSineRatio, reducedEquationHSineRatio,
      reducedEquationHLogPhase, reducedEquationHArctangentShift,
      wrongEquationHModel, Real.arctan_one, Real.sin_pi_div_four,
      Real.sin_neg] at equality

def bedaquePostCalibrationPredictionModel :
    PostCalibrationPredictionModel Unit Unit Unit Unit where
  description := ()
  calibration := ()
  target := ()
  regime := ()
  descriptionValidAt := fun _ _ => True
  calibrationFixesSelectedInputAt := fun _ _ _ => True
  targetOutsideCalibrationAt := fun _ _ _ _ => True
  noAdditionalCalibrationRequiredAt := fun _ _ _ _ => True
  targetPredictedAt := fun _ _ _ _ => True

noncomputable def bedaquePostCalibrationEmpiricalReadout :
    PostCalibrationEmpiricalBoundaryReadout Unit Unit Unit Unit where
  description := ()
  calibration := ()
  target := ()
  regime := ()
  calibrationResidualValue := 0
  targetCalculationResidualValue := 0
  predictedTargetValue := 57 / 100
  observedTargetValue := 1
  observationToleranceValue := 1 / 10
  truncationAllowanceValue := 1 / 10

/--
Bedaque-Hammer-van Kolck v2 pp. 3-4: one datum fixes `Lambda_star` and the
energy dependence (including the quoted effective range) is then predicted.
A possible independent target value can still lie outside the stated error
allowance; fitting one datum does not prove target agreement.
-/
theorem bedaque_realizes_shared_post_calibration_empirical_boundary :
    bedaquePostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt
        bedaquePostCalibrationEmpiricalReadout ∧
      bedaquePostCalibrationEmpiricalReadout.HasEmpiricalDisagreementAt ∧
        ¬bedaquePostCalibrationEmpiricalReadout.HasEmpiricalAgreementAt := by
  norm_num [PostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt,
    PostCalibrationEmpiricalBoundaryReadout.HasCompletedPredictionValuesAt,
    PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalDisagreementAt,
    PostCalibrationEmpiricalBoundaryReadout.HasEmpiricalAgreementAt,
    bedaquePostCalibrationPredictionModel,
    bedaquePostCalibrationEmpiricalReadout]

end Countermodels

end ThreeBodyRenormalizationFramework

end PhysicsLogic.Papers.BedaqueHammerVanKolck1998
