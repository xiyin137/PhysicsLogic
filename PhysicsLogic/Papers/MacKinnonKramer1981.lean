import PhysicsLogic.Framework.OneParameterLocalizationScaling
import PhysicsLogic.Framework.ResolventDecayLocalization
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Formal Logic of Numerical One-Parameter Localization Scaling (1981)

This module parses A. MacKinnon and B. Kramer's paper *One-Parameter Scaling
of Localization Length and Conductance in Disordered Systems*.

The formalization distinguishes:

* the finite quasi-one-dimensional Anderson bar and resolvent definition of
  localization length;
* exact recursive identities from numerical stabilization and error control;
* raw finite-size data from the inferred scaling collapse;
* the sampled two-dimensional localized branch from any claim at weaker
  disorder;
* the three-dimensional branch separation, critical disorder, and fitted
  exponents;
* the transmission and Landauer assumptions used to reconstruct conductance;
* numerical support for one-parameter scaling, continuity, and monotonicity
  from a microscopic or infinite-volume proof; and
* the finite disorder, width, precision, and channel scope.

The recursion, data, collapse, fits, and transport reconstruction occur as
explicit proposition-valued hypotheses. Lean checks the deductions from their
exact outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.MacKinnonKramer1981

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Framework

universe u

structure NumericalScalingTypes where
  System : Type u
  Bar : Type u
  Slice : Type u
  Length : Type u
  Width : Type u
  Disorder : Type u
  Hamiltonian : Type u
  BoundaryCondition : Type u
  Resolvent : Type u
  Matrix : Type u
  LocalizationLength : Type u
  Transmission : Type u
  Conductance : Type u
  Conductivity : Type u
  ScalingFunction : Type u
  ScalingParameter : Type u
  BetaFunction : Type u
  CriticalValue : Type u
  Exponent : Type u
  Error : Type u
  IterationCount : Type u
  Dimension : Type u
  Regime : Type u

inductive NumericalScalingTheory where
  | recursiveFiniteSizeLocalizationScaling
deriving DecidableEq, Repr

inductive NumericalScalingWorld where
  | disorderedElectronicMaterial
deriving DecidableEq, Repr

/-- The paper-local recursive finite-size numerical derivation. -/
inductive NumericalLocalizationFlowDerivation where
  | recursiveFiniteSizeCollapseFlow

/-- The paper's stabilized recursive-resolvent localization route. -/
inductive MacKinnonKramerResolventDecayDerivation where
  | stabilizedRecursiveResolventAndSampledFiniteSizeLocalization
deriving DecidableEq, Repr

inductive NumericalScalingClaim where
  | controlledFiniteBarLocalizationLength
  | oneParameterFiniteSizeCollapse
  | sampledTwoDimensionalLocalization
  | threeDimensionalAndersonTransition
  | reconstructedConductanceFlow
  | numericalScalingSupport
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

/--
Paper-local value readout for MacKinnon and Kramer's printed equations
(1)-(9). Matrix recursion, the resolvent limit, finite-size scaling,
large-width and large-conductance approximations, and the beta-function
chain are kept separate. The two approximation relations are explicit
source-status relations rather than false exact equalities.
-/
structure LocalizationScalingFormulaReadout (Matrix : Type u) where
  selectedDisorderValue : Real
  selectedWidthValue : Real
  selectedLengthValue : Real
  selectedCriticalDisorderValue : Real
  selectedDimensionValue : Nat
  selectedRecursionIndex : Nat
  selectedLocalizationLengthValue : Real
  selectedInfiniteLocalizationLengthValue : Real
  selectedTransmissionValue : Real
  selectedConductanceValue : Real
  selectedConductivityValue : Real
  selectedScalingVariableValue : Real
  selectedScalingFunctionValue : Real
  selectedBetaValue : Real
  selectedOneDimensionalBetaValue : Real
  selectedLogScalingDerivativeValue : Real
  transmissionConductanceValueAt : Real -> Real
  longitudinalLogIncrementValue : Real
  widthLogIncrementValue : Real
  conductanceLogIncrementValue : Real
  longitudinalPartialLogConductanceValue : Real
  widthPartialLogConductanceValue : Real
  resolventTraceNormSquaredValueAt : Nat -> Real
  recursionMatrixValueAt : Nat -> Matrix
  energyMinusSliceHamiltonianValueAt : Nat -> Matrix
  matrixMultiplyValue : Matrix -> Matrix -> Matrix
  matrixSubtractValue : Matrix -> Matrix -> Matrix
  scalingFunctionValueAt : Nat -> Real -> Real
  largeWidthAsymptoticallyEquivalentAt : Real -> Real -> Prop
  largeConductanceAsymptoticallyEquivalentAt : Real -> Real -> Prop

namespace LocalizationScalingFormulaReadout

variable {Matrix : Type u}

noncomputable def logScalingFunction (readout : LocalizationScalingFormulaReadout Matrix)
    (logVariable : Real) : Real :=
  Real.log (readout.scalingFunctionValueAt readout.selectedDimensionValue (Real.exp logVariable))

noncomputable def logConductanceOfLogAttenuation
    (readout : LocalizationScalingFormulaReadout Matrix) (logAttenuation : Real) : Real :=
  Real.log (readout.transmissionConductanceValueAt (Real.exp (-Real.exp logAttenuation)))

noncomputable def fixedAspectLogAttenuation
    (readout : LocalizationScalingFormulaReadout Matrix) (logWidth : Real) : Real :=
  Real.log (2 * readout.selectedLengthValue / readout.selectedWidthValue) -
    readout.logScalingFunction (Real.log readout.selectedInfiniteLocalizationLengthValue - logWidth)

noncomputable def logAttenuationAtLengths
    (readout : LocalizationScalingFormulaReadout Matrix) (logLength logWidth : Real) : Real :=
  Real.log 2 + logLength - logWidth -
    readout.logScalingFunction (Real.log readout.selectedInfiniteLocalizationLengthValue - logWidth)

noncomputable def logConductanceAlongIncrements
    (readout : LocalizationScalingFormulaReadout Matrix) (parameter : Real) : Real :=
  readout.logConductanceOfLogAttenuation
    (readout.logAttenuationAtLengths
      (Real.log readout.selectedLengthValue + parameter * readout.longitudinalLogIncrementValue)
      (Real.log readout.selectedWidthValue + parameter * readout.widthLogIncrementValue))

/-- N/M stays fixed along this trajectory; lambda_infinity is fixed by disorder. -/
noncomputable def scaleTrajectory (readout : LocalizationScalingFormulaReadout Matrix) :
    PositiveLogScaleTrajectory where
  logObservable := fun logWidth =>
    readout.logConductanceOfLogAttenuation (readout.fixedAspectLogAttenuation logWidth)

/-- Derivatives belong to the selected fitted function and transport readout, not raw data. -/
def ReconstructionDerivativeInputsAt (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  0 < readout.selectedConductanceValue /\
    readout.selectedConductanceValue = readout.transmissionConductanceValueAt readout.selectedTransmissionValue /\
    HasDerivAt readout.logScalingFunction readout.selectedLogScalingDerivativeValue
      (Real.log readout.selectedInfiniteLocalizationLengthValue - Real.log readout.selectedWidthValue) /\
    HasDerivAt readout.logConductanceOfLogAttenuation readout.selectedOneDimensionalBetaValue
      (readout.fixedAspectLogAttenuation (Real.log readout.selectedWidthValue))

theorem fixed_aspect_scaling_derivatives_give_the_actual_beta
    (readout : LocalizationScalingFormulaReadout Matrix)
    (inputs : readout.ReconstructionDerivativeInputsAt) :
    HasDerivAt readout.scaleTrajectory.logObservable
      (readout.selectedOneDimensionalBetaValue * readout.selectedLogScalingDerivativeValue)
      (Real.log readout.selectedWidthValue) := by
  have argument := (hasDerivAt_const (Real.log readout.selectedWidthValue)
    (Real.log readout.selectedInfiniteLocalizationLengthValue)).sub (hasDerivAt_id _)
  have scaling := inputs.2.2.1.comp (Real.log readout.selectedWidthValue) argument
  have attenuation := (hasDerivAt_const (Real.log readout.selectedWidthValue)
    (Real.log (2 * readout.selectedLengthValue / readout.selectedWidthValue))).sub scaling
  have transport := inputs.2.2.2.comp (Real.log readout.selectedWidthValue) attenuation
  convert transport using 1
  simp

/-- Positivity and index conditions needed by the printed logarithms and ratios. -/
def FormulaDomainAt
    (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  0 < readout.selectedDisorderValue /\
    0 < readout.selectedWidthValue /\
      1 < readout.selectedLengthValue /\
        0 < readout.selectedLocalizationLengthValue /\
          0 < readout.selectedInfiniteLocalizationLengthValue /\
            (readout.selectedDimensionValue = 2 \/
              readout.selectedDimensionValue = 3) /\
              2 <= readout.selectedRecursionIndex /\
                forall n, 2 <= n ->
                  0 < readout.resolventTraceNormSquaredValueAt n

theorem positive_geometry_identifies_the_two_attenuation_coordinates
    (readout : LocalizationScalingFormulaReadout Matrix)
    (domain : readout.FormulaDomainAt) :
    readout.logAttenuationAtLengths (Real.log readout.selectedLengthValue)
        (Real.log readout.selectedWidthValue) =
      readout.fixedAspectLogAttenuation (Real.log readout.selectedWidthValue) := by
  have lengthPositive : 0 < readout.selectedLengthValue := lt_trans zero_lt_one domain.2.2.1
  unfold logAttenuationAtLengths fixedAspectLogAttenuation
  rw [Real.log_div (by positivity) (ne_of_gt domain.2.1),
    Real.log_mul (by norm_num) (ne_of_gt lengthPositive)]

theorem the_two_length_differential_is_an_actual_directional_derivative
    (readout : LocalizationScalingFormulaReadout Matrix)
    (domain : readout.FormulaDomainAt)
    (inputs : readout.ReconstructionDerivativeInputsAt) :
    HasDerivAt readout.logConductanceAlongIncrements
      (readout.selectedOneDimensionalBetaValue *
        (readout.longitudinalLogIncrementValue +
          (readout.selectedLogScalingDerivativeValue - 1) * readout.widthLogIncrementValue)) 0 := by
  have length := (hasDerivAt_const (0 : Real) (Real.log readout.selectedLengthValue)).add
    ((hasDerivAt_id (0 : Real)).mul_const readout.longitudinalLogIncrementValue)
  have width := (hasDerivAt_const (0 : Real) (Real.log readout.selectedWidthValue)).add
    ((hasDerivAt_id (0 : Real)).mul_const readout.widthLogIncrementValue)
  have variableDerivative := (hasDerivAt_const (0 : Real)
    (Real.log readout.selectedInfiniteLocalizationLengthValue)).sub width
  have scaling := inputs.2.2.1.comp_of_eq (0 : Real) variableDerivative (by simp)
  have attenuation := (((hasDerivAt_const (0 : Real) (Real.log 2)).add length).sub width).sub scaling
  have transportDerivative : HasDerivAt readout.logConductanceOfLogAttenuation
      readout.selectedOneDimensionalBetaValue
      (readout.logAttenuationAtLengths (Real.log readout.selectedLengthValue)
        (Real.log readout.selectedWidthValue)) := by
    rw [readout.positive_geometry_identifies_the_two_attenuation_coordinates domain]
    exact inputs.2.2.2
  have transport := transportDerivative.comp_of_eq (0 : Real) attenuation (by simp [logAttenuationAtLengths])
  convert transport using 1
  ring

/--
PRL p. 1546, equation (1): inverse localization length is the large-N
logarithmic end-to-end resolvent-trace rate.
-/
def EquationOneResolventLocalizationLengthAt
    (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  Filter.Tendsto
      (fun n : Nat =>
        (1 / (2 * ((n : Real) - 1))) *
          Real.log (readout.resolventTraceNormSquaredValueAt n))
      Filter.atTop
      (nhds (1 / readout.selectedLocalizationLengthValue))

/- The literal equation above is kept unchanged. The decay convention below
is a reconstructed interpretation of positive localization length and the
source's exponentially attenuated transmission, not an author-approved erratum. -/
open Filter

noncomputable def normalizedResolventLogRate
    (readout : LocalizationScalingFormulaReadout Matrix) (n : Nat) : Real :=
  (1 / (2 * ((n : Real) - 1))) * Real.log (readout.resolventTraceNormSquaredValueAt n)

/-- The selected length is a defining rate parameter, not an exact finite noisy estimate. -/
def PhysicalResolventDecayNormalizationAt
    (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  Tendsto readout.normalizedResolventLogRate atTop
    (nhds (-1 / readout.selectedLocalizationLengthValue))

theorem positive_localization_length_separates_decay_from_the_printed_sign
    (readout : LocalizationScalingFormulaReadout Matrix)
    (positive : 0 < readout.selectedLocalizationLengthValue)
    (decay : readout.PhysicalResolventDecayNormalizationAt) :
    ¬readout.EquationOneResolventLocalizationLengthAt := by
  intro printed
  have equal := tendsto_nhds_unique decay printed
  have negative : -1 / readout.selectedLocalizationLengthValue < 0 :=
    div_neg_of_neg_of_pos (by norm_num) positive
  have pos : 0 < 1 / readout.selectedLocalizationLengthValue := one_div_pos.mpr positive
  linarith

theorem a_negative_normalized_log_rate_forces_actual_kernel_attenuation
    (readout : LocalizationScalingFormulaReadout Matrix)
    (positiveLength : 0 < readout.selectedLocalizationLengthValue)
    (positiveNorm : ∀ n, 2 <= n -> 0 < readout.resolventTraceNormSquaredValueAt n)
    (decay : readout.PhysicalResolventDecayNormalizationAt) :
    Tendsto readout.resolventTraceNormSquaredValueAt atTop (nhds 0) := by
  have lengths : Tendsto (fun n : Nat => (n : Real) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : Real) tendsto_natCast_atTop_atTop)
  have denominator : Tendsto (fun n : Nat => 2 * ((n : Real) - 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) lengths
  have negative : -1 / readout.selectedLocalizationLengthValue < 0 :=
    div_neg_of_neg_of_pos (by norm_num) positiveLength
  have product := denominator.atTop_mul_neg negative decay
  have logarithm : Tendsto (fun n => Real.log (readout.resolventTraceNormSquaredValueAt n)) atTop atBot := by
    apply product.congr'
    filter_upwards [eventually_ge_atTop (2 : Nat)] with n large
    have nReal : (2 : Real) <= n := by exact_mod_cast large
    dsimp [normalizedResolventLogRate]
    field_simp [show (n : Real) - 1 ≠ 0 from ne_of_gt (by linarith)]
  have exponential := Real.tendsto_exp_atBot.comp logarithm
  apply exponential.congr'
  filter_upwards [eventually_ge_atTop (2 : Nat)] with n large
  exact Real.exp_log (positiveNorm n large)

theorem the_positive_printed_rate_forces_growth_of_the_selected_kernel
    (readout : LocalizationScalingFormulaReadout Matrix)
    (positiveLength : 0 < readout.selectedLocalizationLengthValue)
    (positiveNorm : ∀ n, 2 <= n -> 0 < readout.resolventTraceNormSquaredValueAt n)
    (printed : readout.EquationOneResolventLocalizationLengthAt) :
    Tendsto readout.resolventTraceNormSquaredValueAt atTop atTop := by
  have lengths : Tendsto (fun n : Nat => (n : Real) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : Real) tendsto_natCast_atTop_atTop)
  have denominator : Tendsto (fun n : Nat => 2 * ((n : Real) - 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) lengths
  have positive : 0 < 1 / readout.selectedLocalizationLengthValue := one_div_pos.mpr positiveLength
  have normalized : Tendsto readout.normalizedResolventLogRate atTop
      (nhds (1 / readout.selectedLocalizationLengthValue)) := printed
  have product := denominator.atTop_mul_pos positive normalized
  have logarithm : Tendsto (fun n => Real.log (readout.resolventTraceNormSquaredValueAt n)) atTop atTop := by
    apply product.congr'
    filter_upwards [eventually_ge_atTop (2 : Nat)] with n large
    have nReal : (2 : Real) <= n := by exact_mod_cast large
    dsimp [normalizedResolventLogRate]
    field_simp [show (n : Real) - 1 ≠ 0 from ne_of_gt (by linarith)]
  apply (Real.tendsto_exp_atTop.comp logarithm).congr'
  filter_upwards [eventually_ge_atTop (2 : Nat)] with n large
  exact Real.exp_log (positiveNorm n large)

/--
PRL p. 1546, equation (2): the inverse end-to-end resolvent matrix obeys
the exact slice recursion A_N = (E-H_N) A_(N-1) - A_(N-2).
-/
def EquationTwoRecursiveResolventAt
    (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  forall n,
    2 <= n ->
      readout.recursionMatrixValueAt n =
        readout.matrixSubtractValue
          (readout.matrixMultiplyValue
            (readout.energyMinusSliceHamiltonianValueAt n)
            (readout.recursionMatrixValueAt (n - 1)))
          (readout.recursionMatrixValueAt (n - 2))

/--
PRL p. 1547, equation (3): the selected two- or three-dimensional finite-size
localization ratio is one function of lambda_infinity(W)/M.
-/
def EquationThreeFiniteSizeScalingAt
    (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  readout.selectedLocalizationLengthValue / readout.selectedWidthValue =
    readout.selectedScalingFunctionValue /\
      readout.selectedScalingFunctionValue =
        readout.scalingFunctionValueAt
          readout.selectedDimensionValue
          (readout.selectedInfiniteLocalizationLengthValue /
            readout.selectedWidthValue)

/--
PRL p. 1547, equation (4): below the three-dimensional critical disorder and
at large width, lambda(W,M)/M is asymptotic to M/lambda_infinity(W).
-/
def EquationFourConductingBranchAsymptoticAt
    (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  readout.selectedDisorderValue < readout.selectedCriticalDisorderValue ->
    readout.largeWidthAsymptoticallyEquivalentAt
      (readout.selectedLocalizationLengthValue / readout.selectedWidthValue)
      (readout.selectedWidthValue /
        readout.selectedInfiniteLocalizationLengthValue)

/--
PRL p. 1548, equations (5)-(7): transmission is exponentially small in
N/lambda, the large-conductance relation remains approximate, and the
macroscopic conductivity is the reciprocal infinite-system localization
length.
-/
def EquationsFiveThroughSevenTransportAt
    (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  readout.selectedTransmissionValue =
      Real.exp
        (-2 * readout.selectedLengthValue /
          readout.selectedLocalizationLengthValue) /\
    readout.largeConductanceAsymptoticallyEquivalentAt
      readout.selectedConductanceValue
      (readout.selectedWidthValue ^ 2 /
        (readout.selectedLengthValue *
          readout.selectedInfiniteLocalizationLengthValue)) /\
      readout.selectedConductivityValue =
        1 / readout.selectedInfiniteLocalizationLengthValue

/--
PRL p. 1548, equations (8)-(9): the logarithmic conductance differential is
split into N and M pieces, x = lambda_infinity(W)/M, and beta_d is beta_1
times the logarithmic derivative of the fitted scaling function.
-/
def EquationsEightAndNineBetaAt
    (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  readout.conductanceLogIncrementValue =
      readout.longitudinalPartialLogConductanceValue *
          readout.longitudinalLogIncrementValue +
        readout.widthPartialLogConductanceValue *
          readout.widthLogIncrementValue /\
    readout.selectedScalingVariableValue =
        readout.selectedInfiniteLocalizationLengthValue /
          readout.selectedWidthValue /\
      readout.selectedBetaValue =
        readout.selectedOneDimensionalBetaValue *
          readout.selectedLogScalingDerivativeValue /\
        readout.longitudinalPartialLogConductanceValue = readout.selectedOneDimensionalBetaValue /\
        readout.widthPartialLogConductanceValue =
          readout.selectedOneDimensionalBetaValue * (readout.selectedLogScalingDerivativeValue - 1) /\
        readout.ReconstructionDerivativeInputsAt

theorem equation_nine_is_an_actual_fixed_aspect_derivative
    (readout : LocalizationScalingFormulaReadout Matrix)
    (equations : readout.EquationsEightAndNineBetaAt) :
    HasDerivAt readout.scaleTrajectory.logObservable readout.selectedBetaValue
      (Real.log readout.selectedWidthValue) := by
  rw [equations.2.2.1]
  exact readout.fixed_aspect_scaling_derivatives_give_the_actual_beta equations.2.2.2.2.2

theorem equation_eight_is_the_actual_two_length_differential
    (readout : LocalizationScalingFormulaReadout Matrix)
    (domain : readout.FormulaDomainAt) (equations : readout.EquationsEightAndNineBetaAt) :
    HasDerivAt readout.logConductanceAlongIncrements readout.conductanceLogIncrementValue 0 := by
  rw [equations.1, equations.2.2.2.1, equations.2.2.2.2.1]
  convert readout.the_two_length_differential_is_an_actual_directional_derivative
    domain equations.2.2.2.2.2 using 1
  ring

theorem a_nonzero_one_dimensional_beta_places_a_fixed_point_at_a_zero_scaling_slope
    (readout : LocalizationScalingFormulaReadout Matrix)
    (equations : readout.EquationsEightAndNineBetaAt)
    (nonzero : readout.selectedOneDimensionalBetaValue ≠ 0) :
    readout.selectedBetaValue = 0 ↔ readout.selectedLogScalingDerivativeValue = 0 := by
  rw [equations.2.2.1, mul_eq_zero]
  simp [nonzero]

theorem the_fixed_aspect_trajectory_has_the_selected_physical_conductance
    (readout : LocalizationScalingFormulaReadout Matrix)
    (domain : readout.FormulaDomainAt)
    (scaling : readout.EquationThreeFiniteSizeScalingAt)
    (transmissionLaw : readout.selectedTransmissionValue =
      Real.exp (-2 * readout.selectedLengthValue / readout.selectedLocalizationLengthValue))
    (inputs : readout.ReconstructionDerivativeInputsAt) :
    readout.scaleTrajectory.observable (Real.log readout.selectedWidthValue) =
      readout.selectedConductanceValue := by
  have widthPositive := domain.2.1
  have lengthPositive : 0 < readout.selectedLengthValue := lt_trans zero_lt_one domain.2.2.1
  have localizationPositive := domain.2.2.2.1
  have parameterPositive := domain.2.2.2.2.1
  have scaleValue : readout.scalingFunctionValueAt readout.selectedDimensionValue
      (readout.selectedInfiniteLocalizationLengthValue / readout.selectedWidthValue) =
      readout.selectedLocalizationLengthValue / readout.selectedWidthValue :=
    (scaling.1.trans scaling.2).symm
  have attenuation : Real.exp (readout.fixedAspectLogAttenuation (Real.log readout.selectedWidthValue)) =
      2 * readout.selectedLengthValue / readout.selectedLocalizationLengthValue := by
    unfold fixedAspectLogAttenuation logScalingFunction
    rw [Real.exp_sub (Real.log readout.selectedInfiniteLocalizationLengthValue),
      Real.exp_log parameterPositive, Real.exp_log widthPositive, scaleValue,
      Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (div_pos localizationPositive widthPositive)]
    field_simp
  have transmission : Real.exp (-Real.exp (readout.fixedAspectLogAttenuation
      (Real.log readout.selectedWidthValue))) = readout.selectedTransmissionValue := by
    rw [attenuation, transmissionLaw]
    congr 1
    ring
  change Real.exp (Real.log (readout.transmissionConductanceValueAt
    (Real.exp (-Real.exp (readout.fixedAspectLogAttenuation (Real.log readout.selectedWidthValue)))))) = _
  rw [transmission, ← inputs.2.1, Real.exp_log inputs.1]

theorem reconstructed_conductance_calibrates_a_nonvacuous_beta_derivative
    (readout : LocalizationScalingFormulaReadout Matrix) (beta : Real -> Real)
    (domain : readout.FormulaDomainAt) (scaling : readout.EquationThreeFiniteSizeScalingAt)
    (transmissionLaw : readout.selectedTransmissionValue =
      Real.exp (-2 * readout.selectedLengthValue / readout.selectedLocalizationLengthValue))
    (equations : readout.EquationsEightAndNineBetaAt)
    (betaValue : readout.selectedBetaValue = beta readout.selectedConductanceValue) :
    readout.scaleTrajectory.NonvacuousBetaAt beta (Real.log readout.selectedWidthValue) := by
  apply readout.scaleTrajectory.an_actual_beta_derivative_is_nonvacuous
  unfold PositiveLogScaleTrajectory.HasBetaAt
  rw [readout.the_fixed_aspect_trajectory_has_the_selected_physical_conductance
    domain scaling transmissionLaw equations.2.2.2.2.2, ← betaValue]
  exact readout.equation_nine_is_an_actual_fixed_aspect_derivative equations

/-- The literal printed spine, kept for comparison rather than assumed by the physical route. -/
def SourceFormulaAt
    (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationOneResolventLocalizationLengthAt /\
      readout.EquationTwoRecursiveResolventAt /\
        readout.EquationThreeFiniteSizeScalingAt /\
          readout.EquationFourConductingBranchAsymptoticAt /\
            readout.EquationsFiveThroughSevenTransportAt /\
              readout.EquationsEightAndNineBetaAt

/-- The physical reconstruction keeps the decay convention distinct from printed equation (1). -/
def ReconstructedSourceFormulaAt
    (readout : LocalizationScalingFormulaReadout Matrix) : Prop :=
  readout.FormulaDomainAt /\
    readout.PhysicalResolventDecayNormalizationAt /\
      readout.EquationTwoRecursiveResolventAt /\
        readout.EquationThreeFiniteSizeScalingAt /\
          readout.EquationFourConductingBranchAsymptoticAt /\
            readout.EquationsFiveThroughSevenTransportAt /\
              readout.EquationsEightAndNineBetaAt

theorem reconstructed_source_formulas_exclude_the_literal_positive_rate
    (readout : LocalizationScalingFormulaReadout Matrix)
    (formulas : readout.ReconstructedSourceFormulaAt) :
    ¬readout.EquationOneResolventLocalizationLengthAt :=
  readout.positive_localization_length_separates_decay_from_the_printed_sign
    formulas.1.2.2.2.1 formulas.2.1

theorem equation_five_makes_selected_transmission_positive
    (readout : LocalizationScalingFormulaReadout Matrix)
    (transport : readout.EquationsFiveThroughSevenTransportAt) :
    0 < readout.selectedTransmissionValue := by
  rw [transport.1]
  exact Real.exp_pos _

theorem equation_seven_makes_selected_conductivity_positive
    (readout : LocalizationScalingFormulaReadout Matrix)
    (domain : readout.FormulaDomainAt)
    (transport : readout.EquationsFiveThroughSevenTransportAt) :
    0 < readout.selectedConductivityValue := by
  rw [transport.2.2]
  exact one_div_pos.mpr domain.2.2.2.2.1

namespace Countermodels

/-- A named scaling output can coexist with a false equation-(5) transmission. -/
def wrongNamedScalingFormulaReadout :
    LocalizationScalingFormulaReadout Unit where
  selectedDisorderValue := 1
  selectedWidthValue := 1
  selectedLengthValue := 2
  selectedCriticalDisorderValue := 3
  selectedDimensionValue := 2
  selectedRecursionIndex := 2
  selectedLocalizationLengthValue := 1
  selectedInfiniteLocalizationLengthValue := 1
  selectedTransmissionValue := 0
  selectedConductanceValue := 1
  selectedConductivityValue := 1
  selectedScalingVariableValue := 1
  selectedScalingFunctionValue := 1
  selectedBetaValue := 1
  selectedOneDimensionalBetaValue := 1
  selectedLogScalingDerivativeValue := 1
  transmissionConductanceValueAt := fun _ => 1
  longitudinalLogIncrementValue := 0
  widthLogIncrementValue := 0
  conductanceLogIncrementValue := 0
  longitudinalPartialLogConductanceValue := 0
  widthPartialLogConductanceValue := 0
  resolventTraceNormSquaredValueAt := fun _ => 1
  recursionMatrixValueAt := fun _ => ()
  energyMinusSliceHamiltonianValueAt := fun _ => ()
  matrixMultiplyValue := fun _ _ => ()
  matrixSubtractValue := fun _ _ => ()
  scalingFunctionValueAt := fun _ _ => 1
  largeWidthAsymptoticallyEquivalentAt := fun _ _ => True
  largeConductanceAsymptoticallyEquivalentAt := fun _ _ => True

def NamedLocalizationScalingOutputAt
    (readout : LocalizationScalingFormulaReadout Unit) : Prop :=
  readout.FormulaDomainAt

theorem named_scaling_output_does_not_supply_printed_equations :
    NamedLocalizationScalingOutputAt wrongNamedScalingFormulaReadout /\
      Not wrongNamedScalingFormulaReadout.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · simp [NamedLocalizationScalingOutputAt, FormulaDomainAt,
      wrongNamedScalingFormulaReadout]
  intro formulas
  have transmission := formulas.2.2.2.2.2.1.1
  have positive : 0 < Real.exp (-4 : Real) := Real.exp_pos _
  norm_num [wrongNamedScalingFormulaReadout] at transmission
  rw [← transmission] at positive
  norm_num at positive

/-- The diagnostic uses the actual one-channel Landauer function on 0 < T < 1. -/
noncomputable def landauer (transmission : Real) : Real := transmission / (1 - transmission)

theorem landauer_has_the_actual_logarithmic_attenuation_derivative (u : Real) :
    HasDerivAt (fun v => Real.log (landauer (Real.exp (-Real.exp v))))
      (-Real.exp u / (1 - Real.exp (-Real.exp u))) u := by
  have transmissionPositive := Real.exp_pos (-Real.exp u)
  have transmissionBelowOne : Real.exp (-Real.exp u) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos u))
  have denominatorPositive : 0 < 1 - Real.exp (-Real.exp u) := sub_pos.mpr transmissionBelowOne
  have transmissionDerivative := (Real.hasDerivAt_exp u).neg.exp
  have conductanceDerivative := transmissionDerivative.div
    ((hasDerivAt_const u 1).sub transmissionDerivative) (ne_of_gt denominatorPositive)
  have logarithm := conductanceDerivative.log (ne_of_gt (div_pos transmissionPositive denominatorPositive))
  convert logarithm using 1
  dsimp
  field_simp [ne_of_gt transmissionPositive, ne_of_gt denominatorPositive]
  ring

noncomputable def referenceTransmission : Real := Real.exp (-4)
noncomputable def referenceConductance : Real := landauer referenceTransmission
noncomputable def referenceBeta : Real := -4 / (1 - referenceTransmission)

theorem the_reference_transmission_and_conductance_are_physical :
    0 < referenceTransmission /\ referenceTransmission < 1 /\ 0 < referenceConductance := by
  have upper : referenceTransmission < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨Real.exp_pos _, upper, div_pos (Real.exp_pos _) (sub_pos.mpr upper)⟩

theorem the_reference_one_dimensional_beta_is_strictly_negative : referenceBeta < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr the_reference_transmission_and_conductance_are_physical.2.1)

/-- Only the selected scaling and transport derivatives are realized, not an Anderson spectrum. -/
noncomputable def localScalingReadout (profile : Real -> Real) (slope : Real) :
    LocalizationScalingFormulaReadout Unit :=
  { wrongNamedScalingFormulaReadout with
    selectedDisorderValue := 5
    selectedTransmissionValue := referenceTransmission
    selectedConductanceValue := referenceConductance
    selectedBetaValue := referenceBeta * slope
    selectedOneDimensionalBetaValue := referenceBeta
    selectedLogScalingDerivativeValue := slope
    transmissionConductanceValueAt := landauer
    longitudinalLogIncrementValue := 1
    widthLogIncrementValue := 1
    conductanceLogIncrementValue := referenceBeta * slope
    longitudinalPartialLogConductanceValue := referenceBeta
    widthPartialLogConductanceValue := referenceBeta * (slope - 1)
    scalingFunctionValueAt := fun _ value => Real.exp (profile (Real.log value))
    largeWidthAsymptoticallyEquivalentAt := fun left right => left = right
    largeConductanceAsymptoticallyEquivalentAt := fun left right => left = right }

theorem the_local_scaling_readout_has_positive_geometry (profile : Real -> Real) (slope : Real) :
    (localScalingReadout profile slope).FormulaDomainAt := by
  norm_num [FormulaDomainAt, localScalingReadout, wrongNamedScalingFormulaReadout]

theorem the_local_scaling_readout_has_the_actual_fitted_derivatives
    (profile : Real -> Real) (slope : Real) (normalized : profile 0 = 0)
    (derivative : HasDerivAt profile slope 0) :
    (localScalingReadout profile slope).ReconstructionDerivativeInputsAt := by
  refine ⟨the_reference_transmission_and_conductance_are_physical.2.2, rfl, ?_, ?_⟩
  · change HasDerivAt (fun u => Real.log (Real.exp (profile (Real.log (Real.exp u))))) slope
      (Real.log 1 - Real.log 1)
    simpa using derivative
  · change HasDerivAt (fun u => Real.log (landauer (Real.exp (-Real.exp u)))) referenceBeta
      (Real.log (2 * 2 / 1) - Real.log (Real.exp (profile (Real.log (Real.exp (Real.log 1 - Real.log 1))))))
    norm_num [normalized]
    have transport := landauer_has_the_actual_logarithmic_attenuation_derivative (Real.log 4)
    simpa [referenceBeta, referenceTransmission, Real.exp_log (by norm_num : (0 : Real) < 4)] using transport

theorem the_local_scaling_readout_realizes_both_printed_differential_relations
    (profile : Real -> Real) (slope : Real) (normalized : profile 0 = 0)
    (derivative : HasDerivAt profile slope 0) :
    (localScalingReadout profile slope).EquationsEightAndNineBetaAt := by
  refine ⟨?_, by norm_num [localScalingReadout, wrongNamedScalingFormulaReadout], rfl, rfl, rfl,
    the_local_scaling_readout_has_the_actual_fitted_derivatives profile slope normalized derivative⟩
  change referenceBeta * slope = referenceBeta * 1 + referenceBeta * (slope - 1) * 1
  ring

theorem the_local_scaling_readout_has_the_selected_localization_ratio
    (profile : Real -> Real) (slope : Real) (normalized : profile 0 = 0) :
    (localScalingReadout profile slope).EquationThreeFiniteSizeScalingAt := by
  norm_num [EquationThreeFiniteSizeScalingAt, localScalingReadout, wrongNamedScalingFormulaReadout, normalized]

theorem the_local_scaling_readout_has_a_nonvacuous_derivative_at_the_selected_width
    (profile : Real -> Real) (slope : Real) (normalized : profile 0 = 0)
    (derivative : HasDerivAt profile slope 0) :
    (localScalingReadout profile slope).scaleTrajectory.NonvacuousBetaAt
      (fun _ => referenceBeta * slope) 0 := by
  have result := (localScalingReadout profile slope).reconstructed_conductance_calibrates_a_nonvacuous_beta_derivative
    (fun _ => referenceBeta * slope) (the_local_scaling_readout_has_positive_geometry profile slope)
    (the_local_scaling_readout_has_the_selected_localization_ratio profile slope normalized)
    (by norm_num [localScalingReadout, wrongNamedScalingFormulaReadout, referenceTransmission])
    (the_local_scaling_readout_realizes_both_printed_differential_relations profile slope normalized derivative) rfl
  simpa [localScalingReadout, wrongNamedScalingFormulaReadout] using result

def localizedProfile (u : Real) : Real := u
def alternativeProfile (u : Real) : Real := -u - 2 * u ^ 2

theorem the_localized_profile_has_unit_logarithmic_slope : HasDerivAt localizedProfile 1 0 :=
  hasDerivAt_id 0

theorem the_alternative_profile_has_negative_unit_logarithmic_slope :
    HasDerivAt alternativeProfile (-1) 0 := by
  convert ((hasDerivAt_id (0 : Real)).neg).sub
    (((hasDerivAt_id (0 : Real)).pow 2).const_mul 2) using 1
  norm_num

theorem two_exact_finite_scaling_values_do_not_determine_the_actual_beta_sign :
    (∀ u ∈ ({-1, 0} : Set Real),
      (localScalingReadout localizedProfile 1).scalingFunctionValueAt 2 (Real.exp u) =
        (localScalingReadout alternativeProfile (-1)).scalingFunctionValueAt 2 (Real.exp u)) /\
    (localScalingReadout localizedProfile 1).selectedConductanceValue =
      (localScalingReadout alternativeProfile (-1)).selectedConductanceValue /\
    (localScalingReadout localizedProfile 1).EquationsEightAndNineBetaAt /\
    (localScalingReadout alternativeProfile (-1)).EquationsEightAndNineBetaAt /\
    (localScalingReadout localizedProfile 1).selectedBetaValue < 0 /\
    0 < (localScalingReadout alternativeProfile (-1)).selectedBetaValue := by
  refine ⟨?_, rfl,
    the_local_scaling_readout_realizes_both_printed_differential_relations _ _ rfl
      the_localized_profile_has_unit_logarithmic_slope,
    the_local_scaling_readout_realizes_both_printed_differential_relations _ _ (by norm_num [alternativeProfile]; rfl)
      the_alternative_profile_has_negative_unit_logarithmic_slope, ?_, ?_⟩
  · intro u member
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at member
    rcases member with rfl | rfl <;>
      norm_num [localScalingReadout, localizedProfile, alternativeProfile]
  · simpa [localScalingReadout] using the_reference_one_dimensional_beta_is_strictly_negative
  · change 0 < referenceBeta * (-1)
    nlinarith [the_reference_one_dimensional_beta_is_strictly_negative]

noncomputable def fixedLengthReadout : LocalizationScalingFormulaReadout Unit :=
  { localScalingReadout localizedProfile 1 with
    longitudinalLogIncrementValue := 0
    conductanceLogIncrementValue := 0 }

theorem fixed_length_variation_retains_the_actual_differential_relations :
    fixedLengthReadout.EquationsEightAndNineBetaAt := by
  have original := the_local_scaling_readout_realizes_both_printed_differential_relations
    localizedProfile 1 rfl the_localized_profile_has_unit_logarithmic_slope
  refine ⟨?_, original.2⟩
  change (0 : Real) = referenceBeta * 0 + (referenceBeta * (1 - 1)) * 1
  ring

theorem changing_width_at_fixed_length_is_not_the_fixed_aspect_beta :
    fixedLengthReadout.EquationsEightAndNineBetaAt /\
    HasDerivAt fixedLengthReadout.logConductanceAlongIncrements 0 0 /\
    ¬HasDerivAt fixedLengthReadout.logConductanceAlongIncrements fixedLengthReadout.selectedBetaValue 0 := by
  have actual := fixedLengthReadout.equation_eight_is_the_actual_two_length_differential
    (the_local_scaling_readout_has_positive_geometry localizedProfile 1)
    fixed_length_variation_retains_the_actual_differential_relations
  refine ⟨fixed_length_variation_retains_the_actual_differential_relations, actual, ?_⟩
  intro alleged
  have equality := actual.unique alleged
  change (0 : Real) = referenceBeta * 1 at equality
  nlinarith [the_reference_one_dimensional_beta_is_strictly_negative]

end Countermodels

/- Scalar complex-amplitude controls test normalization and inverse-kernel
confusion. They are not a construction of an Anderson Hamiltonian. -/
namespace ResolventSignControls

noncomputable def decayingAmplitude (n : Nat) : Complex :=
  (Real.exp (-((n : Real) - 1)) : Complex)

noncomputable def growingInverseAmplitude (n : Nat) : Complex :=
  (Real.exp ((n : Real) - 1) : Complex)

theorem inverse_amplitude_is_the_actual_inverse (n : Nat) :
    growingInverseAmplitude n * decayingAmplitude n = 1 := by
  simp only [growingInverseAmplitude, decayingAmplitude, ← Complex.ofReal_mul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

theorem decaying_amplitude_has_the_actual_squared_norm (n : Nat) :
    Complex.normSq (decayingAmplitude n) = Real.exp (-2 * ((n : Real) - 1)) := by
  rw [decayingAmplitude, Complex.normSq_ofReal, ← Real.exp_add]
  congr 1
  ring

theorem growing_inverse_has_the_actual_squared_norm (n : Nat) :
    Complex.normSq (growingInverseAmplitude n) = Real.exp (2 * ((n : Real) - 1)) := by
  rw [growingInverseAmplitude, Complex.normSq_ofReal, ← Real.exp_add]
  congr 1
  ring

noncomputable def decayingReadout : LocalizationScalingFormulaReadout Unit :=
  { Countermodels.localScalingReadout Countermodels.localizedProfile 1 with
    resolventTraceNormSquaredValueAt := fun n => Complex.normSq (decayingAmplitude n) }

noncomputable def growingReadout : LocalizationScalingFormulaReadout Unit :=
  { decayingReadout with
    resolventTraceNormSquaredValueAt := fun n => Complex.normSq (growingInverseAmplitude n) }

theorem both_sign_controls_retain_positive_geometry_and_actual_squared_norms :
    decayingReadout.FormulaDomainAt ∧ growingReadout.FormulaDomainAt := by
  have base := Countermodels.the_local_scaling_readout_has_positive_geometry Countermodels.localizedProfile 1
  rcases base with ⟨disorder, width, length, loc, infiniteLoc, dimension, index, _⟩
  constructor
  · refine ⟨disorder, width, length, loc, infiniteLoc, dimension, index, ?_⟩
    intro n large
    change 0 < Complex.normSq (decayingAmplitude n)
    rw [decaying_amplitude_has_the_actual_squared_norm]
    exact Real.exp_pos _
  · refine ⟨disorder, width, length, loc, infiniteLoc, dimension, index, ?_⟩
    intro n large
    change 0 < Complex.normSq (growingInverseAmplitude n)
    rw [growing_inverse_has_the_actual_squared_norm]
    exact Real.exp_pos _

theorem decaying_readout_has_the_actual_negative_log_rate (n : Nat) (large : 2 <= n) :
    decayingReadout.normalizedResolventLogRate n = -1 := by
  have nReal : (2 : Real) <= n := by exact_mod_cast large
  change (1 / (2 * ((n : Real) - 1))) * Real.log (Complex.normSq (decayingAmplitude n)) = -1
  rw [decaying_amplitude_has_the_actual_squared_norm, Real.log_exp]
  field_simp [show (n : Real) - 1 ≠ 0 from ne_of_gt (by linarith)]

theorem growing_readout_has_the_actual_positive_log_rate (n : Nat) (large : 2 <= n) :
    growingReadout.normalizedResolventLogRate n = 1 := by
  have nReal : (2 : Real) <= n := by exact_mod_cast large
  change (1 / (2 * ((n : Real) - 1))) * Real.log (Complex.normSq (growingInverseAmplitude n)) = 1
  rw [growing_inverse_has_the_actual_squared_norm, Real.log_exp]
  field_simp [show (n : Real) - 1 ≠ 0 from ne_of_gt (by linarith)]

theorem a_genuinely_decaying_kernel_rejects_the_literal_positive_sign :
    decayingReadout.PhysicalResolventDecayNormalizationAt ∧
      ¬decayingReadout.EquationOneResolventLocalizationLengthAt ∧
      Tendsto decayingReadout.resolventTraceNormSquaredValueAt atTop (nhds 0) := by
  have physical : decayingReadout.PhysicalResolventDecayNormalizationAt := by
    change Tendsto decayingReadout.normalizedResolventLogRate atTop (nhds ((-1 : Real) / 1))
    norm_num
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 : Nat)] with n large
    exact (decaying_readout_has_the_actual_negative_log_rate n large).symm
  have positive : 0 < decayingReadout.selectedLocalizationLengthValue := by
    change (0 : Real) < 1
    norm_num
  refine ⟨physical, decayingReadout.positive_localization_length_separates_decay_from_the_printed_sign positive physical,
    decayingReadout.a_negative_normalized_log_rate_forces_actual_kernel_attenuation positive ?_ physical⟩
  intro n large
  change 0 < Complex.normSq (decayingAmplitude n)
  rw [decaying_amplitude_has_the_actual_squared_norm]
  exact Real.exp_pos _

theorem applying_the_printed_sign_to_the_inverse_is_not_decay_of_the_kernel :
    growingReadout.EquationOneResolventLocalizationLengthAt ∧
      ¬growingReadout.PhysicalResolventDecayNormalizationAt := by
  have printed : growingReadout.EquationOneResolventLocalizationLengthAt := by
    change Tendsto growingReadout.normalizedResolventLogRate atTop (nhds ((1 : Real) / 1))
    norm_num
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 : Nat)] with n large
    exact (growing_readout_has_the_actual_positive_log_rate n large).symm
  refine ⟨printed, ?_⟩
  intro physical
  exact growingReadout.positive_localization_length_separates_decay_from_the_printed_sign
    (by change (0 : Real) < 1; norm_num) physical printed

theorem the_literal_sign_control_has_a_genuinely_growing_squared_norm :
    Tendsto growingReadout.resolventTraceNormSquaredValueAt atTop atTop := by
  apply growingReadout.the_positive_printed_rate_forces_growth_of_the_selected_kernel
    (by change (0 : Real) < 1; norm_num) ?_
    applying_the_printed_sign_to_the_inverse_is_not_decay_of_the_kernel.1
  intro n large
  change 0 < Complex.normSq (growingInverseAmplitude n)
  rw [growing_inverse_has_the_actual_squared_norm]
  exact Real.exp_pos _

noncomputable def miscalibratedLengthReadout : LocalizationScalingFormulaReadout Unit :=
  { decayingReadout with selectedLocalizationLengthValue := 2 }

theorem actual_decay_does_not_supply_an_independently_assigned_localization_length :
    Tendsto miscalibratedLengthReadout.resolventTraceNormSquaredValueAt atTop (nhds 0) ∧
      ¬miscalibratedLengthReadout.PhysicalResolventDecayNormalizationAt := by
  refine ⟨a_genuinely_decaying_kernel_rejects_the_literal_positive_sign.2.2, ?_⟩
  intro purported
  have actual := a_genuinely_decaying_kernel_rejects_the_literal_positive_sign.1
  have equal := tendsto_nhds_unique actual purported
  change (-1 : Real) / 1 = (-1 : Real) / 2 at equal
  norm_num at equal

theorem the_actual_decay_control_has_an_inhabited_positive_kernel :
    decayingReadout.FormulaDomainAt ∧
      decayingReadout.PhysicalResolventDecayNormalizationAt ∧
      Tendsto decayingReadout.resolventTraceNormSquaredValueAt atTop (nhds 0) ∧
      0 < decayingReadout.resolventTraceNormSquaredValueAt 2 ∧
      ¬decayingReadout.EquationOneResolventLocalizationLengthAt := by
  have decay := a_genuinely_decaying_kernel_rejects_the_literal_positive_sign
  refine ⟨both_sign_controls_retain_positive_geometry_and_actual_squared_norms.1,
    decay.1, decay.2.2, ?_, decay.2.1⟩
  change 0 < Complex.normSq (decayingAmplitude 2)
  rw [decaying_amplitude_has_the_actual_squared_norm]
  exact Real.exp_pos _

end ResolventSignControls

end LocalizationScalingFormulaReadout

/--
Paper-local physical and numerical vocabulary. No field carries a proof of a
scaling collapse, transition, or infinite-volume localization claim.
-/
structure Framework (T : NumericalScalingTypes) where
  disorderedSystem : T.System
  finiteBar : T.Bar
  isolatedSlice : T.Slice
  barLength : T.Length
  transverseWidth : T.Width
  disorderStrength : T.Disorder
  criticalDisorder : T.CriticalValue
  tightBindingHamiltonian : T.Hamiltonian
  periodicTransverseBoundary : T.BoundaryCondition
  barResolvent : T.Resolvent
  recursiveMatrix : T.Matrix
  finiteBarLocalizationLength : T.LocalizationLength
  infiniteSystemLocalizationLength : T.LocalizationLength
  transmissionCoefficient : T.Transmission
  landauerConductance : T.Conductance
  macroscopicConductivity : T.Conductivity
  twoDimensionalScalingFunction : T.ScalingFunction
  threeDimensionalScalingFunction : T.ScalingFunction
  disorderScalingParameter : T.ScalingParameter
  conductanceBetaFunction : T.BetaFunction
  branchSeparationValue : T.CriticalValue
  localizationExponent : T.Exponent
  conductivityExponent : T.Exponent
  targetRelativeError : T.Error
  stabilizationFrequency : T.IterationCount
  stoppingIteration : T.IterationCount
  twoDimensions : T.Dimension
  threeDimensions : T.Dimension
  finiteBarRegime : T.Regime
  recursiveRegime : T.Regime
  sampledTwoDimensionalRegime : T.Regime
  sampledThreeDimensionalRegime : T.Regime
  localizedRegime : T.Regime
  conductingRegime : T.Regime
  criticalRegime : T.Regime
  conductanceRegime : T.Regime
  infiniteVolumeRegime : T.Regime

  disorderRealValueAt : T.Disorder -> Real
  criticalDisorderRealValueAt : T.CriticalValue -> Real
  widthRealValueAt : T.Width -> Real
  lengthRealValueAt : T.Length -> Real
  localizationLengthRealValueAt :
    T.LocalizationLength -> T.Disorder -> T.Width -> Real
  infiniteLocalizationLengthRealValueAt :
    T.LocalizationLength -> T.Disorder -> Real
  transmissionRealValueAt : T.Transmission -> Real
  conductanceRealValueAt : T.Conductance -> Real
  landauerConductanceFunctionValueAt : T.Conductance -> Real -> Real
  conductivityRealValueAt : T.Conductivity -> Real
  scalingFunctionRealValueAt : T.ScalingFunction -> Real -> Real
  betaRealValueAt : T.BetaFunction -> Real -> Real
  resolventTraceNormSquaredRealValueAt : T.Resolvent -> Nat -> Real
  localizationScalingFormulaReadout :
    LocalizationScalingFormulaReadout T.Matrix

  systemUsesAndersonTightBindingModelAt :
    T.System -> T.Hamiltonian -> T.Regime -> Prop
  barHasLongitudinalLengthAndTransverseWidthAt :
    T.Bar -> T.Length -> T.Width -> T.Dimension -> T.Regime -> Prop
  barLengthMuchGreaterThanWidthAt :
    T.Length -> T.Width -> T.Regime -> Prop
  diagonalDisorderRectangularWithWidthAt :
    T.Hamiltonian -> T.Disorder -> T.Regime -> Prop
  nearestNeighborHoppingNormalizedAt :
    T.Hamiltonian -> T.Regime -> Prop
  periodicTransverseBoundaryAt :
    T.BoundaryCondition -> T.Bar -> T.Regime -> Prop
  sliceHamiltonianAt :
    T.Slice -> T.Hamiltonian -> T.Bar -> T.Regime -> Prop

  localizationLengthDefinedFromResolventTransmissionAt :
    T.LocalizationLength -> T.Resolvent -> T.Bar -> T.Regime -> Prop
  resolventConnectsFirstAndLastSlicesAt :
    T.Resolvent -> T.Bar -> T.Regime -> Prop
  inverseResolventRecursionIdentityCalculatedAt :
    T.Matrix -> T.Resolvent -> T.Hamiltonian -> T.Regime -> Prop
  naiveRecursionNumericallyUnstableAt :
    T.Matrix -> T.IterationCount -> T.Regime -> Prop
  regularMultiplicationStabilizesRecursionAt :
    T.Matrix -> T.Resolvent -> T.IterationCount -> T.Regime -> Prop
  stabilizationFrequencyVariationChecksAccuracyAt :
    T.IterationCount -> T.Error -> T.Regime -> Prop
  localizationLengthVarianceIdentityCalculatedAt :
    T.LocalizationLength -> T.IterationCount -> T.Regime -> Prop
  varianceCalculatedAlongsideMeanAt :
    T.LocalizationLength -> T.Regime -> Prop
  iterationStoppedAtTargetRelativeErrorAt :
    T.IterationCount -> T.Error -> T.LocalizationLength -> T.Regime -> Prop
  numericalAccuracyQuantitativelyControlledAt :
    T.LocalizationLength -> T.Error -> T.Regime -> Prop
  exactRecursionMakesFiniteExtrapolationExactAt :
    T.Matrix -> T.LocalizationLength -> T.Regime -> Prop

  twoDimensionalSampleRangeAt :
    T.Disorder -> T.Width -> T.Regime -> Prop
  threeDimensionalSampleRangeAt :
    T.Disorder -> T.Width -> T.Regime -> Prop
  finiteBarLocalizationDataCalculatedAt :
    T.LocalizationLength -> T.Disorder -> T.Width -> T.Dimension ->
      T.Regime -> Prop
  periodicWidthOneDataDimensionDependentAt :
    T.LocalizationLength -> T.Dimension -> T.Regime -> Prop

  scaleChangeIntroducedAt :
    T.Width -> T.ScalingParameter -> T.Disorder -> T.Regime -> Prop
  scalingParameterDependsOnlyOnDisorderAt :
    T.ScalingParameter -> T.Disorder -> T.Regime -> Prop
  collapseVarianceMinimizedAt :
    T.ScalingParameter -> T.LocalizationLength -> T.Width -> T.Regime -> Prop
  finiteSizeScalingCollapseAt :
    T.LocalizationLength -> T.Width -> T.ScalingFunction ->
      T.ScalingParameter -> T.Regime -> Prop
  unitWidthExponentSelectedByRawDataAt :
    T.Width -> T.Regime -> Prop
  scalingFunctionShapeAssumedBeforeFitAt :
    T.ScalingFunction -> T.Regime -> Prop
  dataCollapseProvesOneParameterScalingAt :
    T.ScalingFunction -> T.Regime -> Prop

  scalingFunctionMonotoneAt :
    T.ScalingFunction -> T.ScalingParameter -> T.Regime -> Prop
  infiniteLocalizationLengthIdentifiedAsLargeWidthLimitAt :
    T.LocalizationLength -> T.LocalizationLength -> T.Width ->
      T.Regime -> Prop
  infiniteLocalizationLengthFiniteAt :
    T.LocalizationLength -> T.Disorder -> T.Dimension -> T.Regime -> Prop
  noSingularityObservedDownToMinimumDisorderAt :
    T.ScalingFunction -> T.Disorder -> T.Regime -> Prop
  sampledDataContainOnlyLocalizedStatesAt :
    T.Dimension -> T.Disorder -> T.Width -> T.Regime -> Prop
  transitionIfPresentLiesBelowSampledDisorderAt :
    T.CriticalValue -> T.Disorder -> T.Regime -> Prop
  allTwoDimensionalDisordersProvedLocalizedAt :
    T.System -> T.Regime -> Prop

  threeDimensionalScalingHasTwoBranchesAt :
    T.ScalingFunction -> T.Regime -> Prop
  scalingFunctionSingularAtBranchSeparationAt :
    T.ScalingFunction -> T.CriticalValue -> T.Regime -> Prop
  lowerBranchFlowsLocalizedAt :
    T.ScalingFunction -> T.Regime -> Prop
  upperBranchFlowsConductingAt :
    T.ScalingFunction -> T.Regime -> Prop
  criticalDisorderEstimatedAt :
    T.CriticalValue -> T.Error -> T.Regime -> Prop
  conductivityDropsContinuouslyAtCriticalDisorderAt :
    T.Conductivity -> T.CriticalValue -> T.Regime -> Prop
  criticalExponentsFittedAt :
    T.Exponent -> T.Exponent -> T.Error -> T.Regime -> Prop
  localizationAndConductivityExponentsEqualWithinErrorAt :
    T.Exponent -> T.Exponent -> T.Error -> T.Regime -> Prop
  criticalValueAndExponentsExactAt :
    T.CriticalValue -> T.Exponent -> T.Exponent -> T.Regime -> Prop

  longBarTransmissionExponentialInLocalizationLengthAt :
    T.Transmission -> T.Length -> T.LocalizationLength -> T.Regime -> Prop
  landauerRelationAssumedAt :
    T.Transmission -> T.Conductance -> T.Regime -> Prop
  largeConductanceRelationCalculatedAt :
    T.Conductance -> T.Width -> T.Length -> T.ScalingParameter ->
      T.Regime -> Prop
  conductivityInverseScalingParameterAt :
    T.Conductivity -> T.ScalingParameter -> T.Regime -> Prop
  fixedAspectRatioSelectedAt :
    T.Length -> T.Width -> T.Regime -> Prop
  conductanceDependsOnlyOnTransmissionAt :
    T.Conductance -> T.Transmission -> T.Regime -> Prop
  dominantChannelAssumptionAt :
    T.Transmission -> T.Regime -> Prop
  betaFunctionDerivedFromScalingFunctionAt :
    T.BetaFunction -> T.ScalingFunction -> T.Conductance -> T.Regime -> Prop
  localizedConductanceBetaAsymptoticAt :
    T.BetaFunction -> T.Conductance -> T.Regime -> Prop
  twoDimensionalConductanceBetaAsymptoticAt :
    T.BetaFunction -> T.Conductance -> T.Regime -> Prop
  threeDimensionalConductanceBetaAsymptoticAt :
    T.BetaFunction -> T.Conductance -> T.Regime -> Prop

  numericalBetaContinuousAt :
    T.BetaFunction -> T.Dimension -> T.Regime -> Prop
  numericalBetaMonotoneAt :
    T.BetaFunction -> T.Conductance -> T.Dimension -> T.Regime -> Prop
  twoDimensionalBetaNegativeOverSampledFlowAt :
    T.BetaFunction -> T.Conductance -> T.Dimension -> T.Regime -> Prop
  numericalResultsSupportSingleScalingVariableAt :
    T.ScalingFunction -> T.BetaFunction -> T.Regime -> Prop
  numericalResultsMicroscopicallyDeriveContinuityAt :
    T.BetaFunction -> T.Regime -> Prop
  numericalResultsMicroscopicallyDeriveMonotonicityAt :
    T.BetaFunction -> T.Regime -> Prop
  finiteNumericsProveInfiniteVolumeLocalizationAt :
    T.System -> T.Regime -> Prop
  dominantChannelCountIndependentOfWidthInLargeLimitAt :
    T.Transmission -> T.Width -> T.Regime -> Prop
  channelArgumentSupportsMultichannelLandauerUseAt :
    T.Transmission -> T.Conductance -> T.Regime -> Prop

  sampledRangeExhaustsAllDisorderAndWidthsAt :
    T.Disorder -> T.Width -> T.Regime -> Prop
  finitePrecisionEffectsEliminatedAt :
    T.Error -> T.Regime -> Prop
  fittedCollapseUniqueOutsideSampledRangeAt :
    T.ScalingFunction -> T.Regime -> Prop
  conclusionsRestrictedToSampledAndExtrapolatedRegimesAt :
    T.System -> T.Regime -> Prop

  theoryUsesRecursiveScalingModelAt :
    NumericalScalingTheory -> T.System -> Prop
  recursiveScalingModelRepresentsWorldAt :
    T.System -> NumericalScalingWorld -> T.Regime -> Prop
  theoryClaimAt :
    NumericalScalingTheory -> T.System -> NumericalScalingClaim ->
      T.Regime -> Prop
  physicalClaimAt :
    NumericalScalingWorld -> T.System -> NumericalScalingClaim ->
      T.Regime -> Prop
  theoryUsesSharedLocalizationScalingModelAt :
    NumericalScalingTheory ->
      OneParameterLocalizationScalingModel
        T.System T.Width T.Conductance T.BetaFunction T.Dimension
          T.CriticalValue T.Regime ->
      Prop
  sharedLocalizationScalingModelRepresentsWorldAt :
    OneParameterLocalizationScalingModel
        T.System T.Width T.Conductance T.BetaFunction T.Dimension
          T.CriticalValue T.Regime ->
      NumericalScalingWorld -> Prop
  theoryAcceptsSharedLocalizationScalingClaimAt :
    NumericalScalingTheory ->
      OneParameterLocalizationScalingModel
        T.System T.Width T.Conductance T.BetaFunction T.Dimension
          T.CriticalValue T.Regime ->
      OneParameterLocalizationScalingClaim -> Prop
  worldRealizesSharedLocalizationScalingClaimAt :
    NumericalScalingWorld ->
      OneParameterLocalizationScalingModel
        T.System T.Width T.Conductance T.BetaFunction T.Dimension
          T.CriticalValue T.Regime ->
      OneParameterLocalizationScalingClaim -> Prop
  theoryUsesSharedResolventDecayLocalizationModelAt :
    NumericalScalingTheory ->
      ResolventDecayLocalizationModel
        T.System T.System T.Resolvent T.LocalizationLength T.Regime -> Prop
  sharedResolventDecayLocalizationModelRepresentsWorldAt :
    ResolventDecayLocalizationModel
        T.System T.System T.Resolvent T.LocalizationLength T.Regime ->
      NumericalScalingWorld -> Prop
  theoryAcceptsSharedResolventDecayLocalizationClaimAt :
    NumericalScalingTheory ->
      ResolventDecayLocalizationModel
        T.System T.System T.Resolvent T.LocalizationLength T.Regime ->
      ResolventDecayLocalizationClaim -> Prop
  worldRealizesSharedResolventDecayLocalizationClaimAt :
    NumericalScalingWorld ->
      ResolventDecayLocalizationModel
        T.System T.System T.Resolvent T.LocalizationLength T.Regime ->
      ResolventDecayLocalizationClaim -> Prop

namespace Framework

variable {T : NumericalScalingTypes}

/-- The sampled two- and three-dimensional sectors are distinct. -/
def DistinctDimensionalSectors (framework : Framework T) : Prop :=
  framework.twoDimensions ≠ framework.threeDimensions

/--
The printed readout is attached to the selected disorder, bar geometry,
localization length, transmission, conductance, conductivity, fitted scaling
function, beta function, and recursive matrix. This prevents equations
(1)-(9) from floating beside unrelated numerical data.
-/
def FormulaReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  let readout := framework.localizationScalingFormulaReadout
  readout.selectedDisorderValue =
      framework.disorderRealValueAt framework.disorderStrength /\
    readout.selectedCriticalDisorderValue =
        framework.criticalDisorderRealValueAt framework.criticalDisorder /\
      readout.selectedWidthValue =
          framework.widthRealValueAt framework.transverseWidth /\
        readout.selectedLengthValue =
            framework.lengthRealValueAt framework.barLength /\
          readout.selectedLocalizationLengthValue =
              framework.localizationLengthRealValueAt
                framework.finiteBarLocalizationLength
                framework.disorderStrength framework.transverseWidth /\
            readout.selectedInfiniteLocalizationLengthValue =
                framework.infiniteLocalizationLengthRealValueAt
                  framework.infiniteSystemLocalizationLength
                  framework.disorderStrength /\
              readout.selectedTransmissionValue =
                  framework.transmissionRealValueAt
                    framework.transmissionCoefficient /\
                readout.selectedConductanceValue =
                    framework.conductanceRealValueAt
                      framework.landauerConductance /\
                  readout.transmissionConductanceValueAt =
                    framework.landauerConductanceFunctionValueAt framework.landauerConductance /\
                  readout.selectedConductivityValue =
                      framework.conductivityRealValueAt
                        framework.macroscopicConductivity /\
                    ((readout.selectedDimensionValue = 2 /\
                        readout.selectedScalingFunctionValue =
                          framework.scalingFunctionRealValueAt
                            framework.twoDimensionalScalingFunction
                            readout.selectedScalingVariableValue /\
                        readout.scalingFunctionValueAt 2 =
                          framework.scalingFunctionRealValueAt framework.twoDimensionalScalingFunction) \/
                      (readout.selectedDimensionValue = 3 /\
                        readout.selectedScalingFunctionValue =
                          framework.scalingFunctionRealValueAt
                            framework.threeDimensionalScalingFunction
                            readout.selectedScalingVariableValue /\
                        readout.scalingFunctionValueAt 3 =
                          framework.scalingFunctionRealValueAt framework.threeDimensionalScalingFunction)) /\
                      readout.selectedBetaValue =
                          framework.betaRealValueAt
                            framework.conductanceBetaFunction
                            readout.selectedConductanceValue /\
                        readout.recursionMatrixValueAt
                            readout.selectedRecursionIndex =
                          framework.recursiveMatrix /\
                        readout.resolventTraceNormSquaredValueAt =
                          framework.resolventTraceNormSquaredRealValueAt framework.barResolvent

/-- Calibrated recursion and positive data, without choosing a sign for the limiting rate. -/
def SelectedRecursionAlgebraPackageAt
    (framework : Framework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.localizationScalingFormulaReadout.FormulaDomainAt /\
      framework.localizationScalingFormulaReadout.EquationTwoRecursiveResolventAt

/-- Reconstructed decay interpretation at fixed disorder and width, not a consequence of finite data. -/
def ResolventDecayInterpretationAt (framework : Framework T) : Prop :=
  framework.localizationScalingFormulaReadout.PhysicalResolventDecayNormalizationAt

/-- The physical finite-bar package retains actual negative decay rate and exact recursion. -/
def SelectedRecursiveFormulaPackageAt
    (framework : Framework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.localizationScalingFormulaReadout.FormulaDomainAt /\
      LocalizationScalingFormulaReadout.PhysicalResolventDecayNormalizationAt
          framework.localizationScalingFormulaReadout /\
        LocalizationScalingFormulaReadout.EquationTwoRecursiveResolventAt
          framework.localizationScalingFormulaReadout

/-- Equations (3)-(4) retained by the finite-size collapse route. -/
def SelectedFiniteSizeFormulaPackageAt
    (framework : Framework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.localizationScalingFormulaReadout.FormulaDomainAt /\
      LocalizationScalingFormulaReadout.EquationThreeFiniteSizeScalingAt
          framework.localizationScalingFormulaReadout /\
        LocalizationScalingFormulaReadout.EquationFourConductingBranchAsymptoticAt
          framework.localizationScalingFormulaReadout

/-- Equations (5)-(9) retained by the conductance reconstruction route. -/
def SelectedTransportFormulaPackageAt
    (framework : Framework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.localizationScalingFormulaReadout.FormulaDomainAt /\
      LocalizationScalingFormulaReadout.EquationsFiveThroughSevenTransportAt
          framework.localizationScalingFormulaReadout /\
        LocalizationScalingFormulaReadout.EquationsEightAndNineBetaAt
          framework.localizationScalingFormulaReadout

theorem selected_formula_packages_reconstruct_source_formula
    (framework : Framework T)
    (recursive : framework.SelectedRecursiveFormulaPackageAt)
    (finiteSize : framework.SelectedFiniteSizeFormulaPackageAt)
    (transport : framework.SelectedTransportFormulaPackageAt) :
    framework.localizationScalingFormulaReadout.ReconstructedSourceFormulaAt := by
  rcases recursive with ⟨_, domain, equationOne, equationTwo⟩
  rcases finiteSize with ⟨_, _, equationThree, equationFour⟩
  rcases transport with ⟨_, _, equationsFiveThroughSeven,
    equationsEightAndNine⟩
  exact
    ⟨domain, equationOne, equationTwo, equationThree, equationFour,
      equationsFiveThroughSeven, equationsEightAndNine⟩

def FiniteBarSetup (framework : Framework T) : Prop :=
  framework.systemUsesAndersonTightBindingModelAt
      framework.disorderedSystem framework.tightBindingHamiltonian
        framework.finiteBarRegime ∧
    framework.barHasLongitudinalLengthAndTransverseWidthAt
        framework.finiteBar framework.barLength framework.transverseWidth
          framework.twoDimensions framework.finiteBarRegime ∧
      framework.barLengthMuchGreaterThanWidthAt
          framework.barLength framework.transverseWidth
            framework.finiteBarRegime ∧
        framework.diagonalDisorderRectangularWithWidthAt
            framework.tightBindingHamiltonian framework.disorderStrength
              framework.finiteBarRegime ∧
          framework.nearestNeighborHoppingNormalizedAt
              framework.tightBindingHamiltonian framework.finiteBarRegime ∧
            framework.periodicTransverseBoundaryAt
                framework.periodicTransverseBoundary framework.finiteBar
                  framework.finiteBarRegime ∧
              framework.sliceHamiltonianAt
                framework.isolatedSlice framework.tightBindingHamiltonian
                  framework.finiteBar framework.finiteBarRegime

def RecursiveLocalizationCalculation (framework : Framework T) : Prop :=
  framework.FiniteBarSetup ->
    framework.localizationLengthDefinedFromResolventTransmissionAt
        framework.finiteBarLocalizationLength framework.barResolvent
          framework.finiteBar framework.recursiveRegime ∧
      framework.resolventConnectsFirstAndLastSlicesAt
          framework.barResolvent framework.finiteBar
            framework.recursiveRegime ∧
        framework.inverseResolventRecursionIdentityCalculatedAt
            framework.recursiveMatrix framework.barResolvent
              framework.tightBindingHamiltonian framework.recursiveRegime ∧
          framework.naiveRecursionNumericallyUnstableAt
              framework.recursiveMatrix framework.stoppingIteration
                framework.recursiveRegime ∧
            framework.regularMultiplicationStabilizesRecursionAt
                framework.recursiveMatrix framework.barResolvent
                  framework.stabilizationFrequency
                    framework.recursiveRegime ∧
              framework.stabilizationFrequencyVariationChecksAccuracyAt
                  framework.stabilizationFrequency
                    framework.targetRelativeError
                      framework.recursiveRegime ∧
                framework.localizationLengthVarianceIdentityCalculatedAt
                    framework.finiteBarLocalizationLength
                      framework.stoppingIteration framework.recursiveRegime ∧
                  framework.varianceCalculatedAlongsideMeanAt
                      framework.finiteBarLocalizationLength
                        framework.recursiveRegime ∧
                    framework.iterationStoppedAtTargetRelativeErrorAt
                        framework.stoppingIteration framework.targetRelativeError
                          framework.finiteBarLocalizationLength
                            framework.recursiveRegime ∧
                      framework.numericalAccuracyQuantitativelyControlledAt
                          framework.finiteBarLocalizationLength
                            framework.targetRelativeError
                              framework.recursiveRegime ∧
                        ¬framework.exactRecursionMakesFiniteExtrapolationExactAt
                          framework.recursiveMatrix
                            framework.finiteBarLocalizationLength
                              framework.recursiveRegime ∧
                          framework.SelectedRecursionAlgebraPackageAt

def EstablishedControlledFiniteBarLocalizationLength
    (framework : Framework T) : Prop :=
  framework.FiniteBarSetup ∧
    framework.RecursiveLocalizationCalculation ∧
      framework.inverseResolventRecursionIdentityCalculatedAt
          framework.recursiveMatrix framework.barResolvent
            framework.tightBindingHamiltonian framework.recursiveRegime ∧
        framework.regularMultiplicationStabilizesRecursionAt
            framework.recursiveMatrix framework.barResolvent
              framework.stabilizationFrequency framework.recursiveRegime ∧
          framework.numericalAccuracyQuantitativelyControlledAt
              framework.finiteBarLocalizationLength
                framework.targetRelativeError framework.recursiveRegime ∧
            ¬framework.exactRecursionMakesFiniteExtrapolationExactAt
              framework.recursiveMatrix framework.finiteBarLocalizationLength
                framework.recursiveRegime ∧
              framework.SelectedRecursiveFormulaPackageAt

theorem exact_recursion_and_error_control_establish_finite_bar_data
    (framework : Framework T)
    (setup : framework.FiniteBarSetup)
    (calculation : framework.RecursiveLocalizationCalculation)
    (normalization : framework.ResolventDecayInterpretationAt) :
    framework.EstablishedControlledFiniteBarLocalizationLength := by
  rcases calculation setup with
    ⟨_, _, recursion, _, stabilized, _, _, _, _, controlled, notExact,
      formulas⟩
  exact
    ⟨setup, calculation, recursion, stabilized, controlled, notExact,
      formulas.1, formulas.2.1, normalization, formulas.2.2⟩

theorem finite_bar_result_retains_recursive_formula_package
    (framework : Framework T)
    (finiteBar : framework.EstablishedControlledFiniteBarLocalizationLength) :
    framework.SelectedRecursiveFormulaPackageAt :=
  finiteBar.2.2.2.2.2.2

/-- Attenuation concerns increasing length at the fixed selected transverse width. -/
def ActualSelectedResolventDecayAt (framework : Framework T) : Prop :=
  0 < framework.localizationLengthRealValueAt framework.finiteBarLocalizationLength
    framework.disorderStrength framework.transverseWidth /\
  (∀ n, 2 <= n -> 0 < framework.resolventTraceNormSquaredRealValueAt framework.barResolvent n) /\
  Filter.Tendsto (framework.resolventTraceNormSquaredRealValueAt framework.barResolvent)
    Filter.atTop (nhds 0)

theorem the_controlled_finite_bar_result_exhibits_actual_resolvent_decay
    (framework : Framework T)
    (finiteBar : framework.EstablishedControlledFiniteBarLocalizationLength) :
    framework.ActualSelectedResolventDecayAt := by
  rcases framework.finite_bar_result_retains_recursive_formula_package finiteBar with
    ⟨calibration, domain, normalization, _⟩
  rcases calibration with ⟨_, _, _, _, length, _, _, _, _, _, _, _, _, kernel⟩
  have attenuates := framework.localizationScalingFormulaReadout
    |>.a_negative_normalized_log_rate_forces_actual_kernel_attenuation
      domain.2.2.2.1 domain.2.2.2.2.2.2.2 normalization
  change 0 < framework.localizationLengthRealValueAt _ _ _ /\
    (∀ n, 2 <= n -> 0 < framework.resolventTraceNormSquaredRealValueAt _ n) /\ _
  rw [← length, ← kernel]
  exact ⟨domain.2.2.2.1, domain.2.2.2.2.2.2.2, attenuates⟩

theorem the_physical_finite_bar_result_rejects_the_literal_positive_rate
    (framework : Framework T)
    (finiteBar : framework.EstablishedControlledFiniteBarLocalizationLength) :
    ¬framework.localizationScalingFormulaReadout.EquationOneResolventLocalizationLengthAt := by
  have formulas := framework.finite_bar_result_retains_recursive_formula_package finiteBar
  exact framework.localizationScalingFormulaReadout
    |>.positive_localization_length_separates_decay_from_the_printed_sign
      formulas.2.1.2.2.2.1 formulas.2.2.1

def SampledRangeLocalData (framework : Framework T) : Prop :=
  framework.twoDimensionalSampleRangeAt
      framework.disorderStrength framework.transverseWidth
        framework.sampledTwoDimensionalRegime ∧
    framework.threeDimensionalSampleRangeAt
      framework.disorderStrength framework.transverseWidth
        framework.sampledThreeDimensionalRegime

def SampledDataSetup (framework : Framework T) : Prop :=
  framework.EstablishedControlledFiniteBarLocalizationLength ∧
    framework.SampledRangeLocalData

theorem finite_bar_result_and_sampled_ranges_yield_sampled_data_setup
    (framework : Framework T)
    (finiteBar :
      framework.EstablishedControlledFiniteBarLocalizationLength)
    (ranges : framework.SampledRangeLocalData) :
    framework.SampledDataSetup :=
  ⟨finiteBar, ranges⟩

def FiniteSizeScalingCalculation (framework : Framework T) : Prop :=
  framework.SampledDataSetup ->
    framework.finiteBarLocalizationDataCalculatedAt
        framework.finiteBarLocalizationLength framework.disorderStrength
          framework.transverseWidth framework.twoDimensions
            framework.sampledTwoDimensionalRegime ∧
      framework.finiteBarLocalizationDataCalculatedAt
          framework.finiteBarLocalizationLength framework.disorderStrength
            framework.transverseWidth framework.threeDimensions
              framework.sampledThreeDimensionalRegime ∧
        framework.periodicWidthOneDataDimensionDependentAt
            framework.finiteBarLocalizationLength framework.twoDimensions
              framework.recursiveRegime ∧
          framework.scaleChangeIntroducedAt
              framework.transverseWidth framework.disorderScalingParameter
                framework.disorderStrength framework.recursiveRegime ∧
            framework.scalingParameterDependsOnlyOnDisorderAt
                framework.disorderScalingParameter framework.disorderStrength
                  framework.recursiveRegime ∧
              framework.collapseVarianceMinimizedAt
                  framework.disorderScalingParameter
                    framework.finiteBarLocalizationLength
                      framework.transverseWidth framework.recursiveRegime ∧
                framework.finiteSizeScalingCollapseAt
                    framework.finiteBarLocalizationLength
                      framework.transverseWidth
                        framework.twoDimensionalScalingFunction
                          framework.disorderScalingParameter
                            framework.sampledTwoDimensionalRegime ∧
                  framework.finiteSizeScalingCollapseAt
                      framework.finiteBarLocalizationLength
                        framework.transverseWidth
                          framework.threeDimensionalScalingFunction
                            framework.disorderScalingParameter
                              framework.sampledThreeDimensionalRegime ∧
                    framework.unitWidthExponentSelectedByRawDataAt
                        framework.transverseWidth framework.recursiveRegime ∧
                      ¬framework.scalingFunctionShapeAssumedBeforeFitAt
                          framework.twoDimensionalScalingFunction
                            framework.recursiveRegime ∧
                        ¬framework.dataCollapseProvesOneParameterScalingAt
                          framework.twoDimensionalScalingFunction
                            framework.recursiveRegime ∧
                          framework.SelectedFiniteSizeFormulaPackageAt

def EstablishedOneParameterFiniteSizeCollapse
    (framework : Framework T) : Prop :=
  framework.SampledDataSetup ∧
    framework.FiniteSizeScalingCalculation ∧
      framework.finiteSizeScalingCollapseAt
          framework.finiteBarLocalizationLength framework.transverseWidth
            framework.twoDimensionalScalingFunction
              framework.disorderScalingParameter
                framework.sampledTwoDimensionalRegime ∧
        framework.finiteSizeScalingCollapseAt
            framework.finiteBarLocalizationLength framework.transverseWidth
              framework.threeDimensionalScalingFunction
                framework.disorderScalingParameter
                  framework.sampledThreeDimensionalRegime ∧
          framework.unitWidthExponentSelectedByRawDataAt
              framework.transverseWidth framework.recursiveRegime ∧
            ¬framework.scalingFunctionShapeAssumedBeforeFitAt
                framework.twoDimensionalScalingFunction
                  framework.recursiveRegime ∧
              ¬framework.dataCollapseProvesOneParameterScalingAt
                framework.twoDimensionalScalingFunction
                  framework.recursiveRegime ∧
                framework.SelectedFiniteSizeFormulaPackageAt

theorem raw_finite_size_data_establish_scaling_collapse
    (framework : Framework T)
    (setup : framework.SampledDataSetup)
    (calculation : framework.FiniteSizeScalingCalculation) :
    framework.EstablishedOneParameterFiniteSizeCollapse := by
  rcases calculation setup with
    ⟨_, _, _, _, _, _, collapse2, collapse3, unitExponent,
      noShapeAssumption, notProof, formulas⟩
  exact
    ⟨setup, calculation, collapse2, collapse3, unitExponent,
      noShapeAssumption, notProof, formulas⟩

theorem finite_size_collapse_retains_formula_package
    (framework : Framework T)
    (collapse : framework.EstablishedOneParameterFiniteSizeCollapse) :
    framework.SelectedFiniteSizeFormulaPackageAt :=
  collapse.2.2.2.2.2.2.2

def TwoDimensionalBranchCalculation (framework : Framework T) : Prop :=
  framework.EstablishedOneParameterFiniteSizeCollapse ->
    framework.scalingFunctionMonotoneAt
        framework.twoDimensionalScalingFunction
          framework.disorderScalingParameter
            framework.sampledTwoDimensionalRegime ∧
      framework.infiniteLocalizationLengthIdentifiedAsLargeWidthLimitAt
          framework.infiniteSystemLocalizationLength
            framework.finiteBarLocalizationLength framework.transverseWidth
              framework.sampledTwoDimensionalRegime ∧
        framework.infiniteLocalizationLengthFiniteAt
            framework.infiniteSystemLocalizationLength
              framework.disorderStrength framework.twoDimensions
                framework.sampledTwoDimensionalRegime ∧
          framework.noSingularityObservedDownToMinimumDisorderAt
              framework.twoDimensionalScalingFunction
                framework.disorderStrength
                  framework.sampledTwoDimensionalRegime ∧
            framework.sampledDataContainOnlyLocalizedStatesAt
                framework.twoDimensions framework.disorderStrength
                  framework.transverseWidth
                    framework.sampledTwoDimensionalRegime ∧
              framework.transitionIfPresentLiesBelowSampledDisorderAt
                  framework.criticalDisorder framework.disorderStrength
                    framework.sampledTwoDimensionalRegime ∧
                ¬framework.allTwoDimensionalDisordersProvedLocalizedAt
                  framework.disorderedSystem framework.infiniteVolumeRegime

def EstablishedSampledTwoDimensionalLocalization
    (framework : Framework T) : Prop :=
  framework.EstablishedOneParameterFiniteSizeCollapse ∧
    framework.TwoDimensionalBranchCalculation ∧
      framework.infiniteLocalizationLengthFiniteAt
          framework.infiniteSystemLocalizationLength
            framework.disorderStrength framework.twoDimensions
              framework.sampledTwoDimensionalRegime ∧
        framework.sampledDataContainOnlyLocalizedStatesAt
            framework.twoDimensions framework.disorderStrength
              framework.transverseWidth framework.sampledTwoDimensionalRegime ∧
          framework.transitionIfPresentLiesBelowSampledDisorderAt
              framework.criticalDisorder framework.disorderStrength
                framework.sampledTwoDimensionalRegime ∧
            ¬framework.allTwoDimensionalDisordersProvedLocalizedAt
              framework.disorderedSystem framework.infiniteVolumeRegime

theorem lower_branch_establishes_localization_only_in_sampled_two_dimensional_range
    (framework : Framework T)
    (collapse : framework.EstablishedOneParameterFiniteSizeCollapse)
    (calculation : framework.TwoDimensionalBranchCalculation) :
    framework.EstablishedSampledTwoDimensionalLocalization := by
  rcases calculation collapse with
    ⟨_, _, finite, _, localized, belowRange, notAllDisorder⟩
  exact
    ⟨collapse, calculation, finite, localized, belowRange, notAllDisorder⟩

def ThreeDimensionalBranchCalculation (framework : Framework T) : Prop :=
  framework.EstablishedOneParameterFiniteSizeCollapse ->
    framework.threeDimensionalScalingHasTwoBranchesAt
        framework.threeDimensionalScalingFunction
          framework.sampledThreeDimensionalRegime ∧
      framework.scalingFunctionSingularAtBranchSeparationAt
          framework.threeDimensionalScalingFunction
            framework.branchSeparationValue
              framework.sampledThreeDimensionalRegime ∧
        framework.lowerBranchFlowsLocalizedAt
            framework.threeDimensionalScalingFunction
              framework.localizedRegime ∧
          framework.upperBranchFlowsConductingAt
              framework.threeDimensionalScalingFunction
                framework.conductingRegime ∧
            framework.criticalDisorderEstimatedAt
                framework.criticalDisorder framework.targetRelativeError
                  framework.criticalRegime ∧
              framework.conductivityDropsContinuouslyAtCriticalDisorderAt
                  framework.macroscopicConductivity
                    framework.criticalDisorder framework.criticalRegime ∧
                framework.criticalExponentsFittedAt
                    framework.localizationExponent
                      framework.conductivityExponent
                        framework.targetRelativeError
                          framework.criticalRegime ∧
                  framework.localizationAndConductivityExponentsEqualWithinErrorAt
                      framework.localizationExponent
                        framework.conductivityExponent
                          framework.targetRelativeError
                            framework.criticalRegime ∧
                    ¬framework.criticalValueAndExponentsExactAt
                      framework.criticalDisorder
                        framework.localizationExponent
                          framework.conductivityExponent
                            framework.criticalRegime

def EstablishedThreeDimensionalAndersonTransition
    (framework : Framework T) : Prop :=
  framework.EstablishedOneParameterFiniteSizeCollapse ∧
    framework.ThreeDimensionalBranchCalculation ∧
      framework.threeDimensionalScalingHasTwoBranchesAt
          framework.threeDimensionalScalingFunction
            framework.sampledThreeDimensionalRegime ∧
        framework.scalingFunctionSingularAtBranchSeparationAt
            framework.threeDimensionalScalingFunction
              framework.branchSeparationValue
                framework.sampledThreeDimensionalRegime ∧
          framework.lowerBranchFlowsLocalizedAt
            framework.threeDimensionalScalingFunction
              framework.localizedRegime ∧
          framework.upperBranchFlowsConductingAt
              framework.threeDimensionalScalingFunction
                framework.conductingRegime ∧
            framework.criticalDisorderEstimatedAt
                framework.criticalDisorder framework.targetRelativeError
                  framework.criticalRegime ∧
              framework.criticalExponentsFittedAt
                  framework.localizationExponent framework.conductivityExponent
                    framework.targetRelativeError framework.criticalRegime ∧
                ¬framework.criticalValueAndExponentsExactAt
                  framework.criticalDisorder framework.localizationExponent
                    framework.conductivityExponent framework.criticalRegime

theorem two_branches_and_fits_establish_three_dimensional_transition
    (framework : Framework T)
    (collapse : framework.EstablishedOneParameterFiniteSizeCollapse)
    (calculation : framework.ThreeDimensionalBranchCalculation) :
    framework.EstablishedThreeDimensionalAndersonTransition := by
  rcases calculation collapse with
    ⟨branches, separation, lower, upper, critical, _, exponents, _,
      notExact⟩
  exact
    ⟨collapse, calculation, branches, separation, lower, upper, critical,
      exponents, notExact⟩

def ConductanceReconstructionLocalData
    (framework : Framework T) : Prop :=
  framework.longBarTransmissionExponentialInLocalizationLengthAt
      framework.transmissionCoefficient framework.barLength
        framework.finiteBarLocalizationLength framework.conductanceRegime ∧
    framework.landauerRelationAssumedAt
        framework.transmissionCoefficient framework.landauerConductance
          framework.conductanceRegime ∧
      framework.fixedAspectRatioSelectedAt
          framework.barLength framework.transverseWidth
            framework.conductanceRegime ∧
        framework.conductanceDependsOnlyOnTransmissionAt
            framework.landauerConductance framework.transmissionCoefficient
              framework.conductanceRegime ∧
          framework.dominantChannelAssumptionAt
            framework.transmissionCoefficient framework.conductanceRegime

def ConductanceReconstructionSetup (framework : Framework T) : Prop :=
  framework.EstablishedOneParameterFiniteSizeCollapse ∧
    framework.ConductanceReconstructionLocalData

theorem scaling_collapse_and_conductance_data_yield_reconstruction_setup
    (framework : Framework T)
    (collapse : framework.EstablishedOneParameterFiniteSizeCollapse)
    (localData : framework.ConductanceReconstructionLocalData) :
    framework.ConductanceReconstructionSetup :=
  ⟨collapse, localData⟩

def ConductanceFlowCalculation (framework : Framework T) : Prop :=
  framework.ConductanceReconstructionSetup ->
    framework.largeConductanceRelationCalculatedAt
        framework.landauerConductance framework.transverseWidth
          framework.barLength framework.disorderScalingParameter
            framework.conductanceRegime ∧
      framework.conductivityInverseScalingParameterAt
          framework.macroscopicConductivity framework.disorderScalingParameter
            framework.conductanceRegime ∧
        framework.betaFunctionDerivedFromScalingFunctionAt
            framework.conductanceBetaFunction
              framework.threeDimensionalScalingFunction
                framework.landauerConductance framework.conductanceRegime ∧
          framework.localizedConductanceBetaAsymptoticAt
              framework.conductanceBetaFunction framework.landauerConductance
                framework.localizedRegime ∧
            framework.twoDimensionalConductanceBetaAsymptoticAt
                framework.conductanceBetaFunction framework.landauerConductance
                  framework.sampledTwoDimensionalRegime ∧
              framework.threeDimensionalConductanceBetaAsymptoticAt
                framework.conductanceBetaFunction framework.landauerConductance
                  framework.sampledThreeDimensionalRegime ∧
                framework.SelectedTransportFormulaPackageAt

def EstablishedReconstructedConductanceFlow
    (framework : Framework T) : Prop :=
  framework.ConductanceReconstructionSetup ∧
    framework.ConductanceFlowCalculation ∧
      framework.conductivityInverseScalingParameterAt
          framework.macroscopicConductivity framework.disorderScalingParameter
            framework.conductanceRegime ∧
        framework.betaFunctionDerivedFromScalingFunctionAt
            framework.conductanceBetaFunction
              framework.threeDimensionalScalingFunction
                framework.landauerConductance framework.conductanceRegime ∧
          framework.localizedConductanceBetaAsymptoticAt
              framework.conductanceBetaFunction framework.landauerConductance
                framework.localizedRegime ∧
            framework.twoDimensionalConductanceBetaAsymptoticAt
                framework.conductanceBetaFunction framework.landauerConductance
                  framework.sampledTwoDimensionalRegime ∧
              framework.threeDimensionalConductanceBetaAsymptoticAt
                framework.conductanceBetaFunction framework.landauerConductance
                  framework.sampledThreeDimensionalRegime ∧
                framework.SelectedTransportFormulaPackageAt

theorem transmission_and_scaling_collapse_establish_conductance_flow
    (framework : Framework T)
    (setup : framework.ConductanceReconstructionSetup)
    (calculation : framework.ConductanceFlowCalculation) :
    framework.EstablishedReconstructedConductanceFlow := by
  rcases calculation setup with
    ⟨_, conductivity, beta, localized, beta2, beta3, formulas⟩
  exact
    ⟨setup, calculation, conductivity, beta, localized, beta2, beta3,
      formulas⟩

theorem conductance_flow_retains_transport_formula_package
    (framework : Framework T)
    (flow : framework.EstablishedReconstructedConductanceFlow) :
    framework.SelectedTransportFormulaPackageAt :=
  flow.2.2.2.2.2.2.2

theorem the_reconstructed_flow_has_a_calibrated_actual_nonvacuous_beta
    (framework : Framework T) (flow : framework.EstablishedReconstructedConductanceFlow) :
    framework.localizationScalingFormulaReadout.scaleTrajectory.NonvacuousBetaAt
      (framework.betaRealValueAt framework.conductanceBetaFunction)
      (Real.log framework.localizationScalingFormulaReadout.selectedWidthValue) := by
  have transport := framework.conductance_flow_retains_transport_formula_package flow
  have scaling := framework.finite_size_collapse_retains_formula_package flow.1.1
  rcases transport.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, beta, _⟩
  exact framework.localizationScalingFormulaReadout.reconstructed_conductance_calibrates_a_nonvacuous_beta_derivative
    (framework.betaRealValueAt framework.conductanceBetaFunction) transport.2.1 scaling.2.2.1
    transport.2.2.1.1 transport.2.2.2 beta

theorem conductance_flow_retains_reconstructed_equations_with_the_literal_rate_separate
    (framework : Framework T)
    (finiteBar : framework.EstablishedControlledFiniteBarLocalizationLength)
    (collapse : framework.EstablishedOneParameterFiniteSizeCollapse)
    (flow : framework.EstablishedReconstructedConductanceFlow) :
    framework.localizationScalingFormulaReadout.ReconstructedSourceFormulaAt :=
  framework.selected_formula_packages_reconstruct_source_formula
    (framework.finite_bar_result_retains_recursive_formula_package finiteBar)
    (framework.finite_size_collapse_retains_formula_package collapse)
    (framework.conductance_flow_retains_transport_formula_package flow)

def NumericalSupportCalculation (framework : Framework T) : Prop :=
  framework.EstablishedReconstructedConductanceFlow ->
    framework.numericalBetaContinuousAt
        framework.conductanceBetaFunction framework.twoDimensions
          framework.conductanceRegime ∧
      framework.numericalBetaContinuousAt
          framework.conductanceBetaFunction framework.threeDimensions
            framework.conductanceRegime ∧
        framework.numericalBetaMonotoneAt
            framework.conductanceBetaFunction framework.landauerConductance
              framework.twoDimensions framework.conductanceRegime ∧
        framework.numericalBetaMonotoneAt
            framework.conductanceBetaFunction framework.landauerConductance
              framework.threeDimensions framework.conductanceRegime ∧
            framework.twoDimensionalBetaNegativeOverSampledFlowAt
                framework.conductanceBetaFunction
                  framework.landauerConductance framework.twoDimensions
                    framework.conductanceRegime ∧
              framework.numericalResultsSupportSingleScalingVariableAt
                framework.threeDimensionalScalingFunction
                  framework.conductanceBetaFunction
                    framework.conductanceRegime ∧
              ¬framework.numericalResultsMicroscopicallyDeriveContinuityAt
                  framework.conductanceBetaFunction
                    framework.infiniteVolumeRegime ∧
                ¬framework.numericalResultsMicroscopicallyDeriveMonotonicityAt
                    framework.conductanceBetaFunction
                      framework.infiniteVolumeRegime ∧
                  ¬framework.finiteNumericsProveInfiniteVolumeLocalizationAt
                      framework.disorderedSystem
                        framework.infiniteVolumeRegime ∧
                    framework.dominantChannelCountIndependentOfWidthInLargeLimitAt
                        framework.transmissionCoefficient
                          framework.transverseWidth
                            framework.conductanceRegime ∧
                      framework.channelArgumentSupportsMultichannelLandauerUseAt
                        framework.transmissionCoefficient
                          framework.landauerConductance
                            framework.conductanceRegime

def EstablishedNumericalScalingSupport (framework : Framework T) : Prop :=
  framework.EstablishedReconstructedConductanceFlow ∧
    framework.NumericalSupportCalculation ∧
      framework.numericalBetaContinuousAt
          framework.conductanceBetaFunction framework.twoDimensions
            framework.conductanceRegime ∧
        framework.numericalBetaMonotoneAt
            framework.conductanceBetaFunction framework.landauerConductance
              framework.twoDimensions framework.conductanceRegime ∧
          framework.numericalBetaContinuousAt
              framework.conductanceBetaFunction framework.threeDimensions
                framework.conductanceRegime ∧
            framework.numericalBetaMonotoneAt
                framework.conductanceBetaFunction
                  framework.landauerConductance framework.threeDimensions
                    framework.conductanceRegime ∧
              framework.twoDimensionalBetaNegativeOverSampledFlowAt
                  framework.conductanceBetaFunction
                    framework.landauerConductance framework.twoDimensions
                      framework.conductanceRegime ∧
                framework.numericalResultsSupportSingleScalingVariableAt
              framework.threeDimensionalScalingFunction
                framework.conductanceBetaFunction framework.conductanceRegime ∧
              ¬framework.numericalResultsMicroscopicallyDeriveContinuityAt
                framework.conductanceBetaFunction
                  framework.infiniteVolumeRegime ∧
                ¬framework.finiteNumericsProveInfiniteVolumeLocalizationAt
                framework.disorderedSystem framework.infiniteVolumeRegime

theorem numerical_beta_supports_but_does_not_prove_scaling_assumptions
    (framework : Framework T)
    (flow : framework.EstablishedReconstructedConductanceFlow)
    (calculation : framework.NumericalSupportCalculation) :
    framework.EstablishedNumericalScalingSupport := by
  rcases calculation flow with
    ⟨continuous2, continuous3, monotone2, monotone3, negative2,
      singleVariable, notContinuityProof, _, notInfiniteProof, _, _⟩
  exact
    ⟨flow, calculation, continuous2, monotone2, continuous3, monotone3,
      negative2, singleVariable, notContinuityProof, notInfiniteProof⟩

def ScopeAssessmentSetup (framework : Framework T) : Prop :=
  framework.EstablishedControlledFiniteBarLocalizationLength ∧
    framework.EstablishedOneParameterFiniteSizeCollapse ∧
      framework.EstablishedSampledTwoDimensionalLocalization ∧
        framework.EstablishedThreeDimensionalAndersonTransition ∧
          framework.EstablishedNumericalScalingSupport

def ScopeAssessment (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ->
    ¬framework.sampledRangeExhaustsAllDisorderAndWidthsAt
        framework.disorderStrength framework.transverseWidth
          framework.infiniteVolumeRegime ∧
      ¬framework.finitePrecisionEffectsEliminatedAt
          framework.targetRelativeError framework.recursiveRegime ∧
        ¬framework.fittedCollapseUniqueOutsideSampledRangeAt
            framework.twoDimensionalScalingFunction
              framework.infiniteVolumeRegime ∧
          framework.conclusionsRestrictedToSampledAndExtrapolatedRegimesAt
            framework.disorderedSystem framework.infiniteVolumeRegime

def EstablishedQualifiedScope (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ∧
    framework.ScopeAssessment ∧
      ¬framework.sampledRangeExhaustsAllDisorderAndWidthsAt
          framework.disorderStrength framework.transverseWidth
            framework.infiniteVolumeRegime ∧
        ¬framework.fittedCollapseUniqueOutsideSampledRangeAt
            framework.twoDimensionalScalingFunction
              framework.infiniteVolumeRegime ∧
          framework.conclusionsRestrictedToSampledAndExtrapolatedRegimesAt
            framework.disorderedSystem framework.infiniteVolumeRegime

theorem finite_ranges_and_numerical_status_limit_the_conclusions
    (framework : Framework T)
    (setup : framework.ScopeAssessmentSetup)
    (assessment : framework.ScopeAssessment) :
    framework.EstablishedQualifiedScope := by
  rcases assessment setup with
    ⟨finiteRange, _, nonunique, restricted⟩
  exact ⟨setup, assessment, finiteRange, nonunique, restricted⟩

def CompleteScopedResult (framework : Framework T) : Prop :=
  framework.EstablishedControlledFiniteBarLocalizationLength ∧
    framework.EstablishedOneParameterFiniteSizeCollapse ∧
      framework.EstablishedSampledTwoDimensionalLocalization ∧
        framework.EstablishedThreeDimensionalAndersonTransition ∧
          framework.EstablishedReconstructedConductanceFlow ∧
            framework.EstablishedNumericalScalingSupport ∧
              framework.EstablishedQualifiedScope ∧
                framework.DistinctDimensionalSectors

theorem all_routes_establish_complete_scoped_result
    (framework : Framework T)
    (finiteBar :
      framework.EstablishedControlledFiniteBarLocalizationLength)
    (collapse : framework.EstablishedOneParameterFiniteSizeCollapse)
    (twoDimensional :
      framework.EstablishedSampledTwoDimensionalLocalization)
    (threeDimensional :
      framework.EstablishedThreeDimensionalAndersonTransition)
    (conductance :
      framework.EstablishedReconstructedConductanceFlow)
    (support : framework.EstablishedNumericalScalingSupport)
    (scope : framework.EstablishedQualifiedScope)
    (distinct : framework.DistinctDimensionalSectors) :
    framework.CompleteScopedResult :=
  ⟨finiteBar, collapse, twoDimensional, threeDimensional, conductance,
    support, scope, distinct⟩

def ClaimHolds
    (framework : Framework T) : NumericalScalingClaim -> Prop
  | .controlledFiniteBarLocalizationLength =>
      framework.EstablishedControlledFiniteBarLocalizationLength
  | .oneParameterFiniteSizeCollapse =>
      framework.EstablishedOneParameterFiniteSizeCollapse
  | .sampledTwoDimensionalLocalization =>
      framework.EstablishedSampledTwoDimensionalLocalization
  | .threeDimensionalAndersonTransition =>
      framework.EstablishedThreeDimensionalAndersonTransition
  | .reconstructedConductanceFlow =>
      framework.EstablishedReconstructedConductanceFlow
  | .numericalScalingSupport =>
      framework.EstablishedNumericalScalingSupport
  | .qualifiedScope => framework.EstablishedQualifiedScope
  | .completeScopedResult => framework.CompleteScopedResult

def theoryModelContext (framework : Framework T) :
    TheoryModelContext
      NumericalScalingWorld NumericalScalingTheory T.System
        NumericalScalingClaim T.Regime where
  modelOf := fun system theory =>
    framework.theoryUsesRecursiveScalingModelAt theory system
  represents := fun system world regime =>
    framework.recursiveScalingModelRepresentsWorldAt system world regime
  modelEntails := fun system claim regime =>
    system = framework.disorderedSystem ∧
      regime = framework.recursiveRegime ∧
        framework.ClaimHolds claim
  theoryEntails := fun theory claim regime =>
    framework.theoryClaimAt
      theory framework.disorderedSystem claim regime
  trueIn := fun world claim regime =>
    framework.physicalClaimAt
      world framework.disorderedSystem claim regime

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryModelContext.ModelConclusionsTransferToTheory
      framework.disorderedSystem .recursiveFiniteSizeLocalizationScaling
        framework.recursiveRegime ∧
    framework.theoryModelContext.ModelConclusionsAreWorldSound
      framework.disorderedSystem .disorderedElectronicMaterial
        framework.recursiveRegime

def TheoryModelGroundedCompleteResult (framework : Framework T) : Prop :=
  framework.CompleteScopedResult ∧
    framework.TheoryModelGrounding

theorem complete_result_and_grounding_establish_grounded_result
    (framework : Framework T)
    (result : framework.CompleteScopedResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.TheoryModelGroundedCompleteResult :=
  ⟨result, grounding⟩

theorem grounded_result_transfers_every_claim
    (framework : Framework T)
    (grounded : framework.TheoryModelGroundedCompleteResult)
    (claim : NumericalScalingClaim)
    (holds : framework.ClaimHolds claim) :
    framework.theoryClaimAt
        .recursiveFiniteSizeLocalizationScaling framework.disorderedSystem
          claim framework.recursiveRegime ∧
      framework.physicalClaimAt
        .disorderedElectronicMaterial framework.disorderedSystem claim
          framework.recursiveRegime := by
  have modelConclusion :
      framework.theoryModelContext.modelEntails
        framework.disorderedSystem claim framework.recursiveRegime :=
    ⟨rfl, rfl, holds⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        framework.theoryModelContext framework.disorderedSystem
          .recursiveFiniteSizeLocalizationScaling claim
            framework.recursiveRegime modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        framework.theoryModelContext framework.disorderedSystem
          .disorderedElectronicMaterial claim framework.recursiveRegime
            modelConclusion grounded.2.2⟩

def toOneParameterLocalizationScalingContext
    (framework : Framework T) :
    OneParameterLocalizationScalingContext
      T.System T.Width T.Conductance T.BetaFunction T.Dimension
        T.CriticalValue T.Regime where
  selectedSystem := framework.disorderedSystem
  selectedObservationScale := framework.transverseWidth
  selectedScalingVariable := framework.landauerConductance
  selectedFlowFunction := framework.conductanceBetaFunction
  selectedTwoDimensions := framework.twoDimensions
  selectedThreeDimensions := framework.threeDimensions
  selectedUnstableSeparator := framework.branchSeparationValue
  selectedRegime := framework.conductanceRegime
  finiteScaleDisorderedSystemSelectedAt :=
    fun system observation _ =>
      system = framework.disorderedSystem ∧
        observation = framework.transverseWidth ∧
          framework.FiniteBarSetup
  singleVariableScaleClosureAt :=
    fun scalingValue scale _ =>
      scalingValue = framework.landauerConductance ∧
        scale = framework.transverseWidth ∧
          framework.twoDimensionalSampleRangeAt
              framework.disorderStrength framework.transverseWidth
                framework.sampledTwoDimensionalRegime ∧
            framework.threeDimensionalSampleRangeAt
                framework.disorderStrength framework.transverseWidth
                  framework.sampledThreeDimensionalRegime ∧
              framework.finiteSizeScalingCollapseAt
                  framework.finiteBarLocalizationLength
                    framework.transverseWidth
                      framework.twoDimensionalScalingFunction
                        framework.disorderScalingParameter
                          framework.sampledTwoDimensionalRegime ∧
                framework.finiteSizeScalingCollapseAt
                    framework.finiteBarLocalizationLength
                      framework.transverseWidth
                        framework.threeDimensionalScalingFunction
                          framework.disorderScalingParameter
                            framework.sampledThreeDimensionalRegime ∧
                  framework.numericalResultsSupportSingleScalingVariableAt
                    framework.threeDimensionalScalingFunction
                      framework.conductanceBetaFunction
                        framework.conductanceRegime
  flowFunctionSpecifiedFromScaleClosureAt :=
    fun scalingValue flow scale _ =>
      scalingValue = framework.landauerConductance ∧
        flow = framework.conductanceBetaFunction ∧
          scale = framework.transverseWidth ∧
            framework.longBarTransmissionExponentialInLocalizationLengthAt
                framework.transmissionCoefficient framework.barLength
                  framework.finiteBarLocalizationLength
                    framework.conductanceRegime ∧
              framework.landauerRelationAssumedAt
                  framework.transmissionCoefficient framework.landauerConductance
                    framework.conductanceRegime ∧
                framework.fixedAspectRatioSelectedAt
                    framework.barLength framework.transverseWidth
                      framework.conductanceRegime ∧
                  framework.conductanceDependsOnlyOnTransmissionAt
                      framework.landauerConductance
                        framework.transmissionCoefficient
                          framework.conductanceRegime ∧
                    framework.dominantChannelAssumptionAt
                        framework.transmissionCoefficient
                          framework.conductanceRegime ∧
                      framework.betaFunctionDerivedFromScalingFunctionAt
                        framework.conductanceBetaFunction
                          framework.threeDimensionalScalingFunction
                            framework.landauerConductance
                              framework.conductanceRegime ∧
                        framework.localizationScalingFormulaReadout.scaleTrajectory.NonvacuousBetaAt
                          (framework.betaRealValueAt framework.conductanceBetaFunction)
                          (Real.log framework.localizationScalingFormulaReadout.selectedWidthValue)
  flowContinuousAt :=
    fun flow dimension _ =>
      flow = framework.conductanceBetaFunction ∧
        framework.numericalBetaContinuousAt
          framework.conductanceBetaFunction dimension framework.conductanceRegime
  flowMonotoneAt :=
    fun flow scalingValue dimension _ =>
      flow = framework.conductanceBetaFunction ∧
        scalingValue = framework.landauerConductance ∧
          framework.numericalBetaMonotoneAt
            framework.conductanceBetaFunction framework.landauerConductance
              dimension framework.conductanceRegime
  localizedAsymptoticAt :=
    fun flow scalingValue _ =>
      flow = framework.conductanceBetaFunction ∧
        scalingValue = framework.landauerConductance ∧
          framework.localizedConductanceBetaAsymptoticAt
            framework.conductanceBetaFunction framework.landauerConductance
              framework.localizedRegime
  diffusiveAsymptoticAt :=
    fun flow scalingValue dimension _ =>
      flow = framework.conductanceBetaFunction ∧
        scalingValue = framework.landauerConductance ∧
          dimension = framework.threeDimensions ∧
            framework.threeDimensionalConductanceBetaAsymptoticAt
              framework.conductanceBetaFunction framework.landauerConductance
                framework.sampledThreeDimensionalRegime
  twoDimensionalNegativeFlowAt :=
    fun flow scalingValue dimension _ =>
      flow = framework.conductanceBetaFunction ∧
        scalingValue = framework.landauerConductance ∧
          dimension = framework.twoDimensions ∧
            framework.twoDimensionalBetaNegativeOverSampledFlowAt
              framework.conductanceBetaFunction framework.landauerConductance
                framework.twoDimensions framework.conductanceRegime
  twoDimensionalLocalizedBranchAt :=
    fun scalingValue dimension _ =>
      scalingValue = framework.landauerConductance ∧
        dimension = framework.twoDimensions ∧
          framework.twoDimensionalBetaNegativeOverSampledFlowAt
              framework.conductanceBetaFunction framework.landauerConductance
                framework.twoDimensions framework.conductanceRegime ∧
            framework.localizedConductanceBetaAsymptoticAt
                framework.conductanceBetaFunction framework.landauerConductance
                  framework.localizedRegime ∧
              framework.infiniteLocalizationLengthFiniteAt
                  framework.infiniteSystemLocalizationLength
                    framework.disorderStrength framework.twoDimensions
                      framework.sampledTwoDimensionalRegime ∧
                framework.sampledDataContainOnlyLocalizedStatesAt
                  framework.twoDimensions framework.disorderStrength
                    framework.transverseWidth
                      framework.sampledTwoDimensionalRegime
  threeDimensionalUnstableSeparatorAt :=
    fun flow separator dimension _ =>
      flow = framework.conductanceBetaFunction ∧
        separator = framework.branchSeparationValue ∧
          dimension = framework.threeDimensions ∧
            framework.threeDimensionalScalingHasTwoBranchesAt
                framework.threeDimensionalScalingFunction
                  framework.sampledThreeDimensionalRegime ∧
              framework.scalingFunctionSingularAtBranchSeparationAt
                  framework.threeDimensionalScalingFunction
                    framework.branchSeparationValue
                      framework.sampledThreeDimensionalRegime ∧
                framework.lowerBranchFlowsLocalizedAt
                    framework.threeDimensionalScalingFunction
                      framework.localizedRegime ∧
                  framework.upperBranchFlowsConductingAt
                    framework.threeDimensionalScalingFunction
                      framework.conductingRegime
  conclusionScopeRetainedAt :=
    fun system _ =>
      system = framework.disorderedSystem ∧
        framework.conclusionsRestrictedToSampledAndExtrapolatedRegimesAt
          framework.disorderedSystem framework.infiniteVolumeRegime
  microscopicOneParameterDerivationEstablishedAt :=
    fun _ _ =>
      framework.dataCollapseProvesOneParameterScalingAt
        framework.twoDimensionalScalingFunction framework.recursiveRegime
  unconditionalInfiniteVolumeLocalizationEstablishedAt :=
    fun system _ _ =>
      framework.allTwoDimensionalDisordersProvedLocalizedAt
          system framework.infiniteVolumeRegime ∨
        framework.finiteNumericsProveInfiniteVolumeLocalizationAt
          system framework.infiniteVolumeRegime
  exactCriticalDataEstablishedAt :=
    fun separator _ =>
      separator = framework.branchSeparationValue ∧
        framework.criticalValueAndExponentsExactAt
          framework.criticalDisorder framework.localizationExponent
            framework.conductivityExponent framework.criticalRegime

def sharedLocalizationScalingModel
    (framework : Framework T) :
    OneParameterLocalizationScalingModel
      T.System T.Width T.Conductance T.BetaFunction T.Dimension
        T.CriticalValue T.Regime :=
  framework.toOneParameterLocalizationScalingContext.selectedModel

theorem one_parameter_localization_scaling_model_retains_paper_semantics
    (framework : Framework T) :
    framework.toOneParameterLocalizationScalingContext
      |>.SelectedOneParameterLocalizationScalingSemanticsAt
        framework.sharedLocalizationScalingModel :=
  rfl

theorem finite_bar_inputs_make_shared_finite_scale_setup
    (framework : Framework T)
    (setup : framework.FiniteBarSetup) :
    framework.toOneParameterLocalizationScalingContext
      |>.FiniteScaleSetupAt framework.sharedLocalizationScalingModel :=
  ⟨framework.one_parameter_localization_scaling_model_retains_paper_semantics,
    rfl, rfl, setup⟩

def toOneParameterLocalizationScalingInterpretation
    (framework : Framework T) :
      OneParameterLocalizationScalingInterpretation
      NumericalScalingTheory NumericalScalingWorld T.System T.Width
        T.Conductance T.BetaFunction T.Dimension T.CriticalValue T.Regime where
  theoryUsesOneParameterLocalizationScalingModel :=
    fun theory model =>
      model = framework.sharedLocalizationScalingModel ∧
        framework.FiniteBarSetup ∧
          framework.theoryUsesSharedLocalizationScalingModelAt theory model
  oneParameterLocalizationScalingModelRepresentsWorld :=
    fun model world =>
      model = framework.sharedLocalizationScalingModel ∧
        framework.FiniteBarSetup ∧
          framework.sharedLocalizationScalingModelRepresentsWorldAt model world
  theoryClaim := framework.theoryAcceptsSharedLocalizationScalingClaimAt
  physicalClaim := framework.worldRealizesSharedLocalizationScalingClaimAt

theorem source_inputs_make_shared_scaling_route_applicable
    (framework : Framework T)
    (finiteBar : framework.EstablishedControlledFiniteBarLocalizationLength)
    (collapse : framework.EstablishedOneParameterFiniteSizeCollapse)
    (twoDimensional :
      framework.EstablishedSampledTwoDimensionalLocalization)
    (threeDimensional :
      framework.EstablishedThreeDimensionalAndersonTransition)
    (conductance : framework.EstablishedReconstructedConductanceFlow)
    (support : framework.EstablishedNumericalScalingSupport)
    (scope : framework.EstablishedQualifiedScope)
    (distinct : framework.DistinctDimensionalSectors) :
    framework.toOneParameterLocalizationScalingContext
      |>.RouteApplicableAt framework.sharedLocalizationScalingModel := by
  have actualBeta := framework.the_reconstructed_flow_has_a_calibrated_actual_nonvacuous_beta conductance
  rcases collapse with
    ⟨collapseSetup, _, collapse2, collapse3, _, _,
      notMicroscopicDerivation, _collapseFormula⟩
  rcases collapseSetup with ⟨_, twoDimensionalRange, threeDimensionalRange⟩
  rcases twoDimensional with
    ⟨_, _, finiteLocalizationLength, sampledLocalized, _, notAllDisorder⟩
  rcases threeDimensional with
    ⟨_, _, branches, separation, lower, upper, _, _, notExactCriticalData⟩
  rcases conductance with
    ⟨conductanceSetup, _, _, betaDefinition, localizedAsymptotic, _,
      diffusiveAsymptotic, _transportFormula⟩
  rcases conductanceSetup with
    ⟨_, transmissionDecay, landauer, fixedAspect, conductanceOnlyTransmission,
      dominantChannel⟩
  rcases support with
    ⟨_, _, continuous2, monotone2, continuous3, monotone3, negative2,
      singleVariable, _, notInfiniteVolumeProof⟩
  rcases scope with ⟨_, _, _, _, restricted⟩
  refine
    ⟨framework.one_parameter_localization_scaling_model_retains_paper_semantics,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact
      ⟨rfl, rfl, finiteBar.1⟩
  · exact distinct
  · intro _
    exact
      ⟨rfl, rfl, twoDimensionalRange, threeDimensionalRange,
        collapse2, collapse3, singleVariable⟩
  · intro _ _
    exact
      ⟨rfl, rfl, rfl, transmissionDecay, landauer, fixedAspect,
        conductanceOnlyTransmission, dominantChannel, betaDefinition, actualBeta⟩
  · intro _ _ _
    exact
      ⟨⟨rfl, continuous2⟩,
        ⟨rfl, continuous3⟩,
        ⟨rfl, rfl, monotone2⟩,
        ⟨rfl, rfl, monotone3⟩⟩
  · intro _ _ _
    exact
      ⟨⟨rfl, rfl, localizedAsymptotic⟩,
        ⟨rfl, rfl, rfl, diffusiveAsymptotic⟩⟩
  · intro _ _ _ _ _ _
    exact
      ⟨⟨rfl, rfl, rfl, negative2⟩,
        ⟨rfl, rfl, negative2, localizedAsymptotic,
          finiteLocalizationLength, sampledLocalized⟩⟩
  · intro _ _ _ _ _ _ _
    exact
      ⟨rfl, rfl, rfl, branches, separation, lower, upper⟩
  · refine
      ⟨⟨rfl, restricted⟩, notMicroscopicDerivation, ?_, ?_⟩
    · intro purportedProof
      exact purportedProof.elim notAllDisorder notInfiniteVolumeProof
    · intro purportedExactData
      exact notExactCriticalData purportedExactData.2

/-- Compatibility projection from the terminal paper result to the route. -/
theorem complete_result_realizes_shared_scaling_route_applicability
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.toOneParameterLocalizationScalingContext
      |>.RouteApplicableAt framework.sharedLocalizationScalingModel := by
  rcases complete with
    ⟨finiteBar, collapse, twoDimensional, threeDimensional, conductance,
      support, scope, distinct⟩
  exact
    framework.source_inputs_make_shared_scaling_route_applicable
      finiteBar collapse twoDimensional threeDimensional conductance support
        scope distinct

/--
The typed 1981 source derivation retains the controlled finite-bar recursion,
finite-size collapse, sampled dimensional branches, conductance reconstruction,
numerical beta support, and qualified scope, but not the shared explanation as
a premise.
-/
def numericalLocalizationFlowDerivationObtains
    (framework : Framework T) :
    NumericalLocalizationFlowDerivation -> Prop
  | .recursiveFiniteSizeCollapseFlow =>
      framework.EstablishedControlledFiniteBarLocalizationLength /\
        framework.EstablishedOneParameterFiniteSizeCollapse /\
          framework.EstablishedSampledTwoDimensionalLocalization /\
            framework.EstablishedThreeDimensionalAndersonTransition /\
              framework.EstablishedReconstructedConductanceFlow /\
                framework.EstablishedNumericalScalingSupport /\
                  framework.EstablishedQualifiedScope /\
                    framework.DistinctDimensionalSectors

/--
Physical Review Letters pp. 1546-1549, equations (1)-(9) and Figures 1-2:
the controlled recursion, finite-size scaling collapse, branch separation,
and reconstructed beta function realize the ordinary structural explanation of
the sampled two-dimensional localized flow and three-dimensional unstable
separator. The result remains restricted to sampled and extrapolated regimes.
-/
theorem
    finite_size_source_inputs_realize_structural_dimensional_localization_flow
    (framework : Framework T)
    (finiteBar : framework.EstablishedControlledFiniteBarLocalizationLength)
    (collapse : framework.EstablishedOneParameterFiniteSizeCollapse)
    (twoDimensional :
      framework.EstablishedSampledTwoDimensionalLocalization)
    (threeDimensional :
      framework.EstablishedThreeDimensionalAndersonTransition)
    (conductance : framework.EstablishedReconstructedConductanceFlow)
    (support : framework.EstablishedNumericalScalingSupport)
    (scope : framework.EstablishedQualifiedScope)
    (distinct : framework.DistinctDimensionalSectors) :
    framework.toOneParameterLocalizationScalingContext
      |>.DirectStructuralDimensionalLocalizationFlowExplanationAt
        framework.sharedLocalizationScalingModel := by
  have route :=
    framework.source_inputs_make_shared_scaling_route_applicable
      finiteBar collapse twoDimensional threeDimensional conductance support
        scope distinct
  exact
    framework.toOneParameterLocalizationScalingContext
      |>.applicable_route_realizes_structural_dimensional_localization_flow
        framework.sharedLocalizationScalingModel route

/--
The typed 1981 finite-size derivation refines the ordinary explanation without
identifying it with Abrahams et al.'s block-composition route.
-/
theorem
    finite_size_source_inputs_realize_source_structural_dimensional_localization_flow
    (framework : Framework T)
    (finiteBar : framework.EstablishedControlledFiniteBarLocalizationLength)
    (collapse : framework.EstablishedOneParameterFiniteSizeCollapse)
    (twoDimensional :
      framework.EstablishedSampledTwoDimensionalLocalization)
    (threeDimensional :
      framework.EstablishedThreeDimensionalAndersonTransition)
    (conductance : framework.EstablishedReconstructedConductanceFlow)
    (support : framework.EstablishedNumericalScalingSupport)
    (scope : framework.EstablishedQualifiedScope)
    (distinct : framework.DistinctDimensionalSectors) :
    framework.toOneParameterLocalizationScalingContext
      |>.DirectSourceStructuralDimensionalLocalizationFlowExplanationAt
        framework.sharedLocalizationScalingModel
        .recursiveFiniteSizeCollapseFlow
        framework.numericalLocalizationFlowDerivationObtains := by
  have route :=
    framework.source_inputs_make_shared_scaling_route_applicable
      finiteBar collapse twoDimensional threeDimensional conductance support
        scope distinct
  exact
    framework.toOneParameterLocalizationScalingContext
      |>.source_derivation_and_applicable_route_realize_source_structural_dimensional_localization_flow
        framework.sharedLocalizationScalingModel
        NumericalLocalizationFlowDerivation.recursiveFiniteSizeCollapseFlow
        framework.numericalLocalizationFlowDerivationObtains
        ⟨finiteBar, collapse, twoDimensional, threeDimensional, conductance,
          support, scope, distinct⟩
        route

theorem complete_result_realizes_shared_one_parameter_localization_scaling
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.toOneParameterLocalizationScalingContext
      |>.EstablishedOneParameterLocalizationScalingAt
        framework.sharedLocalizationScalingModel :=
  framework.toOneParameterLocalizationScalingContext
    |>.applicable_route_establishes_one_parameter_localization_scaling
      framework.sharedLocalizationScalingModel
        (framework.complete_result_realizes_shared_scaling_route_applicability
          complete)

theorem
    complete_result_exhibits_nonvacuous_shared_one_parameter_localization_scaling
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.sharedLocalizationScalingModel
      |>.NonvacuousOneParameterLocalizationScalingAt :=
  framework.toOneParameterLocalizationScalingContext
    |>.established_scaling_exhibits_nonvacuous_one_parameter_localization_scaling
      (framework.complete_result_realizes_shared_one_parameter_localization_scaling
        complete)

theorem complete_result_realizes_two_sector_rg_flow_topology
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.sharedLocalizationScalingModel.toTwoSectorFlowTopologyContext
      |>.NonvacuousTwoSectorFlowTopologyAt
        framework.transverseWidth framework.landauerConductance
          framework.conductanceBetaFunction framework.twoDimensions
            framework.threeDimensions framework.branchSeparationValue
              framework.conductanceRegime :=
  framework.toOneParameterLocalizationScalingContext
    |>.established_scaling_realizes_two_sector_rg_flow_topology
      (framework.complete_result_realizes_shared_one_parameter_localization_scaling
        complete)

/--
The finite-size numerical model is grounded by the selected Anderson bar on
pp. 1546-1547 and explicit theory/world interpretation bridges, independently
of the recursion, collapse, beta-flow, and extrapolation calculations.
-/
theorem finite_size_scaling_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (setup : framework.FiniteBarSetup)
    (theoryUse :
      framework.theoryUsesSharedLocalizationScalingModelAt
        .recursiveFiniteSizeLocalizationScaling
          framework.sharedLocalizationScalingModel)
    (worldRepresentation :
      framework.sharedLocalizationScalingModelRepresentsWorldAt
        framework.sharedLocalizationScalingModel
          .disorderedElectronicMaterial)
    (theoryTransfer :
      ∀ claim,
        (framework.toOneParameterLocalizationScalingContext
          |>.claimHoldsAt framework.sharedLocalizationScalingModel claim) →
            framework.theoryAcceptsSharedLocalizationScalingClaimAt
              .recursiveFiniteSizeLocalizationScaling
                framework.sharedLocalizationScalingModel claim)
    (physicalTransfer :
      ∀ claim,
        (framework.toOneParameterLocalizationScalingContext
          |>.claimHoldsAt framework.sharedLocalizationScalingModel claim) →
            framework.worldRealizesSharedLocalizationScalingClaimAt
              .disorderedElectronicMaterial
                framework.sharedLocalizationScalingModel claim) :
    framework.toOneParameterLocalizationScalingContext
      |>.TheoryModelGroundingAt
        framework.toOneParameterLocalizationScalingInterpretation
          .recursiveFiniteSizeLocalizationScaling
            .disorderedElectronicMaterial
              framework.sharedLocalizationScalingModel := by
  apply
    framework.toOneParameterLocalizationScalingContext
      |>.theory_model_inputs_establish_grounding
        framework.toOneParameterLocalizationScalingInterpretation
          .recursiveFiniteSizeLocalizationScaling
            .disorderedElectronicMaterial
              framework.sharedLocalizationScalingModel
  · exact
      framework.one_parameter_localization_scaling_model_retains_paper_semantics
  · exact framework.finite_bar_inputs_make_shared_finite_scale_setup setup
  · exact ⟨rfl, setup, theoryUse⟩
  · exact ⟨rfl, setup, worldRepresentation⟩
  · exact theoryTransfer
  · exact physicalTransfer

theorem established_shared_scaling_and_grounding_establish_grounded_result
    (framework : Framework T)
    (established :
      framework.toOneParameterLocalizationScalingContext
        |>.EstablishedOneParameterLocalizationScalingAt
          framework.sharedLocalizationScalingModel)
    (grounding :
      framework.toOneParameterLocalizationScalingContext
        |>.TheoryModelGroundingAt
          framework.toOneParameterLocalizationScalingInterpretation
            .recursiveFiniteSizeLocalizationScaling
              .disorderedElectronicMaterial
                framework.sharedLocalizationScalingModel) :
    framework.toOneParameterLocalizationScalingContext
      |>.TheoryModelGroundedOneParameterLocalizationScalingAt
        framework.toOneParameterLocalizationScalingInterpretation
          .recursiveFiniteSizeLocalizationScaling .disorderedElectronicMaterial
            framework.sharedLocalizationScalingModel :=
  framework.toOneParameterLocalizationScalingContext
    |>.established_scaling_and_grounding_establish_grounded_result
      framework.toOneParameterLocalizationScalingInterpretation
        .recursiveFiniteSizeLocalizationScaling .disorderedElectronicMaterial
          framework.sharedLocalizationScalingModel established grounding

theorem complete_result_and_model_inputs_establish_grounded_shared_scaling
    (framework : Framework T)
    (complete : framework.CompleteScopedResult)
    (theoryUse :
      framework.theoryUsesSharedLocalizationScalingModelAt
        .recursiveFiniteSizeLocalizationScaling
          framework.sharedLocalizationScalingModel)
    (worldRepresentation :
      framework.sharedLocalizationScalingModelRepresentsWorldAt
        framework.sharedLocalizationScalingModel
          .disorderedElectronicMaterial)
    (theoryTransfer :
      ∀ claim,
        (framework.toOneParameterLocalizationScalingContext
          |>.claimHoldsAt framework.sharedLocalizationScalingModel claim) →
            framework.theoryAcceptsSharedLocalizationScalingClaimAt
              .recursiveFiniteSizeLocalizationScaling
                framework.sharedLocalizationScalingModel claim)
    (physicalTransfer :
      ∀ claim,
        (framework.toOneParameterLocalizationScalingContext
          |>.claimHoldsAt framework.sharedLocalizationScalingModel claim) →
            framework.worldRealizesSharedLocalizationScalingClaimAt
              .disorderedElectronicMaterial
                framework.sharedLocalizationScalingModel claim) :
    framework.toOneParameterLocalizationScalingContext
      |>.TheoryModelGroundedOneParameterLocalizationScalingAt
        framework.toOneParameterLocalizationScalingInterpretation
          .recursiveFiniteSizeLocalizationScaling
            .disorderedElectronicMaterial
              framework.sharedLocalizationScalingModel := by
  have established :=
    framework.complete_result_realizes_shared_one_parameter_localization_scaling
      complete
  have grounding :=
    framework.finite_size_scaling_model_inputs_establish_theory_model_grounding
      complete.1.1 theoryUse worldRepresentation theoryTransfer physicalTransfer
  exact
    framework
      |>.established_shared_scaling_and_grounding_establish_grounded_result
        established grounding

theorem grounded_shared_scaling_transfers_every_claim
    (framework : Framework T)
    (grounded :
      framework.toOneParameterLocalizationScalingContext
        |>.TheoryModelGroundedOneParameterLocalizationScalingAt
          framework.toOneParameterLocalizationScalingInterpretation
            .recursiveFiniteSizeLocalizationScaling
              .disorderedElectronicMaterial
                framework.sharedLocalizationScalingModel) :
    ∀ claim,
      (framework.toOneParameterLocalizationScalingContext
        |>.toTheoryModelContext
          framework.toOneParameterLocalizationScalingInterpretation).theoryEntails
            (OneParameterLocalizationScalingContext.theoryAt
              NumericalScalingTheory.recursiveFiniteSizeLocalizationScaling
                framework.sharedLocalizationScalingModel)
            claim () ∧
        (framework.toOneParameterLocalizationScalingContext
          |>.toTheoryModelContext
            framework.toOneParameterLocalizationScalingInterpretation).trueIn
              (OneParameterLocalizationScalingContext.worldAt
                NumericalScalingWorld.disorderedElectronicMaterial
                  framework.sharedLocalizationScalingModel)
              claim () :=
  framework.toOneParameterLocalizationScalingContext
    |>.grounded_scaling_transfers_every_claim_to_theory_and_world
      framework.toOneParameterLocalizationScalingInterpretation
        .recursiveFiniteSizeLocalizationScaling .disorderedElectronicMaterial
          framework.sharedLocalizationScalingModel grounded

/-! ## Shared resolvent-decay localization adapter -/

def toResolventDecayLocalizationContext
    (framework : Framework T) :
    ResolventDecayLocalizationContext
      T.System T.System T.Resolvent T.LocalizationLength T.Regime where
  selectedDescription := framework.disorderedSystem
  selectedSystem := framework.disorderedSystem
  selectedKernel := framework.barResolvent
  selectedLocalizationDescriptor := framework.finiteBarLocalizationLength
  selectedRegime := framework.sampledTwoDimensionalRegime
  validity :=
    { validAt := fun description regime =>
        description = framework.disorderedSystem ∧
          regime = framework.sampledTwoDimensionalRegime ∧
            framework.twoDimensionalSampleRangeAt
              framework.disorderStrength framework.transverseWidth
                framework.sampledTwoDimensionalRegime }
  disorderedSystemSelectedAt := fun system regime =>
    system = framework.disorderedSystem ∧
      regime = framework.sampledTwoDimensionalRegime ∧
        framework.FiniteBarSetup
  propagationKernelSelectedAt := fun kernel system regime =>
    kernel = framework.barResolvent ∧
      system = framework.disorderedSystem ∧
        regime = framework.sampledTwoDimensionalRegime ∧
          framework.FiniteBarSetup
  localizationDescriptorCalculatedFromKernelAt :=
    fun descriptor kernel system regime =>
      descriptor = framework.finiteBarLocalizationLength ∧
        kernel = framework.barResolvent ∧
          system = framework.disorderedSystem ∧
            regime = framework.sampledTwoDimensionalRegime ∧
              framework.localizationLengthDefinedFromResolventTransmissionAt
                  framework.finiteBarLocalizationLength
                    framework.barResolvent framework.finiteBar
                      framework.recursiveRegime ∧
                framework.resolventConnectsFirstAndLastSlicesAt
                  framework.barResolvent framework.finiteBar
                    framework.recursiveRegime ∧
                  framework.EstablishedControlledFiniteBarLocalizationLength
  spatialDecayEstablishedAt :=
    fun kernel descriptor system regime =>
      kernel = framework.barResolvent ∧
        descriptor = framework.finiteBarLocalizationLength ∧
          system = framework.disorderedSystem ∧
            regime = framework.sampledTwoDimensionalRegime ∧
              framework.localizationLengthDefinedFromResolventTransmissionAt
                  framework.finiteBarLocalizationLength
                    framework.barResolvent framework.finiteBar
                      framework.recursiveRegime ∧
                framework.resolventConnectsFirstAndLastSlicesAt
                  framework.barResolvent framework.finiteBar
                    framework.recursiveRegime ∧
                  framework.ActualSelectedResolventDecayAt
  localizationIdentifiedFromDecayAt :=
    fun system descriptor regime =>
      system = framework.disorderedSystem ∧
        descriptor = framework.finiteBarLocalizationLength ∧
          regime = framework.sampledTwoDimensionalRegime ∧
            framework.EstablishedSampledTwoDimensionalLocalization
  conclusionScopeRetainedAt := fun system regime =>
    system = framework.disorderedSystem ∧
      regime = framework.sampledTwoDimensionalRegime ∧
        framework.transitionIfPresentLiesBelowSampledDisorderAt
            framework.criticalDisorder framework.disorderStrength
              framework.sampledTwoDimensionalRegime ∧
          ¬framework.allTwoDimensionalDisordersProvedLocalizedAt
            framework.disorderedSystem framework.infiniteVolumeRegime
  unqualifiedAllStateLocalizationEstablishedAt := fun system regime =>
    system = framework.disorderedSystem ∧
      regime = framework.sampledTwoDimensionalRegime ∧
        framework.allTwoDimensionalDisordersProvedLocalizedAt
          framework.disorderedSystem framework.infiniteVolumeRegime

def sharedResolventDecayLocalizationModel
    (framework : Framework T) :
    ResolventDecayLocalizationModel
      T.System T.System T.Resolvent T.LocalizationLength T.Regime :=
  framework.toResolventDecayLocalizationContext.selectedModel

theorem resolvent_decay_localization_model_retains_paper_semantics
    (framework : Framework T) :
    framework.toResolventDecayLocalizationContext
      |>.SelectedResolventDecaySemanticsAt
        framework.sharedResolventDecayLocalizationModel :=
  rfl

/--
Raw source relation for the recursive finite-bar calculation and the sampled
two-dimensional finite-size analysis. It contains no established shared
localization endpoint.
-/
def macKinnonKramerResolventDecayDerivationObtains
    (framework : Framework T) :
    MacKinnonKramerResolventDecayDerivation -> Prop
  | .stabilizedRecursiveResolventAndSampledFiniteSizeLocalization =>
      framework.FiniteBarSetup ∧
        framework.RecursiveLocalizationCalculation ∧
          framework.ResolventDecayInterpretationAt ∧
          framework.twoDimensionalSampleRangeAt
              framework.disorderStrength framework.transverseWidth
                framework.sampledTwoDimensionalRegime ∧
            framework.threeDimensionalSampleRangeAt
                framework.disorderStrength framework.transverseWidth
                  framework.sampledThreeDimensionalRegime ∧
              framework.FiniteSizeScalingCalculation ∧
                framework.TwoDimensionalBranchCalculation

theorem macKinnonKramer_source_inputs_establish_sampled_localization
    (framework : Framework T)
    (source : framework.macKinnonKramerResolventDecayDerivationObtains
      .stabilizedRecursiveResolventAndSampledFiniteSizeLocalization) :
    framework.EstablishedSampledTwoDimensionalLocalization := by
  rcases source with
    ⟨barSetup, recursiveCalculation, normalization, twoRange, threeRange,
      scalingCalculation, branchCalculation⟩
  have finiteBar :=
    framework.exact_recursion_and_error_control_establish_finite_bar_data
      barSetup recursiveCalculation normalization
  have sampledSetup : framework.SampledDataSetup :=
    ⟨finiteBar, twoRange, threeRange⟩
  have collapse :=
    framework.raw_finite_size_data_establish_scaling_collapse
      sampledSetup scalingCalculation
  exact
    framework
      |>.lower_branch_establishes_localization_only_in_sampled_two_dimensional_range
        collapse branchCalculation

def SharedResolventDecayLocalizationGroundingSetup
    (framework : Framework T) : Prop :=
  framework.FiniteBarSetup ∧
    framework.twoDimensionalSampleRangeAt
      framework.disorderStrength framework.transverseWidth
        framework.sampledTwoDimensionalRegime

theorem sampled_localization_realizes_selected_decay_setup
    (framework : Framework T)
    (setup : framework.SharedResolventDecayLocalizationGroundingSetup) :
    framework.toResolventDecayLocalizationContext
      |>.SelectedResolventDecayLocalizationSetupAt
        framework.sharedResolventDecayLocalizationModel := by
  rcases setup with ⟨barSetup, twoRange⟩
  exact
    ⟨framework.resolvent_decay_localization_model_retains_paper_semantics,
      ⟨⟨rfl, rfl, twoRange⟩,
        ⟨rfl, rfl, barSetup⟩,
        ⟨rfl, rfl, rfl, barSetup⟩⟩⟩

def toResolventDecayLocalizationInterpretation
    (framework : Framework T) :
    ResolventDecayLocalizationInterpretation
      NumericalScalingTheory NumericalScalingWorld T.System T.System
        T.Resolvent T.LocalizationLength T.Regime where
  theoryUsesResolventDecayLocalizationModel := fun theory model =>
    framework.theoryUsesSharedResolventDecayLocalizationModelAt theory model
  resolventDecayLocalizationModelRepresentsWorld := fun model world =>
    framework.sharedResolventDecayLocalizationModelRepresentsWorldAt
      model world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsSharedResolventDecayLocalizationClaimAt
      theory model claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesSharedResolventDecayLocalizationClaimAt
      world model claim

theorem sampled_localization_makes_shared_decay_route_applicable
    (framework : Framework T)
    (twoDimensional :
      framework.EstablishedSampledTwoDimensionalLocalization) :
    framework.toResolventDecayLocalizationContext
      |>.ResolventDecayLocalizationRouteApplicableAt
        framework.sharedResolventDecayLocalizationModel := by
  have selectedLocalization := twoDimensional
  rcases twoDimensional with
    ⟨collapse, twoDimensionalCalculation, finiteInfinite, localized,
      transitionBelowRange, notAllDisorders⟩
  rcases collapse with
    ⟨sampledSetup, collapseCalculation, collapse2, collapse3, unitExponent,
      noShapeAssumption, notProof, _collapseFormula⟩
  rcases sampledSetup with ⟨finiteBar, twoRange, threeRange⟩
  have actualDecay := framework.the_controlled_finite_bar_result_exhibits_actual_resolvent_decay finiteBar
  rcases finiteBar with
    ⟨barSetup, recursiveCalculation, recursion, stabilized, controlled,
      notExact, recursiveFormula⟩
  rcases recursiveCalculation barSetup with
    ⟨definition, resolventConnection, inverseRecursion, unstable,
      regularized, frequencyCheck, variance, meanVariance, stopped,
      controlledAgain, notExactAgain, _recursiveFormulaAgain⟩
  have selectedSetup :=
    framework.sampled_localization_realizes_selected_decay_setup
      ⟨barSetup, twoRange⟩
  apply framework.toResolventDecayLocalizationContext
    |>.setup_calculation_and_interpretation_make_localization_route_applicable
  · exact selectedSetup
  · intro _
    exact
      ⟨⟨rfl, rfl, rfl, rfl, definition, resolventConnection,
          ⟨barSetup, recursiveCalculation, recursion, stabilized, controlled,
            notExact, recursiveFormula⟩⟩,
        ⟨rfl, rfl, rfl, rfl, definition, resolventConnection, actualDecay⟩⟩
  · intro _
    refine
      ⟨⟨rfl, rfl, rfl,
          selectedLocalization⟩,
        ⟨rfl, rfl, transitionBelowRange, notAllDisorders⟩, ?_⟩
    intro unqualified
    exact notAllDisorders unqualified.2.2

theorem macKinnonKramer_source_inputs_make_shared_resolvent_decay_route_applicable
    (framework : Framework T)
    (source : framework.macKinnonKramerResolventDecayDerivationObtains
      .stabilizedRecursiveResolventAndSampledFiniteSizeLocalization) :
    framework.toResolventDecayLocalizationContext
      |>.ResolventDecayLocalizationRouteApplicableAt
        framework.sharedResolventDecayLocalizationModel :=
  framework.sampled_localization_makes_shared_decay_route_applicable
    (framework.macKinnonKramer_source_inputs_establish_sampled_localization
      source)

theorem macKinnonKramer_source_inputs_realize_structural_resolvent_decay_localization_explanation
    (framework : Framework T)
    (source : framework.macKinnonKramerResolventDecayDerivationObtains
      .stabilizedRecursiveResolventAndSampledFiniteSizeLocalization) :
    framework.toResolventDecayLocalizationContext
      |>.DirectStructuralResolventDecayLocalizationExplanationAt
        framework.sharedResolventDecayLocalizationModel :=
  framework.toResolventDecayLocalizationContext
    |>.applicable_route_realizes_structural_resolvent_decay_localization_explanation
      (framework
        |>.macKinnonKramer_source_inputs_make_shared_resolvent_decay_route_applicable
          source)

theorem macKinnonKramer_source_inputs_realize_source_structural_resolvent_decay_localization_explanation
    (framework : Framework T)
    (source : framework.macKinnonKramerResolventDecayDerivationObtains
      .stabilizedRecursiveResolventAndSampledFiniteSizeLocalization) :
    framework.toResolventDecayLocalizationContext
      |>.DirectSourceStructuralResolventDecayLocalizationExplanationAt
        framework.sharedResolventDecayLocalizationModel
          .stabilizedRecursiveResolventAndSampledFiniteSizeLocalization
            framework.macKinnonKramerResolventDecayDerivationObtains :=
  framework.toResolventDecayLocalizationContext
    |>.source_derivation_and_applicable_route_realize_source_structural_resolvent_decay_localization_explanation
      .stabilizedRecursiveResolventAndSampledFiniteSizeLocalization
      framework.macKinnonKramerResolventDecayDerivationObtains source
      (framework
        |>.macKinnonKramer_source_inputs_make_shared_resolvent_decay_route_applicable
          source)

theorem sampled_localization_realizes_shared_resolvent_decay_localization
    (framework : Framework T)
    (twoDimensional :
      framework.EstablishedSampledTwoDimensionalLocalization) :
    framework.toResolventDecayLocalizationContext
      |>.EstablishedResolventDecayLocalizationAt
        framework.sharedResolventDecayLocalizationModel :=
  framework.toResolventDecayLocalizationContext
    |>.applicable_route_establishes_resolvent_decay_localization
      (framework.sampled_localization_makes_shared_decay_route_applicable
        twoDimensional)

theorem
    sampled_localization_exhibits_nonvacuous_shared_resolvent_decay_localization
    (framework : Framework T)
    (twoDimensional :
      framework.EstablishedSampledTwoDimensionalLocalization) :
    framework.sharedResolventDecayLocalizationModel
      |>.NonvacuousResolventDecayLocalizationAt :=
  framework.toResolventDecayLocalizationContext
    |>.established_localization_exhibits_nonvacuous_resolvent_decay_localization
      (framework.sampled_localization_realizes_shared_resolvent_decay_localization
        twoDimensional)

theorem resolvent_decay_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (setup : framework.SharedResolventDecayLocalizationGroundingSetup)
    (theoryUse :
      framework.theoryUsesSharedResolventDecayLocalizationModelAt
        .recursiveFiniteSizeLocalizationScaling
          framework.sharedResolventDecayLocalizationModel)
    (worldRepresentation :
      framework.sharedResolventDecayLocalizationModelRepresentsWorldAt
        framework.sharedResolventDecayLocalizationModel
          .disorderedElectronicMaterial)
    (theoryTransfer :
      ∀ claim,
        (framework.toResolventDecayLocalizationContext
          |>.SharedClaimHoldsAt
            framework.sharedResolventDecayLocalizationModel claim) ->
          framework.theoryAcceptsSharedResolventDecayLocalizationClaimAt
            .recursiveFiniteSizeLocalizationScaling
              framework.sharedResolventDecayLocalizationModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toResolventDecayLocalizationContext
          |>.SharedClaimHoldsAt
            framework.sharedResolventDecayLocalizationModel claim) ->
          framework.worldRealizesSharedResolventDecayLocalizationClaimAt
            .disorderedElectronicMaterial
              framework.sharedResolventDecayLocalizationModel claim) :
    framework.toResolventDecayLocalizationContext
      |>.TheoryModelGroundingAt
        framework.toResolventDecayLocalizationInterpretation
          .recursiveFiniteSizeLocalizationScaling .disorderedElectronicMaterial
            framework.sharedResolventDecayLocalizationModel := by
  apply framework.toResolventDecayLocalizationContext
    |>.theory_model_inputs_establish_grounding
      framework.toResolventDecayLocalizationInterpretation
  · exact framework.sampled_localization_realizes_selected_decay_setup
      setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem paper_routes_establish_grounded_sampled_localization
    (framework : Framework T)
    (twoDimensional :
      framework.EstablishedSampledTwoDimensionalLocalization)
    (setup : framework.SharedResolventDecayLocalizationGroundingSetup)
    (theoryUse :
      framework.theoryUsesSharedResolventDecayLocalizationModelAt
        .recursiveFiniteSizeLocalizationScaling
          framework.sharedResolventDecayLocalizationModel)
    (worldRepresentation :
      framework.sharedResolventDecayLocalizationModelRepresentsWorldAt
        framework.sharedResolventDecayLocalizationModel
          .disorderedElectronicMaterial)
    (theoryTransfer :
      ∀ claim,
        (framework.toResolventDecayLocalizationContext
          |>.SharedClaimHoldsAt
            framework.sharedResolventDecayLocalizationModel claim) ->
          framework.theoryAcceptsSharedResolventDecayLocalizationClaimAt
            .recursiveFiniteSizeLocalizationScaling
              framework.sharedResolventDecayLocalizationModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toResolventDecayLocalizationContext
          |>.SharedClaimHoldsAt
            framework.sharedResolventDecayLocalizationModel claim) ->
          framework.worldRealizesSharedResolventDecayLocalizationClaimAt
            .disorderedElectronicMaterial
              framework.sharedResolventDecayLocalizationModel claim) :
    framework.toResolventDecayLocalizationContext
      |>.TheoryModelGroundedResolventDecayLocalizationAt
        framework.toResolventDecayLocalizationInterpretation
          .recursiveFiniteSizeLocalizationScaling .disorderedElectronicMaterial
            framework.sharedResolventDecayLocalizationModel := by
  apply framework.toResolventDecayLocalizationContext
    |>.established_localization_and_grounding_establish_grounded_localization
      framework.toResolventDecayLocalizationInterpretation
  · exact
      framework
        |>.sampled_localization_realizes_shared_resolvent_decay_localization
          twoDimensional
  · exact framework.resolvent_decay_model_inputs_establish_theory_model_grounding
      setup theoryUse worldRepresentation theoryTransfer worldTransfer

theorem grounded_sampled_localization_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.toResolventDecayLocalizationContext
        |>.TheoryModelGroundedResolventDecayLocalizationAt
          framework.toResolventDecayLocalizationInterpretation
            .recursiveFiniteSizeLocalizationScaling
              .disorderedElectronicMaterial
                framework.sharedResolventDecayLocalizationModel) :
    ∀ claim,
      (framework.toResolventDecayLocalizationContext
        |>.toTheoryModelContext
          framework.toResolventDecayLocalizationInterpretation).theoryEntails
            (ResolventDecayLocalizationContext.localizationTheoryAt
              NumericalScalingTheory.recursiveFiniteSizeLocalizationScaling
                framework.sharedResolventDecayLocalizationModel)
            claim () ∧
        (framework.toResolventDecayLocalizationContext
          |>.toTheoryModelContext
            framework.toResolventDecayLocalizationInterpretation).trueIn
              (ResolventDecayLocalizationContext.localizationWorldAt
                NumericalScalingWorld.disorderedElectronicMaterial
                  framework.sharedResolventDecayLocalizationModel)
              claim () :=
  framework.toResolventDecayLocalizationContext
    |>.grounded_localization_transfers_all_claims_to_theory_and_world
      framework.toResolventDecayLocalizationInterpretation
        grounded

namespace Countermodels

structure ReducedResolventRecursionReadout where
  resolventRecursionResidualValue : Real
  finiteExtrapolationResidualValue : Real

def ReducedResolventRecursionReadout.HasExactResolventRecursion
    (readout : ReducedResolventRecursionReadout) : Prop :=
  readout.resolventRecursionResidualValue = 0

def ReducedResolventRecursionReadout.HasExactFiniteExtrapolation
    (readout : ReducedResolventRecursionReadout) : Prop :=
  readout.finiteExtrapolationResidualValue = 0

noncomputable def exactRecursionWithInexactFiniteExtrapolation :
    ReducedResolventRecursionReadout where
  resolventRecursionResidualValue := 0
  finiteExtrapolationResidualValue := 1

theorem exact_recursion_does_not_make_numerical_extrapolation_exact :
    exactRecursionWithInexactFiniteExtrapolation.HasExactResolventRecursion ∧
      ¬exactRecursionWithInexactFiniteExtrapolation.HasExactFiniteExtrapolation := by
  norm_num [ReducedResolventRecursionReadout.HasExactResolventRecursion,
    ReducedResolventRecursionReadout.HasExactFiniteExtrapolation,
    exactRecursionWithInexactFiniteExtrapolation]

structure ReducedFiniteSizeCollapseReadout where
  finiteSizeCollapseResidualValue : Real
  testedTransverseWidthCount : Nat
  microscopicOneParameterDerivationResidualValue : Real

def ReducedFiniteSizeCollapseReadout.HasObservedFiniteSizeCollapse
    (readout : ReducedFiniteSizeCollapseReadout) : Prop :=
  readout.finiteSizeCollapseResidualValue = 0 ∧
    0 < readout.testedTransverseWidthCount

def ReducedFiniteSizeCollapseReadout.HasMicroscopicOneParameterDerivation
    (readout : ReducedFiniteSizeCollapseReadout) : Prop :=
  readout.microscopicOneParameterDerivationResidualValue = 0

noncomputable def finiteSizeCollapseWithoutMicroscopicDerivation :
    ReducedFiniteSizeCollapseReadout where
  finiteSizeCollapseResidualValue := 0
  testedTransverseWidthCount := 3
  microscopicOneParameterDerivationResidualValue := 1

theorem finite_size_collapse_does_not_prove_one_parameter_scaling :
    finiteSizeCollapseWithoutMicroscopicDerivation.HasObservedFiniteSizeCollapse ∧
      ¬finiteSizeCollapseWithoutMicroscopicDerivation.HasMicroscopicOneParameterDerivation := by
  norm_num [ReducedFiniteSizeCollapseReadout.HasObservedFiniteSizeCollapse,
    ReducedFiniteSizeCollapseReadout.HasMicroscopicOneParameterDerivation,
    finiteSizeCollapseWithoutMicroscopicDerivation]

structure ReducedDisorderSamplingReadout where
  sampledDisorderStrengthValue : Real
  unsampledWeakerDisorderStrengthValue : Real
  untestedWeakerDisorderCaseCount : Nat

def ReducedDisorderSamplingReadout.HasSampledTwoDimensionalLocalization
    (readout : ReducedDisorderSamplingReadout) : Prop :=
  0 < readout.unsampledWeakerDisorderStrengthValue ∧
    readout.unsampledWeakerDisorderStrengthValue <
      readout.sampledDisorderStrengthValue

def ReducedDisorderSamplingReadout.CoversEveryWeakerDisorder
    (readout : ReducedDisorderSamplingReadout) : Prop :=
  readout.untestedWeakerDisorderCaseCount = 0

noncomputable def sampledLocalizationWithUntestedWeakerDisorder :
    ReducedDisorderSamplingReadout where
  sampledDisorderStrengthValue := 1
  unsampledWeakerDisorderStrengthValue := (1 : Real) / 10
  untestedWeakerDisorderCaseCount := 1

theorem sampled_two_dimensional_localization_does_not_cover_weaker_disorder :
    sampledLocalizationWithUntestedWeakerDisorder.HasSampledTwoDimensionalLocalization ∧
      ¬sampledLocalizationWithUntestedWeakerDisorder.CoversEveryWeakerDisorder := by
  norm_num [ReducedDisorderSamplingReadout.HasSampledTwoDimensionalLocalization,
    ReducedDisorderSamplingReadout.CoversEveryWeakerDisorder,
    sampledLocalizationWithUntestedWeakerDisorder]

structure ReducedCriticalFitReadout where
  scalingBranchSeparationValue : Real
  fittedCriticalExponentValue : Real
  exactCriticalExponentValue : Real

def ReducedCriticalFitReadout.HasSeparatedScalingBranches
    (readout : ReducedCriticalFitReadout) : Prop :=
  0 < readout.scalingBranchSeparationValue

def ReducedCriticalFitReadout.HasExactCriticalFit
    (readout : ReducedCriticalFitReadout) : Prop :=
  readout.fittedCriticalExponentValue = readout.exactCriticalExponentValue

noncomputable def separatedScalingBranchesWithInexactCriticalFit :
    ReducedCriticalFitReadout where
  scalingBranchSeparationValue := 1
  fittedCriticalExponentValue := 1
  exactCriticalExponentValue := 2

theorem branch_separation_does_not_make_critical_values_exact :
    separatedScalingBranchesWithInexactCriticalFit.HasSeparatedScalingBranches ∧
      ¬separatedScalingBranchesWithInexactCriticalFit.HasExactCriticalFit := by
  norm_num [ReducedCriticalFitReadout.HasSeparatedScalingBranches,
    ReducedCriticalFitReadout.HasExactCriticalFit,
    separatedScalingBranchesWithInexactCriticalFit]

structure ReducedTransportConversionReadout where
  transmissionDecayResidualValue : Real
  landauerConversionResidualValue : Real

def ReducedTransportConversionReadout.HasCalculatedTransmissionDecay
    (readout : ReducedTransportConversionReadout) : Prop :=
  readout.transmissionDecayResidualValue = 0

def ReducedTransportConversionReadout.HasLandauerConductanceRelation
    (readout : ReducedTransportConversionReadout) : Prop :=
  readout.landauerConversionResidualValue = 0

noncomputable def transmissionDecayWithoutLandauerConversion :
    ReducedTransportConversionReadout where
  transmissionDecayResidualValue := 0
  landauerConversionResidualValue := 1

theorem transmission_decay_does_not_supply_landauer_relation :
    transmissionDecayWithoutLandauerConversion.HasCalculatedTransmissionDecay ∧
      ¬transmissionDecayWithoutLandauerConversion.HasLandauerConductanceRelation := by
  norm_num [ReducedTransportConversionReadout.HasCalculatedTransmissionDecay,
    ReducedTransportConversionReadout.HasLandauerConductanceRelation,
    transmissionDecayWithoutLandauerConversion]

structure ReducedNumericalContinuityReadout where
  sampledBetaContinuityResidualValue : Real
  microscopicContinuityDerivationResidualValue : Real

def ReducedNumericalContinuityReadout.HasNumericallyContinuousBeta
    (readout : ReducedNumericalContinuityReadout) : Prop :=
  readout.sampledBetaContinuityResidualValue = 0

def ReducedNumericalContinuityReadout.HasMicroscopicallyDerivedContinuity
    (readout : ReducedNumericalContinuityReadout) : Prop :=
  readout.microscopicContinuityDerivationResidualValue = 0

noncomputable def numericalContinuityWithoutMicroscopicDerivation :
    ReducedNumericalContinuityReadout where
  sampledBetaContinuityResidualValue := 0
  microscopicContinuityDerivationResidualValue := 1

theorem numerical_continuity_does_not_microscopically_derive_continuity :
    numericalContinuityWithoutMicroscopicDerivation.HasNumericallyContinuousBeta ∧
      ¬numericalContinuityWithoutMicroscopicDerivation.HasMicroscopicallyDerivedContinuity := by
  norm_num [ReducedNumericalContinuityReadout.HasNumericallyContinuousBeta,
    ReducedNumericalContinuityReadout.HasMicroscopicallyDerivedContinuity,
    numericalContinuityWithoutMicroscopicDerivation]

/- Scalar-kernel diagnostics, not microscopic Anderson models. Width is M=m+1.
The fixed-aspect path uses N/M; the defining log rate retains N-1. -/
namespace LongitudinalLimitControls

open Filter

noncomputable def amplitude (m n : Nat) : Complex :=
  (Real.exp (-((n : Real) - 1) / ((m : Real) + 1) ^ 2) : Complex)

noncomputable def squaredNorm (m n : Nat) : Real :=
  Complex.normSq (amplitude m n)

def lengthAtAspect (aspect m : Nat) : Nat := aspect * (m + 1)

theorem the_length_path_has_the_actual_selected_aspect (aspect m : Nat) :
    (lengthAtAspect aspect m : Real) / ((m : Real) + 1) = (aspect : Real) := by
  dsimp [lengthAtAspect]
  push_cast
  field_simp [show (m : Real) + 1 ≠ 0 from ne_of_gt (by positivity)]

theorem the_family_uses_actual_complex_squared_norms (m n : Nat) :
    squaredNorm m n = Real.exp ((-2 / ((m : Real) + 1) ^ 2) * ((n : Real) - 1)) := by
  rw [squaredNorm, amplitude, Complex.normSq_ofReal, <- Real.exp_add]
  congr 1
  ring

theorem every_kernel_value_is_positive (m n : Nat) :
    0 < squaredNorm m n := by
  rw [the_family_uses_actual_complex_squared_norms]
  exact Real.exp_pos _

theorem every_fixed_width_has_actual_attenuation (m : Nat) :
    Tendsto (squaredNorm m) atTop (nhds 0) := by
  have separation : Tendsto (fun n : Nat => (n : Real) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : Real) tendsto_natCast_atTop_atTop)
  have width : 0 < ((m : Real) + 1) ^ 2 := by positivity
  have rate : -2 / ((m : Real) + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) width
  have exponent := separation.const_mul_atTop_of_neg rate
  apply (Real.tendsto_exp_atBot.comp exponent).congr
  intro n
  exact (the_family_uses_actual_complex_squared_norms m n).symm

theorem the_normalized_rate_is_set_by_the_width (m n : Nat) (large : 2 <= n) :
    (1 / (2 * ((n : Real) - 1))) * Real.log (squaredNorm m n) =
      -1 / ((m : Real) + 1) ^ 2 := by
  rw [the_family_uses_actual_complex_squared_norms, Real.log_exp]
  have nReal : (2 : Real) <= n := by exact_mod_cast large
  field_simp [show (n : Real) - 1 ≠ 0 from ne_of_gt (by linarith)]

theorem the_fixed_aspect_norm_is_an_actual_width_dependent_value (aspect m : Nat) :
    squaredNorm m (lengthAtAspect aspect m) =
      Real.exp ((-2 * (aspect : Real)) / ((m : Real) + 1) + 2 / ((m : Real) + 1) ^ 2) := by
  rw [the_family_uses_actual_complex_squared_norms]
  congr 1
  have width : (m : Real) + 1 ≠ 0 := ne_of_gt (by positivity)
  dsimp [lengthAtAspect]
  push_cast
  field_simp [width]
  ring

theorem fixed_aspect_growth_has_a_nonzero_limit (aspect : Nat) :
    Tendsto (fun m => squaredNorm m (lengthAtAspect aspect m)) atTop (nhds 1) := by
  have widths : Tendsto (fun m : Nat => (m : Real) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : Real) tendsto_natCast_atTop_atTop
  have inverseWidth := widths.inv_tendsto_atTop
  have exponent : Tendsto (fun m : Nat => (-2 * (aspect : Real)) / ((m : Real) + 1) +
      2 / ((m : Real) + 1) ^ 2)
      atTop (nhds 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (inverseWidth.const_mul (-2 * (aspect : Real))).add ((inverseWidth.pow 2).const_mul (2 : Real))
  have exponential := Real.continuous_exp.continuousAt.tendsto.comp exponent
  simpa only [Function.comp_def, Real.exp_zero,
    the_fixed_aspect_norm_is_an_actual_width_dependent_value] using exponential

theorem fixed_width_decay_does_not_imply_fixed_aspect_decay :
    (forall m, Tendsto (squaredNorm m) atTop (nhds 0)) /\
      Not (Tendsto (fun m => squaredNorm m (lengthAtAspect 100 m)) atTop (nhds 0)) := by
  refine ⟨every_fixed_width_has_actual_attenuation, ?_⟩
  intro vanishing
  have equal := tendsto_nhds_unique (fixed_aspect_growth_has_a_nonzero_limit 100) vanishing
  norm_num at equal

def UniformWidthAttenuation (kernel : Nat -> Nat -> Real) : Prop :=
  forall epsilon : Real, 0 < epsilon ->
    exists cutoff : Nat, forall m n, cutoff <= n -> |kernel m n| < epsilon

theorem uniform_width_control_supplies_fixed_aspect_attenuation
    (kernel : Nat -> Nat -> Real)
    (aspect : Nat) (positiveAspect : 0 < aspect)
    (uniform : UniformWidthAttenuation kernel) :
    Tendsto (fun m => kernel m (lengthAtAspect aspect m)) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro epsilon positive
  obtain ⟨cutoff, control⟩ := uniform epsilon positive
  refine ⟨cutoff, ?_⟩
  intro m large
  have long : cutoff <= lengthAtAspect aspect m := by
    dsimp [lengthAtAspect]
    nlinarith
  simpa only [Real.dist_eq, sub_zero] using control m (lengthAtAspect aspect m) long

theorem the_actual_family_has_no_width_uniform_decay_bound :
    Not (UniformWidthAttenuation squaredNorm) := by
  intro uniform
  exact fixed_width_decay_does_not_imply_fixed_aspect_decay.2
    (uniform_width_control_supplies_fixed_aspect_attenuation squaredNorm 100 (by norm_num) uniform)

theorem an_actual_width_independent_family_realizes_uniform_control :
    UniformWidthAttenuation (fun _ n => squaredNorm 0 n) := by
  intro epsilon positive
  obtain ⟨cutoff, control⟩ :=
    Metric.tendsto_atTop.mp (every_fixed_width_has_actual_attenuation 0) epsilon positive
  refine ⟨cutoff, ?_⟩
  intro _ n large
  simpa only [Real.dist_eq, sub_zero] using control n large

noncomputable def delayedAmplitude (m n : Nat) : Complex :=
  (Real.exp (-max 0 ((n : Real) - 1 - ((m : Real) + 1) ^ 2)) : Complex)

noncomputable def delayedSquaredNorm (m n : Nat) : Real :=
  Complex.normSq (delayedAmplitude m n)

theorem delayed_family_uses_actual_complex_squared_norms (m n : Nat) :
    delayedSquaredNorm m n =
      Real.exp (-2 * max 0 ((n : Real) - 1 - ((m : Real) + 1) ^ 2)) := by
  rw [delayedSquaredNorm, delayedAmplitude, Complex.normSq_ofReal, <- Real.exp_add]
  congr 1
  ring

theorem delayed_norms_are_positive_and_bounded (m n : Nat) :
    0 < delayedSquaredNorm m n /\ delayedSquaredNorm m n <= 1 := by
  rw [delayed_family_uses_actual_complex_squared_norms]
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  have bound := le_max_left (0 : Real) ((n : Real) - 1 - ((m : Real) + 1) ^ 2)
  linarith

theorem the_delayed_tail_has_a_width_dependent_prefactor
    (m n : Nat) (large : (m + 1) ^ 2 + 2 <= n) :
    delayedSquaredNorm m n =
      Real.exp (2 * ((m : Real) + 1) ^ 2) * squaredNorm 0 n := by
  rw [delayed_family_uses_actual_complex_squared_norms,
    the_family_uses_actual_complex_squared_norms, <- Real.exp_add]
  have nReal : ((m : Real) + 1) ^ 2 + 2 <= n := by exact_mod_cast large
  rw [max_eq_right (by linarith : 0 <= (n : Real) - 1 - ((m : Real) + 1) ^ 2)]
  congr 1
  norm_num
  ring

theorem every_delayed_fixed_width_has_actual_attenuation (m : Nat) :
    Tendsto (delayedSquaredNorm m) atTop (nhds 0) := by
  have limit := (every_fixed_width_has_actual_attenuation 0).const_mul
    (Real.exp (2 * ((m : Real) + 1) ^ 2))
  simp only [mul_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_ge_atTop ((m + 1) ^ 2 + 2)] with n large
  exact (the_delayed_tail_has_a_width_dependent_prefactor m n large).symm

theorem every_delayed_fixed_width_has_the_same_asymptotic_rate (m : Nat) :
    Tendsto (fun n : Nat => (1 / (2 * ((n : Real) - 1))) * Real.log (delayedSquaredNorm m n))
      atTop (nhds (-1)) := by
  have separation : Tendsto (fun n : Nat => (n : Real) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : Real) tendsto_natCast_atTop_atTop)
  have correction := separation.inv_tendsto_atTop.const_mul (((m : Real) + 1) ^ 2)
  have rate : Tendsto (fun n : Nat => -1 + ((m : Real) + 1) ^ 2 / ((n : Real) - 1))
      atTop (nhds (-1)) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using correction.const_add (-1)
  apply rate.congr'
  filter_upwards [eventually_ge_atTop ((m + 1) ^ 2 + 2)] with n large
  rw [delayed_family_uses_actual_complex_squared_norms, Real.log_exp]
  have nReal : ((m : Real) + 1) ^ 2 + 2 <= n := by exact_mod_cast large
  rw [max_eq_right (by nlinarith : 0 <= (n : Real) - 1 - ((m : Real) + 1) ^ 2)]
  have sep : (n : Real) - 1 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg ((m : Real) + 1)])
  field_simp [sep]
  ring

theorem sufficiently_wide_delayed_fixed_aspect_values_are_one
    (aspect m : Nat) (wide : aspect <= m + 1) :
    delayedSquaredNorm m (lengthAtAspect aspect m) = 1 := by
  rw [delayed_family_uses_actual_complex_squared_norms]
  have wideReal : (aspect : Real) <= (m : Real) + 1 := by exact_mod_cast wide
  have delayed : (lengthAtAspect aspect m : Real) - 1 - ((m : Real) + 1) ^ 2 <= 0 := by
    dsimp [lengthAtAspect]
    push_cast
    nlinarith [mul_nonneg (show 0 <= (m : Real) + 1 by positivity)
      (show 0 <= (m : Real) + 1 - (aspect : Real) by linarith)]
  simp only [max_eq_left delayed, mul_zero, Real.exp_zero]

theorem every_delayed_fixed_aspect_limit_is_one (aspect : Nat) :
    Tendsto (fun m => delayedSquaredNorm m (lengthAtAspect aspect m)) atTop (nhds 1) := by
  apply (tendsto_const_nhds (x := (1 : Real))).congr'
  filter_upwards [eventually_ge_atTop aspect] with m wide
  exact (sufficiently_wide_delayed_fixed_aspect_values_are_one aspect m (by omega)).symm

theorem a_common_asymptotic_rate_does_not_supply_uniform_tail_control :
    (forall m, Tendsto (fun n : Nat => (1 / (2 * ((n : Real) - 1))) *
      Real.log (delayedSquaredNorm m n)) atTop (nhds (-1))) /\
      Not (UniformWidthAttenuation delayedSquaredNorm) := by
  refine ⟨every_delayed_fixed_width_has_the_same_asymptotic_rate, ?_⟩
  intro uniform
  have zero := uniform_width_control_supplies_fixed_aspect_attenuation
    delayedSquaredNorm 100 (by norm_num) uniform
  have equal := tendsto_nhds_unique zero (every_delayed_fixed_aspect_limit_is_one 100)
  norm_num at equal

end LongitudinalLimitControls

structure ReducedChannelAspectRatioReadout where
  fixedAspectRatioValue : Real
  firstTransverseWidthValue : Nat
  secondTransverseWidthValue : Nat
  firstDominantChannelCount : Nat
  secondDominantChannelCount : Nat

def ReducedChannelAspectRatioReadout.HasFixedAspectRatioAcrossWidths
    (readout : ReducedChannelAspectRatioReadout) : Prop :=
  0 < readout.fixedAspectRatioValue ∧
    readout.firstTransverseWidthValue ≠ readout.secondTransverseWidthValue

def ReducedChannelAspectRatioReadout.HasWidthIndependentDominantChannels
    (readout : ReducedChannelAspectRatioReadout) : Prop :=
  readout.firstDominantChannelCount = readout.secondDominantChannelCount

noncomputable def fixedAspectRatioWithWidthDependentDominantChannels :
    ReducedChannelAspectRatioReadout where
  fixedAspectRatioValue := 2
  firstTransverseWidthValue := 2
  secondTransverseWidthValue := 4
  firstDominantChannelCount := 1
  secondDominantChannelCount := 2

theorem fixed_aspect_ratio_does_not_prove_channel_independence :
    fixedAspectRatioWithWidthDependentDominantChannels.HasFixedAspectRatioAcrossWidths ∧
      ¬fixedAspectRatioWithWidthDependentDominantChannels.HasWidthIndependentDominantChannels := by
  norm_num [ReducedChannelAspectRatioReadout.HasFixedAspectRatioAcrossWidths,
    ReducedChannelAspectRatioReadout.HasWidthIndependentDominantChannels,
    fixedAspectRatioWithWidthDependentDominantChannels]

structure ReducedSamplingCoverageReadout where
  sampledTransverseWidthCount : Nat
  totalAdmissibleTransverseWidthCount : Nat
  sampledDisorderStrengthCount : Nat
  totalAdmissibleDisorderStrengthCount : Nat

def ReducedSamplingCoverageReadout.HasFiniteWidthAndDisorderSample
    (readout : ReducedSamplingCoverageReadout) : Prop :=
  0 < readout.sampledTransverseWidthCount ∧
    0 < readout.sampledDisorderStrengthCount

def ReducedSamplingCoverageReadout.ExhaustsAdmissibleWidthsAndDisorders
    (readout : ReducedSamplingCoverageReadout) : Prop :=
  readout.sampledTransverseWidthCount =
      readout.totalAdmissibleTransverseWidthCount ∧
    readout.sampledDisorderStrengthCount =
      readout.totalAdmissibleDisorderStrengthCount

def finiteSamplingWithoutExhaustiveWidthAndDisorderCoverage :
    ReducedSamplingCoverageReadout where
  sampledTransverseWidthCount := 3
  totalAdmissibleTransverseWidthCount := 5
  sampledDisorderStrengthCount := 2
  totalAdmissibleDisorderStrengthCount := 4

theorem sampled_ranges_do_not_exhaust_all_widths_and_disorders :
    finiteSamplingWithoutExhaustiveWidthAndDisorderCoverage.HasFiniteWidthAndDisorderSample ∧
      ¬finiteSamplingWithoutExhaustiveWidthAndDisorderCoverage.ExhaustsAdmissibleWidthsAndDisorders := by
  norm_num [ReducedSamplingCoverageReadout.HasFiniteWidthAndDisorderSample,
    ReducedSamplingCoverageReadout.ExhaustsAdmissibleWidthsAndDisorders,
    finiteSamplingWithoutExhaustiveWidthAndDisorderCoverage]

structure ReducedNumericalTheoryGroundingReadout where
  numericalScalingRouteResidualValue : Real
  theoryUseResidualValue : Real
  worldRepresentationResidualValue : Real

def ReducedNumericalTheoryGroundingReadout.HasCompletedNumericalScalingRoute
    (readout : ReducedNumericalTheoryGroundingReadout) : Prop :=
  readout.numericalScalingRouteResidualValue = 0

def ReducedNumericalTheoryGroundingReadout.HasTheoryAndWorldGrounding
    (readout : ReducedNumericalTheoryGroundingReadout) : Prop :=
  readout.theoryUseResidualValue = 0 ∧
    readout.worldRepresentationResidualValue = 0

noncomputable def completedNumericalScalingWithoutTheoryWorldGrounding :
    ReducedNumericalTheoryGroundingReadout where
  numericalScalingRouteResidualValue := 0
  theoryUseResidualValue := 1
  worldRepresentationResidualValue := 1

theorem technical_completion_does_not_supply_theory_world_grounding :
    completedNumericalScalingWithoutTheoryWorldGrounding.HasCompletedNumericalScalingRoute ∧
      ¬completedNumericalScalingWithoutTheoryWorldGrounding.HasTheoryAndWorldGrounding := by
  norm_num [ReducedNumericalTheoryGroundingReadout.HasCompletedNumericalScalingRoute,
    ReducedNumericalTheoryGroundingReadout.HasTheoryAndWorldGrounding,
    completedNumericalScalingWithoutTheoryWorldGrounding]

end Countermodels

end Framework

end PhysicsLogic.Papers.MacKinnonKramer1981
