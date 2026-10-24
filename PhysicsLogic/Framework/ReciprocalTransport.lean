import PhysicsLogic.Philosophy.Symmetry
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Reciprocal Transport from Fluctuation Regression

Onsager 1931 and Casimir 1945 independently require the same narrow technical
inference. Equilibrium fluctuations occur in a selected near-equilibrium
process whose microscopic dynamics at the selected field are related to the
reversed dynamics at the reversed field. The macroscopic regression law is
applied only in an explicit intermediate-time window. A separate physical
assumption identifies the ensemble-average regression of those fluctuations
with the macroscopic linear law. Paper-local correlation and coefficient
calculations then yield the parity-sensitive field-reversed relation

`Lᵢⱼ(H) = εᵢ εⱼ Lⱼᵢ(-H)`.

The context owns the selected process, one selected field value, and two
distinct selected transport variables while also retaining the paper's
admissible-field predicate. Its proof-free calculation model retains those
four indices and every relation family used by the shared route. The universal
coefficient relation therefore has a witnessed off-diagonal instance and
cannot be realized only by diagonal identity on a singleton variable type.
Paper adapters must certify the exact transport semantics used by the source
argument; admissibility of a different field or availability of an arbitrary
variable is not enough. The contextual route does not by itself calculate a
correlation function. The classical ensemble component below defines actual
two-time integrals and derives their reversal law from stationary reversible
dynamics. It separately derives coefficient reciprocity, or an error bound,
from exact or controlled finite-lag moment inputs. Neither component justifies
regression, chooses thermodynamic meanings for the variables, or identifies
a heat, electric, chemical, or mechanical coefficient. Those remain paper-local.

A source-sensitive structural projection additionally retains whether the
shared relation came from Onsager's zero-field heat route or Casimir's
parity-sensitive field-reversal and independent-regression route.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework.ReciprocalTransport

open PhysicsLogic.Philosophy.Symmetry
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe uVariable uProcess uField uTheory uWorld uDerivation

inductive TimeReversalParity where
  | even
  | odd
deriving DecidableEq, Repr

def TimeReversalParity.sign : TimeReversalParity → ℝ
  | .even => 1
  | .odd => -1

theorem TimeReversalParity.sign_mul_self (parity : TimeReversalParity) :
    parity.sign * parity.sign = 1 := by
  cases parity <;> simp [TimeReversalParity.sign]

/-!
The following classical ensemble component realizes the two-time averages in
Onsager I, pp. 417-419, and Casimir, pp. 344-345. Reversible microscopic
trajectories, stationary sampling, and observable parity are separate inputs.
No macroscopic regression law follows from those inputs alone.
-/
namespace EquilibriumCorrelation

open MeasureTheory

universe uSample

noncomputable section

set_option backward.isDefEq.respectTransparency false

structure Dynamics (Variable : Type uVariable) (Field : Type uField)
    (Sample : Type uSample) [MeasurableSpace Sample] where
  law : Field → Measure Sample
  evolve : Field → ℝ → Sample ≃ᵐ Sample
  reverse : Sample ≃ᵐ Sample
  reverseField : Field → Field
  parity : Variable → TimeReversalParity
  observable : Field → Variable → Sample → ℝ

namespace Dynamics

variable {Variable : Type uVariable} {Field : Type uField}
  {Sample : Type uSample} [MeasurableSpace Sample]

def EvolutionAt (data : Dynamics Variable Field Sample) (field : Field) : Prop :=
  (∀ sample, data.evolve field 0 sample = sample) ∧
    ∀ first second sample,
      data.evolve field (first + second) sample =
        data.evolve field first (data.evolve field second sample)

def EquilibriumAt (data : Dynamics Variable Field Sample) (field : Field) : Prop :=
  IsProbabilityMeasure (data.law field) ∧
    (∀ time, MeasurePreserving (data.evolve field time)
      (data.law field) (data.law field)) ∧
    ∀ quantity, MemLp (data.observable field quantity) 2 (data.law field)

def CenteredAt (data : Dynamics Variable Field Sample) (field : Field) : Prop :=
  ∀ quantity, ∫ sample, data.observable field quantity sample ∂data.law field = 0

def ReversibleAt (data : Dynamics Variable Field Sample) (field : Field) : Prop :=
  Function.Involutive data.reverse ∧
    data.reverseField (data.reverseField field) = field ∧
    MeasurePreserving data.reverse (data.law field)
      (data.law (data.reverseField field)) ∧
    (∀ time sample,
      data.reverse (data.evolve field time sample) =
        data.evolve (data.reverseField field) (-time) (data.reverse sample)) ∧
    ∀ quantity sample,
      data.observable (data.reverseField field) quantity (data.reverse sample) =
        (data.parity quantity).sign * data.observable field quantity sample

def correlation (data : Dynamics Variable Field Sample) (field : Field)
    (time : ℝ) (first second : Variable) : ℝ :=
  ∫ sample, data.observable field first sample *
    data.observable field second (data.evolve field time sample) ∂data.law field

def CorrelationReversalAt (data : Dynamics Variable Field Sample) (field : Field) : Prop :=
  ∀ time first second, data.correlation field time first second =
    (data.parity first).sign * (data.parity second).sign *
      data.correlation (data.reverseField field) time second first

def NonvacuousCorrelationAt (data : Dynamics Variable Field Sample) (field : Field)
    (first second : Variable) : Prop :=
  data.EvolutionAt field ∧ data.EquilibriumAt field ∧ data.CenteredAt field ∧ first ≠ second ∧
    0 < data.correlation field 0 first first ∧
    0 < data.correlation field 0 second second

def NonvacuousReversalCorrelationAt (data : Dynamics Variable Field Sample) (field : Field)
    (first second : Variable) : Prop :=
  data.NonvacuousCorrelationAt field first second ∧ data.ReversibleAt field ∧
    data.CorrelationReversalAt field

theorem stationary_square_integrable_observables_have_actual_correlation_integrals
    (data : Dynamics Variable Field Sample) (field : Field)
    (equilibrium : data.EquilibriumAt field) (time : ℝ) (first second : Variable) :
    Integrable (fun sample => data.observable field first sample *
      data.observable field second (data.evolve field time sample)) (data.law field) :=
  (equilibrium.2.2 first).integrable_mul
    ((equilibrium.2.2 second).comp_measurePreserving (equilibrium.2.1 time))

theorem zero_lag_is_the_actual_equal_time_moment
    (data : Dynamics Variable Field Sample) (field : Field)
    (evolution : data.EvolutionAt field) (first second : Variable) :
    data.correlation field 0 first second =
      ∫ sample, data.observable field first sample *
        data.observable field second sample ∂data.law field := by
  simp only [correlation, evolution.1]

theorem equal_time_moments_are_symmetric
    (data : Dynamics Variable Field Sample) (field : Field)
    (evolution : data.EvolutionAt field) (first second : Variable) :
    data.correlation field 0 first second = data.correlation field 0 second first := by
  simp only [data.zero_lag_is_the_actual_equal_time_moment field evolution, mul_comm]

theorem reversing_at_the_endpoint_undoes_the_forward_evolution
    (data : Dynamics Variable Field Sample) (field : Field)
    (evolution : data.EvolutionAt field) (reversal : data.ReversibleAt field)
    (time : ℝ) (sample : Sample) :
    data.evolve (data.reverseField field) time
        (data.reverse (data.evolve field time sample)) = data.reverse sample := by
  have undo : data.evolve field (-time) (data.evolve field time sample) = sample := by
    rw [← evolution.2, neg_add_cancel, evolution.1]
  have reversed := reversal.2.2.2.1 (-time) (data.evolve field time sample)
  rw [neg_neg, undo] at reversed
  exact reversed.symm

theorem the_actual_correlation_has_parity_sensitive_field_reversal
    (data : Dynamics Variable Field Sample) (field : Field)
    (evolution : data.EvolutionAt field) (equilibrium : data.EquilibriumAt field)
    (reversal : data.ReversibleAt field) (time : ℝ) (first second : Variable) :
    data.correlation field time first second =
      (data.parity first).sign * (data.parity second).sign *
        data.correlation (data.reverseField field) time second first := by
  let endpoint := (data.evolve field time).trans data.reverse
  have paired : MeasurePreserving endpoint (data.law field)
      (data.law (data.reverseField field)) :=
    reversal.2.2.1.comp (equilibrium.2.1 time)
  have pulled : data.correlation (data.reverseField field) time second first =
      ((data.parity first).sign * (data.parity second).sign) *
        data.correlation field time first second := by
    unfold correlation
    rw [← paired.integral_comp']
    change (∫ sample, data.observable (data.reverseField field) second
        (data.reverse (data.evolve field time sample)) *
      data.observable (data.reverseField field) first
        (data.evolve (data.reverseField field) time
          (data.reverse (data.evolve field time sample))) ∂data.law field) = _
    simp only [data.reversing_at_the_endpoint_undoes_the_forward_evolution
      field evolution reversal, reversal.2.2.2.2]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with sample
    ring
  rw [pulled]
  calc
    data.correlation field time first second =
        ((data.parity first).sign * (data.parity first).sign) *
          ((data.parity second).sign * (data.parity second).sign) *
            data.correlation field time first second := by
      rw [TimeReversalParity.sign_mul_self, TimeReversalParity.sign_mul_self]
      ring
    _ = _ := by ring

theorem stationarity_turns_negative_lag_into_swapped_observables
    (data : Dynamics Variable Field Sample) (field : Field)
    (evolution : data.EvolutionAt field) (equilibrium : data.EquilibriumAt field)
    (time : ℝ) (first second : Variable) :
    data.correlation field (-time) first second =
      data.correlation field time second first := by
  unfold correlation
  rw [← (equilibrium.2.1 time).integral_comp']
  apply integral_congr_ae
  filter_upwards [] with sample
  have undo : data.evolve field (-time) (data.evolve field time sample) = sample := by
    rw [← evolution.2, neg_add_cancel, evolution.1]
  rw [undo, mul_comm]

theorem a_reversible_fluctuating_equilibrium_has_nonvacuous_correlation_reversal
    (data : Dynamics Variable Field Sample) (field : Field) (first second : Variable)
    (fluctuations : data.NonvacuousCorrelationAt field first second)
    (reversal : data.ReversibleAt field) :
    data.NonvacuousReversalCorrelationAt field first second :=
  ⟨fluctuations, reversal,
    data.the_actual_correlation_has_parity_sensitive_field_reversal
      field fluctuations.1 fluctuations.2.1 reversal⟩

theorem equal_parity_at_a_reversal_fixed_field_gives_symmetric_correlations
    (data : Dynamics Variable Field Sample) (field : Field)
    (evolution : data.EvolutionAt field) (equilibrium : data.EquilibriumAt field)
    (reversal : data.ReversibleAt field) (fixed : data.reverseField field = field)
    (time : ℝ) (first second : Variable) (parity : data.parity first = data.parity second) :
    data.correlation field time first second = data.correlation field time second first := by
  have result := data.the_actual_correlation_has_parity_sensitive_field_reversal
    field evolution equilibrium reversal time first second
  simpa only [fixed, parity, TimeReversalParity.sign_mul_self, one_mul] using result

theorem a_differentiable_equal_parity_correlation_has_zero_initial_slope
    (data : Dynamics Variable Field Sample) (field : Field)
    (evolution : data.EvolutionAt field) (equilibrium : data.EquilibriumAt field)
    (reversal : data.ReversibleAt field) (fixed : data.reverseField field = field)
    (first second : Variable) (parity : data.parity first = data.parity second)
    (slope : ℝ) (derivative : HasDerivAt
      (fun time => data.correlation field time first second) slope 0) : slope = 0 := by
  have even : (fun time => data.correlation field (-time) first second) =
      (fun time => data.correlation field time first second) := by
    funext time
    rw [data.stationarity_turns_negative_lag_into_swapped_observables field evolution equilibrium]
    exact (data.equal_parity_at_a_reversal_fixed_field_gives_symmetric_correlations
      field evolution equilibrium reversal fixed time first second parity).symm
  have atNegativeZero : HasDerivAt
      (fun time => data.correlation field time first second) slope (-0) := by
    simpa using derivative
  have reflected := atNegativeZero.comp 0 (hasDerivAt_neg (0 : ℝ))
  have reflected' : HasDerivAt (fun time => data.correlation field (-time) first second)
      (-slope) 0 := by simpa using reflected
  rw [even] at reflected'
  have equality := derivative.unique reflected'
  linarith

/-- Actual error in the source's finite-lag, correlation-weighted regression equation. -/
def regressionResidual (data : Dynamics Variable Field Sample)
    (coefficient : Variable → Variable → Field → ℝ) (field : Field)
    (lag scale : ℝ) (first second : Variable) : ℝ :=
  data.correlation field lag second first - data.correlation field 0 second first -
    lag * scale * coefficient first second field

def ExactRegressionMomentsAt (data : Dynamics Variable Field Sample)
    (coefficient : Variable → Variable → Field → ℝ) (field : Field)
    (lag scale : ℝ) : Prop :=
  ∀ first second, data.regressionResidual coefficient field lag scale first second = 0

theorem actual_correlation_reversal_identifies_the_regression_residual_defect
    (data : Dynamics Variable Field Sample) (field : Field)
    (correlations : data.CorrelationReversalAt field)
    (coefficient : Variable → Variable → Field → ℝ) (lag scale : ℝ)
    (first second : Variable) :
    lag * scale * (coefficient first second field -
      (data.parity first).sign * (data.parity second).sign *
        coefficient second first (data.reverseField field)) =
      (data.parity first).sign * (data.parity second).sign *
        data.regressionResidual coefficient (data.reverseField field) lag scale second first -
      data.regressionResidual coefficient field lag scale first second := by
  unfold regressionResidual
  rw [correlations lag second first, correlations 0 second first]
  ring

theorem the_reciprocity_defect_is_the_parity_weighted_regression_residual
    (data : Dynamics Variable Field Sample) (field : Field)
    (evolution : data.EvolutionAt field) (equilibrium : data.EquilibriumAt field)
    (reversal : data.ReversibleAt field)
    (coefficient : Variable → Variable → Field → ℝ) (lag scale : ℝ)
    (first second : Variable) :
    lag * scale * (coefficient first second field -
      (data.parity first).sign * (data.parity second).sign *
        coefficient second first (data.reverseField field)) =
      (data.parity first).sign * (data.parity second).sign *
        data.regressionResidual coefficient (data.reverseField field) lag scale second first -
      data.regressionResidual coefficient field lag scale first second := by
  exact data.actual_correlation_reversal_identifies_the_regression_residual_defect field
    (data.the_actual_correlation_has_parity_sensitive_field_reversal
      field evolution equilibrium reversal) coefficient lag scale first second

theorem correlation_reversal_and_finite_lag_moments_identify_reciprocal_coefficients
    (data : Dynamics Variable Field Sample) (field : Field)
    (correlations : data.CorrelationReversalAt field)
    (coefficient : Variable → Variable → Field → ℝ) (lag scale : ℝ)
    (nonzeroLag : lag ≠ 0) (nonzeroScale : scale ≠ 0)
    (forward : data.ExactRegressionMomentsAt coefficient field lag scale)
    (backward : data.ExactRegressionMomentsAt coefficient (data.reverseField field) lag scale)
    (first second : Variable) :
    coefficient first second field = (data.parity first).sign * (data.parity second).sign *
      coefficient second first (data.reverseField field) := by
  have defect := data.actual_correlation_reversal_identifies_the_regression_residual_defect
    field correlations coefficient lag scale first second
  rw [forward first second, backward second first, mul_zero, sub_self] at defect
  exact sub_eq_zero.mp ((mul_eq_zero.mp defect).resolve_left (mul_ne_zero nonzeroLag nonzeroScale))

theorem finite_lag_regression_at_both_fields_yields_actual_coefficient_reciprocity
    (data : Dynamics Variable Field Sample) (field : Field)
    (evolution : data.EvolutionAt field) (equilibrium : data.EquilibriumAt field)
    (reversal : data.ReversibleAt field)
    (coefficient : Variable → Variable → Field → ℝ) (lag scale : ℝ)
    (nonzeroLag : lag ≠ 0) (nonzeroScale : scale ≠ 0)
    (forward : data.ExactRegressionMomentsAt coefficient field lag scale)
    (backward : data.ExactRegressionMomentsAt coefficient (data.reverseField field) lag scale)
    (first second : Variable) :
    coefficient first second field = (data.parity first).sign * (data.parity second).sign *
      coefficient second first (data.reverseField field) := by
  exact data.correlation_reversal_and_finite_lag_moments_identify_reciprocal_coefficients field
    (data.the_actual_correlation_has_parity_sensitive_field_reversal field evolution equilibrium reversal)
    coefficient lag scale nonzeroLag nonzeroScale forward backward first second

theorem controlled_regression_errors_bound_the_actual_reciprocity_defect
    (data : Dynamics Variable Field Sample) (field : Field)
    (evolution : data.EvolutionAt field) (equilibrium : data.EquilibriumAt field)
    (reversal : data.ReversibleAt field)
    (coefficient : Variable → Variable → Field → ℝ) (lag scale : ℝ)
    (nonzeroLag : lag ≠ 0) (nonzeroScale : scale ≠ 0)
    (first second : Variable) (forwardError backwardError : ℝ)
    (forward : |data.regressionResidual coefficient field lag scale first second| ≤ forwardError)
    (backward : |data.regressionResidual coefficient (data.reverseField field)
      lag scale second first| ≤ backwardError) :
    |coefficient first second field - (data.parity first).sign * (data.parity second).sign *
      coefficient second first (data.reverseField field)| ≤
        (forwardError + backwardError) / |lag * scale| := by
  have defect := data.the_reciprocity_defect_is_the_parity_weighted_regression_residual
    field evolution equilibrium reversal coefficient lag scale first second
  have signs : |(data.parity first).sign * (data.parity second).sign| = 1 := by
    cases data.parity first <;> cases data.parity second <;> norm_num [TimeReversalParity.sign]
  apply (le_div_iff₀ (abs_pos.mpr (mul_ne_zero nonzeroLag nonzeroScale))).mpr
  rw [mul_comm, ← abs_mul, defect]
  calc
    _ ≤ |(data.parity first).sign * (data.parity second).sign *
        data.regressionResidual coefficient (data.reverseField field) lag scale second first| +
        |data.regressionResidual coefficient field lag scale first second| := abs_sub _ _
    _ ≤ forwardError + backwardError := by
      rw [abs_mul, signs, one_mul]
      linarith

end Dynamics

/-- A stated relative bound; its numerical adequacy for regression is a separate input. -/
def LagSeparatedAt (smaller larger tolerance : ℝ) : Prop :=
  0 < smaller ∧ 0 < tolerance ∧ tolerance < 1 ∧ smaller ≤ tolerance * larger

/-- The two scale comparisons use the same stated relative tolerance. -/
def IntermediateLagWindow (microscopicLag observationLag relaxationTime tolerance : ℝ) : Prop :=
  0 < microscopicLag ∧ 0 < tolerance ∧ tolerance < 1 ∧
    microscopicLag ≤ tolerance * observationLag ∧
    observationLag ≤ tolerance * relaxationTime

theorem two_compatible_lag_separations_define_an_actual_intermediate_window
    (microscopicLag observationLag relaxationTime tolerance : ℝ)
    (early : LagSeparatedAt microscopicLag observationLag tolerance)
    (late : LagSeparatedAt observationLag relaxationTime tolerance) :
    IntermediateLagWindow microscopicLag observationLag relaxationTime tolerance :=
  ⟨early.1, early.2.1, early.2.2.1, early.2.2.2, late.2.2.2⟩

theorem a_controlled_intermediate_window_excludes_zero_and_microscopic_lags
    (microscopicLag observationLag relaxationTime tolerance : ℝ)
    (window : IntermediateLagWindow microscopicLag observationLag relaxationTime tolerance) :
    0 < observationLag ∧ microscopicLag < observationLag ∧ observationLag < relaxationTime := by
  rcases window with ⟨micro, positive, small, lower, upper⟩
  have lag : 0 < observationLag := by nlinarith
  have relax : 0 < relaxationTime := by nlinarith
  exact ⟨lag, by nlinarith, by nlinarith⟩

theorem an_intermediate_window_requires_separation_of_microscopic_and_relaxation_scales
    (microscopicLag observationLag relaxationTime tolerance : ℝ)
    (window : IntermediateLagWindow microscopicLag observationLag relaxationTime tolerance) :
    microscopicLag ≤ tolerance ^ 2 * relaxationTime := by
  rcases window with ⟨_, positive, _, lower, upper⟩
  nlinarith [mul_le_mul_of_nonneg_left upper positive.le]

end

end EquilibriumCorrelation

/--
The physical transformation selected by one microscopic-reversal argument.
The source and target fields remain explicit because ordinary time reversal at
zero field and simultaneous time/field reversal at nonzero field are different
realizations of the same relation.
-/
structure MicroscopicFieldReversalTransformation
    (Process : Type uProcess) (Field : Type uField) where
  process : Process
  sourceField : Field
  targetField : Field

/-- The process and field pair within which reciprocity is explained. -/
structure ReciprocalTransportExplanationScope
    (Process : Type uProcess) (Field : Type uField) where
  process : Process
  sourceField : Field
  targetField : Field

/--
Proof-free transport data fixed before the regression and correlation route
establishes reciprocity. The kinetic-coefficient family is selected here, but
no equality between its entries is stored in the constraint.
-/
structure FieldReversedReciprocityConstraint
    (Variable : Type uVariable)
    (Process : Type uProcess)
    (Field : Type uField) where
  process : Process
  sourceField : Field
  targetField : Field
  leftVariable : Variable
  rightVariable : Variable
  reverseField : Field -> Field
  parity : Variable -> TimeReversalParity
  kineticCoefficient : Variable -> Variable -> Field -> ℝ

/-!
The source-sensitive constraint retains the ordinary selected reciprocity
data together with one typed paper-local derivation and its proposition-valued
realization relation. It stores no route or reciprocity proof.
-/
structure FieldReversedReciprocityDerivationSourceConstraint
    (Variable : Type uVariable)
    (Process : Type uProcess)
    (Field : Type uField)
    (Derivation : Type uDerivation) where
  reciprocityConstraint :
    FieldReversedReciprocityConstraint Variable Process Field
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected parity-sensitive coefficient relation. The structure records the
objects occurring in the phenomenon but carries no proof of reciprocity.
-/
structure FieldReversedReciprocityPhenomenon
    (Variable : Type uVariable)
    (Process : Type uProcess)
    (Field : Type uField) where
  process : Process
  sourceField : Field
  targetField : Field
  leftVariable : Variable
  rightVariable : Variable
  reverseField : Field -> Field
  parity : Variable -> TimeReversalParity
  kineticCoefficient : Variable -> Variable -> Field -> ℝ

/--
The exact selected reciprocal-transport calculation is data-only. It stores
all values and relation families consumed by the route, but no proof of
selection, setup, regression, correlation reversal, or reciprocity.
-/
structure ReciprocalTransportCalculationModel
    (Variable : Type uVariable)
    (Process : Type uProcess)
    (Field : Type uField) where
  process : Process
  field : Field
  leftVariable : Variable
  rightVariable : Variable
  reverseField : Field → Field
  parity : Variable → TimeReversalParity
  kineticCoefficient : Variable → Variable → Field → ℝ
  nearEquilibrium : Process → Prop
  equilibriumFluctuations : Process → Prop
  microscopicReversalRelatesFields : Process → Field → Field → Prop
  fieldReversalAdmissible : Process → Field → Field → Prop
  intermediateRegressionWindow : Process → Prop
  averageRegressionObeysMacroscopicLaw : Process → Prop
  correlationHasParityFieldReversal : Process → Field → Prop

/--
Value-bearing boundary data for distinguishing reversal at a fixed nonzero
field from simultaneous microscopic and field reversal. The trajectory
weights and the selected cross-coefficients are kept separately: microscopic
reversal is a premise for the transport route, not the coefficient result.
-/
structure ReciprocalFieldReversalBoundaryReadout
    (Variable : Type uVariable)
    (Process : Type uProcess)
    (Field : Type uField) where
  process : Process
  sourceField : Field
  sameField : Field
  targetField : Field
  leftVariable : Variable
  rightVariable : Variable
  sourceFieldValue : ℝ
  sameFieldValue : ℝ
  targetFieldValue : ℝ
  forwardTrajectoryWeightValue : ℝ
  sameFieldReverseTrajectoryWeightValue : ℝ
  pairedReverseTrajectoryWeightValue : ℝ
  leftParity : TimeReversalParity
  rightParity : TimeReversalParity
  crossForwardAtSourceValue : ℝ
  crossReverseAtSameFieldValue : ℝ
  crossReverseAtTargetValue : ℝ

namespace ReciprocalFieldReversalBoundaryReadout

variable {Variable : Type uVariable} {Process : Type uProcess}
  {Field : Type uField}

/-- A genuinely nonzero field, its unchanged copy, and its reversed value. -/
def HasNonzeroFieldGeometryAt
    (readout : ReciprocalFieldReversalBoundaryReadout Variable Process Field) :
    Prop :=
  readout.sourceFieldValue ≠ 0 ∧
    readout.sameFieldValue = readout.sourceFieldValue ∧
      readout.targetFieldValue = -readout.sourceFieldValue

/-- Balance against a reversed trajectory while the field is held fixed. -/
def HasSameFieldMicroscopicBalanceAt
    (readout : ReciprocalFieldReversalBoundaryReadout Variable Process Field) :
    Prop :=
  readout.HasNonzeroFieldGeometryAt ∧
    0 < readout.forwardTrajectoryWeightValue ∧
      readout.sameFieldReverseTrajectoryWeightValue =
        readout.forwardTrajectoryWeightValue

/-- Balance against the trajectory in the simultaneously reversed field. -/
def HasFieldPairedMicroscopicBalanceAt
    (readout : ReciprocalFieldReversalBoundaryReadout Variable Process Field) :
    Prop :=
  readout.HasNonzeroFieldGeometryAt ∧
    0 < readout.forwardTrajectoryWeightValue ∧
      readout.pairedReverseTrajectoryWeightValue =
        readout.forwardTrajectoryWeightValue

/-- The selected Onsager-Casimir coefficient relation at the reversed field. -/
def HasFieldReversedParityReciprocityAt
    (readout : ReciprocalFieldReversalBoundaryReadout Variable Process Field) :
    Prop :=
  readout.HasFieldPairedMicroscopicBalanceAt ∧
    readout.crossForwardAtSourceValue =
      readout.leftParity.sign * readout.rightParity.sign *
        readout.crossReverseAtTargetValue

/-- The corresponding parity-sensitive relation with the field held fixed. -/
def HasSameFieldParityReciprocityAt
    (readout : ReciprocalFieldReversalBoundaryReadout Variable Process Field) :
    Prop :=
  readout.crossForwardAtSourceValue =
    readout.leftParity.sign * readout.rightParity.sign *
      readout.crossReverseAtSameFieldValue

end ReciprocalFieldReversalBoundaryReadout

namespace ReciprocalTransportCalculationModel

variable {Variable : Type uVariable} {Process : Type uProcess}
  {Field : Type uField}

/--
The boundary readout retains the exact selected process, field pair,
variables, parity, and coefficient entries of one calculation model. Its
field-paired trajectory balance is equivalent to the model's microscopic
reversal relation at that pair.
-/
def MatchesFieldReversalBoundaryAt
    (model : ReciprocalTransportCalculationModel Variable Process Field)
    (readout : ReciprocalFieldReversalBoundaryReadout Variable Process Field) :
    Prop :=
  readout.process = model.process ∧
    readout.sourceField = model.field ∧
      readout.sameField = model.field ∧
        readout.targetField = model.reverseField model.field ∧
          readout.leftVariable = model.leftVariable ∧
            readout.rightVariable = model.rightVariable ∧
              readout.leftParity = model.parity model.leftVariable ∧
                readout.rightParity = model.parity model.rightVariable ∧
                  readout.crossForwardAtSourceValue =
                      model.kineticCoefficient model.leftVariable
                        model.rightVariable model.field ∧
                    readout.crossReverseAtSameFieldValue =
                        model.kineticCoefficient model.rightVariable
                          model.leftVariable model.field ∧
                      readout.crossReverseAtTargetValue =
                          model.kineticCoefficient model.rightVariable
                            model.leftVariable
                              (model.reverseField model.field) ∧
                        (model.microscopicReversalRelatesFields model.process
                            model.field (model.reverseField model.field) ↔
                          readout.HasFieldPairedMicroscopicBalanceAt)

end ReciprocalTransportCalculationModel

/-- The theory using the selected transport calculation remains distinct. -/
structure ReciprocalTransportTheory
    (Theory : Type uTheory)
    (Variable : Type uVariable)
    (Process : Type uProcess)
    (Field : Type uField) where
  theory : Theory
  model : ReciprocalTransportCalculationModel Variable Process Field

/-- The represented transport situation remains distinct from model and theory. -/
structure ReciprocalTransportWorld
    (World : Type uWorld)
    (Variable : Type uVariable)
    (Process : Type uProcess)
    (Field : Type uField) where
  world : World
  model : ReciprocalTransportCalculationModel Variable Process Field

/-- The exact shared content of the Onsager and Casimir transport routes. -/
inductive ReciprocalTransportClaim where
  | selectedReciprocalTransportSemantics
  | distinctSelectedVariables
  | selectedReversibleNearEquilibriumSetup
  | intermediateRegressionWindow
  | ensembleRegressionObeysMacroscopicLaw
  | scopedRegressionAssumption
  | correlationReversalCalculation
  | regressionCoefficientCalculation
  | correlationHasParityFieldReversal
  | fieldReversedParityReciprocity
  | selectedFieldReversedParityReciprocity
  | reciprocalTransportRouteApplicable
  | establishedReciprocalTransport
deriving DecidableEq, Repr

/--
Paper-local interpretation of a selected reciprocal-transport calculation.
Theory use and representation of a physical situation are independent
bridges; neither is stored in the calculation.
-/
structure ReciprocalTransportInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Variable : Type uVariable)
    (Process : Type uProcess)
    (Field : Type uField) where
  theoryUsesTransportModel :
    Theory →
      ReciprocalTransportCalculationModel Variable Process Field → Prop
  transportModelRepresentsWorld :
    ReciprocalTransportCalculationModel Variable Process Field →
      World → Prop
  theoryClaim :
    Theory →
      ReciprocalTransportCalculationModel Variable Process Field →
        ReciprocalTransportClaim → Prop
  physicalClaim :
    World →
      ReciprocalTransportCalculationModel Variable Process Field →
        ReciprocalTransportClaim → Prop

/--
Shared semantics for the selected fluctuation-regression route. The selected
transport data remain concrete context data so that a paper adapter can build
the exact proof-free model and the semantics can reject substitutions.
-/
structure ReciprocalTransportContext
    (Variable : Type uVariable) (Process : Type uProcess)
    (Field : Type uField) where
  selectedProcess : Process
  selectedFieldValue : Field
  selectedLeftVariable : Variable
  selectedRightVariable : Variable
  selectedField : Field → Prop
  reverseField : Field → Field
  parity : Variable → TimeReversalParity
  kineticCoefficient : Variable → Variable → Field → ℝ
  nearEquilibrium : Process → Prop
  equilibriumFluctuations : Process → Prop
  microscopicReversalRelatesFields : Process → Field → Field → Prop
  fieldReversalAdmissible : Process → Field → Field → Prop
  intermediateRegressionWindow : Process → Prop
  averageRegressionObeysMacroscopicLaw : Process → Prop
  correlationHasParityFieldReversal : Process → Field → Prop

variable {Variable : Type uVariable} {Process : Type uProcess}
  {Field : Type uField}

namespace ReciprocalTransportCalculationModel

/--
The selected cross-variable setup stated directly on one calculation model,
without a context-owned exact-selection certificate.
-/
def DirectSetupAt
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  model.leftVariable ≠ model.rightVariable ∧
    model.nearEquilibrium model.process ∧
      model.equilibriumFluctuations model.process ∧
        model.microscopicReversalRelatesFields model.process model.field
            (model.reverseField model.field) ∧
          model.fieldReversalAdmissible model.process model.field
            (model.reverseField model.field)

/-- The exact field-paired reversal transformation retained by this model. -/
def selectedMicroscopicFieldReversal
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) :
    MicroscopicFieldReversalTransformation Process Field where
  process := model.process
  sourceField := model.field
  targetField := model.reverseField model.field

/-- The exact process and field pair used by the explanation. -/
def selectedReciprocalTransportExplanationScope
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) :
    ReciprocalTransportExplanationScope Process Field where
  process := model.process
  sourceField := model.field
  targetField := model.reverseField model.field

/-- The proof-free selected data constrained by the complete route. -/
def selectedFieldReversedReciprocityConstraint
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) :
    FieldReversedReciprocityConstraint Variable Process Field where
  process := model.process
  sourceField := model.field
  targetField := model.reverseField model.field
  leftVariable := model.leftVariable
  rightVariable := model.rightVariable
  reverseField := model.reverseField
  parity := model.parity
  kineticCoefficient := model.kineticCoefficient

/-- The exact paper-local derivation selected for this reciprocity route. -/
def selectedFieldReversedReciprocityDerivationSourceConstraint
    (model :
      ReciprocalTransportCalculationModel Variable Process Field)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    FieldReversedReciprocityDerivationSourceConstraint
      Variable Process Field Derivation where
  reciprocityConstraint := model.selectedFieldReversedReciprocityConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free universal relation and selected off-diagonal instance. -/
def selectedFieldReversedReciprocityPhenomenon
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) :
    FieldReversedReciprocityPhenomenon Variable Process Field where
  process := model.process
  sourceField := model.field
  targetField := model.reverseField model.field
  leftVariable := model.leftVariable
  rightVariable := model.rightVariable
  reverseField := model.reverseField
  parity := model.parity
  kineticCoefficient := model.kineticCoefficient

/--
Physical-symmetry semantics for the selected microscopic reversal.
The transformation maps the source field to its retained reversal, and its
law-invariance and physical-transformation predicates retain respectively the
microscopic-reversal and field-admissibility relations of the transport
model. No regression or coefficient relation is built into this context,
and no selected-family, descriptive, or variational classification is supplied.
-/
def toMicroscopicFieldReversalSymmetryContext
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) :
    PhysicalSymmetryContext
      (MicroscopicFieldReversalTransformation Process Field)
        Process Field (Variable × Variable) ℝ Field where
  lawInvariantUnder := fun process transformation =>
    process = transformation.process ∧
      transformation.targetField =
          model.reverseField transformation.sourceField ∧
        model.microscopicReversalRelatesFields process
          transformation.sourceField transformation.targetField
  stateTransformsTo := fun transformation sourceField targetField =>
    sourceField = transformation.sourceField ∧
      targetField = transformation.targetField
  observableValue := fun pair field =>
    model.kineticCoefficient pair.1 pair.2 field
  physicallyAdmissible := fun field selectedField =>
    model.fieldReversalAdmissible model.process selectedField
        (model.reverseField selectedField) ∧
      (field = selectedField ∨ field = model.reverseField selectedField)
  physicalTransformation := fun transformation =>
    transformation.process = model.process ∧
      transformation.sourceField = model.field ∧
        transformation.targetField = model.reverseField model.field ∧
          model.fieldReversalAdmissible transformation.process
            transformation.sourceField transformation.targetField

/--
The shared reversible setup realizes a physical symmetry of the selected
microscopic process and exhibits the actual source-to-reversed-field action.
The two field endpoints are admissible in the same selected field-pair scope.
-/
def DirectMicroscopicFieldReversalPhysicalSymmetryAt
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  let symmetry := model.toMicroscopicFieldReversalSymmetryContext
  let reversal := model.selectedMicroscopicFieldReversal
  symmetry.PhysicalSymmetry model.process reversal ∧
    symmetry.physicallyAdmissible model.field model.field ∧
      symmetry.physicallyAdmissible
          (model.reverseField model.field) model.field ∧
        symmetry.stateTransformsTo reversal model.field
          (model.reverseField model.field)

theorem direct_setup_realizes_microscopic_field_reversal_physical_symmetry
    (model :
      ReciprocalTransportCalculationModel Variable Process Field)
    (setup : model.DirectSetupAt) :
    model.DirectMicroscopicFieldReversalPhysicalSymmetryAt := by
  change
    model.toMicroscopicFieldReversalSymmetryContext.PhysicalSymmetry
          model.process model.selectedMicroscopicFieldReversal ∧
      (model.fieldReversalAdmissible model.process model.field
          (model.reverseField model.field) ∧
        (model.field = model.field ∨
          model.field = model.reverseField model.field)) ∧
        (model.fieldReversalAdmissible model.process model.field
            (model.reverseField model.field) ∧
          (model.reverseField model.field = model.field ∨
            model.reverseField model.field = model.reverseField model.field)) ∧
          model.field =
              model.selectedMicroscopicFieldReversal.sourceField ∧
            model.reverseField model.field =
              model.selectedMicroscopicFieldReversal.targetField
  refine
    ⟨⟨?_, ?_⟩,
      ⟨setup.2.2.2.2, Or.inl rfl⟩,
      ⟨setup.2.2.2.2, Or.inr rfl⟩,
      rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, setup.2.2.2.2⟩
  · exact ⟨rfl, rfl, setup.2.2.2.1⟩

/-- The regression law is used only in its retained intermediate window. -/
def DirectRegressionAssumptionAt
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  model.intermediateRegressionWindow model.process ∧
    model.averageRegressionObeysMacroscopicLaw model.process

/-- The complete parity- and field-reversed coefficient relation. -/
def DirectFieldReversedParityReciprocityAt
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  ∀ left right,
    model.kineticCoefficient left right model.field =
      TimeReversalParity.sign (model.parity left) *
        TimeReversalParity.sign (model.parity right) *
          model.kineticCoefficient right left
            (model.reverseField model.field)

/-- The universal result at the retained off-diagonal variable pair. -/
def DirectSelectedFieldReversedParityReciprocityAt
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  model.kineticCoefficient model.leftVariable model.rightVariable model.field =
    TimeReversalParity.sign (model.parity model.leftVariable) *
      TimeReversalParity.sign (model.parity model.rightVariable) *
        model.kineticCoefficient model.rightVariable model.leftVariable
          (model.reverseField model.field)

/--
The complete reciprocal-transport argument as a direct proposition on one
physical model. It retains the actual reversible setup, scoped regression
assumption, realized correlation and coefficient outputs, and selected
off-diagonal relation, but neither implication-valued calculation contracts
nor a context-owned exact-selection certificate.
-/
def NonvacuousReciprocalTransportAt
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  model.DirectSetupAt ∧
    model.DirectRegressionAssumptionAt ∧
    model.correlationHasParityFieldReversal model.process model.field ∧
      model.DirectFieldReversedParityReciprocityAt ∧
        model.DirectSelectedFieldReversedParityReciprocityAt

end ReciprocalTransportCalculationModel

def reciprocalTransportTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) :
    ReciprocalTransportTheory Theory Variable Process Field :=
  ⟨theory, model⟩

def reciprocalTransportWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) :
    ReciprocalTransportWorld World Variable Process Field :=
  ⟨world, model⟩

namespace ReciprocalTransportContext

def calculationModelAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (field : Field) :
    ReciprocalTransportCalculationModel Variable Process Field where
  process := context.selectedProcess
  field := field
  leftVariable := context.selectedLeftVariable
  rightVariable := context.selectedRightVariable
  reverseField := context.reverseField
  parity := context.parity
  kineticCoefficient := context.kineticCoefficient
  nearEquilibrium := context.nearEquilibrium
  equilibriumFluctuations := context.equilibriumFluctuations
  microscopicReversalRelatesFields :=
    context.microscopicReversalRelatesFields
  fieldReversalAdmissible := context.fieldReversalAdmissible
  intermediateRegressionWindow := context.intermediateRegressionWindow
  averageRegressionObeysMacroscopicLaw :=
    context.averageRegressionObeysMacroscopicLaw
  correlationHasParityFieldReversal :=
    context.correlationHasParityFieldReversal

/--
The unique transport model fixed by the context-owned process and field value
together with every route-used relation family.
-/
def selectedModel
    (context :
      ReciprocalTransportContext Variable Process Field) :
    ReciprocalTransportCalculationModel Variable Process Field :=
  context.calculationModelAt context.selectedFieldValue

/--
Exact equality with the context-owned model, together with the separate claim
that its selected field lies in the paper-admissible field family.
-/
def SelectedReciprocalTransportSemanticsAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  context.selectedField context.selectedFieldValue ∧
    model = context.selectedModel

/-- The retained transport pair is genuinely cross-variable. -/
def DistinctSelectedVariablesAt
    (_context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  model.leftVariable ≠ model.rightVariable

def SetupAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  context.SelectedReciprocalTransportSemanticsAt model ∧
    context.DistinctSelectedVariablesAt model ∧
      model.nearEquilibrium model.process ∧
        model.equilibriumFluctuations model.process ∧
          model.microscopicReversalRelatesFields model.process model.field
              (model.reverseField model.field) ∧
            model.fieldReversalAdmissible model.process model.field
              (model.reverseField model.field)

def IntermediateRegressionWindowAt
    (_context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  model.intermediateRegressionWindow model.process

def RegressionAssumption
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  context.IntermediateRegressionWindowAt model ∧
    model.averageRegressionObeysMacroscopicLaw model.process

def CorrelationReversalCalculationAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  context.SetupAt model →
    model.correlationHasParityFieldReversal model.process model.field

def FieldReversedParityReciprocityAt
    (_context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  ∀ left right,
    model.kineticCoefficient left right model.field =
      TimeReversalParity.sign (model.parity left) *
        TimeReversalParity.sign (model.parity right) *
          model.kineticCoefficient right left
            (model.reverseField model.field)

/-- The universal result specialized to the retained off-diagonal pair. -/
def SelectedFieldReversedParityReciprocityAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  context.DistinctSelectedVariablesAt model ∧
    model.kineticCoefficient model.leftVariable model.rightVariable model.field =
      TimeReversalParity.sign (model.parity model.leftVariable) *
        TimeReversalParity.sign (model.parity model.rightVariable) *
          model.kineticCoefficient model.rightVariable model.leftVariable
            (model.reverseField model.field)

def RegressionCoefficientCalculationAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  context.RegressionAssumption model →
    model.correlationHasParityFieldReversal model.process model.field →
      context.FieldReversedParityReciprocityAt model

def RouteApplicableAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  context.SelectedReciprocalTransportSemanticsAt model ∧
    context.SetupAt model ∧
      context.RegressionAssumption model ∧
        context.CorrelationReversalCalculationAt model ∧
          context.RegressionCoefficientCalculationAt model

/--
The explained transport output: the complete field-reversed law together with
its retained cross-variable instance. The latter prevents diagonal identity
from masquerading as the physical reciprocity phenomenon.
-/
def FieldReversedReciprocityPhenomenonAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  context.FieldReversedParityReciprocityAt model ∧
    context.SelectedFieldReversedParityReciprocityAt model

/-!
The structural projection is route-bounded. Satisfaction requires the exact
selected model, reversible near-equilibrium setup, scoped regression
hypothesis, and both paper-local calculations. The constraint stores the
coefficient family but no reciprocal equality. The explanation scope keeps
the selected process and source/reversed field pair explicit.
-/
def toStructuralExplanationContext
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) :
    StructuralExplanationContext
      (ReciprocalTransportCalculationModel Variable Process Field)
      (FieldReversedReciprocityConstraint Variable Process Field)
      (FieldReversedReciprocityPhenomenon Variable Process Field)
      (ReciprocalTransportExplanationScope Process Field) where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedFieldReversedReciprocityConstraint ∧
        scope = model.selectedReciprocalTransportExplanationScope ∧
          context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedFieldReversedReciprocityPhenomenon ∧
        scope = model.selectedReciprocalTransportExplanationScope ∧
          context.FieldReversedReciprocityPhenomenonAt candidate

/-- The complete regression route structurally explains reciprocity. -/
def RouteStructuralFieldReversedReciprocityExplanationAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedFieldReversedReciprocityPhenomenon
      model.selectedReciprocalTransportExplanationScope

/-!
The source-sensitive projection replaces the ordinary constraint by the same
selected transport data paired with a realized paper-local derivation. The
phenomenon and process/field scope are unchanged, so reciprocal outputs do not
identify which physical argument produced them.
-/
def toSourceSensitiveStructuralExplanationContext
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ReciprocalTransportCalculationModel Variable Process Field)
      (FieldReversedReciprocityDerivationSourceConstraint
        Variable Process Field Derivation)
      (FieldReversedReciprocityPhenomenon Variable Process Field)
      (ReciprocalTransportExplanationScope Process Field) where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedFieldReversedReciprocityDerivationSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = model.selectedReciprocalTransportExplanationScope ∧
          derivationObtains sourceDerivation ∧
            context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedFieldReversedReciprocityPhenomenon ∧
        scope = model.selectedReciprocalTransportExplanationScope ∧
          context.FieldReversedReciprocityPhenomenonAt candidate

/-- A source-sensitive structural explanation of reciprocal transport. -/
def RouteSourceStructuralFieldReversedReciprocityExplanationAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains model
    model.selectedFieldReversedReciprocityPhenomenon
      model.selectedReciprocalTransportExplanationScope

def EstablishedReciprocalTransportAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  context.SelectedReciprocalTransportSemanticsAt model ∧
    model.NonvacuousReciprocalTransportAt

theorem established_transport_iff_selected_semantics_and_nonvacuous
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field} :
    context.EstablishedReciprocalTransportAt model ↔
      context.SelectedReciprocalTransportSemanticsAt model ∧
        model.NonvacuousReciprocalTransportAt := by
  rfl

def ReciprocalTransportClaimHoldsAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field)
    (claim : ReciprocalTransportClaim) : Prop :=
  match claim with
  | .selectedReciprocalTransportSemantics =>
      context.SelectedReciprocalTransportSemanticsAt model
  | .distinctSelectedVariables =>
      context.DistinctSelectedVariablesAt model
  | .selectedReversibleNearEquilibriumSetup =>
      context.SetupAt model
  | .intermediateRegressionWindow =>
      context.IntermediateRegressionWindowAt model
  | .ensembleRegressionObeysMacroscopicLaw =>
      model.averageRegressionObeysMacroscopicLaw model.process
  | .scopedRegressionAssumption =>
      context.RegressionAssumption model
  | .correlationReversalCalculation =>
      context.CorrelationReversalCalculationAt model
  | .regressionCoefficientCalculation =>
      context.RegressionCoefficientCalculationAt model
  | .correlationHasParityFieldReversal =>
      model.correlationHasParityFieldReversal model.process model.field
  | .fieldReversedParityReciprocity =>
      context.FieldReversedParityReciprocityAt model
  | .selectedFieldReversedParityReciprocity =>
      context.SelectedFieldReversedParityReciprocityAt model
  | .reciprocalTransportRouteApplicable =>
      context.RouteApplicableAt model
  | .establishedReciprocalTransport =>
      context.EstablishedReciprocalTransportAt model

def toTheoryModelContext
    (context :
      ReciprocalTransportContext Variable Process Field)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ReciprocalTransportInterpretation
        Theory World Variable Process Field) :
    TheoryModelContext
      (ReciprocalTransportWorld World Variable Process Field)
      (ReciprocalTransportTheory Theory Variable Process Field)
      (ReciprocalTransportCalculationModel Variable Process Field)
      ReciprocalTransportClaim
      Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedReciprocalTransportSemanticsAt model ∧
        context.SetupAt model ∧
          interpretation.theoryUsesTransportModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.SelectedReciprocalTransportSemanticsAt model ∧
        context.SetupAt model ∧
          interpretation.transportModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedReciprocalTransportSemanticsAt model ∧
      context.ReciprocalTransportClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesTransportModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.transportModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ReciprocalTransportInterpretation
        Theory World Variable Process Field)
    (theory : Theory)
    (world : World)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (reciprocalTransportTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (reciprocalTransportWorldAt world model) ()

def TheoryModelGroundedReciprocalTransportAt
    (context :
      ReciprocalTransportContext Variable Process Field)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ReciprocalTransportInterpretation
        Theory World Variable Process Field)
    (theory : Theory)
    (world : World)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  context.EstablishedReciprocalTransportAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem theory_model_inputs_establish_grounding
    (context :
      ReciprocalTransportContext Variable Process Field)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ReciprocalTransportInterpretation
        Theory World Variable Process Field)
    (theory : Theory)
    (world : World)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field)
    (selected : context.SelectedReciprocalTransportSemanticsAt model)
    (setup : context.SetupAt model)
    (theoryUses : interpretation.theoryUsesTransportModel theory model)
    (represents : interpretation.transportModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim, context.ReciprocalTransportClaimHoldsAt model claim →
        interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim, context.ReciprocalTransportClaimHoldsAt model claim →
        interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem setup_and_calculations_make_reciprocal_route_applicable
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (setup : context.SetupAt model)
    (regression : context.RegressionAssumption model)
    (correlation : context.CorrelationReversalCalculationAt model)
    (coefficient : context.RegressionCoefficientCalculationAt model) :
    context.RouteApplicableAt model :=
  ⟨setup.1, setup, regression, correlation, coefficient⟩

/--
The source-ordered route yields the universal parity-sensitive relation and
its selected cross-variable instance without consuming the established or
model-native terminal endpoint.
-/
theorem applicable_route_establishes_field_reversed_reciprocity_phenomenon
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (applicable : context.RouteApplicableAt model) :
    context.FieldReversedReciprocityPhenomenonAt model := by
  rcases applicable with
    ⟨_selected, setup, regression, correlationCalculation,
      coefficientCalculation⟩
  have correlation := correlationCalculation setup
  have reciprocity := coefficientCalculation regression correlation
  exact
    ⟨reciprocity, setup.2.1,
      reciprocity model.leftVariable model.rightVariable⟩

/--
Microscopic field reversal, scoped regression, and the two calculations form
a satisfied structural constraint necessitating the reciprocity phenomenon.
-/
theorem applicable_route_realizes_structural_field_reversed_reciprocity_explanation
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (applicable : context.RouteApplicableAt model) :
    context.RouteStructuralFieldReversedReciprocityExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedFieldReversedReciprocityConstraint
        model.selectedFieldReversedReciprocityPhenomenon
          model.selectedReciprocalTransportExplanationScope
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_field_reversed_reciprocity_phenomenon
            candidateRoute⟩

/--
A realized paper-local derivation and the complete applicable route establish
the source-sensitive explanation without consuming the ordinary explanation
or any established transport endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_field_reversed_reciprocity_explanation
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RouteApplicableAt model) :
    context.RouteSourceStructuralFieldReversedReciprocityExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedFieldReversedReciprocityDerivationSourceConstraint
        sourceDerivation derivationObtains)
      model.selectedFieldReversedReciprocityPhenomenon
        model.selectedReciprocalTransportExplanationScope
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedScope, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_field_reversed_reciprocity_phenomenon
            candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_field_reversed_reciprocity_explanation_exposes_source_derivation
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralFieldReversedReciprocityExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary microscopic-
field-reversal reciprocity explanation.
-/
theorem
    source_structural_field_reversed_reciprocity_explanation_entails_ordinary_explanation
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralFieldReversedReciprocityExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralFieldReversedReciprocityExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context.applicable_route_realizes_structural_field_reversed_reciprocity_explanation
      satisfied.2.2.2.2

/-- Structural explanation entails the exact universal and selected output. -/
theorem structural_field_reversed_reciprocity_explanation_entails_phenomenon
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (explanation :
      context.RouteStructuralFieldReversedReciprocityExplanationAt model) :
    context.FieldReversedReciprocityPhenomenonAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedFieldReversedReciprocityPhenomenon
          model.selectedReciprocalTransportExplanationScope explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_field_reversed_reciprocity
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (applicable : context.RouteApplicableAt model) :
    context.EstablishedReciprocalTransportAt model := by
  rcases applicable with
    ⟨selected, setup, regression, correlationCalculation,
      coefficientCalculation⟩
  have correlation := correlationCalculation setup
  have reciprocity := coefficientCalculation regression correlation
  exact
    ⟨selected, setup.2, regression, correlation, reciprocity,
      reciprocity model.leftVariable model.rightVariable⟩

/-- The established endpoint is already the direct model-level proposition. -/
theorem established_transport_exhibits_nonvacuous_reciprocal_transport
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    model.NonvacuousReciprocalTransportAt :=
  established.2

theorem established_transport_exposes_selected_semantics
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    context.SelectedReciprocalTransportSemanticsAt model :=
  established.1

theorem established_transport_exposes_complete_setup
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    context.SetupAt model := by
  rcases established.2 with
    ⟨directSetup, _regression, _correlation, _reciprocity,
      _selectedReciprocity⟩
  exact ⟨established.1, directSetup⟩

theorem established_transport_exposes_distinct_selected_variables
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    context.DistinctSelectedVariablesAt model :=
  established.2.1.1

theorem established_transport_exposes_field_paired_microscopic_reversal
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    model.microscopicReversalRelatesFields model.process model.field
      (model.reverseField model.field) :=
  established.2.1.2.2.2.1

theorem established_transport_realizes_microscopic_field_reversal_physical_symmetry
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    model.DirectMicroscopicFieldReversalPhysicalSymmetryAt :=
  model.direct_setup_realizes_microscopic_field_reversal_physical_symmetry
    established.2.1

theorem established_transport_exposes_regression_assumption
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    context.RegressionAssumption model :=
  established.2.2.1

theorem established_transport_exposes_intermediate_regression_window
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    context.IntermediateRegressionWindowAt model :=
  established.2.2.1.1

theorem established_transport_exposes_macroscopic_regression_law
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    model.averageRegressionObeysMacroscopicLaw model.process :=
  established.2.2.1.2

theorem established_transport_exposes_correlation_calculation
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    context.CorrelationReversalCalculationAt model :=
  fun _setup => established.2.2.2.1

theorem established_transport_exposes_coefficient_calculation
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    context.RegressionCoefficientCalculationAt model :=
  fun _regression _correlation => established.2.2.2.2.1

theorem established_transport_exposes_correlation_result
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    model.correlationHasParityFieldReversal model.process model.field :=
  established.2.2.2.1

theorem established_transport_exposes_reciprocity
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    context.FieldReversedParityReciprocityAt model :=
  established.2.2.2.2.1

theorem established_transport_exposes_selected_reciprocity
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    context.SelectedFieldReversedParityReciprocityAt model :=
  ⟨context.established_transport_exposes_distinct_selected_variables established,
    established.2.2.2.2.2⟩

/-- Reconstruct the implication-valued route view from direct established facts. -/
theorem established_transport_exposes_complete_route
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    context.RouteApplicableAt model := by
  have setup :=
    context.established_transport_exposes_complete_setup established
  have regression :=
    context.established_transport_exposes_regression_assumption established
  have correlationCalculation :=
    context.established_transport_exposes_correlation_calculation established
  have coefficientCalculation :=
    context.established_transport_exposes_coefficient_calculation established
  exact
    ⟨established.1, setup, regression, correlationCalculation,
      coefficientCalculation⟩

theorem established_transport_realizes_every_shared_claim
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model) :
    ∀ claim,
      context.ReciprocalTransportClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedReciprocalTransportSemantics => exact established.1
  | distinctSelectedVariables =>
      exact context.established_transport_exposes_distinct_selected_variables established
  | selectedReversibleNearEquilibriumSetup =>
      exact context.established_transport_exposes_complete_setup established
  | intermediateRegressionWindow =>
      exact context.established_transport_exposes_intermediate_regression_window established
  | ensembleRegressionObeysMacroscopicLaw =>
      exact context.established_transport_exposes_macroscopic_regression_law established
  | scopedRegressionAssumption =>
      exact context.established_transport_exposes_regression_assumption established
  | correlationReversalCalculation =>
      exact context.established_transport_exposes_correlation_calculation established
  | regressionCoefficientCalculation =>
      exact context.established_transport_exposes_coefficient_calculation established
  | correlationHasParityFieldReversal =>
      exact context.established_transport_exposes_correlation_result established
  | fieldReversedParityReciprocity =>
      exact context.established_transport_exposes_reciprocity established
  | selectedFieldReversedParityReciprocity =>
      exact context.established_transport_exposes_selected_reciprocity established
  | reciprocalTransportRouteApplicable =>
      exact context.established_transport_exposes_complete_route established
  | establishedReciprocalTransport => exact established

theorem microscopic_reversal_regression_and_correlation_yield_reciprocity
    (context :
      ReciprocalTransportContext Variable Process Field)
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (setup : context.SetupAt model)
    (regression : context.RegressionAssumption model)
    (correlation : context.CorrelationReversalCalculationAt model)
    (coefficient : context.RegressionCoefficientCalculationAt model) :
    context.FieldReversedParityReciprocityAt model :=
  context.established_transport_exposes_reciprocity
    (context.applicable_route_establishes_field_reversed_reciprocity
      (context.setup_and_calculations_make_reciprocal_route_applicable
        setup regression correlation coefficient))

theorem established_transport_and_grounding_establish_theory_model_grounded_transport
    (context :
      ReciprocalTransportContext Variable Process Field)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ReciprocalTransportInterpretation
        Theory World Variable Process Field}
    {theory : Theory}
    {world : World}
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (established : context.EstablishedReciprocalTransportAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedReciprocalTransportAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_transport_exposes_complete_technical_route
    (context :
      ReciprocalTransportContext Variable Process Field)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ReciprocalTransportInterpretation
        Theory World Variable Process Field}
    {theory : Theory}
    {world : World}
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (grounded :
      context.TheoryModelGroundedReciprocalTransportAt
        interpretation theory world model) :
    context.RouteApplicableAt model :=
  context.established_transport_exposes_complete_route grounded.1

theorem grounded_transport_exposes_theory_and_world_bridges
    (context :
      ReciprocalTransportContext Variable Process Field)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ReciprocalTransportInterpretation
        Theory World Variable Process Field}
    {theory : Theory}
    {world : World}
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (grounded :
      context.TheoryModelGroundedReciprocalTransportAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_transport_transfers_complete_route_to_theory_and_world
    (context :
      ReciprocalTransportContext Variable Process Field)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ReciprocalTransportInterpretation
        Theory World Variable Process Field}
    {theory : Theory}
    {world : World}
    {model :
      ReciprocalTransportCalculationModel Variable Process Field}
    (grounded :
      context.TheoryModelGroundedReciprocalTransportAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (reciprocalTransportTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (reciprocalTransportWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨context.established_transport_exposes_selected_semantics grounded.1,
      context.established_transport_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (reciprocalTransportTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (reciprocalTransportWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

def ReversalInvariantField
    (_context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field) : Prop :=
  model.reverseField model.field = model.field

theorem reversal_invariant_field_specializes_the_reciprocal_relation
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field)
    (invariant : context.ReversalInvariantField model)
    (reciprocity : context.FieldReversedParityReciprocityAt model) :
    ∀ left right,
      model.kineticCoefficient left right model.field =
        TimeReversalParity.sign (model.parity left) *
          TimeReversalParity.sign (model.parity right) *
            model.kineticCoefficient right left model.field := by
  intro left right
  have relation := reciprocity left right
  rw [invariant] at relation
  exact relation

theorem same_parity_pair_has_ordinary_field_reversed_reciprocity
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field)
    (reciprocity : context.FieldReversedParityReciprocityAt model)
    (left right : Variable)
    (sameParity : model.parity left = model.parity right) :
    model.kineticCoefficient left right model.field =
      model.kineticCoefficient right left
        (model.reverseField model.field) := by
  have relation := reciprocity left right
  rw [sameParity] at relation
  cases parity : model.parity right <;>
    simpa [TimeReversalParity.sign, parity] using relation

theorem opposite_parity_pair_has_field_reversed_antisymmetry
    (context :
      ReciprocalTransportContext Variable Process Field)
    (model :
      ReciprocalTransportCalculationModel Variable Process Field)
    (reciprocity : context.FieldReversedParityReciprocityAt model)
    (left right : Variable)
    (oppositeParity : model.parity left ≠ model.parity right) :
    model.kineticCoefficient left right model.field =
      -model.kineticCoefficient right left
        (model.reverseField model.field) := by
  have relation := reciprocity left right
  cases leftParity : model.parity left <;>
    cases rightParity : model.parity right
  · exact False.elim (oppositeParity (leftParity.trans rightParity.symm))
  · simpa [TimeReversalParity.sign, leftParity, rightParity] using relation
  · simpa [TimeReversalParity.sign, leftParity, rightParity] using relation
  · exact False.elim (oppositeParity (leftParity.trans rightParity.symm))

end ReciprocalTransportContext

namespace Countermodels

inductive TestVariable where
  | first
  | second
deriving DecidableEq

inductive TestField where
  | zero
  | positive
  | negative
deriving DecidableEq

def reverseField : TestField → TestField
  | .zero => .zero
  | .positive => .negative
  | .negative => .positive

def evenCoefficient :
    TestVariable → TestVariable → TestField → ℝ
  | .first, .first, _ => 0
  | .second, .second, _ => 0
  | .first, .second, .zero => 3
  | .second, .first, .zero => 3
  | .first, .second, .positive => 5
  | .second, .first, .positive => 7
  | .first, .second, .negative => 7
  | .second, .first, .negative => 5

def evenContext :
    ReciprocalTransportContext TestVariable Unit TestField where
  selectedProcess := ()
  selectedFieldValue := .zero
  selectedLeftVariable := .first
  selectedRightVariable := .second
  selectedField := fun _ => True
  reverseField := reverseField
  parity := fun _ => .even
  kineticCoefficient := evenCoefficient
  nearEquilibrium := fun _ => True
  equilibriumFluctuations := fun _ => True
  microscopicReversalRelatesFields := fun _ _ _ => True
  fieldReversalAdmissible := fun _ _ _ => True
  intermediateRegressionWindow := fun _ => True
  averageRegressionObeysMacroscopicLaw := fun _ => False
  correlationHasParityFieldReversal := fun _ _ => True

def evenModel (field : TestField) :=
  evenContext.calculationModelAt field

theorem microscopic_reversibility_does_not_supply_regression :
    (evenModel .zero).microscopicReversalRelatesFields
        (evenModel .zero).process (evenModel .zero).field
          ((evenModel .zero).reverseField (evenModel .zero).field) ∧
      ¬evenContext.RegressionAssumption (evenModel .zero) := by
  exact ⟨trivial, fun assumption => assumption.2⟩

def sameFieldOnlyContext :
    ReciprocalTransportContext TestVariable Unit TestField :=
  { evenContext with
    selectedFieldValue := .positive
    microscopicReversalRelatesFields := fun _ field reversed =>
      reversed = field }

def sameFieldOnlyModel := sameFieldOnlyContext.selectedModel

def sameFieldOnlyReadout :
    ReciprocalFieldReversalBoundaryReadout TestVariable Unit TestField where
  process := ()
  sourceField := .positive
  sameField := .positive
  targetField := .negative
  leftVariable := .first
  rightVariable := .second
  sourceFieldValue := 1
  sameFieldValue := 1
  targetFieldValue := -1
  forwardTrajectoryWeightValue := 1
  sameFieldReverseTrajectoryWeightValue := 1
  pairedReverseTrajectoryWeightValue := 2
  leftParity := .even
  rightParity := .even
  crossForwardAtSourceValue := 5
  crossReverseAtSameFieldValue := 7
  crossReverseAtTargetValue := 5

theorem same_field_reversibility_does_not_supply_field_paired_reversal :
    sameFieldOnlyModel.MatchesFieldReversalBoundaryAt
        sameFieldOnlyReadout ∧
      sameFieldOnlyReadout.HasSameFieldMicroscopicBalanceAt ∧
        ¬sameFieldOnlyReadout.HasFieldPairedMicroscopicBalanceAt ∧
          ¬sameFieldOnlyModel.microscopicReversalRelatesFields
            sameFieldOnlyModel.process sameFieldOnlyModel.field
              (sameFieldOnlyModel.reverseField sameFieldOnlyModel.field) := by
  norm_num [ReciprocalTransportCalculationModel.MatchesFieldReversalBoundaryAt,
    ReciprocalFieldReversalBoundaryReadout.HasNonzeroFieldGeometryAt,
    ReciprocalFieldReversalBoundaryReadout.HasSameFieldMicroscopicBalanceAt,
    ReciprocalFieldReversalBoundaryReadout.HasFieldPairedMicroscopicBalanceAt,
    sameFieldOnlyReadout, sameFieldOnlyModel, sameFieldOnlyContext,
    evenContext, ReciprocalTransportContext.selectedModel,
    ReciprocalTransportContext.calculationModelAt, evenCoefficient,
    reverseField]
  decide

def pairedMagneticReadout :
    ReciprocalFieldReversalBoundaryReadout TestVariable Unit TestField where
  process := ()
  sourceField := .positive
  sameField := .positive
  targetField := .negative
  leftVariable := .first
  rightVariable := .second
  sourceFieldValue := 1
  sameFieldValue := 1
  targetFieldValue := -1
  forwardTrajectoryWeightValue := 1
  sameFieldReverseTrajectoryWeightValue := 2
  pairedReverseTrajectoryWeightValue := 1
  leftParity := .even
  rightParity := .even
  crossForwardAtSourceValue := 5
  crossReverseAtSameFieldValue := 7
  crossReverseAtTargetValue := 5

theorem field_paired_reversal_retains_modified_reciprocity_without_same_field_reciprocity :
    (evenModel .positive).MatchesFieldReversalBoundaryAt
        pairedMagneticReadout ∧
      pairedMagneticReadout.HasFieldReversedParityReciprocityAt ∧
        ¬pairedMagneticReadout.HasSameFieldMicroscopicBalanceAt ∧
          ¬pairedMagneticReadout.HasSameFieldParityReciprocityAt := by
  norm_num [ReciprocalTransportCalculationModel.MatchesFieldReversalBoundaryAt,
    ReciprocalFieldReversalBoundaryReadout.HasNonzeroFieldGeometryAt,
    ReciprocalFieldReversalBoundaryReadout.HasSameFieldMicroscopicBalanceAt,
    ReciprocalFieldReversalBoundaryReadout.HasFieldPairedMicroscopicBalanceAt,
    ReciprocalFieldReversalBoundaryReadout.HasFieldReversedParityReciprocityAt,
    ReciprocalFieldReversalBoundaryReadout.HasSameFieldParityReciprocityAt,
    pairedMagneticReadout, evenModel, evenContext,
    ReciprocalTransportContext.calculationModelAt, evenCoefficient,
    reverseField, TimeReversalParity.sign]

def vacuousCalculationsContext :
    ReciprocalTransportContext TestVariable Unit TestField :=
  { evenContext with
    nearEquilibrium := fun _ => False
    equilibriumFluctuations := fun _ => False
    averageRegressionObeysMacroscopicLaw := fun _ => False
    correlationHasParityFieldReversal := fun _ _ => False }

def vacuousModel (field : TestField) :=
  vacuousCalculationsContext.calculationModelAt field

theorem implication_valued_calculations_without_setup_or_regression_are_not_applicable :
    vacuousCalculationsContext.CorrelationReversalCalculationAt
        (vacuousModel .zero) ∧
      vacuousCalculationsContext.RegressionCoefficientCalculationAt
        (vacuousModel .zero) ∧
      ¬vacuousCalculationsContext.SetupAt (vacuousModel .zero) ∧
      ¬vacuousCalculationsContext.RegressionAssumption
        (vacuousModel .zero) ∧
      ¬vacuousCalculationsContext.RouteApplicableAt
        (vacuousModel .zero) ∧
      ¬vacuousCalculationsContext.EstablishedReciprocalTransportAt
        (vacuousModel .zero) := by
  have notSetup :
      ¬vacuousCalculationsContext.SetupAt (vacuousModel .zero) := by
    intro setup
    exact setup.2.2.1
  have notRegression :
      ¬vacuousCalculationsContext.RegressionAssumption
        (vacuousModel .zero) := by
    intro regression
    exact regression.2
  have correlation :
      vacuousCalculationsContext.CorrelationReversalCalculationAt
        (vacuousModel .zero) :=
    fun setup => False.elim (notSetup setup)
  have coefficient :
      vacuousCalculationsContext.RegressionCoefficientCalculationAt
        (vacuousModel .zero) :=
    fun regression => False.elim (notRegression regression)
  have notRoute :
      ¬vacuousCalculationsContext.RouteApplicableAt
        (vacuousModel .zero) := by
    intro route
    exact notSetup route.2.1
  exact ⟨correlation, coefficient, notSetup, notRegression, notRoute,
    fun established => notSetup ⟨established.1, established.2.1⟩⟩

theorem
    implication_valued_calculations_without_setup_or_regression_are_not_directly_nonvacuous :
    vacuousCalculationsContext.CorrelationReversalCalculationAt
        (vacuousModel .zero) ∧
      vacuousCalculationsContext.RegressionCoefficientCalculationAt
          (vacuousModel .zero) ∧
        ¬(vacuousModel .zero).NonvacuousReciprocalTransportAt := by
  refine
    ⟨implication_valued_calculations_without_setup_or_regression_are_not_applicable.1,
      implication_valued_calculations_without_setup_or_regression_are_not_applicable.2.1,
      ?_⟩
  intro direct
  exact direct.1.2.1

/--
Correct reciprocal coefficients do not reconstruct the reversible physical
setup, scoped regression premise, or calculations that explain them.
-/
theorem
    reciprocal_outputs_without_physical_route_do_not_realize_structural_explanation :
    (vacuousCalculationsContext.toStructuralExplanationContext
        (vacuousModel .zero)).phenomenonObtains
          (vacuousModel .zero)
            (vacuousModel .zero).selectedFieldReversedReciprocityPhenomenon
              (vacuousModel .zero).selectedReciprocalTransportExplanationScope ∧
      ¬vacuousCalculationsContext.RouteApplicableAt (vacuousModel .zero) ∧
        ¬(vacuousCalculationsContext
          |>.RouteStructuralFieldReversedReciprocityExplanationAt
            (vacuousModel .zero)) := by
  have reciprocity :
      vacuousCalculationsContext.FieldReversedParityReciprocityAt
        (vacuousModel .zero) := by
    intro left right
    cases left <;> cases right <;>
      norm_num [
        ReciprocalTransportContext.FieldReversedParityReciprocityAt,
        vacuousModel, vacuousCalculationsContext, evenContext,
        ReciprocalTransportContext.calculationModelAt, evenCoefficient,
        reverseField, TimeReversalParity.sign]
  have output :
      vacuousCalculationsContext.FieldReversedReciprocityPhenomenonAt
        (vacuousModel .zero) :=
    ⟨reciprocity, by
      constructor
      · change TestVariable.first ≠ TestVariable.second
        intro equality
        cases equality
      · exact reciprocity .first .second⟩
  have phenomenon :
      (vacuousCalculationsContext.toStructuralExplanationContext
          (vacuousModel .zero)).phenomenonObtains
            (vacuousModel .zero)
              (vacuousModel .zero).selectedFieldReversedReciprocityPhenomenon
                (vacuousModel .zero).selectedReciprocalTransportExplanationScope :=
    ⟨rfl, rfl, rfl, output⟩
  have noRoute :
      ¬vacuousCalculationsContext.RouteApplicableAt (vacuousModel .zero) :=
    implication_valued_calculations_without_setup_or_regression_are_not_applicable.2.2.2.2.1
  have noExplanation :
      ¬(vacuousCalculationsContext
        |>.RouteStructuralFieldReversedReciprocityExplanationAt
          (vacuousModel .zero)) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

def unscopedRegressionContext :
    ReciprocalTransportContext TestVariable Unit TestField :=
  { evenContext with
    intermediateRegressionWindow := fun _ => False
    averageRegressionObeysMacroscopicLaw := fun _ => True }

def unscopedRegressionModel :=
  unscopedRegressionContext.calculationModelAt TestField.zero

theorem macroscopic_regression_without_intermediate_window_is_not_applicable :
    unscopedRegressionModel.averageRegressionObeysMacroscopicLaw
        unscopedRegressionModel.process ∧
      ¬unscopedRegressionContext.IntermediateRegressionWindowAt
        unscopedRegressionModel ∧
      ¬unscopedRegressionContext.RegressionAssumption
        unscopedRegressionModel ∧
      ¬unscopedRegressionContext.RouteApplicableAt
        unscopedRegressionModel := by
  refine ⟨trivial, ?_, ?_, ?_⟩
  · intro window
    exact window
  · intro regression
    exact regression.1
  · intro route
    exact route.2.2.1.1

theorem even_context_has_field_reversed_reciprocity :
    evenContext.FieldReversedParityReciprocityAt
      (evenModel .positive) := by
  intro left right
  cases left <;> cases right <;>
    norm_num [
      ReciprocalTransportContext.FieldReversedParityReciprocityAt,
      evenModel, ReciprocalTransportContext.calculationModelAt,
      evenContext, evenCoefficient, reverseField,
      TimeReversalParity.sign]

theorem field_reversed_reciprocity_does_not_imply_same_field_reciprocity :
    evenContext.FieldReversedParityReciprocityAt
        (evenModel .positive) ∧
      (evenModel .positive).kineticCoefficient
          .first .second .positive ≠
        (evenModel .positive).kineticCoefficient
          .second .first .positive := by
  constructor
  · exact even_context_has_field_reversed_reciprocity
  · norm_num [
      evenModel, ReciprocalTransportContext.calculationModelAt,
      evenContext, evenCoefficient]

def oppositeParityCoefficient :
    TestVariable → TestVariable → TestField → ℝ
  | .first, .first, _ => 0
  | .second, .second, _ => 0
  | .first, .second, _ => 2
  | .second, .first, _ => -2

def oppositeParityContext :
    ReciprocalTransportContext TestVariable Unit TestField :=
  { evenContext with
    parity := fun selected =>
      match selected with
      | .first => .even
      | .second => .odd
    kineticCoefficient := oppositeParityCoefficient
    averageRegressionObeysMacroscopicLaw := fun _ => True }

def oppositeParityModel (field : TestField) :=
  oppositeParityContext.calculationModelAt field

theorem opposite_parity_reciprocity_is_not_ordinary_reciprocity :
    oppositeParityContext.FieldReversedParityReciprocityAt
        (oppositeParityModel .zero) ∧
      (oppositeParityModel .zero).kineticCoefficient
          .first .second .zero ≠
        (oppositeParityModel .zero).kineticCoefficient
          .second .first .zero := by
  constructor
  · intro left right
    cases left <;> cases right
    all_goals
      norm_num [
        ReciprocalTransportContext.FieldReversedParityReciprocityAt,
        oppositeParityModel,
        ReciprocalTransportContext.calculationModelAt,
        oppositeParityContext, evenContext, oppositeParityCoefficient,
        reverseField, TimeReversalParity.sign]
    all_goals rfl
  · norm_num [
      oppositeParityModel,
      ReciprocalTransportContext.calculationModelAt,
      oppositeParityContext, evenContext, oppositeParityCoefficient]

theorem opposite_parity_context_establishes_reciprocal_transport :
    oppositeParityContext.EstablishedReciprocalTransportAt
      (oppositeParityModel .zero) := by
  apply
    oppositeParityContext
      |>.applicable_route_establishes_field_reversed_reciprocity
  have setup :
      oppositeParityContext.SetupAt (oppositeParityModel .zero) :=
    ⟨⟨trivial, rfl⟩, by
        change TestVariable.first ≠ TestVariable.second
        decide,
      trivial, trivial, trivial, trivial⟩
  refine ⟨setup.1, setup, ⟨trivial, trivial⟩, ?_, ?_⟩
  · intro _
    trivial
  · intro _ _
    exact opposite_parity_reciprocity_is_not_ordinary_reciprocity.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def theoryRejectsReciprocity :
    ReciprocalTransportInterpretation
      TestTheory TestWorld TestVariable Unit TestField where
  theoryUsesTransportModel := fun _ _ => True
  transportModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .fieldReversedParityReciprocity => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_technical_transport_does_not_supply_theory_model_grounding :
    oppositeParityContext.EstablishedReciprocalTransportAt
        (oppositeParityModel .zero) ∧
      ¬oppositeParityContext.TheoryModelGroundingAt
        theoryRejectsReciprocity .selected .selected
          (oppositeParityModel .zero) := by
  refine
    ⟨opposite_parity_context_establishes_reciprocal_transport, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      ReciprocalTransportClaim.fieldReversedParityReciprocity
      ⟨oppositeParityContext.established_transport_exposes_selected_semantics
          opposite_parity_context_establishes_reciprocal_transport,
        oppositeParityContext.established_transport_exposes_reciprocity
          opposite_parity_context_establishes_reciprocal_transport⟩
  exact transferred.2

def allTransportClaimsDeclaredTrue :
    ReciprocalTransportInterpretation
      TestTheory TestWorld TestVariable Unit TestField where
  theoryUsesTransportModel := fun _ _ => True
  transportModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def nonreciprocalCoefficient :
    TestVariable → TestVariable → TestField → ℝ
  | .first, .first, _ => 0
  | .second, .second, _ => 0
  | .first, .second, _ => 1
  | .second, .first, _ => 2

/--
The physical reversible setup is present, but the independent regression
hypothesis, correlation output, and reciprocal coefficient relation are not.
-/
def setupWithoutTransportOutputsContext :
    ReciprocalTransportContext TestVariable Unit TestField :=
  { evenContext with
    kineticCoefficient := nonreciprocalCoefficient
    averageRegressionObeysMacroscopicLaw := fun _ => False
    correlationHasParityFieldReversal := fun _ _ => False }

def setupWithoutTransportOutputsModel :=
  setupWithoutTransportOutputsContext.selectedModel

def selectedSetupWithoutTransportOutputs :
    setupWithoutTransportOutputsContext.SetupAt
      setupWithoutTransportOutputsModel := by
  simp [ReciprocalTransportContext.SetupAt,
    ReciprocalTransportContext.SelectedReciprocalTransportSemanticsAt,
    ReciprocalTransportContext.DistinctSelectedVariablesAt,
    setupWithoutTransportOutputsModel, setupWithoutTransportOutputsContext,
    ReciprocalTransportContext.selectedModel,
    ReciprocalTransportContext.calculationModelAt, evenContext, reverseField]

/--
A physically admissible microscopic reversal does not supply the independent
regression hypothesis or the reciprocal coefficient relation. This model has
the complete reversible setup but deliberately nonreciprocal coefficients and
no macroscopic regression law.
-/
theorem microscopic_field_reversal_physical_symmetry_does_not_supply_reciprocal_transport :
    setupWithoutTransportOutputsModel.DirectMicroscopicFieldReversalPhysicalSymmetryAt ∧
      ¬setupWithoutTransportOutputsContext.FieldReversedParityReciprocityAt
          setupWithoutTransportOutputsModel ∧
        ¬setupWithoutTransportOutputsModel.NonvacuousReciprocalTransportAt := by
  refine
    ⟨setupWithoutTransportOutputsModel
        |>.direct_setup_realizes_microscopic_field_reversal_physical_symmetry
          selectedSetupWithoutTransportOutputs.2,
      ?_, ?_⟩
  · intro reciprocity
    have selected := reciprocity TestVariable.first TestVariable.second
    norm_num [setupWithoutTransportOutputsModel,
      setupWithoutTransportOutputsContext,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt,
      ReciprocalTransportContext.FieldReversedParityReciprocityAt,
      nonreciprocalCoefficient, evenContext, reverseField,
      TimeReversalParity.sign] at selected
  · intro transport
    exact transport.2.1.2

def groundingWithSetupWithoutTransportOutputs :
    setupWithoutTransportOutputsContext.TheoryModelGroundingAt
      allTransportClaimsDeclaredTrue .selected .selected
        setupWithoutTransportOutputsModel := by
  apply setupWithoutTransportOutputsContext
    |>.theory_model_inputs_establish_grounding
      allTransportClaimsDeclaredTrue .selected .selected
        setupWithoutTransportOutputsModel
  · exact ⟨trivial, rfl⟩
  · exact selectedSetupWithoutTransportOutputs
  · trivial
  · trivial
  · intro _claim _claimHolds
    trivial
  · intro _claim _claimHolds
    trivial

theorem theory_model_grounding_requires_selected_reversible_setup :
    ¬vacuousCalculationsContext.TheoryModelGroundingAt
      allTransportClaimsDeclaredTrue .selected .selected
        (vacuousModel .zero) := by
  intro grounding
  have setup :
      vacuousCalculationsContext.SetupAt (vacuousModel .zero) :=
    grounding.1.1.2.2.1
  exact setup.2.2.1

theorem theory_model_grounding_does_not_supply_regression_or_outputs :
    setupWithoutTransportOutputsContext.TheoryModelGroundingAt
        allTransportClaimsDeclaredTrue .selected .selected
          setupWithoutTransportOutputsModel ∧
      ¬setupWithoutTransportOutputsContext.RegressionAssumption
          setupWithoutTransportOutputsModel ∧
        ¬setupWithoutTransportOutputsModel.correlationHasParityFieldReversal
            setupWithoutTransportOutputsModel.process
              setupWithoutTransportOutputsModel.field ∧
          ¬setupWithoutTransportOutputsContext.FieldReversedParityReciprocityAt
            setupWithoutTransportOutputsModel := by
  refine ⟨groundingWithSetupWithoutTransportOutputs, ?_, ?_, ?_⟩
  · intro regression
    exact regression.2
  · intro correlation
    exact correlation
  · intro reciprocity
    have selectedRelation := reciprocity TestVariable.first TestVariable.second
    norm_num [setupWithoutTransportOutputsModel,
      setupWithoutTransportOutputsContext,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt,
      ReciprocalTransportContext.FieldReversedParityReciprocityAt,
      nonreciprocalCoefficient, evenContext, reverseField,
      TimeReversalParity.sign] at selectedRelation

theorem theory_model_grounding_does_not_supply_transport_route :
    setupWithoutTransportOutputsContext.TheoryModelGroundingAt
        allTransportClaimsDeclaredTrue .selected .selected
          setupWithoutTransportOutputsModel ∧
      ¬setupWithoutTransportOutputsContext.RouteApplicableAt
        setupWithoutTransportOutputsModel := by
  refine ⟨groundingWithSetupWithoutTransportOutputs, ?_⟩
  intro route
  exact
    theory_model_grounding_does_not_supply_regression_or_outputs.2.1
      route.2.2.1

theorem theory_and_world_reciprocity_do_not_reconstruct_transport_route :
    let model := setupWithoutTransportOutputsModel
    let semantic :=
      setupWithoutTransportOutputsContext.toTheoryModelContext
        allTransportClaimsDeclaredTrue
    let theory := reciprocalTransportTheoryAt TestTheory.selected model
    let world := reciprocalTransportWorldAt TestWorld.selected model
    semantic.theoryEntails
        theory .fieldReversedParityReciprocity () ∧
      semantic.trueIn
          world .fieldReversedParityReciprocity () ∧
        ¬setupWithoutTransportOutputsContext.EstablishedReciprocalTransportAt
          model := by
  dsimp
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro established
  exact
    theory_model_grounding_does_not_supply_regression_or_outputs.2.1
      (setupWithoutTransportOutputsContext
        |>.established_transport_exposes_regression_assumption established)

theorem all_theory_and_world_transport_claims_do_not_reconstruct_transport_route :
    let model := setupWithoutTransportOutputsModel
    let semantic :=
      setupWithoutTransportOutputsContext.toTheoryModelContext
        allTransportClaimsDeclaredTrue
    let theory := reciprocalTransportTheoryAt TestTheory.selected model
    let world := reciprocalTransportWorldAt TestWorld.selected model
    (∀ claim,
      semantic.theoryEntails theory claim () ∧
        semantic.trueIn world claim ()) ∧
      ¬setupWithoutTransportOutputsContext.EstablishedReciprocalTransportAt
        model := by
  dsimp
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact
      theory_model_grounding_does_not_supply_regression_or_outputs.2.1
        (setupWithoutTransportOutputsContext
          |>.established_transport_exposes_regression_assumption established)

/-- A universal diagonal identity is not a substantive cross-variable route. -/
def singletonVariableContext :
    ReciprocalTransportContext Unit Unit TestField where
  selectedProcess := ()
  selectedFieldValue := .zero
  selectedLeftVariable := ()
  selectedRightVariable := ()
  selectedField := fun _ => True
  reverseField := reverseField
  parity := fun _ => .even
  kineticCoefficient := fun _ _ _ => 0
  nearEquilibrium := fun _ => True
  equilibriumFluctuations := fun _ => True
  microscopicReversalRelatesFields := fun _ _ _ => True
  fieldReversalAdmissible := fun _ _ _ => True
  intermediateRegressionWindow := fun _ => True
  averageRegressionObeysMacroscopicLaw := fun _ => True
  correlationHasParityFieldReversal := fun _ _ => True

def singletonVariableModel := singletonVariableContext.selectedModel

theorem singleton_variable_reciprocity_does_not_supply_cross_variable_setup :
    singletonVariableContext.SelectedReciprocalTransportSemanticsAt
        singletonVariableModel ∧
      singletonVariableModel.nearEquilibrium singletonVariableModel.process ∧
      singletonVariableModel.equilibriumFluctuations
        singletonVariableModel.process ∧
      singletonVariableModel.microscopicReversalRelatesFields
        singletonVariableModel.process singletonVariableModel.field
          (singletonVariableModel.reverseField singletonVariableModel.field) ∧
      singletonVariableModel.fieldReversalAdmissible
        singletonVariableModel.process singletonVariableModel.field
          (singletonVariableModel.reverseField singletonVariableModel.field) ∧
      singletonVariableContext.FieldReversedParityReciprocityAt
        singletonVariableModel ∧
      ¬singletonVariableContext.SelectedFieldReversedParityReciprocityAt
        singletonVariableModel ∧
      ¬singletonVariableContext.DistinctSelectedVariablesAt
        singletonVariableModel ∧
      ¬singletonVariableContext.SetupAt singletonVariableModel ∧
      ¬singletonVariableContext.RouteApplicableAt singletonVariableModel := by
  have notDistinct :
      ¬singletonVariableContext.DistinctSelectedVariablesAt
        singletonVariableModel := by
    intro distinct
    exact distinct rfl
  have notSetup :
      ¬singletonVariableContext.SetupAt singletonVariableModel := by
    intro setup
    exact notDistinct setup.2.1
  have notSelectedReciprocity :
      ¬singletonVariableContext.SelectedFieldReversedParityReciprocityAt
        singletonVariableModel := by
    intro selected
    exact notDistinct selected.1
  refine
    ⟨⟨trivial, rfl⟩, trivial, trivial, trivial, trivial, ?_,
      notSelectedReciprocity, notDistinct, notSetup, ?_⟩
  · intro left right
    cases left
    cases right
    norm_num [singletonVariableModel, singletonVariableContext,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt,
      TimeReversalParity.sign]
  · intro route
    exact notSetup route.2.1

inductive SelectionProcess where
  | chosen
  | other
deriving DecidableEq

/--
A finite parity-sensitive realization of the complete route. The selected
positive field reverses to the negative field, the retained variables have
opposite time-reversal parity, and the off-diagonal coefficients obey the
Onsager-Casimir sign rule without collapsing to a diagonal identity.
-/
def routeActiveCoefficient :
    TestVariable → TestVariable → TestField → ℝ
  | .first, .first, _ => 1
  | .second, .second, _ => 2
  | .first, .second, .zero => 2
  | .first, .second, .positive => 3
  | .first, .second, .negative => -5
  | .second, .first, .zero => -2
  | .second, .first, .positive => 5
  | .second, .first, .negative => -3

def routeActiveContext :
    ReciprocalTransportContext
      TestVariable SelectionProcess TestField where
  selectedProcess := .chosen
  selectedFieldValue := .positive
  selectedLeftVariable := .first
  selectedRightVariable := .second
  selectedField := fun field => field = .positive
  reverseField := reverseField
  parity := fun selected =>
    match selected with
    | .first => .even
    | .second => .odd
  kineticCoefficient := routeActiveCoefficient
  nearEquilibrium := fun process => process = .chosen
  equilibriumFluctuations := fun process => process = .chosen
  microscopicReversalRelatesFields := fun process field reversed =>
    process = .chosen ∧ field = .positive ∧ reversed = .negative
  fieldReversalAdmissible := fun process field reversed =>
    process = .chosen ∧ field = .positive ∧ reversed = .negative
  intermediateRegressionWindow := fun process => process = .chosen
  averageRegressionObeysMacroscopicLaw := fun process => process = .chosen
  correlationHasParityFieldReversal := fun process field =>
    process = .chosen ∧ field = .positive

def routeActiveModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  routeActiveContext.selectedModel

def routeActiveRoute :
    routeActiveContext.RouteApplicableAt routeActiveModel := by
  apply routeActiveContext.setup_and_calculations_make_reciprocal_route_applicable
  · simp [ReciprocalTransportContext.SetupAt,
      ReciprocalTransportContext.SelectedReciprocalTransportSemanticsAt,
      ReciprocalTransportContext.DistinctSelectedVariablesAt,
      routeActiveModel, routeActiveContext,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt, reverseField]
  · simp [ReciprocalTransportContext.RegressionAssumption,
      ReciprocalTransportContext.IntermediateRegressionWindowAt,
      routeActiveModel, routeActiveContext,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt]
  · intro _setup
    simp [routeActiveModel, routeActiveContext,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt]
  · intro _regression _correlation left right
    cases left <;> cases right <;>
      norm_num [routeActiveModel, routeActiveContext,
        ReciprocalTransportContext.selectedModel,
        ReciprocalTransportContext.calculationModelAt,
        routeActiveCoefficient, reverseField,
        TimeReversalParity.sign] <;> rfl

def routeActiveEstablished :
    routeActiveContext.EstablishedReciprocalTransportAt routeActiveModel :=
  routeActiveContext
    |>.applicable_route_establishes_field_reversed_reciprocity
      routeActiveRoute

/-!
Completed reciprocal transport and its ordinary structural explanation do not
determine which paper-local derivation produced the relation.
-/
theorem
    completed_transport_and_route_without_source_derivation_have_no_source_structural_explanation :
    routeActiveContext.EstablishedReciprocalTransportAt routeActiveModel ∧
      routeActiveContext.RouteApplicableAt routeActiveModel ∧
        routeActiveContext.RouteStructuralFieldReversedReciprocityExplanationAt
            routeActiveModel ∧
          ¬routeActiveContext.RouteSourceStructuralFieldReversedReciprocityExplanationAt
            routeActiveModel () (fun _ : Unit => False) := by
  have ordinary :=
    routeActiveContext
      |>.applicable_route_realizes_structural_field_reversed_reciprocity_explanation
        routeActiveRoute
  refine ⟨routeActiveEstablished, routeActiveRoute, ordinary, ?_⟩
  intro sourced
  exact
    routeActiveContext
      |>.source_structural_field_reversed_reciprocity_explanation_exposes_source_derivation
        sourced

theorem route_active_model_realizes_nonvacuous_reciprocal_transport :
    routeActiveModel.NonvacuousReciprocalTransportAt :=
  routeActiveContext
    |>.established_transport_exhibits_nonvacuous_reciprocal_transport
      routeActiveEstablished

inductive DirectReciprocalTransportIndex where
  | process
  | field
  | leftVariable
  | rightVariable
deriving DecidableEq, Repr

def modelWithChangedDirectReciprocalTransportIndex :
    DirectReciprocalTransportIndex →
      ReciprocalTransportCalculationModel
        TestVariable SelectionProcess TestField
  | .process => { routeActiveModel with process := .other }
  | .field => { routeActiveModel with field := .negative }
  | .leftVariable => { routeActiveModel with leftVariable := .second }
  | .rightVariable => { routeActiveModel with rightVariable := .first }

inductive DirectReciprocalTransportRelation where
  | fieldReversalMap
  | timeReversalParity
  | kineticCoefficient
  | nearEquilibrium
  | equilibriumFluctuations
  | microscopicFieldReversal
  | admissibleFieldReversal
  | intermediateRegressionWindow
  | macroscopicRegressionLaw
  | correlationFieldReversal
deriving DecidableEq, Repr

def modelWithChangedDirectReciprocalTransportRelation :
    DirectReciprocalTransportRelation →
      ReciprocalTransportCalculationModel
        TestVariable SelectionProcess TestField
  | .fieldReversalMap =>
      { routeActiveModel with reverseField := fun field => field }
  | .timeReversalParity =>
      { routeActiveModel with parity := fun _ => .even }
  | .kineticCoefficient =>
      { routeActiveModel with kineticCoefficient := fun _ _ _ => 1 }
  | .nearEquilibrium =>
      { routeActiveModel with nearEquilibrium := fun _ => False }
  | .equilibriumFluctuations =>
      { routeActiveModel with equilibriumFluctuations := fun _ => False }
  | .microscopicFieldReversal =>
      { routeActiveModel with
          microscopicReversalRelatesFields := fun _ _ _ => False }
  | .admissibleFieldReversal =>
      { routeActiveModel with
          fieldReversalAdmissible := fun _ _ _ => False }
  | .intermediateRegressionWindow =>
      { routeActiveModel with
          intermediateRegressionWindow := fun _ => False }
  | .macroscopicRegressionLaw =>
      { routeActiveModel with
          averageRegressionObeysMacroscopicLaw := fun _ => False }
  | .correlationFieldReversal =>
      { routeActiveModel with
          correlationHasParityFieldReversal := fun _ _ => False }

theorem all_four_selected_reciprocal_transport_indices_change_route_used_semantics :
    ∀ index : DirectReciprocalTransportIndex,
      ¬(modelWithChangedDirectReciprocalTransportIndex index
        |>.NonvacuousReciprocalTransportAt) := by
  intro index
  cases index <;>
    simp [modelWithChangedDirectReciprocalTransportIndex,
      ReciprocalTransportCalculationModel.NonvacuousReciprocalTransportAt,
      ReciprocalTransportCalculationModel.DirectSetupAt,
      ReciprocalTransportCalculationModel.DirectRegressionAssumptionAt,
      ReciprocalTransportCalculationModel.DirectFieldReversedParityReciprocityAt,
      ReciprocalTransportCalculationModel.DirectSelectedFieldReversedParityReciprocityAt,
      routeActiveModel, routeActiveContext,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt,
      routeActiveCoefficient, reverseField,
      TimeReversalParity.sign]

theorem all_ten_reciprocal_transport_functions_and_relations_change_route_used_semantics :
    ∀ relation : DirectReciprocalTransportRelation,
      ¬(modelWithChangedDirectReciprocalTransportRelation relation
        |>.NonvacuousReciprocalTransportAt) := by
  intro relation
  cases relation <;>
    simp [modelWithChangedDirectReciprocalTransportRelation,
      ReciprocalTransportCalculationModel.NonvacuousReciprocalTransportAt,
      ReciprocalTransportCalculationModel.DirectSetupAt,
      ReciprocalTransportCalculationModel.DirectRegressionAssumptionAt,
      ReciprocalTransportCalculationModel.DirectFieldReversedParityReciprocityAt,
      ReciprocalTransportCalculationModel.DirectSelectedFieldReversedParityReciprocityAt,
      routeActiveModel, routeActiveContext,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt,
      routeActiveCoefficient, reverseField,
      TimeReversalParity.sign] <;>
    norm_num [routeActiveCoefficient]

def selectedDataContext :
    ReciprocalTransportContext TestVariable SelectionProcess TestField where
  selectedProcess := .chosen
  selectedFieldValue := .zero
  selectedLeftVariable := .first
  selectedRightVariable := .second
  selectedField := fun field => field = .zero ∨ field = .positive
  reverseField := reverseField
  parity := fun _ => .even
  kineticCoefficient := evenCoefficient
  nearEquilibrium := fun _ => True
  equilibriumFluctuations := fun _ => True
  microscopicReversalRelatesFields := fun _ _ _ => True
  fieldReversalAdmissible := fun _ _ _ => True
  intermediateRegressionWindow := fun _ => True
  averageRegressionObeysMacroscopicLaw := fun _ => True
  correlationHasParityFieldReversal := fun _ _ => True

def selectedTransportModel :=
  selectedDataContext.selectedModel

def changedProcessModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with process := .other }

def changedFieldModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with field := .positive }

def changedLeftVariableModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with leftVariable := .second }

def changedRightVariableModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with rightVariable := .first }

def identityField (field : TestField) : TestField :=
  field

def changedReversalModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with reverseField := identityField }

def changedParity (selected : TestVariable) : TimeReversalParity :=
  match selected with
  | .first => .odd
  | .second => .even

def changedParityModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with parity := changedParity }

def zeroCoefficient
    (_left _right : TestVariable) (_field : TestField) : ℝ :=
  0

def changedCoefficientModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with kineticCoefficient := zeroCoefficient }

def changedNearEquilibriumModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with nearEquilibrium := fun _ => False }

def changedEquilibriumFluctuationsModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with equilibriumFluctuations := fun _ => False }

def changedMicroscopicFieldReversalModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with
      microscopicReversalRelatesFields := fun _ _ _ => False }

def changedFieldReversalModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with fieldReversalAdmissible := fun _ _ _ => False }

def changedRegressionWindowModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with
      intermediateRegressionWindow := fun _ => False }

def changedRegressionModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with
      averageRegressionObeysMacroscopicLaw := fun _ => False }

def changedCorrelationModel :
    ReciprocalTransportCalculationModel
      TestVariable SelectionProcess TestField :=
  { selectedTransportModel with
      correlationHasParityFieldReversal := fun _ _ => False }

theorem all_fourteen_reciprocal_transport_model_components_are_observable :
    selectedDataContext.SelectedReciprocalTransportSemanticsAt
        selectedTransportModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedProcessModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedFieldModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedLeftVariableModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedRightVariableModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedReversalModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedParityModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedCoefficientModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedNearEquilibriumModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedEquilibriumFluctuationsModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedMicroscopicFieldReversalModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedFieldReversalModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedRegressionWindowModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedRegressionModel ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
          changedCorrelationModel := by
  refine
    ⟨⟨Or.inl rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
  · intro selected
    have changed := congrArg
      (fun model => model.process) selected.2
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.field) selected.2
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.leftVariable) selected.2
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.rightVariable) selected.2
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.reverseField TestField.positive) selected.2
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.parity TestVariable.first) selected.2
    cases changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.kineticCoefficient
          TestVariable.first TestVariable.second TestField.zero) selected.2
    change (0 : ℝ) = 3 at changed
    norm_num at changed
  · intro selected
    have changed := congrArg
      (fun model => model.nearEquilibrium SelectionProcess.chosen) selected.2
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.equilibriumFluctuations SelectionProcess.chosen)
        selected.2
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.microscopicReversalRelatesFields SelectionProcess.chosen
          TestField.zero TestField.zero) selected.2
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.fieldReversalAdmissible SelectionProcess.chosen
          TestField.zero TestField.zero) selected.2
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.intermediateRegressionWindow SelectionProcess.chosen)
          selected.2
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.averageRegressionObeysMacroscopicLaw SelectionProcess.chosen)
          selected.2
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.correlationHasParityFieldReversal
          SelectionProcess.chosen TestField.zero) selected.2
    change False = True at changed
    exact Eq.mpr changed trivial

theorem alternative_admissible_field_is_rejected_by_exact_selection :
    selectedDataContext.selectedField changedFieldModel.field ∧
      ¬selectedDataContext.SelectedReciprocalTransportSemanticsAt
        changedFieldModel :=
  ⟨Or.inr rfl,
    all_fourteen_reciprocal_transport_model_components_are_observable.2.2.1⟩

inductive PhysicalReciprocalVariable where
  | anisotropicHeatGradientXAxis
  | anisotropicHeatGradientYAxis
  | capacitiveTerminalCharge
  | inductiveCircuitCurrent
  | hallElectricCurrentXAxis
  | hallElectricCurrentYAxis
deriving DecidableEq, Repr

inductive PhysicalReciprocalProcess where
  | zeroFieldAnisotropicCrystalHeatRegression
  | magneticMixedParityFourPoleRegression
  | magneticHallConductorResponse
deriving DecidableEq, Repr

inductive PhysicalReciprocalField where
  | noExternalMagneticOrCoriolisField
  | positiveMagneticField
  | reversedMagneticField
  | positiveCoriolisRotation
  | reversedCoriolisRotation
deriving DecidableEq, Repr

inductive PhysicalReciprocalTimeRegime where
  | microscopicCollisionLag
  | intermediateFluctuationRegressionObservation
  | macroscopicRelaxationTime
deriving DecidableEq, Repr

inductive PhysicalReciprocalSourceBridge where
  | zeroFieldMicroscopicTrajectoryReversalBalance
  | anisotropicCrystalEquilibriumHeatFluctuations
  | independentIntermediateTimeFluctuationRegression
  | zeroFieldHeatFluctuationCorrelationSymmetry
  | simultaneousMagneticFieldAndVelocityReversal
  | oppositeParityCapacitiveInductiveCorrelation
  | symmetricResistanceEvenUnderMagneticFieldReversal
  | antisymmetricHallResistanceOddUnderMagneticFieldReversal
  | antisymmetricHallChannelProducesNoEntropy
deriving DecidableEq, Repr

inductive PhysicalReciprocalScopeObligation where
  | anisotropicZeroFieldHeatReciprocity
  | generalTransportTheoremBeyondOnsagerPartI
  | independentFluctuationRegressionAssumption
  | ordinarySameMagneticFieldMicroscopicReversal
  | ordinarySameCoriolisRotationMicroscopicReversal
  | jointlyReversedMagneticFieldReciprocity
  | antisymmetricHallEntropyProduction
deriving DecidableEq, Repr

inductive PhysicalReciprocalScopeStatus where
  | provedInSelectedOriginalPaper
  | deferredBeyondSelectedOriginalPaper
  | separatelyAssumed
  | excludedAtFixedExternalField
  | restoredByJointExternalFieldReversal
  | nondissipative
  | notAddressed
deriving DecidableEq, Repr

def physicalReciprocalFieldReversal :
    PhysicalReciprocalField → PhysicalReciprocalField
  | .noExternalMagneticOrCoriolisField =>
      .noExternalMagneticOrCoriolisField
  | .positiveMagneticField => .reversedMagneticField
  | .reversedMagneticField => .positiveMagneticField
  | .positiveCoriolisRotation => .reversedCoriolisRotation
  | .reversedCoriolisRotation => .positiveCoriolisRotation

def physicalReciprocalVariableParity :
    PhysicalReciprocalVariable → TimeReversalParity
  | .anisotropicHeatGradientXAxis => .even
  | .anisotropicHeatGradientYAxis => .even
  | .capacitiveTerminalCharge => .even
  | .inductiveCircuitCurrent => .odd
  | .hallElectricCurrentXAxis => .odd
  | .hallElectricCurrentYAxis => .odd

def physicalReciprocalSourceBridgeAt :
    PhysicalReciprocalProcess → PhysicalReciprocalSourceBridge → Prop
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .zeroFieldMicroscopicTrajectoryReversalBalance => True
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .anisotropicCrystalEquilibriumHeatFluctuations => True
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .independentIntermediateTimeFluctuationRegression => True
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .zeroFieldHeatFluctuationCorrelationSymmetry => True
  | .magneticMixedParityFourPoleRegression,
      .independentIntermediateTimeFluctuationRegression => True
  | .magneticMixedParityFourPoleRegression,
      .simultaneousMagneticFieldAndVelocityReversal => True
  | .magneticMixedParityFourPoleRegression,
      .oppositeParityCapacitiveInductiveCorrelation => True
  | .magneticHallConductorResponse,
      .simultaneousMagneticFieldAndVelocityReversal => True
  | .magneticHallConductorResponse,
      .symmetricResistanceEvenUnderMagneticFieldReversal => True
  | .magneticHallConductorResponse,
      .antisymmetricHallResistanceOddUnderMagneticFieldReversal => True
  | .magneticHallConductorResponse,
      .antisymmetricHallChannelProducesNoEntropy => True
  | _, _ => False

def physicalReciprocalScopeStatusAt :
    PhysicalReciprocalProcess → PhysicalReciprocalScopeObligation →
      PhysicalReciprocalScopeStatus
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .anisotropicZeroFieldHeatReciprocity => .provedInSelectedOriginalPaper
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .generalTransportTheoremBeyondOnsagerPartI =>
        .deferredBeyondSelectedOriginalPaper
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .independentFluctuationRegressionAssumption => .separatelyAssumed
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .ordinarySameMagneticFieldMicroscopicReversal =>
        .excludedAtFixedExternalField
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .ordinarySameCoriolisRotationMicroscopicReversal =>
        .excludedAtFixedExternalField
  | .magneticMixedParityFourPoleRegression,
      .independentFluctuationRegressionAssumption => .separatelyAssumed
  | .magneticMixedParityFourPoleRegression,
      .jointlyReversedMagneticFieldReciprocity =>
        .restoredByJointExternalFieldReversal
  | .magneticHallConductorResponse,
      .jointlyReversedMagneticFieldReciprocity =>
        .restoredByJointExternalFieldReversal
  | .magneticHallConductorResponse,
      .antisymmetricHallEntropyProduction => .nondissipative
  | _, _ => .notAddressed

def physicalReciprocalRegressionValidity :
    ValidityContext PhysicalReciprocalProcess PhysicalReciprocalTimeRegime where
  validAt
    | .zeroFieldAnisotropicCrystalHeatRegression,
        .intermediateFluctuationRegressionObservation => True
    | .magneticMixedParityFourPoleRegression,
        .intermediateFluctuationRegressionObservation => True
    | .magneticHallConductorResponse,
        .intermediateFluctuationRegressionObservation => True
    | _, _ => False

def physicalReciprocalTimeEarlierThan :
    PhysicalReciprocalTimeRegime → PhysicalReciprocalTimeRegime → Prop
  | .microscopicCollisionLag,
      .intermediateFluctuationRegressionObservation => True
  | .intermediateFluctuationRegressionObservation,
      .macroscopicRelaxationTime => True
  | .microscopicCollisionLag, .macroscopicRelaxationTime => True
  | _, _ => False

def physicalReciprocalOrdinarySameFieldReversalAt :
    PhysicalReciprocalProcess → PhysicalReciprocalField → Prop
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .noExternalMagneticOrCoriolisField => True
  | .magneticMixedParityFourPoleRegression,
      .noExternalMagneticOrCoriolisField => True
  | _, _ => False

def physicalReciprocalJointFieldReversalAt :
    PhysicalReciprocalProcess → PhysicalReciprocalField →
      PhysicalReciprocalField → Prop
  | .zeroFieldAnisotropicCrystalHeatRegression,
      .noExternalMagneticOrCoriolisField,
      .noExternalMagneticOrCoriolisField => True
  | .magneticMixedParityFourPoleRegression,
      .positiveMagneticField, .reversedMagneticField => True
  | .magneticMixedParityFourPoleRegression,
      .reversedMagneticField, .positiveMagneticField => True
  | .magneticHallConductorResponse,
      .positiveMagneticField, .reversedMagneticField => True
  | .magneticHallConductorResponse,
      .reversedMagneticField, .positiveMagneticField => True
  | _, _, _ => False

def physicalReciprocalCoefficient :
    PhysicalReciprocalVariable → PhysicalReciprocalVariable →
      PhysicalReciprocalField → ℝ
  | .anisotropicHeatGradientXAxis,
      .anisotropicHeatGradientXAxis, _ => 2
  | .anisotropicHeatGradientYAxis,
      .anisotropicHeatGradientYAxis, _ => 2
  | .capacitiveTerminalCharge, .capacitiveTerminalCharge, _ => 1
  | .inductiveCircuitCurrent, .inductiveCircuitCurrent, _ => 1
  | .hallElectricCurrentXAxis, .hallElectricCurrentXAxis, _ => 4
  | .hallElectricCurrentYAxis, .hallElectricCurrentYAxis, _ => 4
  | .anisotropicHeatGradientXAxis,
      .anisotropicHeatGradientYAxis,
      .noExternalMagneticOrCoriolisField => 3
  | .anisotropicHeatGradientYAxis,
      .anisotropicHeatGradientXAxis,
      .noExternalMagneticOrCoriolisField => 3
  | .anisotropicHeatGradientXAxis,
      .anisotropicHeatGradientYAxis, .positiveMagneticField => 4
  | .anisotropicHeatGradientYAxis,
      .anisotropicHeatGradientXAxis, .positiveMagneticField => 6
  | .anisotropicHeatGradientXAxis,
      .anisotropicHeatGradientYAxis, .reversedMagneticField => 6
  | .anisotropicHeatGradientYAxis,
      .anisotropicHeatGradientXAxis, .reversedMagneticField => 4
  | .capacitiveTerminalCharge, .inductiveCircuitCurrent,
      .noExternalMagneticOrCoriolisField => 2
  | .inductiveCircuitCurrent, .capacitiveTerminalCharge,
      .noExternalMagneticOrCoriolisField => -2
  | .capacitiveTerminalCharge, .inductiveCircuitCurrent,
      .positiveMagneticField => 5
  | .inductiveCircuitCurrent, .capacitiveTerminalCharge,
      .positiveMagneticField => -7
  | .capacitiveTerminalCharge, .inductiveCircuitCurrent,
      .reversedMagneticField => 7
  | .inductiveCircuitCurrent, .capacitiveTerminalCharge,
      .reversedMagneticField => -5
  | .hallElectricCurrentXAxis, .hallElectricCurrentYAxis,
      .positiveMagneticField => 4
  | .hallElectricCurrentYAxis, .hallElectricCurrentXAxis,
      .positiveMagneticField => 2
  | .hallElectricCurrentXAxis, .hallElectricCurrentYAxis,
      .reversedMagneticField => 2
  | .hallElectricCurrentYAxis, .hallElectricCurrentXAxis,
      .reversedMagneticField => 4
  | _, _, _ => 0

noncomputable def physicalHallSymmetricCrossCoefficientAt
    (field : PhysicalReciprocalField) : ℝ :=
  (physicalReciprocalCoefficient
        .hallElectricCurrentXAxis .hallElectricCurrentYAxis field +
      physicalReciprocalCoefficient
        .hallElectricCurrentYAxis .hallElectricCurrentXAxis field) / 2

noncomputable def physicalHallAntisymmetricCrossCoefficientAt
    (field : PhysicalReciprocalField) : ℝ :=
  (physicalReciprocalCoefficient
        .hallElectricCurrentXAxis .hallElectricCurrentYAxis field -
      physicalReciprocalCoefficient
        .hallElectricCurrentYAxis .hallElectricCurrentXAxis field) / 2

def physicalHallEntropyProductionAt
    (field : PhysicalReciprocalField) (firstForce secondForce : ℝ) : ℝ :=
  physicalReciprocalCoefficient
          .hallElectricCurrentXAxis .hallElectricCurrentXAxis field *
        firstForce ^ 2 +
      (physicalReciprocalCoefficient
            .hallElectricCurrentXAxis .hallElectricCurrentYAxis field +
          physicalReciprocalCoefficient
            .hallElectricCurrentYAxis .hallElectricCurrentXAxis field) *
          firstForce * secondForce +
        physicalReciprocalCoefficient
          .hallElectricCurrentYAxis .hallElectricCurrentYAxis field *
            secondForce ^ 2

noncomputable def physicalAntisymmetricHallEntropyContributionAt
    (field : PhysicalReciprocalField)
    (firstForce secondForce : ℝ) : ℝ :=
  physicalHallAntisymmetricCrossCoefficientAt field *
        firstForce * secondForce +
      -physicalHallAntisymmetricCrossCoefficientAt field *
        secondForce * firstForce

def physicalOnsagerZeroFieldHeatTransportContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField where
  selectedProcess := .zeroFieldAnisotropicCrystalHeatRegression
  selectedFieldValue := .noExternalMagneticOrCoriolisField
  selectedLeftVariable := .anisotropicHeatGradientXAxis
  selectedRightVariable := .anisotropicHeatGradientYAxis
  selectedField := fun field => field = .noExternalMagneticOrCoriolisField
  reverseField := physicalReciprocalFieldReversal
  parity := physicalReciprocalVariableParity
  kineticCoefficient := physicalReciprocalCoefficient
  nearEquilibrium := fun _ => True
  equilibriumFluctuations := fun process =>
    match process with
    | .zeroFieldAnisotropicCrystalHeatRegression =>
        physicalReciprocalSourceBridgeAt process
          .anisotropicCrystalEquilibriumHeatFluctuations
    | .magneticMixedParityFourPoleRegression => True
    | .magneticHallConductorResponse => True
  microscopicReversalRelatesFields := physicalReciprocalJointFieldReversalAt
  fieldReversalAdmissible := physicalReciprocalJointFieldReversalAt
  intermediateRegressionWindow := fun process =>
    physicalReciprocalRegressionValidity.validAt process
      .intermediateFluctuationRegressionObservation
  averageRegressionObeysMacroscopicLaw := fun process =>
    physicalReciprocalSourceBridgeAt process
      .independentIntermediateTimeFluctuationRegression
  correlationHasParityFieldReversal := fun process field =>
    match process, field with
    | .zeroFieldAnisotropicCrystalHeatRegression,
        .noExternalMagneticOrCoriolisField =>
          physicalReciprocalSourceBridgeAt process
            .zeroFieldHeatFluctuationCorrelationSymmetry
    | .magneticMixedParityFourPoleRegression,
        .positiveMagneticField =>
          physicalReciprocalSourceBridgeAt process
            .oppositeParityCapacitiveInductiveCorrelation
    | .magneticMixedParityFourPoleRegression,
        .reversedMagneticField =>
          physicalReciprocalSourceBridgeAt process
            .oppositeParityCapacitiveInductiveCorrelation
    | _, _ => False

def physicalOnsagerZeroFieldHeatTransportModel :=
  physicalOnsagerZeroFieldHeatTransportContext.selectedModel

def physicalOnsagerWithoutIndependentRegressionContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalOnsagerZeroFieldHeatTransportContext with
    averageRegressionObeysMacroscopicLaw := fun process =>
      process = .magneticMixedParityFourPoleRegression }

def physicalOnsagerWithoutIndependentRegressionModel :=
  physicalOnsagerWithoutIndependentRegressionContext.selectedModel

def physicalOnsagerWithoutIntermediateObservationWindowContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalOnsagerZeroFieldHeatTransportContext with
    intermediateRegressionWindow := fun process =>
      physicalReciprocalRegressionValidity.validAt process
        .microscopicCollisionLag }

def physicalOnsagerWithoutIntermediateObservationWindowModel :=
  physicalOnsagerWithoutIntermediateObservationWindowContext.selectedModel

def physicalOnsagerWithoutHeatCorrelationSymmetryContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalOnsagerZeroFieldHeatTransportContext with
    correlationHasParityFieldReversal := fun process _field =>
      process = .magneticMixedParityFourPoleRegression }

def physicalOnsagerWithoutHeatCorrelationSymmetryModel :=
  physicalOnsagerWithoutHeatCorrelationSymmetryContext.selectedModel

def physicalOnsagerWithMagneticFieldContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalOnsagerZeroFieldHeatTransportContext with
    selectedFieldValue := .positiveMagneticField
    selectedField := fun field => field = .positiveMagneticField }

def physicalOnsagerWithMagneticFieldModel :=
  physicalOnsagerWithMagneticFieldContext.selectedModel

def physicalOnsagerWithCoriolisRotationContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalOnsagerZeroFieldHeatTransportContext with
    selectedFieldValue := .positiveCoriolisRotation
    selectedField := fun field => field = .positiveCoriolisRotation }

def physicalOnsagerWithCoriolisRotationModel :=
  physicalOnsagerWithCoriolisRotationContext.selectedModel

def physicalOnsagerWithCoincidentHeatVariablesContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalOnsagerZeroFieldHeatTransportContext with
    selectedRightVariable := .anisotropicHeatGradientXAxis }

def physicalOnsagerWithCoincidentHeatVariablesModel :=
  physicalOnsagerWithCoincidentHeatVariablesContext.selectedModel

def physicalCasimirMagneticParityTransportContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalOnsagerZeroFieldHeatTransportContext with
    selectedProcess := .magneticMixedParityFourPoleRegression
    selectedFieldValue := .positiveMagneticField
    selectedLeftVariable := .capacitiveTerminalCharge
    selectedRightVariable := .inductiveCircuitCurrent
    selectedField := fun field =>
      field = .positiveMagneticField ∨ field = .reversedMagneticField }

def physicalCasimirMagneticParityTransportModel :=
  physicalCasimirMagneticParityTransportContext.selectedModel

def physicalCasimirWithoutJointMagneticFieldReversalContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalCasimirMagneticParityTransportContext with
    microscopicReversalRelatesFields := fun process field reversed =>
      physicalReciprocalOrdinarySameFieldReversalAt process field ∧
        reversed = field }

def physicalCasimirWithoutJointMagneticFieldReversalModel :=
  physicalCasimirWithoutJointMagneticFieldReversalContext.selectedModel

def physicalCasimirWithoutIndependentRegressionContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalCasimirMagneticParityTransportContext with
    averageRegressionObeysMacroscopicLaw := fun process =>
      process = .zeroFieldAnisotropicCrystalHeatRegression }

def physicalCasimirWithoutIndependentRegressionModel :=
  physicalCasimirWithoutIndependentRegressionContext.selectedModel

def physicalCasimirWithoutIntermediateObservationWindowContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalCasimirMagneticParityTransportContext with
    intermediateRegressionWindow := fun process =>
      physicalReciprocalRegressionValidity.validAt process
        .macroscopicRelaxationTime }

def physicalCasimirWithoutIntermediateObservationWindowModel :=
  physicalCasimirWithoutIntermediateObservationWindowContext.selectedModel

def physicalCasimirWithoutParityCorrelationContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalCasimirMagneticParityTransportContext with
    correlationHasParityFieldReversal := fun process _field =>
      process = .zeroFieldAnisotropicCrystalHeatRegression }

def physicalCasimirWithoutParityCorrelationModel :=
  physicalCasimirWithoutParityCorrelationContext.selectedModel

def physicalCasimirWithIncorrectEvenParityContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalCasimirMagneticParityTransportContext with
    parity := fun _ => .even }

def physicalCasimirWithIncorrectEvenParityModel :=
  physicalCasimirWithIncorrectEvenParityContext.selectedModel

def physicalCasimirWithoutDistinctCapacitiveInductiveVariablesContext :
    ReciprocalTransportContext
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField :=
  { physicalCasimirMagneticParityTransportContext with
    selectedRightVariable := .capacitiveTerminalCharge }

def physicalCasimirWithoutDistinctCapacitiveInductiveVariablesModel :=
  physicalCasimirWithoutDistinctCapacitiveInductiveVariablesContext.selectedModel

def physicalCasimirMagneticReversalBoundaryReadout :
    ReciprocalFieldReversalBoundaryReadout
      PhysicalReciprocalVariable PhysicalReciprocalProcess
        PhysicalReciprocalField where
  process := .magneticMixedParityFourPoleRegression
  sourceField := .positiveMagneticField
  sameField := .positiveMagneticField
  targetField := .reversedMagneticField
  leftVariable := .capacitiveTerminalCharge
  rightVariable := .inductiveCircuitCurrent
  sourceFieldValue := 1
  sameFieldValue := 1
  targetFieldValue := -1
  forwardTrajectoryWeightValue := 1
  sameFieldReverseTrajectoryWeightValue := 2
  pairedReverseTrajectoryWeightValue := 1
  leftParity := .even
  rightParity := .odd
  crossForwardAtSourceValue := 5
  crossReverseAtSameFieldValue := -7
  crossReverseAtTargetValue := -5

theorem
    physical_reciprocal_regression_is_restricted_to_intermediate_observation_times :
    physicalReciprocalRegressionValidity.RegimeRestricted
        .zeroFieldAnisotropicCrystalHeatRegression ∧
      physicalReciprocalRegressionValidity.RegimeRestricted
          .magneticMixedParityFourPoleRegression ∧
        physicalReciprocalTimeEarlierThan
            .microscopicCollisionLag
              .intermediateFluctuationRegressionObservation ∧
          physicalReciprocalTimeEarlierThan
              .intermediateFluctuationRegressionObservation
                .macroscopicRelaxationTime ∧
            ¬physicalReciprocalRegressionValidity.validAt
                .zeroFieldAnisotropicCrystalHeatRegression
                  .microscopicCollisionLag ∧
              ¬physicalReciprocalRegressionValidity.validAt
                .magneticMixedParityFourPoleRegression
                  .macroscopicRelaxationTime := by
  exact
    ⟨⟨.intermediateFluctuationRegressionObservation,
        .microscopicCollisionLag, trivial, id⟩,
      ⟨.intermediateFluctuationRegressionObservation,
        .macroscopicRelaxationTime, trivial, id⟩,
      trivial, trivial, id, id⟩

theorem
    hall_antisymmetry_changes_transverse_response_without_entropy_production :
    physicalHallSymmetricCrossCoefficientAt .positiveMagneticField = 3 ∧
      physicalHallSymmetricCrossCoefficientAt .reversedMagneticField = 3 ∧
        physicalHallAntisymmetricCrossCoefficientAt .positiveMagneticField = 1 ∧
          physicalHallAntisymmetricCrossCoefficientAt .reversedMagneticField = -1 ∧
            physicalReciprocalCoefficient
                .hallElectricCurrentXAxis .hallElectricCurrentYAxis
                  .positiveMagneticField ≠
              physicalReciprocalCoefficient
                .hallElectricCurrentYAxis .hallElectricCurrentXAxis
                  .positiveMagneticField ∧
              (∀ firstForce secondForce,
                physicalHallEntropyProductionAt .positiveMagneticField
                    firstForce secondForce =
                  physicalHallEntropyProductionAt .reversedMagneticField
                    firstForce secondForce) ∧
                (∀ firstForce secondForce,
                  physicalAntisymmetricHallEntropyContributionAt
                    .positiveMagneticField firstForce secondForce = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((4 : ℝ) + 2) / 2 = 3
    norm_num
  · change ((2 : ℝ) + 4) / 2 = 3
    norm_num
  · change ((4 : ℝ) - 2) / 2 = 1
    norm_num
  · change ((2 : ℝ) - 4) / 2 = -1
    norm_num
  · norm_num [physicalReciprocalCoefficient]
  · intro firstForce secondForce
    dsimp [physicalHallEntropyProductionAt, physicalReciprocalCoefficient]
    ring
  · intro firstForce secondForce
    dsimp [physicalAntisymmetricHallEntropyContributionAt,
      physicalHallAntisymmetricCrossCoefficientAt,
      physicalReciprocalCoefficient]
    ring

theorem physical_onsager_zero_field_heat_model_is_nonvacuous :
    physicalOnsagerZeroFieldHeatTransportModel.NonvacuousReciprocalTransportAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ReciprocalTransportCalculationModel.DirectSetupAt,
      physicalOnsagerZeroFieldHeatTransportModel,
      physicalOnsagerZeroFieldHeatTransportContext,
      physicalReciprocalSourceBridgeAt,
      physicalReciprocalJointFieldReversalAt,
      physicalReciprocalFieldReversal,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt]
  · simp [ReciprocalTransportCalculationModel.DirectRegressionAssumptionAt,
      physicalOnsagerZeroFieldHeatTransportModel,
      physicalOnsagerZeroFieldHeatTransportContext,
      physicalReciprocalRegressionValidity,
      physicalReciprocalSourceBridgeAt,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt]
  · simp [physicalOnsagerZeroFieldHeatTransportModel,
      physicalOnsagerZeroFieldHeatTransportContext,
      physicalReciprocalSourceBridgeAt,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt]
  · intro left right
    cases left <;> cases right <;>
      norm_num [physicalOnsagerZeroFieldHeatTransportModel,
        physicalOnsagerZeroFieldHeatTransportContext,
        physicalReciprocalCoefficient,
        physicalReciprocalVariableParity,
        physicalReciprocalFieldReversal,
        TimeReversalParity.sign,
        ReciprocalTransportContext.selectedModel,
        ReciprocalTransportContext.calculationModelAt] <;> rfl
  · norm_num
      [ReciprocalTransportCalculationModel.DirectSelectedFieldReversedParityReciprocityAt,
        physicalOnsagerZeroFieldHeatTransportModel,
        physicalOnsagerZeroFieldHeatTransportContext,
        physicalReciprocalCoefficient,
        physicalReciprocalVariableParity,
        physicalReciprocalFieldReversal,
        TimeReversalParity.sign,
        ReciprocalTransportContext.selectedModel,
        ReciprocalTransportContext.calculationModelAt]

theorem physical_casimir_magnetic_parity_model_is_nonvacuous :
    physicalCasimirMagneticParityTransportModel.NonvacuousReciprocalTransportAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ReciprocalTransportCalculationModel.DirectSetupAt,
      physicalCasimirMagneticParityTransportModel,
      physicalCasimirMagneticParityTransportContext,
      physicalOnsagerZeroFieldHeatTransportContext,
      physicalReciprocalSourceBridgeAt,
      physicalReciprocalJointFieldReversalAt,
      physicalReciprocalFieldReversal,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt]
  · simp [ReciprocalTransportCalculationModel.DirectRegressionAssumptionAt,
      physicalCasimirMagneticParityTransportModel,
      physicalCasimirMagneticParityTransportContext,
      physicalOnsagerZeroFieldHeatTransportContext,
      physicalReciprocalRegressionValidity,
      physicalReciprocalSourceBridgeAt,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt]
  · simp [physicalCasimirMagneticParityTransportModel,
      physicalCasimirMagneticParityTransportContext,
      physicalOnsagerZeroFieldHeatTransportContext,
      physicalReciprocalSourceBridgeAt,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt]
  · intro left right
    cases left <;> cases right <;>
      norm_num [physicalCasimirMagneticParityTransportModel,
        physicalCasimirMagneticParityTransportContext,
        physicalOnsagerZeroFieldHeatTransportContext,
        physicalReciprocalCoefficient,
        physicalReciprocalVariableParity,
        physicalReciprocalFieldReversal,
        TimeReversalParity.sign,
        ReciprocalTransportContext.selectedModel,
        ReciprocalTransportContext.calculationModelAt] <;> rfl
  · norm_num
      [ReciprocalTransportCalculationModel.DirectSelectedFieldReversedParityReciprocityAt,
        physicalCasimirMagneticParityTransportModel,
        physicalCasimirMagneticParityTransportContext,
        physicalOnsagerZeroFieldHeatTransportContext,
        physicalReciprocalCoefficient,
        physicalReciprocalVariableParity,
        physicalReciprocalFieldReversal,
        TimeReversalParity.sign,
        ReciprocalTransportContext.selectedModel,
        ReciprocalTransportContext.calculationModelAt]
    rfl

theorem
    reciprocal_transport_distinguishes_zero_field_heat_magnetic_parity_hall_entropy_and_regression :
    physicalOnsagerZeroFieldHeatTransportModel.process ≠
        physicalCasimirMagneticParityTransportModel.process ∧
      physicalOnsagerZeroFieldHeatTransportModel.field ≠
          physicalCasimirMagneticParityTransportModel.field ∧
        physicalOnsagerZeroFieldHeatTransportModel.leftVariable ≠
            physicalCasimirMagneticParityTransportModel.leftVariable ∧
          physicalOnsagerZeroFieldHeatTransportModel.rightVariable ≠
              physicalCasimirMagneticParityTransportModel.rightVariable ∧
            physicalReciprocalFieldReversal
                .noExternalMagneticOrCoriolisField =
                  .noExternalMagneticOrCoriolisField ∧
              physicalReciprocalFieldReversal .positiveMagneticField =
                  .reversedMagneticField ∧
                physicalReciprocalFieldReversal .positiveCoriolisRotation =
                    .reversedCoriolisRotation ∧
                  physicalReciprocalVariableParity
                      .anisotropicHeatGradientXAxis = .even ∧
                    physicalReciprocalVariableParity
                        .anisotropicHeatGradientYAxis = .even ∧
                      physicalReciprocalVariableParity
                          .capacitiveTerminalCharge = .even ∧
                        physicalReciprocalVariableParity
                            .inductiveCircuitCurrent = .odd ∧
                          physicalReciprocalOrdinarySameFieldReversalAt
                              .zeroFieldAnisotropicCrystalHeatRegression
                                .noExternalMagneticOrCoriolisField ∧
                            ¬physicalReciprocalOrdinarySameFieldReversalAt
                                .zeroFieldAnisotropicCrystalHeatRegression
                                  .positiveMagneticField ∧
                              ¬physicalReciprocalOrdinarySameFieldReversalAt
                                  .zeroFieldAnisotropicCrystalHeatRegression
                                    .positiveCoriolisRotation ∧
                                physicalReciprocalJointFieldReversalAt
                                    .magneticMixedParityFourPoleRegression
                                      .positiveMagneticField
                                        .reversedMagneticField ∧
                                  ¬physicalReciprocalJointFieldReversalAt
                                      .magneticMixedParityFourPoleRegression
                                        .positiveMagneticField
                                          .positiveMagneticField ∧
                                    physicalReciprocalScopeStatusAt
                                        .zeroFieldAnisotropicCrystalHeatRegression
                                          .anisotropicZeroFieldHeatReciprocity =
                                            .provedInSelectedOriginalPaper ∧
                                      physicalReciprocalScopeStatusAt
                                          .zeroFieldAnisotropicCrystalHeatRegression
                                            .generalTransportTheoremBeyondOnsagerPartI =
                                              .deferredBeyondSelectedOriginalPaper ∧
                                        physicalReciprocalScopeStatusAt
                                            .zeroFieldAnisotropicCrystalHeatRegression
                                              .ordinarySameMagneticFieldMicroscopicReversal =
                                                .excludedAtFixedExternalField ∧
                                          physicalReciprocalScopeStatusAt
                                              .zeroFieldAnisotropicCrystalHeatRegression
                                                .ordinarySameCoriolisRotationMicroscopicReversal =
                                                  .excludedAtFixedExternalField ∧
                                            physicalReciprocalScopeStatusAt
                                                .magneticMixedParityFourPoleRegression
                                                  .independentFluctuationRegressionAssumption =
                                                    .separatelyAssumed ∧
                                              physicalReciprocalScopeStatusAt
                                                  .magneticMixedParityFourPoleRegression
                                                    .jointlyReversedMagneticFieldReciprocity =
                                                      .restoredByJointExternalFieldReversal ∧
                                                physicalReciprocalScopeStatusAt
                                                    .magneticHallConductorResponse
                                                      .antisymmetricHallEntropyProduction =
                                                        .nondissipative ∧
                                                  physicalReciprocalRegressionValidity.RegimeRestricted
                                                      .zeroFieldAnisotropicCrystalHeatRegression ∧
                                                    physicalReciprocalRegressionValidity.RegimeRestricted
                                                        .magneticMixedParityFourPoleRegression ∧
                                                      ¬physicalOnsagerWithoutIndependentRegressionModel.NonvacuousReciprocalTransportAt ∧
                                                        ¬physicalOnsagerWithoutIntermediateObservationWindowModel.NonvacuousReciprocalTransportAt ∧
                                                          ¬physicalOnsagerWithoutHeatCorrelationSymmetryModel.NonvacuousReciprocalTransportAt ∧
                                                            ¬physicalOnsagerWithMagneticFieldModel.NonvacuousReciprocalTransportAt ∧
                                                              ¬physicalOnsagerWithCoriolisRotationModel.NonvacuousReciprocalTransportAt ∧
                                                                ¬physicalOnsagerWithCoincidentHeatVariablesModel.NonvacuousReciprocalTransportAt ∧
                                                                  ¬physicalCasimirWithoutJointMagneticFieldReversalModel.NonvacuousReciprocalTransportAt ∧
                                                                    ¬physicalCasimirWithoutIndependentRegressionModel.NonvacuousReciprocalTransportAt ∧
                                                                      ¬physicalCasimirWithoutIntermediateObservationWindowModel.NonvacuousReciprocalTransportAt ∧
                                                                        ¬physicalCasimirWithoutParityCorrelationModel.NonvacuousReciprocalTransportAt ∧
                                                                          ¬physicalCasimirWithIncorrectEvenParityModel.NonvacuousReciprocalTransportAt ∧
                                                                            ¬physicalCasimirWithoutDistinctCapacitiveInductiveVariablesModel.NonvacuousReciprocalTransportAt ∧
                                                                              physicalCasimirMagneticParityTransportModel.MatchesFieldReversalBoundaryAt
                                                                                  physicalCasimirMagneticReversalBoundaryReadout ∧
                                                                                physicalCasimirMagneticReversalBoundaryReadout.HasFieldReversedParityReciprocityAt ∧
                                                                                  ¬physicalCasimirMagneticReversalBoundaryReadout.HasSameFieldMicroscopicBalanceAt ∧
                                                                                    ¬physicalCasimirMagneticReversalBoundaryReadout.HasSameFieldParityReciprocityAt ∧
                                                                                      physicalHallSymmetricCrossCoefficientAt .positiveMagneticField = 3 ∧
                                                                                        physicalHallSymmetricCrossCoefficientAt .reversedMagneticField = 3 ∧
                                                                                          physicalHallAntisymmetricCrossCoefficientAt .positiveMagneticField = 1 ∧
                                                                                            physicalHallAntisymmetricCrossCoefficientAt .reversedMagneticField = -1 ∧
                                                                                              (∀ firstForce secondForce,
                                                                                                physicalAntisymmetricHallEntropyContributionAt
                                                                                                  .positiveMagneticField firstForce secondForce = 0) ∧
                                                                                                physicalOnsagerZeroFieldHeatTransportContext.EstablishedReciprocalTransportAt
                                                                                                    physicalOnsagerZeroFieldHeatTransportModel ∧
                                                                                                  physicalCasimirMagneticParityTransportContext.EstablishedReciprocalTransportAt
                                                                                                    physicalCasimirMagneticParityTransportModel := by
  have timeScope :=
    physical_reciprocal_regression_is_restricted_to_intermediate_observation_times
  have hallScope :=
    hall_antisymmetry_changes_transverse_response_without_entropy_production
  have onsagerNonvacuous := physical_onsager_zero_field_heat_model_is_nonvacuous
  have casimirNonvacuous := physical_casimir_magnetic_parity_model_is_nonvacuous
  have noIncorrectParity :
      ¬physicalCasimirWithIncorrectEvenParityModel.NonvacuousReciprocalTransportAt := by
    intro nonvacuous
    have violated :=
      nonvacuous.2.2.2.1
        .capacitiveTerminalCharge .inductiveCircuitCurrent
    norm_num [physicalCasimirWithIncorrectEvenParityModel,
      physicalCasimirWithIncorrectEvenParityContext,
      physicalCasimirMagneticParityTransportContext,
      physicalOnsagerZeroFieldHeatTransportContext,
      physicalReciprocalCoefficient,
      physicalReciprocalFieldReversal, TimeReversalParity.sign,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt] at violated
  have onsagerEstablished :
      physicalOnsagerZeroFieldHeatTransportContext
        |>.EstablishedReciprocalTransportAt
          physicalOnsagerZeroFieldHeatTransportModel := by
    exact ⟨⟨rfl, rfl⟩, onsagerNonvacuous⟩
  have casimirEstablished :
      physicalCasimirMagneticParityTransportContext
        |>.EstablishedReciprocalTransportAt
          physicalCasimirMagneticParityTransportModel := by
    exact ⟨⟨Or.inl rfl, rfl⟩, casimirNonvacuous⟩
  have noMissingControls :
      ¬physicalOnsagerWithoutIndependentRegressionModel.NonvacuousReciprocalTransportAt ∧
        ¬physicalOnsagerWithoutIntermediateObservationWindowModel.NonvacuousReciprocalTransportAt ∧
          ¬physicalOnsagerWithoutHeatCorrelationSymmetryModel.NonvacuousReciprocalTransportAt ∧
            ¬physicalOnsagerWithMagneticFieldModel.NonvacuousReciprocalTransportAt ∧
              ¬physicalOnsagerWithCoriolisRotationModel.NonvacuousReciprocalTransportAt ∧
                ¬physicalOnsagerWithCoincidentHeatVariablesModel.NonvacuousReciprocalTransportAt ∧
                  ¬physicalCasimirWithoutJointMagneticFieldReversalModel.NonvacuousReciprocalTransportAt ∧
                    ¬physicalCasimirWithoutIndependentRegressionModel.NonvacuousReciprocalTransportAt ∧
                      ¬physicalCasimirWithoutIntermediateObservationWindowModel.NonvacuousReciprocalTransportAt ∧
                        ¬physicalCasimirWithoutParityCorrelationModel.NonvacuousReciprocalTransportAt ∧
                          ¬physicalCasimirWithoutDistinctCapacitiveInductiveVariablesModel.NonvacuousReciprocalTransportAt := by
    simp [ReciprocalTransportCalculationModel.NonvacuousReciprocalTransportAt,
      ReciprocalTransportCalculationModel.DirectSetupAt,
      ReciprocalTransportCalculationModel.DirectRegressionAssumptionAt,
      physicalOnsagerWithoutIndependentRegressionModel,
      physicalOnsagerWithoutIndependentRegressionContext,
      physicalOnsagerWithoutIntermediateObservationWindowModel,
      physicalOnsagerWithoutIntermediateObservationWindowContext,
      physicalOnsagerWithoutHeatCorrelationSymmetryModel,
      physicalOnsagerWithoutHeatCorrelationSymmetryContext,
      physicalOnsagerWithMagneticFieldModel,
      physicalOnsagerWithMagneticFieldContext,
      physicalOnsagerWithCoriolisRotationModel,
      physicalOnsagerWithCoriolisRotationContext,
      physicalOnsagerWithCoincidentHeatVariablesModel,
      physicalOnsagerWithCoincidentHeatVariablesContext,
      physicalCasimirWithoutJointMagneticFieldReversalModel,
      physicalCasimirWithoutJointMagneticFieldReversalContext,
      physicalCasimirWithoutIndependentRegressionModel,
      physicalCasimirWithoutIndependentRegressionContext,
      physicalCasimirWithoutIntermediateObservationWindowModel,
      physicalCasimirWithoutIntermediateObservationWindowContext,
      physicalCasimirWithoutParityCorrelationModel,
      physicalCasimirWithoutParityCorrelationContext,
      physicalCasimirWithoutDistinctCapacitiveInductiveVariablesModel,
      physicalCasimirWithoutDistinctCapacitiveInductiveVariablesContext,
      physicalCasimirMagneticParityTransportContext,
      physicalOnsagerZeroFieldHeatTransportContext,
      physicalReciprocalRegressionValidity,
      physicalReciprocalSourceBridgeAt,
      physicalReciprocalOrdinarySameFieldReversalAt,
      physicalReciprocalJointFieldReversalAt,
      physicalReciprocalFieldReversal,
      ReciprocalTransportContext.selectedModel,
      ReciprocalTransportContext.calculationModelAt]
  obtain ⟨noOnsagerRegression, noOnsagerWindow, noOnsagerCorrelation,
      noOnsagerMagnetic, noOnsagerCoriolis, noOnsagerDistinctVariables,
      noCasimirJointReversal, noCasimirRegression, noCasimirWindow,
      noCasimirCorrelation, noCasimirDistinctVariables⟩ := noMissingControls
  have hallNondissipative :
      ∀ firstForce secondForce,
        physicalAntisymmetricHallEntropyContributionAt
          .positiveMagneticField firstForce secondForce = 0 :=
    hallScope.2.2.2.2.2.2
  simp only [timeScope.1, timeScope.2.1,
    noOnsagerRegression, noOnsagerWindow, noOnsagerCorrelation,
    noOnsagerMagnetic, noOnsagerCoriolis, noOnsagerDistinctVariables,
    noCasimirJointReversal, noCasimirRegression, noCasimirWindow,
    noCasimirCorrelation, noIncorrectParity, noCasimirDistinctVariables,
    hallScope.1, hallScope.2.1, hallScope.2.2.1, hallScope.2.2.2.1,
    hallNondissipative, onsagerEstablished, casimirEstablished,
    and_self, and_true, true_and]
  norm_num [physicalOnsagerZeroFieldHeatTransportModel,
    physicalOnsagerZeroFieldHeatTransportContext,
    physicalCasimirMagneticParityTransportModel,
    physicalCasimirMagneticParityTransportContext,
    physicalReciprocalFieldReversal,
    physicalReciprocalVariableParity,
    physicalReciprocalOrdinarySameFieldReversalAt,
    physicalReciprocalJointFieldReversalAt,
    physicalReciprocalScopeStatusAt,
    ReciprocalTransportContext.selectedModel,
    ReciprocalTransportContext.calculationModelAt,
    ReciprocalTransportCalculationModel.MatchesFieldReversalBoundaryAt,
    ReciprocalFieldReversalBoundaryReadout.HasNonzeroFieldGeometryAt,
    ReciprocalFieldReversalBoundaryReadout.HasSameFieldMicroscopicBalanceAt,
    ReciprocalFieldReversalBoundaryReadout.HasFieldPairedMicroscopicBalanceAt,
    ReciprocalFieldReversalBoundaryReadout.HasFieldReversedParityReciprocityAt,
    ReciprocalFieldReversalBoundaryReadout.HasSameFieldParityReciprocityAt,
    physicalCasimirMagneticReversalBoundaryReadout,
    physicalReciprocalCoefficient, TimeReversalParity.sign]
  simp
  constructor
  · rfl
  · change (5 : ℝ) ≠ 7
    norm_num

end Countermodels

end PhysicsLogic.Framework.ReciprocalTransport
