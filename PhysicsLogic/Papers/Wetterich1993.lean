import PhysicsLogic.Framework.ExactRegulatedScaleFlow
import PhysicsLogic.Paradigm.OrderedLimits
import PhysicsLogic.Paradigm.RenormalizationGroup
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Wetterich 1993

This module parses the argument of *Exact evolution equation for the effective
potential*.  The regulated functional construction, exact effective-action
flow, endpoint interpretation, exact potential projection, and qualified
truncation are kept as distinct logical routes.

Functional integration, Legendre-transform identities, Hessian inversion,
limit calculations, and projection to the potential equation remain explicit
paper-local hypotheses.  The checked Lean theorems preserve the paper's
important distinction between the exact infinite flow system and the useful
but not quantitatively error-controlled truncation. The original exact
equation itself is retained as a value-level trace relation with explicit
logarithmic-scale, regulator-derivative, inverse, trace, and differentiability
obligations; those paper-local conventions are not exported by the shared
scale-flow adapter.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Wetterich1993

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.RenormalizationGroup
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.OrderedLimits
open PhysicsLogic.Framework

universe u

structure WetterichTypes where
  Description : Type u
  Scale : Type u
  Regulator : Type u
  FlowEquation : Type u
  PotentialEquation : Type u
  Truncation : Type u
  Regime : Type u
  Observable : Type u
  Value : Type u
  Accuracy : Type u
  FormulaConfiguration : Type u
  FormulaKernel : Type u
  [formulaKernelRing : Ring FormulaKernel]

attribute [instance] WetterichTypes.formulaKernelRing

/--
Value-level content of the original paper's exact average-action equation.
The connected propagator and regulated Hessian belong to one unital,
possibly noncommutative operator algebra. Addition, composition, and inverse
use the mathematical operations of that algebra. No finite-dimensional or
bounded-operator hypothesis is imposed here. A mathematical realization must
provide a common calculation domain; Hessian, regulator-derivative, and trace
realizations remain explicit analytic obligations.
-/
structure ExactFlowFormulaReadout
    (Configuration Kernel : Type u) [Ring Kernel] where
  referenceConfiguration : Configuration
  scaleValueAt : Real -> Real
  averageActionValueAt : Real -> Configuration -> Real
  hessianKernelAt : Real -> Configuration -> Kernel
  regulatorKernelAt : Real -> Kernel
  regulatorScaleDerivativeKernelAt : Real -> Kernel
  connectedPropagatorKernelAt : Real -> Configuration -> Kernel
  traceValue : Kernel -> Real
  regulatorDerivativeRepresentsAt : Real -> Prop
  traceDefinedAt : Kernel -> Prop

namespace ExactFlowFormulaReadout

variable {Configuration Kernel : Type u} [Ring Kernel]

def FlowDerivativeDomainAt
    (readout : ExactFlowFormulaReadout Configuration Kernel) : Prop :=
  ∀ time configuration,
    DifferentiableAt Real
      (fun time' => readout.averageActionValueAt time' configuration)
      time

/--
The paper's variable `t` is logarithmic scale: a positive scale path
satisfies `d k / d t = k`. This keeps the `∂_t = k ∂_k` convention as
value-level content instead of a renamed predicate.
-/
def LogarithmicScaleDomainAt
    (readout : ExactFlowFormulaReadout Configuration Kernel) : Prop :=
  ∀ time,
    0 < readout.scaleValueAt time /\
      DifferentiableAt Real readout.scaleValueAt time /\
        deriv readout.scaleValueAt time = readout.scaleValueAt time

def regulatedHessianKernelAt
    (readout : ExactFlowFormulaReadout Configuration Kernel)
    (time : Real) (configuration : Configuration) : Kernel :=
  readout.hessianKernelAt time configuration + readout.regulatorKernelAt time

/-- The connected two-point function is the inverse of the same regulated Hessian. -/
def ConnectedInverseIdentityAt
    (readout : ExactFlowFormulaReadout Configuration Kernel)
    (time : Real) (configuration : Configuration) : Prop :=
  readout.connectedPropagatorKernelAt time configuration *
      readout.regulatedHessianKernelAt time configuration = 1 /\
    readout.regulatedHessianKernelAt time configuration *
      readout.connectedPropagatorKernelAt time configuration = 1

noncomputable def propagatorKernelAt
    (readout : ExactFlowFormulaReadout Configuration Kernel)
    (time : Real) (configuration : Configuration) : Kernel :=
  Ring.inverse (readout.regulatedHessianKernelAt time configuration)

noncomputable def tracedFlowKernelAt
    (readout : ExactFlowFormulaReadout Configuration Kernel)
    (time : Real) (configuration : Configuration) : Kernel :=
  readout.propagatorKernelAt time configuration *
    readout.regulatorScaleDerivativeKernelAt time

theorem connected_inverse_identities_make_the_regulated_hessian_invertible
    (readout : ExactFlowFormulaReadout Configuration Kernel)
    (time : Real) (configuration : Configuration)
    (inverse : readout.ConnectedInverseIdentityAt time configuration) :
    IsUnit (readout.regulatedHessianKernelAt time configuration) :=
  isUnit_iff_exists.mpr
    ⟨readout.connectedPropagatorKernelAt time configuration, inverse.2, inverse.1⟩

theorem the_actual_inverse_is_the_connected_propagator
    (readout : ExactFlowFormulaReadout Configuration Kernel)
    (time : Real) (configuration : Configuration)
    (inverse : readout.ConnectedInverseIdentityAt time configuration) :
    readout.propagatorKernelAt time configuration =
      readout.connectedPropagatorKernelAt time configuration := by
  have unit := readout.connected_inverse_identities_make_the_regulated_hessian_invertible
    time configuration inverse
  unfold propagatorKernelAt
  calc
    Ring.inverse (readout.regulatedHessianKernelAt time configuration) =
        Ring.inverse (readout.regulatedHessianKernelAt time configuration) * 1 := by simp
    _ = Ring.inverse (readout.regulatedHessianKernelAt time configuration) *
        (readout.regulatedHessianKernelAt time configuration *
          readout.connectedPropagatorKernelAt time configuration) := by rw [inverse.2]
    _ = (Ring.inverse (readout.regulatedHessianKernelAt time configuration) *
        readout.regulatedHessianKernelAt time configuration) *
          readout.connectedPropagatorKernelAt time configuration := by rw [mul_assoc]
    _ = readout.connectedPropagatorKernelAt time configuration := by
      rw [Ring.inverse_mul_cancel _ unit, one_mul]

/--
The fixed-field scale derivative after the quadratic cutoff subtraction,
before identifying the connected propagator with the Hessian inverse.
Author TeX lines 213-231 supply this calculation as a separate input.
-/
def ConnectedTraceEvolutionEquationAt
    (readout : ExactFlowFormulaReadout Configuration Kernel) : Prop :=
  readout.LogarithmicScaleDomainAt /\
    readout.FlowDerivativeDomainAt /\
      forall time configuration,
        readout.regulatorDerivativeRepresentsAt time /\
          readout.traceDefinedAt
              (readout.connectedPropagatorKernelAt time configuration *
                readout.regulatorScaleDerivativeKernelAt time) /\
            deriv (fun next => readout.averageActionValueAt next configuration) time =
              (1 / 2 : Real) * readout.traceValue
                (readout.connectedPropagatorKernelAt time configuration *
                  readout.regulatorScaleDerivativeKernelAt time)

def ExactFlowDomainAt
    (readout : ExactFlowFormulaReadout Configuration Kernel) : Prop :=
  readout.LogarithmicScaleDomainAt /\
    readout.FlowDerivativeDomainAt /\
      forall time configuration,
        readout.regulatorDerivativeRepresentsAt time /\
          IsUnit (readout.regulatedHessianKernelAt time configuration) /\
            readout.ConnectedInverseIdentityAt time configuration /\
              readout.traceDefinedAt (readout.tracedFlowKernelAt time configuration)

/--
Original author-TeX equation (2), label `eqn:wetterich`:
`∂_t Γ_k[φ] = 1/2 Tr[(Γ_k^(2)[φ] + R_k)^(-1) ∂_t R_k]`.
The parameter `time` represents the paper's logarithmic scale variable
`t`, for which `∂_t = k ∂_k`.
-/
def FlowTraceIdentityAt
    (readout : ExactFlowFormulaReadout Configuration Kernel) : Prop :=
  forall time configuration,
    deriv (fun next => readout.averageActionValueAt next configuration) time =
      (1 / 2 : Real) * readout.traceValue (readout.tracedFlowKernelAt time configuration)

/-- The printed identity is a physical flow equation only on its explicit calculation domain. -/
def ExactEvolutionEquationAt
    (readout : ExactFlowFormulaReadout Configuration Kernel) : Prop :=
  readout.ExactFlowDomainAt /\ readout.FlowTraceIdentityAt

theorem connected_trace_calculation_and_inverse_identities_give_exact_flow
    (readout : ExactFlowFormulaReadout Configuration Kernel)
    (calculation : readout.ConnectedTraceEvolutionEquationAt)
    (inverse : forall time configuration,
      readout.ConnectedInverseIdentityAt time configuration) :
    readout.ExactEvolutionEquationAt := by
  refine ⟨⟨calculation.1, calculation.2.1, ?_⟩, ?_⟩
  · intro time configuration
    have source := calculation.2.2 time configuration
    have same := readout.the_actual_inverse_is_the_connected_propagator
      time configuration (inverse time configuration)
    refine ⟨source.1,
      readout.connected_inverse_identities_make_the_regulated_hessian_invertible
        time configuration (inverse time configuration),
      inverse time configuration, ?_⟩
    simpa only [tracedFlowKernelAt, same] using source.2.1
  · intro time configuration
    have same := readout.the_actual_inverse_is_the_connected_propagator
      time configuration (inverse time configuration)
    simpa only [tracedFlowKernelAt, same] using (calculation.2.2 time configuration).2.2

theorem exact_flow_retains_the_connected_inverse_identity
    (readout : ExactFlowFormulaReadout Configuration Kernel)
    (flow : readout.ExactEvolutionEquationAt)
    (time : Real) (configuration : Configuration) :
    readout.ConnectedInverseIdentityAt time configuration :=
  (flow.1.2.2 time configuration).2.2.1

theorem exact_flow_uses_a_genuine_two_sided_inverse
    (readout : ExactFlowFormulaReadout Configuration Kernel)
    (flow : readout.ExactEvolutionEquationAt)
    (time : Real) (configuration : Configuration) :
    readout.propagatorKernelAt time configuration *
        readout.regulatedHessianKernelAt time configuration = 1 /\
      readout.regulatedHessianKernelAt time configuration *
        readout.propagatorKernelAt time configuration = 1 := by
  have unit := (flow.1.2.2 time configuration).2.1
  exact ⟨Ring.inverse_mul_cancel _ unit, Ring.mul_inverse_cancel _ unit⟩

namespace Countermodels

/--
The logarithmic-scale convention, differentiable average action, represented
regulator derivative, defined inverse, and finite trace do not by themselves
supply the exact average-action flow equality.
-/
def NamedExactFlowOutputAt
    (readout : ExactFlowFormulaReadout Configuration Kernel) : Prop :=
  readout.ExactFlowDomainAt

noncomputable def wrongNamedOutput :
    ExactFlowFormulaReadout Real Real where
  referenceConfiguration := 0
  scaleValueAt := fun time => Real.exp time
  averageActionValueAt := fun _ field => field ^ 2 / 2
  hessianKernelAt := fun _ _ => 1
  regulatorKernelAt := Real.exp
  regulatorScaleDerivativeKernelAt := Real.exp
  connectedPropagatorKernelAt := fun time _ => (1 + Real.exp time)⁻¹
  traceValue := id
  regulatorDerivativeRepresentsAt := fun time => HasDerivAt Real.exp (Real.exp time) time
  traceDefinedAt := fun _ => True

theorem named_exact_flow_output_does_not_supply_equation_two :
    NamedExactFlowOutputAt wrongNamedOutput /\
      ¬wrongNamedOutput.ExactEvolutionEquationAt := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro time
      exact ⟨Real.exp_pos time,
        (Real.hasDerivAt_exp time).differentiableAt,
        (Real.hasDerivAt_exp time).deriv⟩
    · intro time configuration
      fun_prop
    · intro time configuration
      have positive : 0 < 1 + Real.exp time := by positivity
      have nonzero := ne_of_gt positive
      refine ⟨Real.hasDerivAt_exp time, ?_, ?_, trivial⟩
      · exact isUnit_iff_ne_zero.mpr (by simpa [regulatedHessianKernelAt, wrongNamedOutput] using nonzero)
      · simp [ConnectedInverseIdentityAt, regulatedHessianKernelAt, wrongNamedOutput, nonzero]
  intro formula
  have equation := formula.2 (0 : Real) (0 : Real)
  simp only [wrongNamedOutput,
    tracedFlowKernelAt, propagatorKernelAt, regulatedHessianKernelAt,
    Ring.inverse_eq_inv] at equation
  norm_num at equation

/-- Explicit quadratic controls, not a construction of the continuum functional integral. -/
noncomputable def gaussianControl (mass : Real) : ExactFlowFormulaReadout Real Real :=
  { wrongNamedOutput with
    averageActionValueAt := fun time field =>
      mass * field ^ 2 / 2 + Real.log (mass + Real.exp time) / 2
    hessianKernelAt := fun _ _ => mass
    connectedPropagatorKernelAt := fun time _ => (mass + Real.exp time)⁻¹ }

noncomputable def gaussianGeneratingValueAt (mass time source : Real) : Real :=
  source ^ 2 / (2 * (mass + Real.exp time)) - Real.log (mass + Real.exp time) / 2

noncomputable def gaussianSourceAt (mass time field : Real) : Real :=
  (mass + Real.exp time) * field

theorem gaussian_control_has_the_actual_field_gradient (mass time field : Real) :
    HasDerivAt ((gaussianControl mass).averageActionValueAt time) (mass * field) field := by
  have calculation := ((((hasDerivAt_id field).pow 2).const_mul mass).div_const 2)
    |>.add_const (Real.log (mass + Real.exp time) / 2)
  convert calculation using 1
  norm_num
  ring

theorem gaussian_control_retains_the_actual_hessian (mass time field : Real) :
    (gaussianControl mass).hessianKernelAt time field =
      deriv (deriv ((gaussianControl mass).averageActionValueAt time)) field := by
  have gradient : deriv ((gaussianControl mass).averageActionValueAt time) =
      fun value => mass * value :=
    funext fun value => (gaussian_control_has_the_actual_field_gradient mass time value).deriv
  rw [gradient]
  simpa [gaussianControl] using ((hasDerivAt_id field).const_mul mass).deriv.symm

theorem gaussian_generating_function_has_the_actual_mean (mass time source : Real) :
    HasDerivAt (gaussianGeneratingValueAt mass time)
      (source / (mass + Real.exp time)) source := by
  have calculation := (((hasDerivAt_id source).pow 2).div_const (2 * (mass + Real.exp time)))
    |>.sub_const (Real.log (mass + Real.exp time) / 2)
  convert calculation using 1
  norm_num [div_eq_mul_inv, mul_inv_rev]
  ring

theorem gaussian_control_retains_the_connected_generating_hessian
    (mass time source : Real) (field : Real) :
    (gaussianControl mass).connectedPropagatorKernelAt time field =
      deriv (deriv (gaussianGeneratingValueAt mass time)) source := by
  have gradient : deriv (gaussianGeneratingValueAt mass time) =
      fun value => value / (mass + Real.exp time) :=
    funext fun value => (gaussian_generating_function_has_the_actual_mean mass time value).deriv
  rw [gradient]
  simp [gaussianControl]

theorem gaussian_source_choice_returns_the_selected_average_field
    (mass : Real) (nonnegative : 0 <= mass) (time field : Real) :
    deriv (gaussianGeneratingValueAt mass time) (gaussianSourceAt mass time field) = field := by
  rw [(gaussian_generating_function_has_the_actual_mean mass time _).deriv]
  have positive : 0 < mass + Real.exp time := add_pos_of_nonneg_of_pos nonnegative (Real.exp_pos time)
  simp [gaussianSourceAt, ne_of_gt positive]

theorem gaussian_legendre_subtraction_recovers_the_selected_average_action
    (mass : Real) (nonnegative : 0 <= mass) (time field : Real) :
    gaussianSourceAt mass time field * field -
        gaussianGeneratingValueAt mass time (gaussianSourceAt mass time field) -
          Real.exp time * field ^ 2 / 2 =
      (gaussianControl mass).averageActionValueAt time field := by
  have positive : 0 < mass + Real.exp time := add_pos_of_nonneg_of_pos nonnegative (Real.exp_pos time)
  dsimp [gaussianSourceAt, gaussianGeneratingValueAt, gaussianControl]
  field_simp [ne_of_gt positive]
  ring

theorem gaussian_control_has_the_actual_scale_derivative
    (mass : Real) (nonnegative : 0 <= mass) (time field : Real) :
    HasDerivAt (fun next => (gaussianControl mass).averageActionValueAt next field)
      ((1 / 2 : Real) * ((mass + Real.exp time)⁻¹ * Real.exp time)) time := by
  have positive : 0 < mass + Real.exp time := add_pos_of_nonneg_of_pos nonnegative (Real.exp_pos time)
  have calculation := (((Real.hasDerivAt_exp time).const_add mass).log (ne_of_gt positive)).div_const 2
    |>.const_add (mass * field ^ 2 / 2)
  convert calculation using 1
  ring

theorem gaussian_control_has_actual_connected_inverse_identities
    (mass : Real) (nonnegative : 0 <= mass) (time field : Real) :
    (gaussianControl mass).ConnectedInverseIdentityAt time field := by
  have positive : 0 < mass + Real.exp time := add_pos_of_nonneg_of_pos nonnegative (Real.exp_pos time)
  simp [ConnectedInverseIdentityAt, regulatedHessianKernelAt, gaussianControl,
    wrongNamedOutput, ne_of_gt positive]

theorem gaussian_control_has_the_connected_trace_calculation
    (mass : Real) (nonnegative : 0 <= mass) :
    (gaussianControl mass).ConnectedTraceEvolutionEquationAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro time
    exact ⟨Real.exp_pos time, (Real.hasDerivAt_exp time).differentiableAt,
      (Real.hasDerivAt_exp time).deriv⟩
  · intro time field
    exact (gaussian_control_has_the_actual_scale_derivative mass nonnegative time field).differentiableAt
  · intro time field
    exact ⟨Real.hasDerivAt_exp time, trivial,
      (gaussian_control_has_the_actual_scale_derivative mass nonnegative time field).deriv⟩

theorem the_inverse_substitution_derives_the_quadratic_control_flow
    (mass : Real) (nonnegative : 0 <= mass) :
    (gaussianControl mass).ExactEvolutionEquationAt :=
  (gaussianControl mass).connected_trace_calculation_and_inverse_identities_give_exact_flow
    (gaussian_control_has_the_connected_trace_calculation mass nonnegative)
    (gaussian_control_has_actual_connected_inverse_identities mass nonnegative)

/-- A correct trace equality with a false connected-propagator interpretation. -/
noncomputable def zeroConnectedControl : ExactFlowFormulaReadout Real Real :=
  { gaussianControl 0 with
    averageActionValueAt := fun _ _ => 0
    connectedPropagatorKernelAt := fun _ _ => 0 }

theorem a_connected_trace_equality_does_not_supply_the_inverse_identity :
    zeroConnectedControl.ConnectedTraceEvolutionEquationAt /\
      Not (zeroConnectedControl.ConnectedInverseIdentityAt 0 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro time
    exact ⟨Real.exp_pos time, (Real.hasDerivAt_exp time).differentiableAt,
      (Real.hasDerivAt_exp time).deriv⟩
  · intro time field
    exact (hasDerivAt_const time (0 : Real)).differentiableAt
  · intro time field
    refine ⟨Real.hasDerivAt_exp time, trivial, ?_⟩
    simp [zeroConnectedControl, gaussianControl, wrongNamedOutput]
  · norm_num [ConnectedInverseIdentityAt, regulatedHessianKernelAt,
      zeroConnectedControl, gaussianControl, wrongNamedOutput]

theorem a_connected_trace_equality_does_not_supply_the_exact_flow :
    zeroConnectedControl.ConnectedTraceEvolutionEquationAt /\
      Not zeroConnectedControl.ExactEvolutionEquationAt := by
  refine ⟨a_connected_trace_equality_does_not_supply_the_inverse_identity.1, ?_⟩
  intro flow
  exact a_connected_trace_equality_does_not_supply_the_inverse_identity.2
    (zeroConnectedControl.exact_flow_retains_the_connected_inverse_identity flow 0 0)

/-- An unregulated zero mode, outside the invertible-Hessian domain. -/
noncomputable def singularHessianControl : ExactFlowFormulaReadout Real Real :=
  { zeroConnectedControl with
    regulatorKernelAt := fun _ => 0
    regulatorScaleDerivativeKernelAt := fun _ => 0
    regulatorDerivativeRepresentsAt := fun time =>
      HasDerivAt (fun _ : Real => (0 : Real)) 0 time }

theorem a_totalized_inverse_trace_identity_does_not_supply_an_admissible_flow :
    singularHessianControl.FlowTraceIdentityAt /\
      Not singularHessianControl.ExactEvolutionEquationAt := by
  refine ⟨?_, ?_⟩
  · intro time field
    simp [singularHessianControl, zeroConnectedControl, gaussianControl,
      wrongNamedOutput, tracedFlowKernelAt, propagatorKernelAt,
      regulatedHessianKernelAt]
  · intro flow
    have invertible := (flow.1.2.2 0 0).2.1
    norm_num [regulatedHessianKernelAt, singularHessianControl,
      zeroConnectedControl, gaussianControl, wrongNamedOutput] at invertible

end Countermodels

end ExactFlowFormulaReadout

inductive RegulatorShape where
  | preferred
  | sharper
  | softer
deriving DecidableEq, Repr

inductive RegulatorLimitOperation where
  | zeroMomentum
  | infraredScale
deriving DecidableEq, Repr

/-- Divergence is a different physical outcome from a finite zero limit. -/
inductive RegulatorLimitOutcome where
  | finite (value : Real)
  | divergent

noncomputable def RegulatorLimitOutcome.toEReal : RegulatorLimitOutcome -> EReal
  | .finite value => (value : EReal)
  | .divergent => ⊤

theorem extended_values_distinguish_finite_and_divergent_outcomes :
    Function.Injective RegulatorLimitOutcome.toEReal := by
  intro first second same
  cases first <;> cases second <;> simp_all [RegulatorLimitOutcome.toEReal]

/--
The original source's shape family retains distinct beta values, its positive
scale and momentum domain, separate masslike and sharper asymptotic
expressions, source candidates, and the wavefunction normalization. Established
outcomes are computed from this same inverse-propagator family; they are not
independently assigned fields.
-/
structure RegulatorShapeFormulaReadout where
  shapeBetaValueAt : RegulatorShape → Real
  shapeAValue : Real
  selectedScaleValue : Real
  firstPositiveMomentumSquaredValue : Real
  secondPositiveMomentumSquaredValue : Real
  profileValueAt : Real → Real → Real → Real → Real
  inverseAveragePropagatorValueAt : Real → Real → Real → Real → Real
  preferredLeadingInverseAt : Real → Real → Real
  sharperLeadingInverseAt : Real → Real → Real
  orderedOutcomeCandidateAt :
    RegulatorShape → RegulatorLimitOperation → RegulatorLimitOperation →
      RegulatorLimitOutcome → Prop
  wavefunctionRenormalizationAt : Real -> Real

namespace RegulatorShapeFormulaReadout

/-- Original inverse-average-propagator profile, journal p. 91. -/
noncomputable def sourceProfileAt
    (shapeBeta shapeA scale momentumSquared : Real) : Real :=
  Real.exp
    (-(shapeA * Real.rpow (momentumSquared / scale ^ 2) shapeBeta))

/-- `P(q) = q^2 / (1 - f_k(q)^2)` on the positive physical domain. -/
noncomputable def sourceInverseAveragePropagatorAt
    (shapeBeta shapeA scale momentumSquared : Real) : Real :=
  momentumSquared /
    (1 - sourceProfileAt shapeBeta shapeA scale momentumSquared ^ 2)

end RegulatorShapeFormulaReadout

namespace ActualRegulatorLimits

open Filter Topology RegulatorShapeFormulaReadout
open PhysicsLogic.Paradigm.OrderedLimits

noncomputable section

def positiveZero : Filter Real := nhdsWithin 0 (Set.Ioi 0)

def exponentialDenominator (argument : Real) : Real := 1 - Real.exp (-argument)

def exponentialNormalizer (argument : Real) : Real := argument / exponentialDenominator argument

theorem a_positive_argument_has_a_positive_exponential_denominator
    (argument : Real) (positive : 0 < argument) : 0 < exponentialDenominator argument := by
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos positive))

set_option backward.isDefEq.respectTransparency false in
theorem the_exponential_denominator_has_derivative_one_at_zero :
    HasDerivAt exponentialDenominator 1 0 := by
  convert ((hasDerivAt_id (0 : Real)).neg.exp).const_sub 1 using 1
  norm_num [exponentialDenominator]

theorem the_exponential_denominator_has_its_actual_small_argument_slope :
    Tendsto (fun argument => exponentialDenominator argument / argument) positiveZero (nhds 1) := by
  simpa only [zero_add, exponentialDenominator, neg_zero, Real.exp_zero, sub_self,
    sub_zero, smul_eq_mul, inv_mul_eq_div] using
      the_exponential_denominator_has_derivative_one_at_zero.tendsto_slope_zero_right

set_option backward.isDefEq.respectTransparency false in
theorem the_exponential_normalizer_tends_to_one :
    Tendsto exponentialNormalizer positiveZero (nhds 1) := by
  have inverse := the_exponential_denominator_has_its_actual_small_argument_slope.inv₀ (by norm_num : (1 : Real) ≠ 0)
  simpa only [exponentialNormalizer, inv_div, inv_one] using inverse

theorem the_half_a_source_inverse_has_the_actual_exponential_denominator
    (shape scale momentumSquared : Real) :
    sourceInverseAveragePropagatorAt shape (1 / 2) scale momentumSquared =
      momentumSquared / exponentialDenominator ((momentumSquared / scale ^ 2) ^ shape) := by
  unfold sourceInverseAveragePropagatorAt sourceProfileAt exponentialDenominator
  rw [← Real.exp_nat_mul]
  congr 3
  norm_num
  ring

theorem a_positive_scaled_momentum_approaches_zero (scale : Real) (positive : 0 < scale) :
    Tendsto (fun momentumSquared : Real => momentumSquared / scale ^ 2) positiveZero positiveZero := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [zero_div] using (tendsto_id.mono_left
      (show positiveZero ≤ nhds (0 : Real) from nhdsWithin_le_nhds)).div_const (scale ^ 2)
  · filter_upwards [self_mem_nhdsWithin] with momentumSquared h
    exact div_pos h (pow_pos positive 2)

theorem the_preferred_inverse_is_the_actual_scaled_normalizer
    (scale momentumSquared : Real) (scalePositive : 0 < scale) (momentumPositive : 0 < momentumSquared) :
    sourceInverseAveragePropagatorAt 1 (1 / 2) scale momentumSquared =
      scale ^ 2 * exponentialNormalizer (momentumSquared / scale ^ 2) := by
  rw [the_half_a_source_inverse_has_the_actual_exponential_denominator, Real.rpow_one]
  have denominator := a_positive_argument_has_a_positive_exponential_denominator
    (momentumSquared / scale ^ 2) (div_pos momentumPositive (pow_pos scalePositive 2))
  unfold exponentialNormalizer
  field_simp [scalePositive.ne', denominator.ne']

theorem the_preferred_inverse_has_zero_momentum_limit_scale_squared
    (scale : Real) (positive : 0 < scale) :
    Tendsto (sourceInverseAveragePropagatorAt 1 (1 / 2) scale) positiveZero (nhds (scale ^ 2)) := by
  have normalizer := the_exponential_normalizer_tends_to_one.comp
    (a_positive_scaled_momentum_approaches_zero scale positive)
  have limit := normalizer.const_mul (scale ^ 2)
  simp only [mul_one] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with momentumSquared h
  exact (the_preferred_inverse_is_the_actual_scaled_normalizer scale momentumSquared positive h).symm

theorem the_sharper_inverse_has_its_actual_singular_factor
    (scale momentumSquared : Real) (scalePositive : 0 < scale) (momentumPositive : 0 < momentumSquared) :
    momentumSquared * sourceInverseAveragePropagatorAt 2 (1 / 2) scale momentumSquared =
      scale ^ 4 * exponentialNormalizer ((momentumSquared / scale ^ 2) ^ 2) := by
  rw [the_half_a_source_inverse_has_the_actual_exponential_denominator, Real.rpow_two]
  have denominator := a_positive_argument_has_a_positive_exponential_denominator
    ((momentumSquared / scale ^ 2) ^ 2) (pow_pos (div_pos momentumPositive (pow_pos scalePositive 2)) 2)
  unfold exponentialNormalizer
  field_simp [scalePositive.ne', denominator.ne']

theorem the_sharper_inverse_has_the_actual_inverse_momentum_asymptotic
    (scale : Real) (positive : 0 < scale) :
    Tendsto (fun momentumSquared => momentumSquared * sourceInverseAveragePropagatorAt 2 (1 / 2) scale momentumSquared)
      positiveZero (nhds (scale ^ 4)) := by
  have argument : Tendsto (fun momentumSquared : Real => (momentumSquared / scale ^ 2) ^ 2)
      positiveZero positiveZero := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_pow (by decide : (2 : Nat) ≠ 0)] using
        ((a_positive_scaled_momentum_approaches_zero scale positive).mono_right nhdsWithin_le_nhds).pow 2
    · filter_upwards [self_mem_nhdsWithin] with momentumSquared h
      exact pow_pos (div_pos h (pow_pos positive 2)) 2
  have limit := (the_exponential_normalizer_tends_to_one.comp argument).const_mul (scale ^ 4)
  simp only [mul_one] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with momentumSquared h
  exact (the_sharper_inverse_has_its_actual_singular_factor scale momentumSquared positive h).symm

theorem the_sharper_inverse_diverges_at_zero_momentum
    (scale : Real) (positive : 0 < scale) :
    Tendsto (sourceInverseAveragePropagatorAt 2 (1 / 2) scale) positiveZero atTop := by
  have limit := tendsto_inv_nhdsGT_zero.atTop_mul_pos (pow_pos positive 4)
    (the_sharper_inverse_has_the_actual_inverse_momentum_asymptotic scale positive)
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with momentumSquared h
  change 0 < momentumSquared at h
  field_simp [h.ne']

theorem a_fixed_positive_momentum_outgrows_a_vanishing_scale
    (momentumSquared : Real) (positive : 0 < momentumSquared) :
    Tendsto (fun scale : Real => momentumSquared / scale ^ 2) positiveZero atTop := by
  have grows : Tendsto (fun scale : Real => (scale⁻¹) ^ 2) positiveZero atTop :=
    (tendsto_pow_atTop (by decide : (2 : Nat) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  simpa only [inv_pow, ← div_eq_mul_inv] using grows.const_mul_atTop positive

theorem every_positive_shape_has_the_unregulated_fixed_momentum_limit
    (shape momentumSquared : Real) (shapePositive : 0 < shape) (momentumPositive : 0 < momentumSquared) :
    Tendsto (fun scale => sourceInverseAveragePropagatorAt shape (1 / 2) scale momentumSquared)
      positiveZero (nhds momentumSquared) := by
  have argument := (tendsto_rpow_atTop shapePositive).comp
    (a_fixed_positive_momentum_outgrows_a_vanishing_scale momentumSquared momentumPositive)
  have exponential := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp argument)
  have ratio : Tendsto (fun scale : Real => momentumSquared /
      (1 - Real.exp (-((momentumSquared / scale ^ 2) ^ shape)))) positiveZero (nhds (momentumSquared / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub exponential) (by norm_num)
  simpa only [sub_zero, div_one] using ratio.congr (fun scale =>
    (the_half_a_source_inverse_has_the_actual_exponential_denominator shape scale momentumSquared).symm)

theorem the_softer_inverse_has_the_actual_square_root_factor
    (scale momentumSquared : Real) (scalePositive : 0 < scale) (momentumPositive : 0 < momentumSquared) :
    sourceInverseAveragePropagatorAt (1 / 2) (1 / 2) scale momentumSquared =
      (scale ^ 2 * Real.sqrt (momentumSquared / scale ^ 2)) *
        exponentialNormalizer (Real.sqrt (momentumSquared / scale ^ 2)) := by
  rw [the_half_a_source_inverse_has_the_actual_exponential_denominator, ← Real.sqrt_eq_rpow]
  have argument := div_pos momentumPositive (pow_pos scalePositive 2)
  have rootPositive := Real.sqrt_pos.mpr argument
  have square := Real.sq_sqrt argument.le
  have denominator := a_positive_argument_has_a_positive_exponential_denominator _ rootPositive
  unfold exponentialNormalizer
  field_simp [denominator.ne']
  rw [square]
  field_simp [scalePositive.ne']

theorem the_softer_inverse_has_zero_zero_momentum_limit
    (scale : Real) (positive : 0 < scale) :
    Tendsto (sourceInverseAveragePropagatorAt (1 / 2) (1 / 2) scale) positiveZero (nhds 0) := by
  have scaled := a_positive_scaled_momentum_approaches_zero scale positive
  have root : Tendsto (fun momentumSquared : Real => Real.sqrt (momentumSquared / scale ^ 2))
      positiveZero positiveZero := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp
        (scaled.mono_right nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with momentumSquared h
      exact Real.sqrt_pos.mpr (div_pos h (pow_pos positive 2))
  have factor := (root.mono_right nhdsWithin_le_nhds).const_mul (scale ^ 2)
  have limit := factor.mul (the_exponential_normalizer_tends_to_one.comp root)
  simp only [mul_zero, zero_mul] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with momentumSquared h
  exact (the_softer_inverse_has_the_actual_square_root_factor scale momentumSquared positive h).symm

set_option backward.isDefEq.respectTransparency false in
theorem the_exponential_denominator_has_its_actual_derivative (argument : Real) :
    HasDerivAt exponentialDenominator (Real.exp (-argument)) argument := by
  convert ((hasDerivAt_id argument).neg.exp).const_sub 1 using 1
  simp

theorem the_normalizer_has_the_actual_half_linear_correction :
    Tendsto (fun argument => (exponentialNormalizer argument - 1) / argument)
      positiveZero (nhds (1 / 2)) := by
  have identity : Tendsto (fun argument : Real => argument) positiveZero (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have exponential : Tendsto (fun argument : Real => Real.exp (-argument)) positiveZero (nhds 1) := by
    simpa only [neg_zero, Real.exp_zero] using (Real.continuous_exp.tendsto (-(0 : Real))).comp identity.neg
  have denominator : Tendsto exponentialDenominator positiveZero (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds.sub exponential :
      Tendsto (fun argument : Real => 1 - Real.exp (-argument)) positiveZero (nhds (1 - 1)))
  have ratio : Tendsto (fun argument =>
      (exponentialDenominator argument / argument) /
        (exponentialDenominator argument / argument + Real.exp (-argument)))
      positiveZero (nhds (1 / 2)) := by
    convert the_exponential_denominator_has_its_actual_small_argument_slope.div
      (the_exponential_denominator_has_its_actual_small_argument_slope.add exponential)
      (by norm_num : (1 : Real) + 1 ≠ 0) using 1
    norm_num
  have derivativeRatio : Tendsto (fun argument => exponentialDenominator argument /
      (exponentialDenominator argument + argument * Real.exp (-argument)))
      positiveZero (nhds (1 / 2)) := by
    apply ratio.congr'
    filter_upwards [self_mem_nhdsWithin] with argument positive
    change 0 < argument at positive
    have dpos := a_positive_argument_has_a_positive_exponential_denominator argument positive
    have first : 0 < exponentialDenominator argument / argument + Real.exp (-argument) := by positivity
    have second : 0 < exponentialDenominator argument + argument * Real.exp (-argument) := by positivity
    field_simp [positive.ne', first.ne', second.ne']
  have derivativeNumerator : ∀ᶠ argument in positiveZero,
      HasDerivAt (fun argument => argument - exponentialDenominator argument)
        (exponentialDenominator argument) argument := by
    apply Filter.Eventually.of_forall
    intro argument
    simpa only [exponentialDenominator] using
      (hasDerivAt_id argument).sub (the_exponential_denominator_has_its_actual_derivative argument)
  have derivativeDenominator : ∀ᶠ argument in positiveZero,
      HasDerivAt (fun argument => argument * exponentialDenominator argument)
        (exponentialDenominator argument + argument * Real.exp (-argument)) argument := by
    apply Filter.Eventually.of_forall
    intro argument
    simpa only [one_mul] using
      (hasDerivAt_id argument).mul (the_exponential_denominator_has_its_actual_derivative argument)
  have nonzero : ∀ᶠ argument in positiveZero,
      exponentialDenominator argument + argument * Real.exp (-argument) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with argument positive
    change 0 < argument at positive
    exact (add_pos (a_positive_argument_has_a_positive_exponential_denominator argument positive)
      (mul_pos positive (Real.exp_pos _))).ne'
  have numeratorZero : Tendsto (fun argument => argument - exponentialDenominator argument) positiveZero (nhds 0) := by
    simpa only [sub_zero] using identity.sub denominator
  have denominatorZero : Tendsto (fun argument => argument * exponentialDenominator argument) positiveZero (nhds 0) := by
    simpa only [mul_zero] using identity.mul denominator
  have calculation := HasDerivAt.lhopital_zero_nhdsGT derivativeNumerator derivativeDenominator
    nonzero numeratorZero denominatorZero derivativeRatio
  apply calculation.congr'
  filter_upwards [self_mem_nhdsWithin] with argument positive
  change 0 < argument at positive
  have denominatorPositive := a_positive_argument_has_a_positive_exponential_denominator argument positive
  unfold exponentialNormalizer
  field_simp [positive.ne', denominatorPositive.ne']

theorem the_preferred_source_inverse_has_its_actual_half_momentum_coefficient
    (scale : Real) (positive : 0 < scale) :
    Tendsto (fun momentumSquared =>
      (sourceInverseAveragePropagatorAt 1 (1 / 2) scale momentumSquared - scale ^ 2) / momentumSquared)
      positiveZero (nhds (1 / 2)) := by
  have calculation := the_normalizer_has_the_actual_half_linear_correction.comp
    (a_positive_scaled_momentum_approaches_zero scale positive)
  apply calculation.congr'
  filter_upwards [self_mem_nhdsWithin] with momentumSquared momentumPositive
  change 0 < momentumSquared at momentumPositive
  dsimp only [Function.comp_def]
  rw [the_preferred_inverse_is_the_actual_scaled_normalizer scale momentumSquared positive momentumPositive]
  field_simp [positive.ne', momentumPositive.ne']

theorem the_preferred_leading_expression_has_a_remainder_smaller_than_momentum_squared
    (scale : Real) (positive : 0 < scale) :
    Tendsto (fun momentumSquared =>
      (sourceInverseAveragePropagatorAt 1 (1 / 2) scale momentumSquared -
        (scale ^ 2 + (1 / 2 : Real) * momentumSquared)) / momentumSquared)
      positiveZero (nhds 0) := by
  have calculation := (the_preferred_source_inverse_has_its_actual_half_momentum_coefficient scale positive).sub_const (1 / 2)
  simp only [sub_self] at calculation
  apply calculation.congr'
  filter_upwards [self_mem_nhdsWithin] with momentumSquared momentumPositive
  change 0 < momentumSquared at momentumPositive
  field_simp [momentumPositive.ne']
  ring

/-- The source regulator is the inverse average propagator minus the kinetic term, times Z. -/
def sourceRegulatorAt (shape : Real) (wavefunction : Real -> Real)
    (scale momentumSquared : Real) : Real :=
  wavefunction momentumSquared *
    (sourceInverseAveragePropagatorAt shape (1 / 2) scale momentumSquared - momentumSquared)

theorem the_actual_regulator_retains_the_original_exponential_ratio
    (shape : Real) (wavefunction : Real -> Real) (scale momentumSquared : Real)
    (scalePositive : 0 < scale) (momentumPositive : 0 < momentumSquared) :
    sourceRegulatorAt shape wavefunction scale momentumSquared =
      wavefunction momentumSquared * momentumSquared *
        Real.exp (-((momentumSquared / scale ^ 2) ^ shape)) /
          exponentialDenominator ((momentumSquared / scale ^ 2) ^ shape) := by
  have positive := Real.rpow_pos_of_pos (div_pos momentumPositive (pow_pos scalePositive 2)) shape
  have denominator := a_positive_argument_has_a_positive_exponential_denominator _ positive
  unfold sourceRegulatorAt
  rw [the_half_a_source_inverse_has_the_actual_exponential_denominator]
  field_simp [denominator.ne']
  unfold exponentialDenominator
  ring

theorem the_actual_regulator_is_positive_at_nonzero_momentum
    (shape : Real) (wavefunction : Real -> Real) (scale momentumSquared : Real)
    (scalePositive : 0 < scale) (momentumPositive : 0 < momentumSquared)
    (wavefunctionPositive : 0 < wavefunction momentumSquared) :
    0 < sourceRegulatorAt shape wavefunction scale momentumSquared := by
  rw [the_actual_regulator_retains_the_original_exponential_ratio shape wavefunction scale momentumSquared
    scalePositive momentumPositive]
  exact div_pos (mul_pos (mul_pos wavefunctionPositive momentumPositive) (Real.exp_pos _))
    (a_positive_argument_has_a_positive_exponential_denominator _
      (Real.rpow_pos_of_pos (div_pos momentumPositive (pow_pos scalePositive 2)) shape))

theorem finite_wavefunction_normalization_preserves_the_softer_zero_mode_limit
    (wavefunction : Real -> Real) (normalization scale : Real)
    (finite : Tendsto wavefunction positiveZero (nhds normalization)) (positive : 0 < scale) :
    Tendsto (sourceRegulatorAt (1 / 2) wavefunction scale) positiveZero (nhds 0) := by
  have identity : Tendsto (fun momentumSquared : Real => momentumSquared) positiveZero (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have limit := finite.mul ((the_softer_inverse_has_zero_zero_momentum_limit scale positive).sub identity)
  simpa only [sub_self, mul_zero] using limit

def inverseFamily (shape : Real) : ObservableLimitFamily Real Real EReal where
  valueAt := fun momentumSquared scale => (sourceInverseAveragePropagatorAt shape (1 / 2) scale momentumSquared : EReal)
  firstApproach := positiveZero
  secondApproach := positiveZero

theorem the_preferred_profile_has_actual_momentum_then_scale_limit_zero :
    (inverseFamily 1).HasFirstThenSecondLimitAt 0 := by
  refine ⟨fun scale => ((scale ^ 2 : Real) : EReal), ⟨?_, ?_⟩, ?_, ?_⟩
  · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
    infer_instance
  · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
    infer_instance
  · filter_upwards [self_mem_nhdsWithin] with scale positive
    exact EReal.tendsto_coe.mpr (the_preferred_inverse_has_zero_momentum_limit_scale_squared scale positive)
  · have limit : Tendsto (fun scale : Real => scale ^ 2) positiveZero (nhds (0 : Real)) := by
      simpa only [zero_pow (by decide : (2 : Nat) ≠ 0)] using
        (tendsto_id.mono_left (show positiveZero ≤ nhds (0 : Real) from nhdsWithin_le_nhds)).pow 2
    exact EReal.tendsto_coe.mpr limit

theorem a_positive_shape_has_actual_scale_then_momentum_limit_zero
    (shape : Real) (positive : 0 < shape) :
    (inverseFamily shape).swap.HasFirstThenSecondLimitAt 0 := by
  refine ⟨fun momentumSquared => (momentumSquared : EReal), ⟨?_, ?_⟩, ?_, ?_⟩
  · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
    infer_instance
  · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
    infer_instance
  · filter_upwards [self_mem_nhdsWithin] with momentumSquared momentumPositive
    exact EReal.tendsto_coe.mpr
      (every_positive_shape_has_the_unregulated_fixed_momentum_limit shape momentumSquared positive momentumPositive)
  · exact EReal.tendsto_coe.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem the_preferred_profile_has_two_actual_commuting_limits :
    (inverseFamily 1).CommutingLimitsAt :=
  ⟨0, the_preferred_profile_has_actual_momentum_then_scale_limit_zero,
    a_positive_shape_has_actual_scale_then_momentum_limit_zero 1 (by norm_num)⟩

theorem the_sharper_profile_has_actual_momentum_then_scale_divergence :
    (inverseFamily 2).HasFirstThenSecondLimitAt ⊤ := by
  refine ⟨fun _ => ⊤, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
  · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
    infer_instance
  · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
    infer_instance
  · filter_upwards [self_mem_nhdsWithin] with scale positive
    exact EReal.tendsto_coe_nhds_top_iff.mpr (the_sharper_inverse_diverges_at_zero_momentum scale positive)

theorem the_sharper_profile_has_two_actual_noncommuting_limits :
    (inverseFamily 2).NoncommutingLimitsAt :=
  ⟨⊤, 0, the_sharper_profile_has_actual_momentum_then_scale_divergence,
    a_positive_shape_has_actual_scale_then_momentum_limit_zero 2 (by norm_num), by simp⟩

def ultravioletRegulatorFamily (shape : Real) (wavefunction : Real -> Real) :
    ObservableLimitFamily Real Real EReal where
  valueAt := fun momentumSquared scale => (sourceRegulatorAt shape wavefunction scale momentumSquared : EReal)
  firstApproach := positiveZero
  secondApproach := atTop

theorem the_softer_zero_mode_remains_zero_in_the_ultraviolet
    (wavefunction : Real -> Real) (normalization : Real)
    (finite : Tendsto wavefunction positiveZero (nhds normalization)) :
    (ultravioletRegulatorFamily (1 / 2) wavefunction).HasFirstThenSecondLimitAt 0 := by
  refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
  · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
    infer_instance
  · change (atTop : Filter Real).NeBot
    infer_instance
  · filter_upwards [eventually_gt_atTop (0 : Real)] with scale positive
    exact EReal.tendsto_coe.mpr
      (finite_wavefunction_normalization_preserves_the_softer_zero_mode_limit wavefunction normalization scale finite positive)

theorem the_softer_actual_zero_mode_does_not_diverge_in_the_ultraviolet
    (wavefunction : Real -> Real) (normalization : Real)
    (finite : Tendsto wavefunction positiveZero (nhds normalization)) :
    Not ((ultravioletRegulatorFamily (1 / 2) wavefunction).HasFirstThenSecondLimitAt ⊤) := by
  intro divergence
  have impossible := (ultravioletRegulatorFamily (1 / 2) wavefunction).two_realizations_of_one_order_have_the_same_value
    0 ⊤ (the_softer_zero_mode_remains_zero_in_the_ultraviolet wavefunction normalization finite) divergence
  simp at impossible

theorem totalized_zero_momentum_values_do_not_replace_physical_limits :
    sourceInverseAveragePropagatorAt 1 (1 / 2) 1 0 = 0 /\
      Tendsto (sourceInverseAveragePropagatorAt 1 (1 / 2) 1) positiveZero (nhds 1) /\
        Not (Tendsto (sourceInverseAveragePropagatorAt 1 (1 / 2) 1) positiveZero (nhds 0)) := by
  have actual := the_preferred_inverse_has_zero_momentum_limit_scale_squared 1 (by norm_num)
  norm_num only [one_pow] at actual
  refine ⟨by simp [sourceInverseAveragePropagatorAt], actual, ?_⟩
  intro zero
  haveI : positiveZero.NeBot := by change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot; infer_instance
  have impossible := tendsto_nhds_unique actual zero
  norm_num at impossible

end

open Filter Topology RegulatorShapeFormulaReadout PhysicsLogic.Paradigm.OrderedLimits

noncomputable section

theorem the_source_inverse_retains_its_general_positive_shape_parameter
    (shape shapeA scale momentumSquared : Real) :
    sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared =
      momentumSquared / exponentialDenominator (2 * shapeA * (momentumSquared / scale ^ 2) ^ shape) := by
  unfold sourceInverseAveragePropagatorAt sourceProfileAt exponentialDenominator
  rw [← Real.exp_nat_mul]
  congr 3
  norm_num
  ring

theorem a_positive_power_preserves_the_positive_zero_approach (power : Real) (positive : 0 < power) :
    Tendsto (fun argument : Real => argument ^ power) positiveZero positiveZero := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [Real.zero_rpow positive.ne'] using
      (Real.continuous_rpow_const positive.le).continuousAt.tendsto.mono_left
        (show positiveZero ≤ nhds (0 : Real) from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with argument argumentPositive
    exact Real.rpow_pos_of_pos argumentPositive power

theorem the_general_source_inverse_has_the_actual_small_momentum_factor
    (shape shapeA scale momentumSquared : Real)
    (shapeAPositive : 0 < shapeA) (scalePositive : 0 < scale) (momentumPositive : 0 < momentumSquared) :
    sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared =
      (scale ^ 2 / (2 * shapeA)) * (momentumSquared / scale ^ 2) ^ (1 - shape) *
        exponentialNormalizer (2 * shapeA * (momentumSquared / scale ^ 2) ^ shape) := by
  have basePositive := div_pos momentumPositive (pow_pos scalePositive 2)
  have product : (momentumSquared / scale ^ 2) ^ (1 - shape) *
      (momentumSquared / scale ^ 2) ^ shape = momentumSquared / scale ^ 2 := by
    rw [← Real.rpow_add basePositive, sub_add_cancel, Real.rpow_one]
  have scaled := congrArg (fun value : Real => scale ^ 2 * value) product
  have denominator := a_positive_argument_has_a_positive_exponential_denominator
    (2 * shapeA * (momentumSquared / scale ^ 2) ^ shape)
      (mul_pos (mul_pos (by norm_num) shapeAPositive) (Real.rpow_pos_of_pos basePositive shape))
  rw [the_source_inverse_retains_its_general_positive_shape_parameter]
  unfold exponentialNormalizer
  field_simp [scalePositive.ne', shapeAPositive.ne', denominator.ne']
  field_simp [scalePositive.ne'] at scaled
  nlinarith [scaled]

theorem the_general_source_normalizer_argument_approaches_zero
    (shape shapeA scale : Real) (shapePositive : 0 < shape) (shapeAPositive : 0 < shapeA) (scalePositive : 0 < scale) :
    Tendsto (fun momentumSquared : Real => 2 * shapeA * (momentumSquared / scale ^ 2) ^ shape)
      positiveZero positiveZero := by
  have power := (a_positive_power_preserves_the_positive_zero_approach shape shapePositive).comp
    (a_positive_scaled_momentum_approaches_zero scale scalePositive)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero] using (power.mono_right nhdsWithin_le_nhds).const_mul (2 * shapeA)
  · filter_upwards [self_mem_nhdsWithin] with momentumSquared positive
    exact mul_pos (mul_pos (by norm_num) shapeAPositive)
      (Real.rpow_pos_of_pos (div_pos positive (pow_pos scalePositive 2)) shape)

theorem every_sharper_positive_profile_diverges_at_zero_momentum
    (shape shapeA scale : Real) (sharper : 1 < shape) (shapeAPositive : 0 < shapeA) (scalePositive : 0 < scale) :
    Tendsto (sourceInverseAveragePropagatorAt shape shapeA scale) positiveZero atTop := by
  have singular := (tendsto_rpow_neg_nhdsGT_zero (by linarith : 1 - shape < 0)).comp
    (a_positive_scaled_momentum_approaches_zero scale scalePositive)
  have normalizer := the_exponential_normalizer_tends_to_one.comp
    (the_general_source_normalizer_argument_approaches_zero shape shapeA scale (by linarith) shapeAPositive scalePositive)
  have coefficient := div_pos (pow_pos scalePositive 2) (mul_pos (by norm_num : (0 : Real) < 2) shapeAPositive)
  have limit := (singular.const_mul_atTop coefficient).atTop_mul_pos (by norm_num : (0 : Real) < 1) normalizer
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with momentumSquared positive
  exact (the_general_source_inverse_has_the_actual_small_momentum_factor shape shapeA scale momentumSquared
    shapeAPositive scalePositive positive).symm

theorem every_softer_positive_profile_has_zero_zero_momentum_limit
    (shape shapeA scale : Real) (shapePositive : 0 < shape) (softer : shape < 1)
    (shapeAPositive : 0 < shapeA) (scalePositive : 0 < scale) :
    Tendsto (sourceInverseAveragePropagatorAt shape shapeA scale) positiveZero (nhds 0) := by
  have vanishing := (a_positive_power_preserves_the_positive_zero_approach (1 - shape) (by linarith)).comp
    (a_positive_scaled_momentum_approaches_zero scale scalePositive)
  have normalizer := the_exponential_normalizer_tends_to_one.comp
    (the_general_source_normalizer_argument_approaches_zero shape shapeA scale shapePositive shapeAPositive scalePositive)
  have limit := ((vanishing.mono_right nhdsWithin_le_nhds).const_mul (scale ^ 2 / (2 * shapeA))).mul normalizer
  simp only [mul_zero, zero_mul] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with momentumSquared positive
  exact (the_general_source_inverse_has_the_actual_small_momentum_factor shape shapeA scale momentumSquared
    shapeAPositive scalePositive positive).symm

theorem every_positive_source_profile_has_the_fixed_momentum_infrared_limit
    (shape shapeA momentumSquared : Real) (shapePositive : 0 < shape) (shapeAPositive : 0 < shapeA)
    (momentumPositive : 0 < momentumSquared) :
    Tendsto (fun scale => sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared)
      positiveZero (nhds momentumSquared) := by
  have argument := ((tendsto_rpow_atTop shapePositive).comp
    (a_fixed_positive_momentum_outgrows_a_vanishing_scale momentumSquared momentumPositive)).const_mul_atTop
      (mul_pos (by norm_num : (0 : Real) < 2) shapeAPositive)
  have exponential := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp argument)
  have ratio : Tendsto (fun scale : Real => momentumSquared /
      (1 - Real.exp (-(2 * shapeA * (momentumSquared / scale ^ 2) ^ shape)))) positiveZero
        (nhds (momentumSquared / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub exponential) (by norm_num)
  simpa only [sub_zero, div_one] using ratio.congr (fun scale =>
    (the_source_inverse_retains_its_general_positive_shape_parameter shape shapeA scale momentumSquared).symm)

def parametricInverseFamily (shape shapeA : Real) : ObservableLimitFamily Real Real EReal where
  valueAt := fun momentumSquared scale => (sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared : EReal)
  firstApproach := positiveZero
  secondApproach := positiveZero

theorem the_full_sharper_parameter_range_has_actual_noncommuting_orders
    (shape shapeA : Real) (sharper : 1 < shape) (shapeAPositive : 0 < shapeA) :
    (parametricInverseFamily shape shapeA).NoncommutingLimitsAt := by
  have forward : (parametricInverseFamily shape shapeA).HasFirstThenSecondLimitAt ⊤ := by
    refine ⟨fun _ => ⊤, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · filter_upwards [self_mem_nhdsWithin] with scale positive
      exact EReal.tendsto_coe_nhds_top_iff.mpr
        (every_sharper_positive_profile_diverges_at_zero_momentum shape shapeA scale sharper shapeAPositive positive)
  have reverse : (parametricInverseFamily shape shapeA).swap.HasFirstThenSecondLimitAt 0 := by
    refine ⟨fun momentumSquared => (momentumSquared : EReal), ⟨?_, ?_⟩, ?_, ?_⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · filter_upwards [self_mem_nhdsWithin] with momentumSquared positive
      exact EReal.tendsto_coe.mpr
        (every_positive_source_profile_has_the_fixed_momentum_infrared_limit shape shapeA momentumSquared
          (by linarith) shapeAPositive positive)
    · exact EReal.tendsto_coe.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact ⟨⊤, 0, forward, reverse, by simp⟩

def parametricUltravioletRegulatorFamily (shape shapeA : Real) (wavefunction : Real -> Real) :
    ObservableLimitFamily Real Real EReal where
  valueAt := fun momentumSquared scale =>
    (wavefunction momentumSquared *
      (sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared - momentumSquared) : Real)
  firstApproach := positiveZero
  secondApproach := atTop

theorem finite_wavefunction_normalization_gives_zero_mode_failure_for_every_softer_positive_shape
    (shape shapeA : Real) (wavefunction : Real -> Real) (normalization : Real)
    (shapePositive : 0 < shape) (softer : shape < 1) (shapeAPositive : 0 < shapeA)
    (finite : Tendsto wavefunction positiveZero (nhds normalization)) :
    (parametricUltravioletRegulatorFamily shape shapeA wavefunction).HasFirstThenSecondLimitAt 0 /\
      Not ((parametricUltravioletRegulatorFamily shape shapeA wavefunction).HasFirstThenSecondLimitAt ⊤) := by
  have zero : (parametricUltravioletRegulatorFamily shape shapeA wavefunction).HasFirstThenSecondLimitAt 0 := by
    refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (atTop : Filter Real).NeBot
      infer_instance
    · filter_upwards [eventually_gt_atTop (0 : Real)] with scale positive
      have identity : Tendsto (fun momentumSquared : Real => momentumSquared) positiveZero (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have limit := finite.mul ((every_softer_positive_profile_has_zero_zero_momentum_limit
        shape shapeA scale shapePositive softer shapeAPositive positive).sub identity)
      simp only [sub_self, mul_zero] at limit
      exact EReal.tendsto_coe.mpr limit
  refine ⟨zero, ?_⟩
  intro divergence
  have impossible := (parametricUltravioletRegulatorFamily shape shapeA wavefunction).two_realizations_of_one_order_have_the_same_value
    0 ⊤ zero divergence
  simp at impossible

def singularWavefunction (momentumSquared : Real) : Real := (Real.sqrt momentumSquared)⁻¹

theorem a_singular_wavefunction_changes_the_actual_softer_zero_mode
    (scale momentumSquared : Real) (scalePositive : 0 < scale) (momentumPositive : 0 < momentumSquared) :
    sourceRegulatorAt (1 / 2) singularWavefunction scale momentumSquared =
      scale * exponentialNormalizer (Real.sqrt (momentumSquared / scale ^ 2)) *
        Real.exp (-Real.sqrt (momentumSquared / scale ^ 2)) := by
  rw [the_actual_regulator_retains_the_original_exponential_ratio (1 / 2) singularWavefunction
    scale momentumSquared scalePositive momentumPositive, ← Real.sqrt_eq_rpow]
  have rootPositive := Real.sqrt_pos.mpr (div_pos momentumPositive (pow_pos scalePositive 2))
  have denominator := a_positive_argument_has_a_positive_exponential_denominator _ rootPositive
  unfold singularWavefunction exponentialNormalizer
  rw [Real.sqrt_div momentumPositive.le, Real.sqrt_sq scalePositive.le]
  field_simp [(Real.sqrt_pos.mpr momentumPositive).ne', scalePositive.ne', denominator.ne']
  have square := Real.sq_sqrt momentumPositive.le
  rw [square]

theorem the_singular_wavefunction_gives_a_nonzero_softer_zero_mode_limit
    (scale : Real) (positive : 0 < scale) :
    Tendsto (sourceRegulatorAt (1 / 2) singularWavefunction scale) positiveZero (nhds scale) := by
  have root : Tendsto (fun momentumSquared : Real => Real.sqrt (momentumSquared / scale ^ 2))
      positiveZero positiveZero := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp
        ((a_positive_scaled_momentum_approaches_zero scale positive).mono_right nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with momentumSquared h
      exact Real.sqrt_pos.mpr (div_pos h (pow_pos positive 2))
  have exponential : Tendsto (fun momentumSquared => Real.exp (-Real.sqrt (momentumSquared / scale ^ 2)))
      positiveZero (nhds 1) := by
    simpa only [neg_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto (-(0 : Real))).comp (root.mono_right nhdsWithin_le_nhds).neg
  have limit := ((the_exponential_normalizer_tends_to_one.comp root).const_mul scale).mul exponential
  simp only [mul_one] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with momentumSquared h
  exact (a_singular_wavefunction_changes_the_actual_softer_zero_mode scale momentumSquared positive h).symm

theorem the_singular_softer_zero_mode_actually_diverges_in_the_ultraviolet :
    (ultravioletRegulatorFamily (1 / 2) singularWavefunction).HasFirstThenSecondLimitAt ⊤ := by
  refine ⟨fun scale => (scale : EReal), ⟨?_, ?_⟩, ?_, EReal.tendsto_coe_atTop⟩
  · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
    infer_instance
  · change (atTop : Filter Real).NeBot
    infer_instance
  · filter_upwards [eventually_gt_atTop (0 : Real)] with scale positive
    exact EReal.tendsto_coe.mpr (the_singular_wavefunction_gives_a_nonzero_softer_zero_mode_limit scale positive)

theorem the_softer_zero_mode_warning_needs_its_finite_wavefunction_qualification :
    (∀ scale momentumSquared, 0 < scale -> 0 < momentumSquared ->
      0 < sourceRegulatorAt (1 / 2) singularWavefunction scale momentumSquared) /\
      (ultravioletRegulatorFamily (1 / 2) singularWavefunction).HasFirstThenSecondLimitAt ⊤ /\
        Not (∃ normalization, Tendsto singularWavefunction positiveZero (nhds normalization)) := by
  refine ⟨?_, the_singular_softer_zero_mode_actually_diverges_in_the_ultraviolet, ?_⟩
  · intro scale momentumSquared scalePositive momentumPositive
    exact the_actual_regulator_is_positive_at_nonzero_momentum (1 / 2) singularWavefunction
      scale momentumSquared scalePositive momentumPositive (inv_pos.mpr (Real.sqrt_pos.mpr momentumPositive))
  · rintro ⟨normalization, finite⟩
    exact the_softer_actual_zero_mode_does_not_diverge_in_the_ultraviolet singularWavefunction normalization finite
      the_singular_softer_zero_mode_actually_diverges_in_the_ultraviolet

def parametricRegulatorFamily (shape shapeA : Real) (wavefunction : Real -> Real) :
    ObservableLimitFamily Real Real EReal where
  valueAt := fun momentumSquared scale =>
    (wavefunction momentumSquared *
      (sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared - momentumSquared) : Real)
  firstApproach := positiveZero
  secondApproach := positiveZero

theorem the_actual_regulator_has_zero_fixed_momentum_infrared_limit
    (shape shapeA : Real) (wavefunction : Real -> Real) (momentumSquared : Real)
    (shapePositive : 0 < shape) (shapeAPositive : 0 < shapeA) (momentumPositive : 0 < momentumSquared) :
    Tendsto (fun scale => wavefunction momentumSquared *
      (sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared - momentumSquared))
      positiveZero (nhds 0) := by
  have inverse := every_positive_source_profile_has_the_fixed_momentum_infrared_limit
    shape shapeA momentumSquared shapePositive shapeAPositive momentumPositive
  simpa only [sub_self, mul_zero] using (inverse.sub_const momentumSquared).const_mul (wavefunction momentumSquared)

theorem a_nonzero_finite_wavefunction_transports_sharper_noncommutation_to_the_regulator
    (shape shapeA : Real) (wavefunction : Real -> Real) (normalization : Real)
    (sharper : 1 < shape) (shapeAPositive : 0 < shapeA) (normalizationPositive : 0 < normalization)
    (finite : Tendsto wavefunction positiveZero (nhds normalization)) :
    (parametricRegulatorFamily shape shapeA wavefunction).NoncommutingLimitsAt := by
  have forward : (parametricRegulatorFamily shape shapeA wavefunction).HasFirstThenSecondLimitAt ⊤ := by
    refine ⟨fun _ => ⊤, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · filter_upwards [self_mem_nhdsWithin] with scale positive
      have identity : Tendsto (fun momentumSquared : Real => momentumSquared) positiveZero (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have inverse := every_sharper_positive_profile_diverges_at_zero_momentum shape shapeA scale sharper shapeAPositive positive
      have difference : Tendsto (fun momentumSquared =>
          sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared - momentumSquared) positiveZero atTop := by
        simpa only [sub_eq_add_neg] using inverse.atTop_add identity.neg
      exact EReal.tendsto_coe_nhds_top_iff.mpr (finite.pos_mul_atTop normalizationPositive difference)
  have reverse : (parametricRegulatorFamily shape shapeA wavefunction).swap.HasFirstThenSecondLimitAt 0 := by
    refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · filter_upwards [self_mem_nhdsWithin] with momentumSquared positive
      exact EReal.tendsto_coe.mpr (the_actual_regulator_has_zero_fixed_momentum_infrared_limit
        shape shapeA wavefunction momentumSquared (by linarith) shapeAPositive positive)
  exact ⟨⊤, 0, forward, reverse, by simp⟩

theorem a_vanishing_wavefunction_removes_the_sharper_zero_mode_divergence
    (scale : Real) (positive : 0 < scale) :
    Tendsto (fun momentumSquared => momentumSquared *
      (sourceInverseAveragePropagatorAt 2 (1 / 2) scale momentumSquared - momentumSquared)) positiveZero (nhds (scale ^ 4)) := by
  have identity : Tendsto (fun momentumSquared : Real => momentumSquared) positiveZero (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have limit := (the_sharper_inverse_has_the_actual_inverse_momentum_asymptotic scale positive).sub (identity.pow 2)
  simp only [zero_pow (by decide : (2 : Nat) ≠ 0), sub_zero] at limit
  exact limit.congr (fun momentumSquared => by ring)

theorem the_sharper_regulator_with_vanishing_wavefunction_has_actual_commuting_limits :
    (parametricRegulatorFamily 2 (1 / 2) id).CommutingLimitsAt := by
  have forward : (parametricRegulatorFamily 2 (1 / 2) id).HasFirstThenSecondLimitAt 0 := by
    refine ⟨fun scale => ((scale ^ 4 : Real) : EReal), ⟨?_, ?_⟩, ?_, ?_⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · filter_upwards [self_mem_nhdsWithin] with scale positive
      exact EReal.tendsto_coe.mpr (a_vanishing_wavefunction_removes_the_sharper_zero_mode_divergence scale positive)
    · apply EReal.tendsto_coe.mpr
      simpa only [zero_pow (by decide : (4 : Nat) ≠ 0)] using
        (tendsto_id.mono_left (show positiveZero ≤ nhds (0 : Real) from nhdsWithin_le_nhds)).pow 4
  have reverse : (parametricRegulatorFamily 2 (1 / 2) id).swap.HasFirstThenSecondLimitAt 0 := by
    refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · filter_upwards [self_mem_nhdsWithin] with momentumSquared positive
      exact EReal.tendsto_coe.mpr (the_actual_regulator_has_zero_fixed_momentum_infrared_limit
        2 (1 / 2) id momentumSquared (by norm_num) (by norm_num) positive)
  exact ⟨0, forward, reverse⟩

theorem inverse_propagator_noncommutation_does_not_supply_regulator_noncommutation :
    (inverseFamily 2).NoncommutingLimitsAt /\
      (∀ scale momentumSquared, 0 < scale -> 0 < momentumSquared ->
        0 < sourceRegulatorAt 2 id scale momentumSquared) /\
        Not ((parametricRegulatorFamily 2 (1 / 2) id).NoncommutingLimitsAt) := by
  refine ⟨the_sharper_profile_has_two_actual_noncommuting_limits, ?_, ?_⟩
  · intro scale momentumSquared scalePositive momentumPositive
    exact the_actual_regulator_is_positive_at_nonzero_momentum 2 id scale momentumSquared
      scalePositive momentumPositive momentumPositive
  · exact (parametricRegulatorFamily 2 (1 / 2) id).actual_commutation_excludes_noncommutation
      the_sharper_regulator_with_vanishing_wavefunction_has_actual_commuting_limits

end

end ActualRegulatorLimits

namespace RegulatorShapeFormulaReadout

def FormulaDomainAt (readout : RegulatorShapeFormulaReadout) : Prop :=
  readout.shapeBetaValueAt .preferred = 1 ∧
    readout.shapeBetaValueAt .sharper = 2 ∧
      readout.shapeBetaValueAt .softer = 1 / 2 ∧
        readout.shapeAValue = 1 / 2 ∧
          0 < readout.selectedScaleValue ∧
            0 < readout.secondPositiveMomentumSquaredValue ∧
              readout.secondPositiveMomentumSquaredValue <
                  readout.firstPositiveMomentumSquaredValue ∧
                readout.firstPositiveMomentumSquaredValue <
                    readout.selectedScaleValue ^ 2 ∧
                  (∀ shape shapeA scale momentumSquared,
                    0 < shape → 0 < shapeA → 0 < scale → 0 < momentumSquared →
                      readout.profileValueAt shape shapeA scale momentumSquared =
                        sourceProfileAt shape shapeA scale momentumSquared) ∧
                    ∀ shape shapeA scale momentumSquared,
                      0 < shape → 0 < shapeA → 0 < scale → 0 < momentumSquared →
                        readout.inverseAveragePropagatorValueAt shape shapeA scale momentumSquared =
                          sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared

open Filter Topology ActualRegulatorLimits

def parametricInverseFamily (readout : RegulatorShapeFormulaReadout) (shape shapeA : Real) :
    ObservableLimitFamily Real Real EReal where
  valueAt := fun momentumSquared scale =>
    (readout.inverseAveragePropagatorValueAt shape shapeA scale momentumSquared : EReal)
  firstApproach := positiveZero
  secondApproach := positiveZero

def inverseFamily (readout : RegulatorShapeFormulaReadout) (shape : RegulatorShape) :
    ObservableLimitFamily Real Real EReal :=
  readout.parametricInverseFamily (readout.shapeBetaValueAt shape) readout.shapeAValue

def parametricRegulatorFamily (readout : RegulatorShapeFormulaReadout) (shape shapeA : Real) :
    ObservableLimitFamily Real Real EReal where
  valueAt := fun momentumSquared scale =>
    (readout.wavefunctionRenormalizationAt momentumSquared *
      (readout.inverseAveragePropagatorValueAt shape shapeA scale momentumSquared - momentumSquared) : Real)
  firstApproach := positiveZero
  secondApproach := positiveZero

def parametricUltravioletRegulatorFamily (readout : RegulatorShapeFormulaReadout) (shape shapeA : Real) :
    ObservableLimitFamily Real Real EReal where
  valueAt := fun momentumSquared scale =>
    (readout.wavefunctionRenormalizationAt momentumSquared *
      (readout.inverseAveragePropagatorValueAt shape shapeA scale momentumSquared - momentumSquared) : Real)
  firstApproach := positiveZero
  secondApproach := atTop

def ultravioletRegulatorFamily (readout : RegulatorShapeFormulaReadout) (shape : RegulatorShape) :
    ObservableLimitFamily Real Real EReal :=
  readout.parametricUltravioletRegulatorFamily (readout.shapeBetaValueAt shape) readout.shapeAValue

/-- The full positive parameter range; transferring P's result to R retains the wavefunction condition. -/
def GeneralSharperProfileQualificationAt (readout : RegulatorShapeFormulaReadout) : Prop :=
  (∀ shape shapeA, 1 < shape -> 0 < shapeA ->
    (readout.parametricInverseFamily shape shapeA).NoncommutingLimitsAt) ∧
    ∀ shape shapeA normalization, 1 < shape -> 0 < shapeA -> 0 < normalization ->
      Tendsto readout.wavefunctionRenormalizationAt positiveZero (nhds normalization) ->
        (readout.parametricRegulatorFamily shape shapeA).NoncommutingLimitsAt

/-- The source's softer-profile warning is conditional on finite limiting wavefunction normalization. -/
def GeneralSofterProfileQualificationAt (readout : RegulatorShapeFormulaReadout) : Prop :=
  ∀ shape shapeA normalization, 0 < shape -> shape < 1 -> 0 < shapeA ->
    Tendsto readout.wavefunctionRenormalizationAt positiveZero (nhds normalization) ->
      (readout.parametricUltravioletRegulatorFamily shape shapeA).HasFirstThenSecondLimitAt 0 ∧
        Not ((readout.parametricUltravioletRegulatorFamily shape shapeA).HasFirstThenSecondLimitAt ⊤)

theorem the_represented_inverse_agrees_with_the_source_on_the_positive_domain
    (readout : RegulatorShapeFormulaReadout) (domain : readout.FormulaDomainAt)
    (shape shapeA scale momentumSquared : Real)
    (shapePositive : 0 < shape) (shapeAPositive : 0 < shapeA)
    (scalePositive : 0 < scale) (momentumPositive : 0 < momentumSquared) :
    readout.inverseAveragePropagatorValueAt shape shapeA scale momentumSquared =
      sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared := by
  obtain ⟨_, _, _, _, _, _, _, _, _, inverse⟩ := domain
  exact inverse shape shapeA scale momentumSquared shapePositive shapeAPositive scalePositive momentumPositive

theorem positive_profile_agreement_preserves_an_actual_ordered_value
    (source represented : Real -> Real -> EReal) (outerApproach : Filter Real)
    (positiveOuter : ∀ᶠ outer in outerApproach, 0 < outer)
    (agreement : ∀ first second, 0 < first -> 0 < second -> source first second = represented first second)
    (value : EReal)
    (actual : (ObservableLimitFamily.mk source positiveZero outerApproach).HasFirstThenSecondLimitAt value) :
    (ObservableLimitFamily.mk represented positiveZero outerApproach).HasFirstThenSecondLimitAt value := by
  apply ObservableLimitFamily.eventual_reexpression_preserves_the_same_iterated_value
    (ObservableLimitFamily.mk source positiveZero outerApproach) represented value ?_ actual
  filter_upwards [positiveOuter] with second secondPositive
  filter_upwards [self_mem_nhdsWithin] with first firstPositive
  exact agreement first second firstPositive secondPositive

theorem the_source_formula_domain_supplies_the_full_parameter_qualifications
    (readout : RegulatorShapeFormulaReadout) (domain : readout.FormulaDomainAt) :
    readout.GeneralSharperProfileQualificationAt ∧ readout.GeneralSofterProfileQualificationAt := by
  have positive : ∀ᶠ parameter in positiveZero, 0 < parameter := self_mem_nhdsWithin
  have inverseAgreement (shape shapeA : Real) (shapePositive : 0 < shape) (shapeAPositive : 0 < shapeA)
      (momentumSquared scale : Real) (momentumPositive : 0 < momentumSquared) (scalePositive : 0 < scale) :
      (sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared : EReal) =
        (readout.inverseAveragePropagatorValueAt shape shapeA scale momentumSquared : EReal) := by
    rw [the_represented_inverse_agrees_with_the_source_on_the_positive_domain readout domain
      shape shapeA scale momentumSquared shapePositive shapeAPositive scalePositive momentumPositive]
  have regulatorAgreement (shape shapeA : Real) (shapePositive : 0 < shape) (shapeAPositive : 0 < shapeA)
      (momentumSquared scale : Real) (momentumPositive : 0 < momentumSquared) (scalePositive : 0 < scale) :
      ((readout.wavefunctionRenormalizationAt momentumSquared *
        (sourceInverseAveragePropagatorAt shape shapeA scale momentumSquared - momentumSquared) : Real) : EReal) =
      ((readout.wavefunctionRenormalizationAt momentumSquared *
        (readout.inverseAveragePropagatorValueAt shape shapeA scale momentumSquared - momentumSquared) : Real) : EReal) := by
    rw [the_represented_inverse_agrees_with_the_source_on_the_positive_domain readout domain
      shape shapeA scale momentumSquared shapePositive shapeAPositive scalePositive momentumPositive]
  constructor
  · constructor
    · intro shape shapeA sharper shapeAPositive
      obtain ⟨firstValue, secondValue, forward, reverse, different⟩ :=
        the_full_sharper_parameter_range_has_actual_noncommuting_orders shape shapeA sharper shapeAPositive
      refine ⟨firstValue, secondValue, ?_, ?_, different⟩
      · exact positive_profile_agreement_preserves_an_actual_ordered_value _ _ positiveZero positive
          (inverseAgreement shape shapeA (by linarith) shapeAPositive) firstValue forward
      · exact positive_profile_agreement_preserves_an_actual_ordered_value _ _ positiveZero positive
          (fun scale momentumSquared scalePositive momentumPositive =>
            inverseAgreement shape shapeA (by linarith) shapeAPositive momentumSquared scale momentumPositive scalePositive)
          secondValue reverse
    · intro shape shapeA normalization sharper shapeAPositive normalizationPositive finite
      obtain ⟨firstValue, secondValue, forward, reverse, different⟩ :=
        a_nonzero_finite_wavefunction_transports_sharper_noncommutation_to_the_regulator
          shape shapeA readout.wavefunctionRenormalizationAt normalization sharper shapeAPositive normalizationPositive finite
      refine ⟨firstValue, secondValue, ?_, ?_, different⟩
      · exact positive_profile_agreement_preserves_an_actual_ordered_value _ _ positiveZero positive
          (regulatorAgreement shape shapeA (by linarith) shapeAPositive) firstValue forward
      · exact positive_profile_agreement_preserves_an_actual_ordered_value _ _ positiveZero positive
          (fun scale momentumSquared scalePositive momentumPositive =>
            regulatorAgreement shape shapeA (by linarith) shapeAPositive momentumSquared scale momentumPositive scalePositive)
          secondValue reverse
  · intro shape shapeA normalization shapePositive softer shapeAPositive finite
    have original := finite_wavefunction_normalization_gives_zero_mode_failure_for_every_softer_positive_shape
      shape shapeA readout.wavefunctionRenormalizationAt normalization shapePositive softer shapeAPositive finite
    have zero : (readout.parametricUltravioletRegulatorFamily shape shapeA).HasFirstThenSecondLimitAt 0 :=
      positive_profile_agreement_preserves_an_actual_ordered_value _ _ atTop (eventually_gt_atTop 0)
        (regulatorAgreement shape shapeA shapePositive shapeAPositive) 0 original.1
    refine ⟨zero, ?_⟩
    intro divergence
    have impossible := (readout.parametricUltravioletRegulatorFamily shape shapeA).two_realizations_of_one_order_have_the_same_value
      0 ⊤ zero divergence
    simp at impossible

/-- The same represented inverse function supplies both actual limit orders. -/
def RealizedRegulatorOutcomeAt
    (readout : RegulatorShapeFormulaReadout) (shape : RegulatorShape)
    (first second : RegulatorLimitOperation) (outcome : RegulatorLimitOutcome) : Prop :=
  match first, second with
  | .zeroMomentum, .infraredScale =>
      (readout.inverseFamily shape).HasFirstThenSecondLimitAt outcome.toEReal
  | .infraredScale, .zeroMomentum =>
      (readout.inverseFamily shape).swap.HasFirstThenSecondLimitAt outcome.toEReal
  | _, _ => False

/-- The source's next-to-leading expression has an actual remainder o(q^2) at fixed positive k. -/
def PreferredMasslikeLeadingExpansionAt
    (readout : RegulatorShapeFormulaReadout) : Prop :=
  (∀ scale momentumSquared,
    0 < scale → 0 < momentumSquared → momentumSquared < scale ^ 2 →
      readout.preferredLeadingInverseAt scale momentumSquared =
        scale ^ 2 + (1 / 2 : Real) * momentumSquared) ∧
    ∀ scale, 0 < scale ->
      Tendsto (fun momentumSquared =>
        (readout.inverseAveragePropagatorValueAt (readout.shapeBetaValueAt .preferred)
          readout.shapeAValue scale momentumSquared -
            readout.preferredLeadingInverseAt scale momentumSquared) / momentumSquared)
        positiveZero (nhds 0)

/-- The actual inverse function has the stated k^4/q^2 leading singularity. -/
def SharperDivergentLeadingExpansionAt
    (readout : RegulatorShapeFormulaReadout) : Prop :=
  (∀ scale momentumSquared,
    0 < scale → 0 < momentumSquared → momentumSquared < scale ^ 2 →
      readout.sharperLeadingInverseAt scale momentumSquared =
        scale ^ 4 / momentumSquared) ∧
    ∀ scale, 0 < scale ->
      Tendsto (fun momentumSquared => momentumSquared *
        readout.inverseAveragePropagatorValueAt (readout.shapeBetaValueAt .sharper)
          readout.shapeAValue scale momentumSquared) positiveZero (nhds (scale ^ 4))

def toOrderedRegulatorLimitContext
    (readout : RegulatorShapeFormulaReadout) :
    OrderedLimitContext
      RegulatorShape RegulatorLimitOperation Unit RegulatorLimitOutcome Unit where
  systemAdmissibleAt := fun shape _ =>
    shape = .preferred ∨ shape = .sharper
  operationAvailableAt := fun _ shape _ =>
    shape = .preferred ∨ shape = .sharper
  orderedOperationsAdmissibleAt := fun first second _ _ => first ≠ second
  observableAvailableAt := fun _ shape _ =>
    shape = .preferred ∨ shape = .sharper
  candidateValueAt := fun first second _ outcome shape _ =>
    readout.orderedOutcomeCandidateAt shape first second outcome
  outcomeEstablishedAt := fun first second _ outcome shape _ =>
    readout.RealizedRegulatorOutcomeAt shape first second outcome

def PreferredRegulatorCommutationAt
    (readout : RegulatorShapeFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.PreferredMasslikeLeadingExpansionAt ∧
      (readout.toOrderedRegulatorLimitContext
        |>.NonvacuousOrderCommutationAt
          .preferred .zeroMomentum .infraredScale () ())

def SharperRegulatorNoncommutationAt
    (readout : RegulatorShapeFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.SharperDivergentLeadingExpansionAt ∧
      (readout.toOrderedRegulatorLimitContext
        |>.NoncommutingEstablishedOrdersAt
          .sharper .zeroMomentum .infraredScale () ()) ∧
        readout.GeneralSharperProfileQualificationAt

def SofterRegulatorUltravioletFailureAt
    (readout : RegulatorShapeFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.shapeBetaValueAt .softer < 1 ∧
      (∃ normalization, Tendsto readout.wavefunctionRenormalizationAt positiveZero (nhds normalization)) ∧
        (readout.ultravioletRegulatorFamily .softer).HasFirstThenSecondLimitAt 0 ∧
          Not ((readout.ultravioletRegulatorFamily .softer).HasFirstThenSecondLimitAt ⊤) ∧
            readout.GeneralSofterProfileQualificationAt

namespace Countermodels

private def originalSourceOrderedOutcome :
    RegulatorShape → RegulatorLimitOperation → RegulatorLimitOperation →
      RegulatorLimitOutcome → Prop
  | .preferred, .zeroMomentum, .infraredScale, .finite value => value = 0
  | .preferred, .infraredScale, .zeroMomentum, .finite value => value = 0
  | .sharper, .zeroMomentum, .infraredScale, .divergent => True
  | .sharper, .infraredScale, .zeroMomentum, .finite value => value = 0
  | _, _, _, _ => False

noncomputable def originalRegulatorShapeReadout :
    RegulatorShapeFormulaReadout where
  shapeBetaValueAt
    | .preferred => 1
    | .sharper => 2
    | .softer => 1 / 2
  shapeAValue := 1 / 2
  selectedScaleValue := 1
  firstPositiveMomentumSquaredValue := 1 / 2
  secondPositiveMomentumSquaredValue := 1 / 4
  profileValueAt := sourceProfileAt
  inverseAveragePropagatorValueAt := sourceInverseAveragePropagatorAt
  preferredLeadingInverseAt := fun scale momentumSquared =>
    scale ^ 2 + (1 / 2 : Real) * momentumSquared
  sharperLeadingInverseAt := fun scale momentumSquared =>
    scale ^ 4 / momentumSquared
  orderedOutcomeCandidateAt := originalSourceOrderedOutcome
  wavefunctionRenormalizationAt := fun _ => 1

theorem original_regulator_shapes_realize_distinct_commuting_and_divergent_orders :
    originalRegulatorShapeReadout.PreferredRegulatorCommutationAt ∧
      originalRegulatorShapeReadout.SharperRegulatorNoncommutationAt ∧
        originalRegulatorShapeReadout.SofterRegulatorUltravioletFailureAt ∧
          originalRegulatorShapeReadout.preferredLeadingInverseAt 1 (1 / 2) =
              5 / 4 ∧
            originalRegulatorShapeReadout.preferredLeadingInverseAt 1 (1 / 4) =
                9 / 8 ∧
              originalRegulatorShapeReadout.sharperLeadingInverseAt 1 (1 / 2) =
                  2 ∧
                originalRegulatorShapeReadout.sharperLeadingInverseAt 1 (1 / 4) =
                  4 := by
  have domain : originalRegulatorShapeReadout.FormulaDomainAt := by
    norm_num [FormulaDomainAt, originalRegulatorShapeReadout]
  have preferredForward :
      originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
        |>.EstablishedOrderedValueAt
          .preferred .zeroMomentum .infraredScale () (.finite 0) () := by
    constructor
    · simp [OrderedLimitContext.CandidateOrderedValueAt,
        OrderedLimitContext.OrderedRouteSetupAt, toOrderedRegulatorLimitContext,
        originalRegulatorShapeReadout, originalSourceOrderedOutcome]
    · change (ActualRegulatorLimits.inverseFamily 1).HasFirstThenSecondLimitAt 0
      exact the_preferred_profile_has_actual_momentum_then_scale_limit_zero
  have preferredReverse :
      originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
        |>.EstablishedOrderedValueAt
          .preferred .infraredScale .zeroMomentum () (.finite 0) () := by
    constructor
    · simp [OrderedLimitContext.CandidateOrderedValueAt,
        OrderedLimitContext.OrderedRouteSetupAt, toOrderedRegulatorLimitContext,
        originalRegulatorShapeReadout, originalSourceOrderedOutcome]
    · change (ActualRegulatorLimits.inverseFamily 1).swap.HasFirstThenSecondLimitAt 0
      exact a_positive_shape_has_actual_scale_then_momentum_limit_zero 1 (by norm_num)
  have preferredRule :
      originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
        |>.OrderCommutationPrincipleAt
          .preferred .zeroMomentum .infraredScale () () := by
    intro first second forward reverse
    have firstActual : (ActualRegulatorLimits.inverseFamily 1).HasFirstThenSecondLimitAt first.toEReal := forward.2
    have secondActual : (ActualRegulatorLimits.inverseFamily 1).swap.HasFirstThenSecondLimitAt second.toEReal := reverse.2
    apply extended_values_distinguish_finite_and_divergent_outcomes
    exact ((ActualRegulatorLimits.inverseFamily 1).two_realizations_of_one_order_have_the_same_value
      first.toEReal 0 firstActual the_preferred_profile_has_actual_momentum_then_scale_limit_zero).trans
      ((ActualRegulatorLimits.inverseFamily 1).swap.two_realizations_of_one_order_have_the_same_value
        second.toEReal 0 secondActual
          (a_positive_shape_has_actual_scale_then_momentum_limit_zero 1 (by norm_num))).symm
  have sharperForward :
      originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
        |>.EstablishedOrderedValueAt
          .sharper .zeroMomentum .infraredScale () .divergent () := by
    constructor
    · simp [OrderedLimitContext.CandidateOrderedValueAt,
        OrderedLimitContext.OrderedRouteSetupAt, toOrderedRegulatorLimitContext,
        originalRegulatorShapeReadout, originalSourceOrderedOutcome]
    · change (ActualRegulatorLimits.inverseFamily 2).HasFirstThenSecondLimitAt ⊤
      exact the_sharper_profile_has_actual_momentum_then_scale_divergence
  have sharperReverse :
      originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
        |>.EstablishedOrderedValueAt
          .sharper .infraredScale .zeroMomentum () (.finite 0) () := by
    constructor
    · simp [OrderedLimitContext.CandidateOrderedValueAt,
        OrderedLimitContext.OrderedRouteSetupAt, toOrderedRegulatorLimitContext,
        originalRegulatorShapeReadout, originalSourceOrderedOutcome]
    · change (ActualRegulatorLimits.inverseFamily 2).swap.HasFirstThenSecondLimitAt 0
      exact a_positive_shape_has_actual_scale_then_momentum_limit_zero 2 (by norm_num)
  have preferred : originalRegulatorShapeReadout.PreferredRegulatorCommutationAt := by
    refine ⟨domain, ⟨?_, ?_⟩, ?_⟩
    · intro scale momentum positiveScale positiveMomentum lowMomentum
      rfl
    · intro scale positive
      exact the_preferred_leading_expression_has_a_remainder_smaller_than_momentum_squared scale positive
    · exact OrderedLimitContext.both_established_orders_commute_through_explicit_principle
        originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
          .preferred .zeroMomentum .infraredScale () (.finite 0) (.finite 0)
            () preferredForward preferredReverse preferredRule
  have sharper : originalRegulatorShapeReadout.SharperRegulatorNoncommutationAt := by
    refine ⟨domain, ⟨?_, ?_⟩, ?_,
      (the_source_formula_domain_supplies_the_full_parameter_qualifications originalRegulatorShapeReadout domain).1⟩
    · intro scale momentum positiveScale positiveMomentum lowMomentum
      rfl
    · intro scale positive
      exact the_sharper_inverse_has_the_actual_inverse_momentum_asymptotic scale positive
    · exact ⟨.divergent, .finite 0, sharperForward, sharperReverse, fun impossible => by cases impossible⟩
  refine ⟨preferred, sharper, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨domain, by norm_num [originalRegulatorShapeReadout], ⟨1, tendsto_const_nhds⟩, ?_, ?_⟩
    · exact the_softer_zero_mode_remains_zero_in_the_ultraviolet (fun _ => 1) 1 tendsto_const_nhds
    · exact ⟨the_softer_actual_zero_mode_does_not_diverge_in_the_ultraviolet (fun _ => 1) 1 tendsto_const_nhds,
        (the_source_formula_domain_supplies_the_full_parameter_qualifications originalRegulatorShapeReadout domain).2⟩
  all_goals norm_num [originalRegulatorShapeReadout] <;> rfl

theorem preferred_shape_commutation_does_not_transfer_to_sharper_shape :
    originalRegulatorShapeReadout.PreferredRegulatorCommutationAt ∧
      ¬(originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
          |>.NonvacuousOrderCommutationAt
            .sharper .zeroMomentum .infraredScale () ()) := by
  have original :=
    original_regulator_shapes_realize_distinct_commuting_and_divergent_orders
  refine ⟨original.1, ?_⟩
  intro commutation
  exact
    OrderedLimitContext.nonvacuous_commutation_excludes_established_noncommutation
      originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
        .sharper .zeroMomentum .infraredScale () () commutation
          original.2.1.2.2.1

theorem sharper_shape_noncommutation_does_not_transfer_to_preferred_shape :
    originalRegulatorShapeReadout.SharperRegulatorNoncommutationAt ∧
      ¬(originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
          |>.NoncommutingEstablishedOrdersAt
            .preferred .zeroMomentum .infraredScale () ()) := by
  have original :=
    original_regulator_shapes_realize_distinct_commuting_and_divergent_orders
  exact
    ⟨original.2.1,
      OrderedLimitContext.nonvacuous_commutation_excludes_established_noncommutation
        originalRegulatorShapeReadout.toOrderedRegulatorLimitContext
          .preferred .zeroMomentum .infraredScale () () original.1.2.2⟩

noncomputable def zeroProfileWithNamedRegulatorShape :
    RegulatorShapeFormulaReadout :=
  { originalRegulatorShapeReadout with
      profileValueAt := fun _ _ _ _ => 0 }

theorem named_regulator_shape_does_not_supply_original_exponential_profile :
    zeroProfileWithNamedRegulatorShape.shapeBetaValueAt .preferred = 1 ∧
      zeroProfileWithNamedRegulatorShape.shapeAValue = 1 / 2 ∧
        ¬zeroProfileWithNamedRegulatorShape.FormulaDomainAt := by
  refine ⟨rfl, rfl, ?_⟩
  intro domain
  obtain ⟨_preferred, _sharper, _softer, _shapeA, _scale,
    _secondMomentum, _momentumOrder, _smallMomentum, profile,
    _inverse⟩ := domain
  have required := profile 1 (1 / 2) 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have nonzero :
      sourceProfileAt 1 (1 / 2) 1 (1 / 2) ≠ 0 := by
    exact Real.exp_ne_zero _
  apply nonzero
  simpa [zeroProfileWithNamedRegulatorShape,
    originalRegulatorShapeReadout] using required.symm

end Countermodels

end RegulatorShapeFormulaReadout

inductive WetterichTheory where
  | effectiveAverageActionFlow
deriving DecidableEq, Repr

inductive WetterichWorld where
  | selectedScalarFieldSystem
deriving DecidableEq, Repr

/--
Typed source tokens for the exact average-action flow and its separate
derivative-expansion potential projection. Common shared endpoints do not
identify either with Wegner-Houghton's sharp-shell route.
-/
inductive WetterichExactFlowDerivation where
  | regulatedLegendreExactFlow
  | derivativeExpansionPotentialFlow
deriving DecidableEq, Repr

inductive FlowClaim where
  | exactEffectiveActionFlow
  | classicalToFullInterpolation
  | exactPotentialFlow
  | qualifiedUsefulTruncation
deriving DecidableEq, Repr

/--
The selected paper-local calculation contains physical and mathematical data
only.  It carries no proof of the flow equation, endpoint limits, truncation,
or interpretation.
-/
structure FlowCalculationModel (T : WetterichTypes) where
  classicalAction : T.Description
  fullEffectiveAction : T.Description
  averageActionAt : T.Scale → T.Description
  ultravioletScale : T.Scale
  exactFlowEquation : T.FlowEquation
  exactPotentialEquation : T.PotentialEquation
  approximatePotentialEquation : T.PotentialEquation
  selectedTruncation : T.Truncation
  selectedRegime : T.Regime

structure Framework (T : WetterichTypes) where
  classicalAction : T.Description
  fullEffectiveAction : T.Description
  averageActionAt : T.Scale → T.Description
  ultravioletScale : T.Scale
  regulatorAt : T.Scale → T.Regulator
  regulatorShapeFormulaReadout : RegulatorShapeFormulaReadout
  regulatorShapeFormulaRepresentsAt :
    RegulatorShapeFormulaReadout → (T.Scale → T.Regulator) → Prop

  exactFlowFormulaReadout :
    ExactFlowFormulaReadout T.FormulaConfiguration T.FormulaKernel
  formulaAverageActionFamilyRepresentsAt :
    (Real → T.FormulaConfiguration → Real) →
      (T.Scale → T.Description) → Prop
  formulaHessianFamilyRepresentsAt :
    (Real → T.FormulaConfiguration → T.FormulaKernel) →
      (T.Scale → T.Description) → Prop
  formulaRegulatorFamilyRepresentsAt :
    (Real → T.FormulaKernel) → (T.Scale → T.Regulator) → Prop
  formulaRegulatorDerivativeFamilyRepresentsAt :
    (Real → T.FormulaKernel) → (T.Scale → T.Regulator) → Prop
  formulaConnectedPropagatorFamilyRepresentsAt :
    (Real → T.FormulaConfiguration → T.FormulaKernel) →
      (T.Scale → T.Description) → (T.Scale → T.Regulator) → Prop
  formulaExactFlowEquationRepresentsAt :
    ExactFlowFormulaReadout T.FormulaConfiguration T.FormulaKernel →
      T.FlowEquation → Prop

  exactFlowEquation : T.FlowEquation
  exactPotentialEquation : T.PotentialEquation
  approximatePotentialEquation : T.PotentialEquation
  derivativeExpansion : T.Truncation
  localPotentialTruncation : T.Truncation

  selectedRegime : T.Regime
  selectedObservableSector : T.Observable → Prop
  selectedAccuracy : T.Accuracy

  regulatedQuadraticTermAdded : T.Description → Prop
  scaleDependentGeneratingFunctionalDefined : T.Description → Prop
  averageFieldIsSourceDerivative : T.Description → Prop
  connectedTwoPointFunctionDefined : T.Description → Prop
  modifiedLegendreTransformDefined : T.Description → Prop
  propagatorHessianInverseIdentity : T.Description → Prop
  cutoffTermSubtractedFromLegendreTransform : T.Description → Prop
  fixedAverageFieldScaleDerivativeCalculated : T.Description → Prop

  flowEquationHolds : T.FlowEquation → Prop
  flowUsesFullScaleDependentPropagator : T.FlowEquation → Prop

  regulatorPositive : T.Regulator → Prop
  infraredRegulatorVanishes : (T.Scale → T.Regulator) → Prop
  ultravioletRegulatorDiverges : (T.Scale → T.Regulator) → Prop
  momentumIntegralUltravioletFinite : T.FlowEquation → Prop
  momentumIntegralInfraredFinite : T.FlowEquation → Prop
  flowLocalizedNearScale : T.FlowEquation → Prop

  convergesToAtInfrared :
    (T.Scale → T.Description) → T.Description → Prop
  convergesToAtUltraviolet :
    (T.Scale → T.Description) → T.Description → Prop
  interpolatesBetween :
    (T.Scale → T.Description) → T.Description → T.Description → Prop
  ultravioletInitialValueAdequate :
    T.Description → T.Scale → T.Description → Prop
  flowSolutionDetermines :
    T.FlowEquation → T.Description → T.Description → Prop

  derivativeExpansionSelected : T.Truncation → Prop
  constantFieldExpansionAvailable : T.Truncation → Prop
  containsGeneralQuadraticFluctuationTerms : T.Truncation → Prop
  potentialHessianCalculated : T.Truncation → Prop
  potentialEquationHolds : T.PotentialEquation → Prop

  truncationSelected : T.Truncation → Prop
  regulatorChoiceCompatibleWithTruncation :
    (T.Scale → T.Regulator) → T.Truncation → Prop
  waveFunctionDerivativeTermsNeglected : T.Truncation → Prop
  additionalKineticTermNeglected : T.Truncation → Prop
  neglectedTermsExpectedToVanishAtZeroAnomalousDimension :
    T.Truncation → Prop
  priorApplicationsSupportUsefulness : T.Truncation → Prop
  systematicCorrectionsAvailable :
    T.PotentialEquation → T.PotentialEquation → Prop
  quantitativeErrorControlLeftOpen : T.Truncation → Prop

  predictions :
    PredictionContext T.Truncation T.Regime T.Observable T.Value
  validity : ValidityContext T.Truncation T.Regime
  agreesWithin : T.Accuracy → T.Value → T.Value → Prop

  zeroModeLimitProblemForSharperRegulator :
    (T.Scale → T.Regulator) → Prop
  zeroModeUltravioletProblemForSofterRegulator :
    (T.Scale → T.Regulator) → Prop
  naturalMasslikeRegulatorAvoidsTheseComplications :
    (T.Scale → T.Regulator) → Prop
  exactConstrainedAverageActionCorrespondenceLeftOpen :
    T.Description → (T.Scale → T.Description) → Prop

  modelOf :
    FlowCalculationModel T → WetterichTheory → Prop
  represents :
    FlowCalculationModel T → WetterichWorld → T.Regime → Prop
  modelEntails :
    FlowCalculationModel T → FlowClaim → T.Regime → Prop
  theoryEntails :
    WetterichTheory → FlowClaim → T.Regime → Prop
  trueIn :
    WetterichWorld → FlowClaim → T.Regime → Prop

  theoryUsesSharedExactFlowModel :
    WetterichTheory →
      ExactRegulatedScaleFlowModel
        T.Description T.Scale T.Regulator T.FlowEquation
          T.Truncation T.PotentialEquation →
      Prop
  sharedExactFlowModelRepresentsWorld :
    ExactRegulatedScaleFlowModel
        T.Description T.Scale T.Regulator T.FlowEquation
          T.Truncation T.PotentialEquation →
      WetterichWorld → Prop
  theorySharedExactFlowClaim :
    WetterichTheory →
      ExactRegulatedScaleFlowModel
        T.Description T.Scale T.Regulator T.FlowEquation
          T.Truncation T.PotentialEquation →
      ExactRegulatedScaleFlowClaim → Prop
  physicalSharedExactFlowClaim :
    WetterichWorld →
      ExactRegulatedScaleFlowModel
        T.Description T.Scale T.Regulator T.FlowEquation
          T.Truncation T.PotentialEquation →
      ExactRegulatedScaleFlowClaim → Prop

namespace Framework

variable {T : WetterichTypes}

def flowModel (framework : Framework T) : FlowCalculationModel T where
  classicalAction := framework.classicalAction
  fullEffectiveAction := framework.fullEffectiveAction
  averageActionAt := framework.averageActionAt
  ultravioletScale := framework.ultravioletScale
  exactFlowEquation := framework.exactFlowEquation
  exactPotentialEquation := framework.exactPotentialEquation
  approximatePotentialEquation := framework.approximatePotentialEquation
  selectedTruncation := framework.localPotentialTruncation
  selectedRegime := framework.selectedRegime

def toTheoryModelContext
    (framework : Framework T) :
    TheoryModelContext
      WetterichWorld WetterichTheory (FlowCalculationModel T)
        FlowClaim T.Regime where
  modelOf := framework.modelOf
  represents := framework.represents
  modelEntails := framework.modelEntails
  theoryEntails := framework.theoryEntails
  trueIn := framework.trueIn

def toApproximationContext
    (framework : Framework T) :
    ApproximationContext
      T.Truncation T.Regime T.Observable T.Value T.Accuracy where
  predictions := framework.predictions
  validity := framework.validity
  agreesWithin := framework.agreesWithin

/--
The real-valued equation readout is attached to the selected effective-action
family, Hessian family, regulator family, regulator scale derivative,
connected-propagator family, and abstract exact-flow equation. This prevents an unrelated trace identity from
counting as Wetterich's selected equation.
-/
def FormulaReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  framework.formulaAverageActionFamilyRepresentsAt
      framework.exactFlowFormulaReadout.averageActionValueAt
      framework.averageActionAt /\
    framework.formulaHessianFamilyRepresentsAt
        framework.exactFlowFormulaReadout.hessianKernelAt
        framework.averageActionAt /\
      framework.formulaRegulatorFamilyRepresentsAt
          framework.exactFlowFormulaReadout.regulatorKernelAt
          framework.regulatorAt /\
        framework.formulaRegulatorDerivativeFamilyRepresentsAt
            framework.exactFlowFormulaReadout.regulatorScaleDerivativeKernelAt
            framework.regulatorAt /\
          framework.formulaConnectedPropagatorFamilyRepresentsAt
              framework.exactFlowFormulaReadout.connectedPropagatorKernelAt
              framework.averageActionAt framework.regulatorAt /\
            framework.formulaExactFlowEquationRepresentsAt
              framework.exactFlowFormulaReadout framework.exactFlowEquation

def ExactFlowEquationFormulaAt (framework : Framework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.exactFlowFormulaReadout.ExactEvolutionEquationAt

def RegulatedHessianInverseIdentityAt (framework : Framework T) : Prop :=
  framework.propagatorHessianInverseIdentity framework.classicalAction /\
    forall time configuration,
      framework.exactFlowFormulaReadout.ConnectedInverseIdentityAt time configuration

def ConnectedScaleDerivativeFormulaAt (framework : Framework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.exactFlowFormulaReadout.ConnectedTraceEvolutionEquationAt

def RegulatedFunctionalSetup (framework : Framework T) : Prop :=
  framework.regulatedQuadraticTermAdded framework.classicalAction ∧
    framework.scaleDependentGeneratingFunctionalDefined
      framework.classicalAction ∧
      framework.averageFieldIsSourceDerivative framework.classicalAction ∧
        framework.connectedTwoPointFunctionDefined framework.classicalAction ∧
          framework.modifiedLegendreTransformDefined
            framework.classicalAction ∧
            framework.RegulatedHessianInverseIdentityAt ∧
              framework.cutoffTermSubtractedFromLegendreTransform
                framework.classicalAction ∧
                framework.fixedAverageFieldScaleDerivativeCalculated
                  framework.classicalAction

/--
The imported functional calculation supplies the connected-propagator trace
after the cutoff subtraction. The final inverse-Hessian equation is derived
below using the separately supplied inverse identities, not assumed as the
calculation's value-level output.
-/
def ExactFlowCalculation (framework : Framework T) : Prop :=
  framework.RegulatedFunctionalSetup →
    framework.flowEquationHolds framework.exactFlowEquation ∧
      framework.flowUsesFullScaleDependentPropagator
        framework.exactFlowEquation ∧
        framework.ConnectedScaleDerivativeFormulaAt

def ExactFlowRouteApplicable (framework : Framework T) : Prop :=
  framework.RegulatedFunctionalSetup ∧
    framework.ExactFlowCalculation

def EstablishedExactFlow (framework : Framework T) : Prop :=
  framework.ExactFlowRouteApplicable ∧
    framework.flowEquationHolds framework.exactFlowEquation ∧
      framework.flowUsesFullScaleDependentPropagator
        framework.exactFlowEquation

theorem regulated_legendre_calculation_establishes_exact_flow
    (framework : Framework T)
    (route : framework.ExactFlowRouteApplicable) :
    framework.EstablishedExactFlow := by
  exact ⟨route, (route.2 route.1).1, (route.2 route.1).2.1⟩

theorem exact_flow_calculation_retains_equation_two_formula
    (framework : Framework T)
    (setup : framework.RegulatedFunctionalSetup)
    (calculation : framework.ExactFlowCalculation) :
    framework.ExactFlowEquationFormulaAt := by
  have connected := (calculation setup).2.2
  refine ⟨connected.1, ?_⟩
  exact framework.exactFlowFormulaReadout
    |>.connected_trace_calculation_and_inverse_identities_give_exact_flow
      connected.2 setup.2.2.2.2.2.1.2

theorem established_exact_flow_retains_the_actual_inverse
    (framework : Framework T)
    (flow : framework.EstablishedExactFlow)
    (time : Real) (configuration : T.FormulaConfiguration) :
    framework.exactFlowFormulaReadout.propagatorKernelAt time configuration *
        framework.exactFlowFormulaReadout.regulatedHessianKernelAt time configuration = 1 /\
      framework.exactFlowFormulaReadout.regulatedHessianKernelAt time configuration *
        framework.exactFlowFormulaReadout.propagatorKernelAt time configuration = 1 :=
  framework.exactFlowFormulaReadout.exact_flow_uses_a_genuine_two_sided_inverse
    (framework.exact_flow_calculation_retains_equation_two_formula flow.1.1 flow.1.2).2
    time configuration

def InfraredEndpointCalculation (framework : Framework T) : Prop :=
  framework.EstablishedExactFlow →
    framework.infraredRegulatorVanishes framework.regulatorAt →
      framework.convergesToAtInfrared
        framework.averageActionAt framework.fullEffectiveAction

def UltravioletEndpointCalculation (framework : Framework T) : Prop :=
  framework.EstablishedExactFlow →
    framework.ultravioletRegulatorDiverges framework.regulatorAt →
      framework.convergesToAtUltraviolet
        framework.averageActionAt framework.classicalAction

def InterpolationBridge (framework : Framework T) : Prop :=
  framework.convergesToAtInfrared
      framework.averageActionAt framework.fullEffectiveAction →
    framework.convergesToAtUltraviolet
        framework.averageActionAt framework.classicalAction →
      framework.interpolatesBetween framework.averageActionAt
        framework.classicalAction framework.fullEffectiveAction

def CompleteSolutionBridge (framework : Framework T) : Prop :=
  framework.EstablishedExactFlow →
    framework.convergesToAtInfrared
        framework.averageActionAt framework.fullEffectiveAction →
      framework.ultravioletInitialValueAdequate framework.classicalAction
          framework.ultravioletScale
          (framework.averageActionAt framework.ultravioletScale) →
        framework.flowSolutionDetermines framework.exactFlowEquation
          (framework.averageActionAt framework.ultravioletScale)
          framework.fullEffectiveAction

def EndpointRouteApplicable (framework : Framework T) : Prop :=
  framework.EstablishedExactFlow ∧
    framework.regulatorPositive
      (framework.regulatorAt framework.ultravioletScale) ∧
      framework.infraredRegulatorVanishes framework.regulatorAt ∧
        framework.ultravioletRegulatorDiverges framework.regulatorAt ∧
          framework.momentumIntegralUltravioletFinite
            framework.exactFlowEquation ∧
            framework.momentumIntegralInfraredFinite
              framework.exactFlowEquation ∧
              framework.flowLocalizedNearScale framework.exactFlowEquation ∧
                framework.ultravioletInitialValueAdequate
                  framework.classicalAction framework.ultravioletScale
                  (framework.averageActionAt framework.ultravioletScale) ∧
                  framework.InfraredEndpointCalculation ∧
                    framework.UltravioletEndpointCalculation ∧
                      framework.InterpolationBridge ∧
                        framework.CompleteSolutionBridge

def EstablishedEndpointInterpolation (framework : Framework T) : Prop :=
  framework.EndpointRouteApplicable ∧
    framework.convergesToAtInfrared
      framework.averageActionAt framework.fullEffectiveAction ∧
      framework.convergesToAtUltraviolet
        framework.averageActionAt framework.classicalAction ∧
        framework.interpolatesBetween framework.averageActionAt
          framework.classicalAction framework.fullEffectiveAction ∧
          framework.flowSolutionDetermines framework.exactFlowEquation
            (framework.averageActionAt framework.ultravioletScale)
            framework.fullEffectiveAction

theorem regulator_endpoints_establish_interpolation
    (framework : Framework T)
    (route : framework.EndpointRouteApplicable) :
    framework.EstablishedEndpointInterpolation := by
  rcases route with
    ⟨exactFlow, positive, infraredCondition, ultravioletCondition,
      ultravioletFinite, infraredFinite, localized, ultravioletInitial,
      infraredCalculation, ultravioletCalculation, interpolationBridge,
      completeSolutionBridge⟩
  have route : framework.EndpointRouteApplicable :=
    ⟨exactFlow, positive, infraredCondition, ultravioletCondition,
      ultravioletFinite, infraredFinite, localized, ultravioletInitial,
      infraredCalculation, ultravioletCalculation, interpolationBridge,
      completeSolutionBridge⟩
  have infrared :=
    infraredCalculation exactFlow infraredCondition
  have ultraviolet :=
    ultravioletCalculation exactFlow ultravioletCondition
  have interpolation :=
    interpolationBridge infrared ultraviolet
  have complete :=
    completeSolutionBridge exactFlow infrared ultravioletInitial
  exact ⟨route, infrared, ultraviolet, interpolation, complete⟩

/--
The exact equation, infrared endpoint, and adequate ultraviolet initial value
have different roles.  Only the latter two are the paper-local conditions
used by the complete-solution bridge.
-/
def CompleteSolutionConditions (framework : Framework T) : Prop :=
  framework.convergesToAtInfrared
      framework.averageActionAt framework.fullEffectiveAction ∧
    framework.ultravioletInitialValueAdequate framework.classicalAction
      framework.ultravioletScale
      (framework.averageActionAt framework.ultravioletScale)

def toScaleFlowIntegrationContext
    (framework : Framework T) :
    ScaleFlowIntegrationContext
      (T.Scale → T.Description) T.FlowEquation where
  exactInfinitesimalGeneratorFor := fun equation family =>
    equation = framework.exactFlowEquation ∧
      family = framework.averageActionAt ∧
        framework.EstablishedExactFlow
  integratedScaleFlowFor := fun equation family =>
    equation = framework.exactFlowEquation ∧
      family = framework.averageActionAt ∧
        framework.flowSolutionDetermines equation
          (family framework.ultravioletScale)
          framework.fullEffectiveAction

theorem exact_flow_realizes_shared_infinitesimal_scale_generator
    (framework : Framework T)
    (established : framework.EstablishedExactFlow) :
    framework.toScaleFlowIntegrationContext
      |>.ExactInfinitesimalGeneratorAt
        framework.exactFlowEquation framework.averageActionAt :=
  ⟨rfl, rfl, established⟩

theorem complete_solution_bridge_realizes_shared_generator_integration_bridge
    (framework : Framework T)
    (bridge : framework.CompleteSolutionBridge) :
    framework.toScaleFlowIntegrationContext
      |>.IntegrationBridgeAt framework.CompleteSolutionConditions
        framework.exactFlowEquation framework.averageActionAt := by
  intro exactGenerator conditions
  exact
    ⟨rfl, rfl,
      bridge exactGenerator.2.2 conditions.1 conditions.2⟩

/--
The endpoint route supplies exactly what the shared paradigm requires beyond
the generator: infrared convergence, an adequate ultraviolet initial value,
and the paper's complete-solution bridge.
-/
theorem endpoint_route_establishes_shared_integrated_scale_flow
    (framework : Framework T)
    (route : framework.EndpointRouteApplicable) :
    framework.toScaleFlowIntegrationContext
      |>.EstablishedIntegratedScaleFlowAt
        framework.CompleteSolutionConditions
        framework.exactFlowEquation framework.averageActionAt := by
  have endpointResult :=
    framework.regulator_endpoints_establish_interpolation route
  rcases route with
    ⟨exactFlow, _positive, _infraredCondition, _ultravioletCondition,
      _ultravioletFinite, _infraredFinite, _localized, ultravioletInitial,
      _infraredCalculation, _ultravioletCalculation, _interpolationBridge,
      completeSolutionBridge⟩
  have exactGenerator :=
    framework.exact_flow_realizes_shared_infinitesimal_scale_generator
      exactFlow
  have conditions : framework.CompleteSolutionConditions :=
    ⟨endpointResult.2.1, ultravioletInitial⟩
  have sharedBridge :=
    framework
      |>.complete_solution_bridge_realizes_shared_generator_integration_bridge
        completeSolutionBridge
  exact
    exact_generator_conditions_and_bridge_establish_integrated_scale_flow
      framework.toScaleFlowIntegrationContext
      framework.CompleteSolutionConditions
      framework.exactFlowEquation framework.averageActionAt
      exactGenerator conditions sharedBridge

def DerivativeExpansionSetup (framework : Framework T) : Prop :=
  framework.derivativeExpansionSelected framework.derivativeExpansion ∧
    framework.constantFieldExpansionAvailable framework.derivativeExpansion ∧
      framework.containsGeneralQuadraticFluctuationTerms
        framework.derivativeExpansion ∧
        framework.potentialHessianCalculated framework.derivativeExpansion

def ExactPotentialProjectionCalculation
    (framework : Framework T) : Prop :=
  framework.EstablishedExactFlow →
    framework.DerivativeExpansionSetup →
      framework.potentialEquationHolds framework.exactPotentialEquation

def PotentialRouteApplicable (framework : Framework T) : Prop :=
  framework.EstablishedExactFlow ∧
    framework.DerivativeExpansionSetup ∧
      framework.ExactPotentialProjectionCalculation

/--
Raw source premises for the two shared exact-flow stages. The full-flow
source retains the regulated functional setup and exact calculation; the
projected-flow source additionally retains the derivative-expansion setup
and potential projection calculation. Neither branch stores a shared
established endpoint.
-/
def wetterichExactFlowDerivationObtains
    (framework : Framework T) :
    WetterichExactFlowDerivation -> Prop
  | .regulatedLegendreExactFlow =>
      framework.RegulatedFunctionalSetup ∧
        framework.ExactFlowCalculation
  | .derivativeExpansionPotentialFlow =>
      framework.RegulatedFunctionalSetup ∧
        framework.ExactFlowCalculation ∧
          framework.DerivativeExpansionSetup ∧
            framework.ExactPotentialProjectionCalculation

def EstablishedExactPotentialFlow (framework : Framework T) : Prop :=
  framework.PotentialRouteApplicable ∧
    framework.potentialEquationHolds framework.exactPotentialEquation

theorem constant_field_projection_establishes_exact_potential_flow
    (framework : Framework T)
    (route : framework.PotentialRouteApplicable) :
    framework.EstablishedExactPotentialFlow :=
  ⟨route, route.2.2 route.1 route.2.1⟩

def toSharedExactFlowContext
    (framework : Framework T) :
    ExactRegulatedScaleFlowContext
      T.Description T.Scale T.Regulator T.FlowEquation
        T.Truncation T.PotentialEquation where
  selectedDescriptionAt := framework.averageActionAt
  selectedRegulatorAt := framework.regulatorAt
  selectedScale := framework.ultravioletScale
  selectedExactEquation := framework.exactFlowEquation
  selectedSector := framework.derivativeExpansion
  selectedExactProjectedEquation := framework.exactPotentialEquation
  scaleDependentSetup := fun descriptionAt regulatorAt scale =>
    descriptionAt = framework.averageActionAt ∧
      regulatorAt = framework.regulatorAt ∧
        scale = framework.ultravioletScale ∧
          framework.RegulatedFunctionalSetup
  exactFlowEquationFor := fun descriptionAt regulatorAt scale equation =>
    descriptionAt = framework.averageActionAt ∧
      regulatorAt = framework.regulatorAt ∧
        scale = framework.ultravioletScale ∧
          equation = framework.exactFlowEquation ∧
          framework.flowEquationHolds equation ∧
            framework.flowUsesFullScaleDependentPropagator equation ∧
              framework.ExactFlowEquationFormulaAt
  projectionSetupFor :=
    fun descriptionAt regulatorAt scale equation sector =>
      descriptionAt = framework.averageActionAt ∧
        regulatorAt = framework.regulatorAt ∧
          scale = framework.ultravioletScale ∧
            equation = framework.exactFlowEquation ∧
            sector = framework.derivativeExpansion ∧
              framework.DerivativeExpansionSetup
  exactProjectedFlowEquationFor :=
    fun descriptionAt regulatorAt scale equation sector projectedEquation =>
      descriptionAt = framework.averageActionAt ∧
        regulatorAt = framework.regulatorAt ∧
          scale = framework.ultravioletScale ∧
            equation = framework.exactFlowEquation ∧
            sector = framework.derivativeExpansion ∧
              projectedEquation = framework.exactPotentialEquation ∧
                framework.potentialEquationHolds projectedEquation

def sharedExactFlowModel
    (framework : Framework T) :
  ExactRegulatedScaleFlowModel
      T.Description T.Scale T.Regulator T.FlowEquation
        T.Truncation T.PotentialEquation :=
  framework.toSharedExactFlowContext.selectedModel

theorem exact_regulated_scale_flow_model_retains_paper_semantics
    (framework : Framework T) :
    framework.toSharedExactFlowContext
      |>.SelectedExactRegulatedScaleFlowSemanticsAt
        framework.sharedExactFlowModel :=
  rfl

theorem regulated_functional_setup_realizes_shared_scale_setup
    (framework : Framework T)
    (setup : framework.RegulatedFunctionalSetup) :
    framework.toSharedExactFlowContext.ScaleDependentSetupAt
      framework.sharedExactFlowModel :=
  ⟨rfl, rfl, rfl, setup⟩

theorem regulated_functional_setup_realizes_shared_selected_scale_setup
    (framework : Framework T)
    (setup : framework.RegulatedFunctionalSetup) :
    framework.toSharedExactFlowContext.SelectedScaleDependentSetupAt
      framework.sharedExactFlowModel :=
  ⟨framework.exact_regulated_scale_flow_model_retains_paper_semantics,
    framework.regulated_functional_setup_realizes_shared_scale_setup setup⟩

theorem exact_flow_calculation_realizes_shared_calculation
    (framework : Framework T)
    (calculation : framework.ExactFlowCalculation) :
    framework.toSharedExactFlowContext.ExactFlowCalculationAt
      framework.sharedExactFlowModel := by
  intro sharedSetup
  have result := calculation sharedSetup.2.2.2
  exact ⟨rfl, rfl, rfl, rfl, result.1, result.2.1,
    framework.exact_flow_calculation_retains_equation_two_formula
      sharedSetup.2.2.2 calculation⟩

theorem wetterich_inputs_make_shared_exact_flow_route_applicable
    (framework : Framework T)
    (route : framework.ExactFlowRouteApplicable) :
    framework.toSharedExactFlowContext.ExactFlowRouteApplicableAt
      framework.sharedExactFlowModel :=
  framework.toSharedExactFlowContext
    |>.setup_and_calculation_make_exact_flow_route_applicable
      framework.exact_regulated_scale_flow_model_retains_paper_semantics
      (framework
        |>.regulated_functional_setup_realizes_shared_scale_setup route.1)
      (framework
        |>.exact_flow_calculation_realizes_shared_calculation route.2)

/--
The typed regulated-Legendre source reconstructs the raw shared full-flow
route rather than storing an established exact-flow endpoint.
-/
theorem
    wetterich_exact_flow_source_derivation_makes_shared_route_applicable
    (framework : Framework T)
    (source :
      framework.wetterichExactFlowDerivationObtains
        .regulatedLegendreExactFlow) :
    framework.toSharedExactFlowContext.ExactFlowRouteApplicableAt
      framework.sharedExactFlowModel := by
  rcases source with ⟨setup, calculation⟩
  exact
    framework
      |>.wetterich_inputs_make_shared_exact_flow_route_applicable
        ⟨setup, calculation⟩

/-- The raw regulated-Legendre route realizes the ordinary explanation. -/
theorem
    wetterich_inputs_realize_structural_exact_regulated_flow_explanation
    (framework : Framework T)
    (route : framework.ExactFlowRouteApplicable) :
    framework.toSharedExactFlowContext
      |>.DirectStructuralExactRegulatedFlowExplanationAt
        framework.sharedExactFlowModel :=
  framework.toSharedExactFlowContext
    |>.applicable_exact_flow_route_realizes_structural_exact_regulated_flow_explanation
      (framework
        |>.wetterich_inputs_make_shared_exact_flow_route_applicable route)

/--
The original regulated-Legendre derivation realizes a source-sensitive
full-flow explanation without consuming an established endpoint.
-/
theorem
    wetterich_source_inputs_realize_source_structural_exact_regulated_flow_explanation
    (framework : Framework T)
    (source :
      framework.wetterichExactFlowDerivationObtains
        .regulatedLegendreExactFlow) :
    framework.toSharedExactFlowContext
      |>.DirectSourceStructuralExactRegulatedFlowExplanationAt
        framework.sharedExactFlowModel .regulatedLegendreExactFlow
          framework.wetterichExactFlowDerivationObtains :=
  framework.toSharedExactFlowContext
    |>.source_derivation_and_applicable_exact_flow_route_realize_source_structural_exact_regulated_flow_explanation
      .regulatedLegendreExactFlow framework.wetterichExactFlowDerivationObtains
      source
      (framework
        |>.wetterich_exact_flow_source_derivation_makes_shared_route_applicable
          source)

theorem wetterich_exact_flow_realizes_shared_exact_regulated_scale_flow
    (framework : Framework T)
    (route : framework.ExactFlowRouteApplicable) :
    framework.toSharedExactFlowContext
      |>.EstablishedExactRegulatedScaleFlowAt
        framework.sharedExactFlowModel :=
  framework.toSharedExactFlowContext
    |>.applicable_route_establishes_exact_regulated_scale_flow
      (framework
        |>.wetterich_inputs_make_shared_exact_flow_route_applicable route)

/--
The completed shared exact-flow endpoint is classified as Wetterich's exact
infinitesimal scale generator through the paper-local effective-average-action
semantics. Integrated ultraviolet-to-infrared flow remains a separate endpoint
route with additional boundary and solution hypotheses.

Primary-source anchor: the original article's regulated functional
construction and exact full-propagator flow equation.
-/
theorem wetterich_shared_exact_flow_realizes_exact_infinitesimal_generator
    (framework : Framework T)
    (route : framework.ExactFlowRouteApplicable) :
    framework.toScaleFlowIntegrationContext
      |>.ExactInfinitesimalGeneratorAt
        framework.exactFlowEquation framework.averageActionAt := by
  apply
    framework.toSharedExactFlowContext
      |>.established_exact_regulated_flow_with_scale_generator_semantics_realizes_exact_infinitesimal_generator
        framework.toScaleFlowIntegrationContext
        (framework.wetterich_exact_flow_realizes_shared_exact_regulated_scale_flow
          route)
  intro exactTechnicalFlow
  exact
    framework.exact_flow_realizes_shared_infinitesimal_scale_generator
      ⟨route,
        exactTechnicalFlow.2.2.2.2.1,
        exactTechnicalFlow.2.2.2.2.2.1⟩

/-- The shared endpoint retains the paper's actual operator equation and source families. -/
theorem established_shared_flow_retains_the_selected_formula
    (framework : Framework T)
    (flow : framework.toSharedExactFlowContext.EstablishedExactRegulatedScaleFlowAt
      framework.sharedExactFlowModel) :
    framework.ExactFlowEquationFormulaAt := by
  have physical := flow.2.2
  exact physical.2.2.2.2.2.2

theorem established_shared_flow_retains_the_actual_inverse
    (framework : Framework T)
    (flow : framework.toSharedExactFlowContext.EstablishedExactRegulatedScaleFlowAt
      framework.sharedExactFlowModel)
    (time : Real) (configuration : T.FormulaConfiguration) :
    framework.exactFlowFormulaReadout.ConnectedInverseIdentityAt time configuration :=
  framework.exactFlowFormulaReadout.exact_flow_retains_the_connected_inverse_identity
    (framework.established_shared_flow_retains_the_selected_formula flow).2
    time configuration

theorem derivative_expansion_realizes_shared_projection_setup
    (framework : Framework T)
    (setup : framework.DerivativeExpansionSetup) :
    framework.toSharedExactFlowContext.ProjectionSetupAt
      framework.sharedExactFlowModel :=
  ⟨rfl, rfl, rfl, rfl, rfl, setup⟩

theorem potential_calculation_realizes_shared_exact_projection
    (framework : Framework T)
    (flowRoute : framework.ExactFlowRouteApplicable)
    (calculation : framework.ExactPotentialProjectionCalculation) :
    framework.toSharedExactFlowContext.ExactProjectionCalculationAt
      framework.sharedExactFlowModel := by
  intro sharedFlow sharedSetup
  rcases sharedFlow.2.2 with
    ⟨_sharedDescription, _sharedRegulator, _sharedScale, _sharedEquation,
      holds, fullPropagator⟩
  rcases sharedSetup with
    ⟨_projectionDescription, _projectionRegulator, _projectionScale,
      _projectionEquation, _projectionSector, localSetup⟩
  have localFlow : framework.EstablishedExactFlow :=
    ⟨flowRoute, holds, fullPropagator.1⟩
  have projected := calculation localFlow localSetup
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, projected⟩

theorem wetterich_inputs_make_shared_projection_route_applicable
    (framework : Framework T)
    (route : framework.PotentialRouteApplicable) :
    framework.toSharedExactFlowContext.ExactProjectionRouteApplicableAt
      framework.sharedExactFlowModel := by
  rcases route with ⟨localFlow, setup, calculation⟩
  exact
    framework.toSharedExactFlowContext
      |>.exact_flow_projection_inputs_make_route_applicable
        (framework
          |>.wetterich_exact_flow_realizes_shared_exact_regulated_scale_flow
            localFlow.1)
        (framework
          |>.derivative_expansion_realizes_shared_projection_setup setup)
        (framework
          |>.potential_calculation_realizes_shared_exact_projection
            localFlow.1 calculation)

/--
The typed derivative-expansion source reconstructs the complete shared
projected-flow route from raw full-flow and projection premises.
-/
theorem
    wetterich_projection_source_derivation_makes_shared_route_applicable
    (framework : Framework T)
    (source :
      framework.wetterichExactFlowDerivationObtains
        .derivativeExpansionPotentialFlow) :
    framework.toSharedExactFlowContext.ExactProjectionRouteApplicableAt
      framework.sharedExactFlowModel := by
  rcases source with
    ⟨flowSetup, flowCalculation, projectionSetup, projectionCalculation⟩
  have localFlowRoute : framework.ExactFlowRouteApplicable :=
    ⟨flowSetup, flowCalculation⟩
  exact
    framework
      |>.wetterich_inputs_make_shared_projection_route_applicable
        ⟨framework
            |>.regulated_legendre_calculation_establishes_exact_flow
              localFlowRoute,
          projectionSetup, projectionCalculation⟩

/-- The raw derivative-expansion route realizes the ordinary explanation. -/
theorem
    wetterich_projection_inputs_realize_structural_exact_projected_scale_flow_explanation
    (framework : Framework T)
    (route : framework.PotentialRouteApplicable) :
    framework.toSharedExactFlowContext
      |>.DirectStructuralExactProjectedScaleFlowExplanationAt
        framework.sharedExactFlowModel :=
  framework.toSharedExactFlowContext
    |>.applicable_projection_route_realizes_structural_exact_projected_scale_flow_explanation
      (framework
        |>.wetterich_inputs_make_shared_projection_route_applicable route)

/--
The original derivative-expansion source realizes a source-sensitive
projected-flow explanation without consuming an established endpoint.
-/
theorem
    wetterich_projection_source_inputs_realize_source_structural_exact_projected_scale_flow_explanation
    (framework : Framework T)
    (source :
      framework.wetterichExactFlowDerivationObtains
        .derivativeExpansionPotentialFlow) :
    framework.toSharedExactFlowContext
      |>.DirectSourceStructuralExactProjectedScaleFlowExplanationAt
        framework.sharedExactFlowModel .derivativeExpansionPotentialFlow
          framework.wetterichExactFlowDerivationObtains :=
  framework.toSharedExactFlowContext
    |>.source_derivation_and_applicable_projection_route_realize_source_structural_exact_projected_scale_flow_explanation
      .derivativeExpansionPotentialFlow
      framework.wetterichExactFlowDerivationObtains source
      (framework
        |>.wetterich_projection_source_derivation_makes_shared_route_applicable
          source)

theorem wetterich_potential_realizes_shared_exact_projected_scale_flow
    (framework : Framework T)
    (route : framework.PotentialRouteApplicable) :
    framework.toSharedExactFlowContext
      |>.EstablishedExactProjectedScaleFlowAt
        framework.sharedExactFlowModel :=
  framework.toSharedExactFlowContext
    |>.applicable_projection_establishes_exact_projected_scale_flow
      (framework
        |>.wetterich_inputs_make_shared_projection_route_applicable route)

theorem
    wetterich_projection_exhibits_nonvacuous_shared_exact_projected_scale_flow
    (framework : Framework T)
    (route : framework.PotentialRouteApplicable) :
    framework.sharedExactFlowModel
      |>.NonvacuousExactProjectedScaleFlowAt :=
  framework.toSharedExactFlowContext
    |>.established_projection_exhibits_nonvacuous_exact_projected_scale_flow
      (framework
        |>.wetterich_potential_realizes_shared_exact_projected_scale_flow
          route)

def toSharedExactFlowInterpretation
    (framework : Framework T) :
    ExactRegulatedScaleFlowInterpretation
      WetterichTheory WetterichWorld
        T.Description T.Scale T.Regulator T.FlowEquation
          T.Truncation T.PotentialEquation where
  theoryUsesFlowModel := framework.theoryUsesSharedExactFlowModel
  flowModelRepresentsWorld :=
    framework.sharedExactFlowModelRepresentsWorld
  theoryClaim := framework.theorySharedExactFlowClaim
  physicalClaim := framework.physicalSharedExactFlowClaim

/--
The abstract and p. 90 define the average-action family, its regulator, an
actual scale, and the regulated functional setup for scalar-field critical
systems before deriving the exact evolution equation. Grounding uses that
selected setup, its physical representation, and claim-by-claim
interpretation; it assumes no exact flow equation or projected potential flow.
-/
theorem wetterich_model_inputs_establish_shared_grounding
    (framework : Framework T)
    (setup : framework.RegulatedFunctionalSetup)
    (modelUse :
      framework.theoryUsesSharedExactFlowModel
        .effectiveAverageActionFlow framework.sharedExactFlowModel)
    (representation :
      framework.sharedExactFlowModelRepresentsWorld
        framework.sharedExactFlowModel .selectedScalarFieldSystem)
    (theoryTransfer :
      ∀ claim,
        framework.toSharedExactFlowContext.ExactFlowClaimHoldsAt
            framework.sharedExactFlowModel claim →
          framework.theorySharedExactFlowClaim
            .effectiveAverageActionFlow framework.sharedExactFlowModel claim)
    (physicalTransfer :
      ∀ claim,
        framework.toSharedExactFlowContext.ExactFlowClaimHoldsAt
            framework.sharedExactFlowModel claim →
          framework.physicalSharedExactFlowClaim
            .selectedScalarFieldSystem framework.sharedExactFlowModel claim) :
    framework.toSharedExactFlowContext
      |>.TheoryModelGroundingAt
        framework.toSharedExactFlowInterpretation
          .effectiveAverageActionFlow .selectedScalarFieldSystem
            framework.sharedExactFlowModel := by
  apply
    framework.toSharedExactFlowContext
      |>.theory_model_inputs_establish_grounding
        framework.toSharedExactFlowInterpretation
  · exact
      framework
        |>.regulated_functional_setup_realizes_shared_selected_scale_setup
          setup
  · exact modelUse
  · exact representation
  · exact theoryTransfer
  · exact physicalTransfer

theorem wetterich_projection_establishes_grounded_shared_flow
    (framework : Framework T)
    (route : framework.PotentialRouteApplicable)
    (modelUse :
      framework.theoryUsesSharedExactFlowModel
        .effectiveAverageActionFlow framework.sharedExactFlowModel)
    (representation :
      framework.sharedExactFlowModelRepresentsWorld
        framework.sharedExactFlowModel .selectedScalarFieldSystem)
    (theoryTransfer :
      ∀ claim,
        framework.toSharedExactFlowContext.ExactFlowClaimHoldsAt
            framework.sharedExactFlowModel claim →
          framework.theorySharedExactFlowClaim
            .effectiveAverageActionFlow framework.sharedExactFlowModel claim)
    (physicalTransfer :
      ∀ claim,
        framework.toSharedExactFlowContext.ExactFlowClaimHoldsAt
            framework.sharedExactFlowModel claim →
          framework.physicalSharedExactFlowClaim
            .selectedScalarFieldSystem framework.sharedExactFlowModel claim) :
    framework.toSharedExactFlowContext
      |>.TheoryModelGroundedExactProjectedScaleFlowAt
        framework.toSharedExactFlowInterpretation
          .effectiveAverageActionFlow .selectedScalarFieldSystem
            framework.sharedExactFlowModel := by
  have established :=
    framework
      |>.wetterich_potential_realizes_shared_exact_projected_scale_flow
        route
  exact
    framework.toSharedExactFlowContext
      |>.established_projection_and_grounding_establish_grounded_result
        framework.toSharedExactFlowInterpretation
          .effectiveAverageActionFlow .selectedScalarFieldSystem
            framework.sharedExactFlowModel established
              (framework
                |>.wetterich_model_inputs_establish_shared_grounding
                  route.1.1.1 modelUse representation
                    theoryTransfer physicalTransfer)

theorem grounded_wetterich_flow_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.toSharedExactFlowContext
        |>.TheoryModelGroundedExactProjectedScaleFlowAt
          framework.toSharedExactFlowInterpretation
            .effectiveAverageActionFlow .selectedScalarFieldSystem
              framework.sharedExactFlowModel) :
    ∀ claim,
      (framework.toSharedExactFlowContext.toTheoryModelContext
        framework.toSharedExactFlowInterpretation
        |>.theoryEntails
          (ExactRegulatedScaleFlowContext.flowTheoryAt
            .effectiveAverageActionFlow framework.sharedExactFlowModel)
          claim ()) ∧
        (framework.toSharedExactFlowContext.toTheoryModelContext
          framework.toSharedExactFlowInterpretation
          |>.trueIn
            (ExactRegulatedScaleFlowContext.flowWorldAt
              .selectedScalarFieldSystem framework.sharedExactFlowModel)
            claim ()) :=
  framework.toSharedExactFlowContext
    |>.grounded_projection_transfers_all_shared_claims
      framework.toSharedExactFlowInterpretation grounded

def TruncationSetup (framework : Framework T) : Prop :=
  framework.truncationSelected framework.localPotentialTruncation ∧
    framework.regulatorChoiceCompatibleWithTruncation
      framework.regulatorAt framework.localPotentialTruncation ∧
      framework.waveFunctionDerivativeTermsNeglected
        framework.localPotentialTruncation ∧
        framework.additionalKineticTermNeglected
          framework.localPotentialTruncation

def ApproximatePotentialReductionCalculation
    (framework : Framework T) : Prop :=
  framework.EstablishedExactPotentialFlow →
    framework.TruncationSetup →
      framework.potentialEquationHolds framework.approximatePotentialEquation

def SystematicCorrectionBridge (framework : Framework T) : Prop :=
  framework.EstablishedExactPotentialFlow →
    framework.potentialEquationHolds framework.approximatePotentialEquation →
      framework.systematicCorrectionsAvailable
        framework.exactPotentialEquation
        framework.approximatePotentialEquation

def TruncationRouteApplicable (framework : Framework T) : Prop :=
  framework.EstablishedExactPotentialFlow ∧
    framework.TruncationSetup ∧
      framework.ApproximatePotentialReductionCalculation ∧
        framework.neglectedTermsExpectedToVanishAtZeroAnomalousDimension
          framework.localPotentialTruncation ∧
          framework.priorApplicationsSupportUsefulness
            framework.localPotentialTruncation ∧
            framework.SystematicCorrectionBridge ∧
              framework.quantitativeErrorControlLeftOpen
                framework.localPotentialTruncation

def QualifiedUsefulTruncation (framework : Framework T) : Prop :=
  framework.potentialEquationHolds framework.approximatePotentialEquation ∧
    framework.neglectedTermsExpectedToVanishAtZeroAnomalousDimension
      framework.localPotentialTruncation ∧
      framework.priorApplicationsSupportUsefulness
        framework.localPotentialTruncation ∧
        framework.systematicCorrectionsAvailable
          framework.exactPotentialEquation
          framework.approximatePotentialEquation ∧
          framework.quantitativeErrorControlLeftOpen
            framework.localPotentialTruncation

def EstablishedQualifiedTruncation (framework : Framework T) : Prop :=
  framework.TruncationRouteApplicable ∧
    framework.QualifiedUsefulTruncation

theorem exact_potential_flow_supports_qualified_truncation
    (framework : Framework T)
    (route : framework.TruncationRouteApplicable) :
    framework.EstablishedQualifiedTruncation := by
  have approximate := route.2.2.1 route.1 route.2.1
  have corrections := route.2.2.2.2.2.1 route.1 approximate
  exact
    ⟨route,
      approximate,
      route.2.2.2.1,
      route.2.2.2.2.1,
      corrections,
      route.2.2.2.2.2.2⟩

/--
The paper does not provide the regime, an inhabited target-prediction sector,
prediction agreement, and quantitative accuracy needed for the stronger
foundation-level notion. This theorem states exactly what an additional
calculation would have to establish.
-/
theorem explicit_prediction_control_would_establish_controlled_approximation
    (framework : Framework T)
    (validApproximate :
      framework.validity.validAt
        framework.localPotentialTruncation framework.selectedRegime)
    (validTarget :
      framework.validity.validAt
        framework.derivativeExpansion framework.selectedRegime)
    (activeTarget :
      framework.toApproximationContext.ActiveTargetSectorAt
        framework.derivativeExpansion framework.selectedRegime
          framework.selectedObservableSector)
    (predictionControl :
      framework.predictions.Approximates framework.agreesWithin
        framework.localPotentialTruncation framework.derivativeExpansion
        framework.selectedRegime framework.selectedObservableSector
        framework.selectedAccuracy) :
    framework.toApproximationContext.ControlledApproximation
      framework.localPotentialTruncation framework.derivativeExpansion
      framework.selectedRegime framework.selectedObservableSector
      framework.selectedAccuracy :=
  ⟨validApproximate, validTarget, activeTarget, predictionControl⟩

def SharperRegulatorZeroModeQualificationAt
    (framework : Framework T) : Prop :=
  framework.zeroModeLimitProblemForSharperRegulator framework.regulatorAt ∧
    framework.regulatorShapeFormulaRepresentsAt
        framework.regulatorShapeFormulaReadout framework.regulatorAt ∧
      (framework.regulatorShapeFormulaReadout
        |>.SharperRegulatorNoncommutationAt)

def SofterRegulatorZeroModeQualificationAt
    (framework : Framework T) : Prop :=
  framework.zeroModeUltravioletProblemForSofterRegulator
      framework.regulatorAt ∧
    framework.regulatorShapeFormulaRepresentsAt
        framework.regulatorShapeFormulaReadout framework.regulatorAt ∧
      (framework.regulatorShapeFormulaReadout
        |>.SofterRegulatorUltravioletFailureAt)

def NaturalMasslikeRegulatorQualificationAt
    (framework : Framework T) : Prop :=
  framework.naturalMasslikeRegulatorAvoidsTheseComplications
      framework.regulatorAt ∧
    framework.regulatorShapeFormulaRepresentsAt
        framework.regulatorShapeFormulaReadout framework.regulatorAt ∧
      (framework.regulatorShapeFormulaReadout
        |>.PreferredRegulatorCommutationAt)

def ScopeQualifications (framework : Framework T) : Prop :=
  framework.SharperRegulatorZeroModeQualificationAt ∧
    framework.SofterRegulatorZeroModeQualificationAt ∧
      framework.NaturalMasslikeRegulatorQualificationAt ∧
        framework.exactConstrainedAverageActionCorrespondenceLeftOpen
          framework.classicalAction framework.averageActionAt

theorem scope_qualifications_distinguish_commuting_preferred_and_noncommuting_sharper_shapes
    (framework : Framework T)
    (scope : framework.ScopeQualifications) :
    (framework.regulatorShapeFormulaReadout.toOrderedRegulatorLimitContext
        |>.NonvacuousOrderCommutationAt
          .preferred .zeroMomentum .infraredScale () ()) ∧
      (framework.regulatorShapeFormulaReadout.toOrderedRegulatorLimitContext
        |>.NoncommutingEstablishedOrdersAt
          .sharper .zeroMomentum .infraredScale () ()) :=
  ⟨scope.2.2.1.2.2.2.2, scope.1.2.2.2.2.1⟩

theorem scope_qualifications_exclude_noncommutation_for_the_preferred_shape
    (framework : Framework T)
    (scope : framework.ScopeQualifications) :
    ¬(framework.regulatorShapeFormulaReadout.toOrderedRegulatorLimitContext
        |>.NoncommutingEstablishedOrdersAt
          .preferred .zeroMomentum .infraredScale () ()) :=
  OrderedLimitContext.nonvacuous_commutation_excludes_established_noncommutation
    framework.regulatorShapeFormulaReadout.toOrderedRegulatorLimitContext
      .preferred .zeroMomentum .infraredScale () ()
      (framework
        |>.scope_qualifications_distinguish_commuting_preferred_and_noncommuting_sharper_shapes
          scope).1

def CompleteTechnicalResult (framework : Framework T) : Prop :=
  framework.EstablishedExactFlow ∧
    framework.EstablishedEndpointInterpolation ∧
      framework.EstablishedExactPotentialFlow ∧
        framework.EstablishedQualifiedTruncation ∧
          framework.ScopeQualifications

def SelectedFlowClaim : FlowClaim → Prop
  | .exactEffectiveActionFlow => True
  | .classicalToFullInterpolation => True
  | .exactPotentialFlow => True
  | .qualifiedUsefulTruncation => True

def ModelRealizationBridge (framework : Framework T) : Prop :=
  framework.CompleteTechnicalResult →
    ∀ claim,
      SelectedFlowClaim claim →
        framework.modelEntails
          framework.flowModel claim framework.selectedRegime

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.toTheoryModelContext.ModelConclusionsTransferToTheory
      framework.flowModel .effectiveAverageActionFlow
        framework.selectedRegime ∧
    framework.toTheoryModelContext.ModelConclusionsAreWorldSound
      framework.flowModel .selectedScalarFieldSystem
        framework.selectedRegime

def GroundedScopedConclusion (framework : Framework T) : Prop :=
  framework.CompleteTechnicalResult ∧
    framework.TheoryModelGrounding ∧
      ∀ claim,
        SelectedFlowClaim claim →
          framework.theoryEntails .effectiveAverageActionFlow claim
              framework.selectedRegime ∧
            framework.trueIn .selectedScalarFieldSystem claim
              framework.selectedRegime

theorem complete_routes_establish_grounded_scoped_conclusion
    (framework : Framework T)
    (technical : framework.CompleteTechnicalResult)
    (realization : framework.ModelRealizationBridge)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedScopedConclusion := by
  refine ⟨technical, grounding, ?_⟩
  intro claim selected
  have modelClaim := realization technical claim selected
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        framework.toTheoryModelContext framework.flowModel
        .effectiveAverageActionFlow claim framework.selectedRegime
        modelClaim grounding.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        framework.toTheoryModelContext framework.flowModel
        .selectedScalarFieldSystem claim framework.selectedRegime
        modelClaim grounding.2⟩

namespace Countermodels

structure ReducedWetterichRouteReadout where
  exactFlowDerivativeValue : Real
  exactFlowTraceContributionValue : Real
  infraredRegulatorLimitValue : Real
  infraredActionMismatchValue : Real
  ultravioletGrowthRateValue : Real
  ultravioletActionMismatchValue : Real
  finiteCutoffInitialMismatchValue : Real
  finiteCutoffToleranceValue : Real
  effectiveActionValue : Real
  classicalActionValue : Real
  interpolatedInfraredActionValue : Real
  interpolatedUltravioletActionValue : Real
  potentialDerivativeValue : Real
  truncatedPotentialRightHandSideValue : Real
  omittedKineticContributionValue : Real
  anomalousDimensionValue : Real
  predictionErrorValue : Real
  predictionToleranceValue : Real
  selectedSystemIndex : Nat
  selectedRegimeIndex : Nat
  scalarSystemRepresentedAt : Nat → Nat → Prop

def exactFlowEstablished
    (readout : ReducedWetterichRouteReadout) : Prop :=
  readout.exactFlowDerivativeValue =
    readout.exactFlowTraceContributionValue

def endpointConditionsEstablished
    (readout : ReducedWetterichRouteReadout) : Prop :=
  readout.infraredRegulatorLimitValue = 0 /\
    readout.infraredActionMismatchValue = 0 /\
      0 < readout.ultravioletGrowthRateValue /\
        readout.ultravioletActionMismatchValue = 0 /\
          |readout.finiteCutoffInitialMismatchValue| ≤
              readout.finiteCutoffToleranceValue /\
            0 < readout.finiteCutoffToleranceValue

def interpolationEstablished
    (readout : ReducedWetterichRouteReadout) : Prop :=
  readout.interpolatedInfraredActionValue = readout.effectiveActionValue /\
    readout.interpolatedUltravioletActionValue = readout.classicalActionValue

def approximateEquationEstablished
    (readout : ReducedWetterichRouteReadout) : Prop :=
  readout.omittedKineticContributionValue = 0 /\
    readout.anomalousDimensionValue = 0 /\
      readout.potentialDerivativeValue =
        readout.truncatedPotentialRightHandSideValue

def controlledApproximationEstablished
    (readout : ReducedWetterichRouteReadout) : Prop :=
  |readout.predictionErrorValue| ≤ readout.predictionToleranceValue /\
    0 < readout.predictionToleranceValue

def technicalResultEstablished
    (readout : ReducedWetterichRouteReadout) : Prop :=
  exactFlowEstablished readout /\
    endpointConditionsEstablished readout /\
      interpolationEstablished readout /\
        approximateEquationEstablished readout

def physicalGroundingEstablished
    (readout : ReducedWetterichRouteReadout) : Prop :=
  readout.scalarSystemRepresentedAt
    readout.selectedSystemIndex readout.selectedRegimeIndex

noncomputable def exactWithoutEndpoints : ReducedWetterichRouteReadout where
  exactFlowDerivativeValue := 1
  exactFlowTraceContributionValue := 1
  infraredRegulatorLimitValue := 1
  infraredActionMismatchValue := 1
  ultravioletGrowthRateValue := 0
  ultravioletActionMismatchValue := 1
  finiteCutoffInitialMismatchValue := 1
  finiteCutoffToleranceValue := 0
  effectiveActionValue := 1
  classicalActionValue := 1
  interpolatedInfraredActionValue := 0
  interpolatedUltravioletActionValue := 0
  potentialDerivativeValue := 0
  truncatedPotentialRightHandSideValue := 0
  omittedKineticContributionValue := 1
  anomalousDimensionValue := 1
  predictionErrorValue := 1
  predictionToleranceValue := 0
  selectedSystemIndex := 0
  selectedRegimeIndex := 0
  scalarSystemRepresentedAt := fun system regime => system + regime = 1

theorem exact_flow_does_not_supply_endpoint_interpolation :
    exactFlowEstablished exactWithoutEndpoints /\
      Not (endpointConditionsEstablished exactWithoutEndpoints) /\
        Not (interpolationEstablished exactWithoutEndpoints) := by
  norm_num [exactFlowEstablished, endpointConditionsEstablished,
    interpolationEstablished, exactWithoutEndpoints]

noncomputable def usefulWithoutControl : ReducedWetterichRouteReadout where
  exactFlowDerivativeValue := 1
  exactFlowTraceContributionValue := 1
  infraredRegulatorLimitValue := 0
  infraredActionMismatchValue := 0
  ultravioletGrowthRateValue := 1
  ultravioletActionMismatchValue := 0
  finiteCutoffInitialMismatchValue := 0
  finiteCutoffToleranceValue := 1
  effectiveActionValue := 1
  classicalActionValue := 2
  interpolatedInfraredActionValue := 1
  interpolatedUltravioletActionValue := 2
  potentialDerivativeValue := 2
  truncatedPotentialRightHandSideValue := 2
  omittedKineticContributionValue := 0
  anomalousDimensionValue := 0
  predictionErrorValue := 1
  predictionToleranceValue := (1 / 10 : Real)
  selectedSystemIndex := 0
  selectedRegimeIndex := 0
  scalarSystemRepresentedAt := fun system regime => system + regime = 1

theorem approximate_equation_does_not_supply_quantitative_control :
    approximateEquationEstablished usefulWithoutControl /\
      Not (controlledApproximationEstablished usefulWithoutControl) := by
  norm_num [approximateEquationEstablished,
    controlledApproximationEstablished, usefulWithoutControl]

theorem completed_technical_routes_do_not_supply_grounding :
    technicalResultEstablished usefulWithoutControl /\
      Not (physicalGroundingEstablished usefulWithoutControl) := by
  norm_num [technicalResultEstablished, exactFlowEstablished,
    endpointConditionsEstablished, interpolationEstablished,
    approximateEquationEstablished, physicalGroundingEstablished,
    usefulWithoutControl]

end Countermodels

end Framework

end PhysicsLogic.Papers.Wetterich1993
