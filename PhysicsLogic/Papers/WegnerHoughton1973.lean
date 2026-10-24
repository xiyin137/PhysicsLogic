import PhysicsLogic.Framework.ExactRegulatedScaleFlow
import PhysicsLogic.Framework.LargeComponentSphericalCorrespondence
import PhysicsLogic.Paradigm.RenormalizationGroup
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Wegner-Houghton 1973

This module parses *Renormalization Group Equation for Critical Phenomena*.
It separates five parts of the paper:

* the infinitesimal momentum-shell elimination and its cumulant justification;
* momentum, volume, and field rescalings that turn the shell equation into the
  generator of the renormalization group;
* the fixed-point equation and identification of the field-rescaling
  coefficient with the anomalous exponent;
* the `4 - epsilon` calculation for the `n`-vector model;
* the independent `n → infinity` calculation and comparison with the
  spherical model.

The functional integrations, perturbative vertex calculations, nonlinear
fixed-point analysis, and exponent calculations remain explicit paper-local
hypotheses.  The shared regulated-scale-flow framework captures only the
exact full flow and the exact `n`-vector invariant projection.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WegnerHoughton1973

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.RenormalizationGroup

universe u

structure WegnerHoughtonTypes where
  Hamiltonian : Type u
  Scale : Type u
  Regulator : Type u
  FlowEquation : Type u
  Sector : Type u
  ProjectedEquation : Type u
  FixedPoint : Type u
  Exponent : Type u
  Expansion : Type u
  Dimension : Type u
  Regime : Type u
  FormulaConfiguration : Type u
  FormulaMode : Type u
  FormulaShellDirection : Type u

/--
Value-level content of the paper's basic sharp-cutoff equation (2.20).
The readout keeps the Fourier configuration, retained modes, unit-shell
directions, opposite shell direction, retained-configuration projection,
first and second Hamiltonian derivatives, primed momentum derivative, angular
shell integral, and Fourier sum distinct. The angular integral and mode sum
remain supplied mathematical operations: their definedness and the
logarithm/quotient domain are explicit obligations rather than silently
totalized functional analysis.
-/
structure SharpShellFormulaReadout
    (Configuration Mode ShellDirection : Type u) where
  hamiltonianValueAt : Real -> Configuration -> Real
  modeValueAt : Configuration -> Mode -> Real
  shellModeAt : ShellDirection -> Mode
  oppositeShellDirection : ShellDirection -> ShellDirection
  retainedConfigurationAt : Configuration -> Configuration
  firstModeDerivativeValueAt :
    Real -> Configuration -> Mode -> Real
  secondModeDerivativeValueAt :
    Real -> Configuration -> Mode -> Mode -> Real
  primedMomentumDilationDerivativeValueAt :
    Real -> Configuration -> Mode -> Real
  shellAngularIntegral : (ShellDirection -> Real) -> Real
  modeSum : (Mode -> Real) -> Real
  numberOfFourierComponents : Real
  spatialDimension : Real
  solidAngle : Real
  anomalousExponent : Real
  shellAngularIntegralDefinedAt : (ShellDirection -> Real) -> Prop
  modeSumDefinedAt : (Mode -> Real) -> Prop
  primedDerivativeOmitsMomentumDeltaAt :
    Real -> Configuration -> Mode -> Prop

namespace SharpShellFormulaReadout

variable {Configuration Mode ShellDirection : Type u}

def FlowDerivativeDomainAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection) :
    Prop :=
  forall flowParameter configuration,
    DifferentiableAt Real
      (fun flowParameter' =>
        readout.hamiltonianValueAt flowParameter' configuration)
      flowParameter

def projectedFirstModeDerivativeValueAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection)
    (flowParameter : Real) (configuration : Configuration)
    (mode : Mode) : Real :=
  readout.firstModeDerivativeValueAt flowParameter
    (readout.retainedConfigurationAt configuration) mode

def projectedShellHessianValueAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection)
    (flowParameter : Real) (configuration : Configuration)
    (direction : ShellDirection) : Real :=
  readout.secondModeDerivativeValueAt flowParameter
    (readout.retainedConfigurationAt configuration)
    (readout.shellModeAt direction)
    (readout.shellModeAt (readout.oppositeShellDirection direction))

noncomputable def shellIntegrandValueAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection)
    (flowParameter : Real) (configuration : Configuration)
    (direction : ShellDirection) : Real :=
  Real.log
      (readout.projectedShellHessianValueAt
        flowParameter configuration direction) -
    (readout.projectedFirstModeDerivativeValueAt flowParameter configuration
        (readout.shellModeAt direction) *
      readout.projectedFirstModeDerivativeValueAt flowParameter configuration
        (readout.shellModeAt
          (readout.oppositeShellDirection direction))) /
      readout.projectedShellHessianValueAt
        flowParameter configuration direction

def momentumRenumberingSummandValueAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection)
    (flowParameter : Real) (configuration : Configuration)
    (mode : Mode) : Real :=
  readout.modeValueAt configuration mode *
    readout.primedMomentumDilationDerivativeValueAt
      flowParameter configuration mode

def fieldRescalingSummandValueAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection)
    (flowParameter : Real) (configuration : Configuration)
    (mode : Mode) : Real :=
  readout.modeValueAt configuration mode *
    readout.firstModeDerivativeValueAt flowParameter configuration mode

noncomputable def shellContributionValueAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection)
    (flowParameter : Real) (configuration : Configuration) : Real :=
  (readout.numberOfFourierComponents * readout.spatialDimension /
      (2 * readout.solidAngle)) *
    readout.shellAngularIntegral
      (readout.shellIntegrandValueAt flowParameter configuration)

def momentumRenumberingContributionValueAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection)
    (flowParameter : Real) (configuration : Configuration) : Real :=
  -readout.modeSum
    (readout.momentumRenumberingSummandValueAt flowParameter configuration)

def volumeRescalingContributionValueAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection)
    (flowParameter : Real) (configuration : Configuration) : Real :=
  readout.spatialDimension *
    readout.hamiltonianValueAt flowParameter configuration

noncomputable def fieldRescalingContributionValueAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection)
    (flowParameter : Real) (configuration : Configuration) : Real :=
  ((1 / 2 : Real) *
      (2 - readout.anomalousExponent - readout.spatialDimension)) *
    readout.modeSum
      (readout.fieldRescalingSummandValueAt flowParameter configuration)

noncomputable def traceRescalingContributionValue
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection) :
    Real :=
  -((1 / 2 : Real) * (2 - readout.anomalousExponent) *
      readout.numberOfFourierComponents)

/--
The paper's shell formula is meaningful only after the angular measure,
Fourier trace, logarithm, quotient, and primed momentum derivative have the
printed domains. Positivity of the projected shell Hessian discharges both the
logarithm and denominator obligations without pretending that the paper proves
the corresponding functional-analytic facts in Lean.
-/
def FormulaDomainAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection) :
    Prop :=
  0 < readout.numberOfFourierComponents /\
    0 < readout.spatialDimension /\
      0 < readout.solidAngle /\
        (forall direction,
          readout.oppositeShellDirection
              (readout.oppositeShellDirection direction) = direction) /\
          (forall configuration,
            readout.retainedConfigurationAt
                (readout.retainedConfigurationAt configuration) =
              readout.retainedConfigurationAt configuration) /\
            (forall configuration direction,
              readout.modeValueAt
                  (readout.retainedConfigurationAt configuration)
                  (readout.shellModeAt direction) = 0) /\
              forall flowParameter configuration,
                (forall direction,
                  0 < readout.projectedShellHessianValueAt
                    flowParameter configuration direction) /\
                  readout.shellAngularIntegralDefinedAt
                    (readout.shellIntegrandValueAt
                      flowParameter configuration) /\
                    readout.modeSumDefinedAt
                      (readout.momentumRenumberingSummandValueAt
                        flowParameter configuration) /\
                      readout.modeSumDefinedAt
                        (readout.fieldRescalingSummandValueAt
                          flowParameter configuration) /\
                        forall mode,
                          readout.primedDerivativeOmitsMomentumDeltaAt
                            flowParameter configuration mode

/--
Original journal p. 403, equation (2.20):

`partial_l H = (N d / 2 Omega) int dOmega [log(P H_{e,-e})
  - (P H_e)(P H_{-e}) / (P H_{e,-e})]
  - sum_k S_k (k partial'_k) H_k + d H
  + 1/2 (2 - eta - d) sum_k S_k H_k
  - 1/2 (2 - eta) N`.

The five named contributions correspond respectively to equations
(2.14)--(2.18). The prime convention is retained by
`primedDerivativeOmitsMomentumDeltaAt`.
-/
def EquationTwentyAt
    (readout : SharpShellFormulaReadout Configuration Mode ShellDirection) :
    Prop :=
  readout.FlowDerivativeDomainAt /\
    readout.FormulaDomainAt /\
      forall flowParameter configuration,
        deriv
            (fun flowParameter' =>
              readout.hamiltonianValueAt flowParameter' configuration)
            flowParameter =
          readout.shellContributionValueAt flowParameter configuration +
            readout.momentumRenumberingContributionValueAt
              flowParameter configuration +
              readout.volumeRescalingContributionValueAt
                flowParameter configuration +
                readout.fieldRescalingContributionValueAt
                  flowParameter configuration +
                  readout.traceRescalingContributionValue

namespace Countermodels

/--
The differentiable Hamiltonian, retained-shell projection, positive Hessian,
defined angular integral/Fourier traces, and primed-derivative convention do
not by themselves supply the equation-(2.20) equality.
-/
def NamedExactGeneratorOutputAt
    (readout :
      SharpShellFormulaReadout Configuration Mode ShellDirection) : Prop :=
  readout.FlowDerivativeDomainAt /\ readout.FormulaDomainAt

noncomputable def wrongNamedGeneratorOutput :
    SharpShellFormulaReadout Unit Unit Unit where
  hamiltonianValueAt := fun flowParameter _ => flowParameter
  modeValueAt := fun _ _ => 0
  shellModeAt := fun _ => ()
  oppositeShellDirection := id
  retainedConfigurationAt := id
  firstModeDerivativeValueAt := fun _ _ _ => 0
  secondModeDerivativeValueAt := fun _ _ _ _ => 1
  primedMomentumDilationDerivativeValueAt := fun _ _ _ => 0
  shellAngularIntegral := fun _ => 0
  modeSum := fun _ => 0
  numberOfFourierComponents := 1
  spatialDimension := 1
  solidAngle := 1
  anomalousExponent := 0
  shellAngularIntegralDefinedAt := fun _ => True
  modeSumDefinedAt := fun _ => True
  primedDerivativeOmitsMomentumDeltaAt := fun _ _ _ => True

theorem named_exact_generator_output_does_not_supply_equation_twenty :
    NamedExactGeneratorOutputAt wrongNamedGeneratorOutput /\
      Not wrongNamedGeneratorOutput.EquationTwentyAt := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro flowParameter configuration
      fun_prop
    · norm_num [FormulaDomainAt, wrongNamedGeneratorOutput,
        projectedShellHessianValueAt, shellIntegrandValueAt,
        projectedFirstModeDerivativeValueAt,
        momentumRenumberingSummandValueAt, fieldRescalingSummandValueAt]
  intro formula
  have equation := formula.2.2 (0 : Real) ()
  norm_num [wrongNamedGeneratorOutput, EquationTwentyAt,
    shellContributionValueAt, shellIntegrandValueAt,
    projectedFirstModeDerivativeValueAt, projectedShellHessianValueAt,
    momentumRenumberingContributionValueAt,
    momentumRenumberingSummandValueAt, volumeRescalingContributionValueAt,
    fieldRescalingContributionValueAt, fieldRescalingSummandValueAt,
    traceRescalingContributionValue] at equation

end Countermodels

end SharpShellFormulaReadout

/--
Paper-local value readout for the controlled `ε = 4 - d` calculation on
printed pp. 405-406. The fields are truncated perturbative values, not exact
finite-`ε` observables: equations (3.20), (3.21), (3.30), and (3.32) retain the
coefficients that the supplied vertex calculation extracts.
-/
structure EpsilonExpansionFormulaReadout (T : WegnerHoughtonTypes) where
  exactGeneratorEquation : T.FlowEquation
  expansion : T.Expansion
  dimension : T.Dimension
  gaussianFixedPoint : T.FixedPoint
  interactingFixedPoint : T.FixedPoint
  anomalousExponent : T.Exponent
  thermalExponent : T.Exponent
  regime : T.Regime
  componentCountValue : Real
  epsilonValue : Real
  dimensionValue : Real
  momentumSquaredValue : Real
  quarticCouplingThroughFirstOrderValue : Real
  quadraticPotentialThroughFirstOrderValue : Real
  anomalousExponentThroughSecondOrderValue : Real
  thermalEigenvalueThroughFirstOrderValue : Real

namespace EpsilonExpansionFormulaReadout

variable {T : WegnerHoughtonTypes}

/--
The expansion is selected on the positive-`ε` side of four dimensions with a
positive number of vector components. The equalities below are the printed
truncated values; this domain does not claim convergence at finite `ε`.
-/
def FormulaDomainAt
    (readout : EpsilonExpansionFormulaReadout T) : Prop :=
  0 < readout.componentCountValue /\
    0 < readout.epsilonValue /\
      0 < readout.dimensionValue /\
        readout.epsilonValue = 4 - readout.dimensionValue

/--
Printed p. 406, equations (3.20)-(3.21): the interacting quartic coupling and
quadratic potential are retained through first order in `ε`.
-/
def EquationsThreeTwentyAndThreeTwentyOneAt
    (readout : EpsilonExpansionFormulaReadout T) : Prop :=
  readout.quarticCouplingThroughFirstOrderValue =
      readout.epsilonValue /
        (2 * (1 + 8 / readout.componentCountValue)) /\
    readout.quadraticPotentialThroughFirstOrderValue =
      readout.momentumSquaredValue -
        ((readout.componentCountValue + 2) /
            (2 * (readout.componentCountValue + 8))) *
          readout.epsilonValue

/--
Printed p. 406, equation (3.30): the anomalous exponent retained through
second order in `ε`.
-/
def EquationThreeThirtyAt
    (readout : EpsilonExpansionFormulaReadout T) : Prop :=
  readout.anomalousExponentThroughSecondOrderValue =
    (1 / 2 : Real) * readout.epsilonValue ^ 2 *
      (readout.componentCountValue + 2) /
        (readout.componentCountValue + 8) ^ 2

/--
Printed p. 406, equation (3.32): the thermal eigenvalue retained through first
order in `ε`.
-/
def EquationThreeThirtyTwoAt
    (readout : EpsilonExpansionFormulaReadout T) : Prop :=
  readout.thermalEigenvalueThroughFirstOrderValue =
    2 -
      (readout.componentCountValue + 2) /
          (readout.componentCountValue + 8) *
        readout.epsilonValue

def SourceFormulaAt
    (readout : EpsilonExpansionFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationsThreeTwentyAndThreeTwentyOneAt /\
      readout.EquationThreeThirtyAt /\
        readout.EquationThreeThirtyTwoAt

theorem positive_component_domain_keeps_denominators_nonzero
    (readout : EpsilonExpansionFormulaReadout T)
    (domain : readout.FormulaDomainAt) :
    readout.componentCountValue ≠ 0 /\
      readout.componentCountValue + 8 ≠ 0 /\
        1 + 8 / readout.componentCountValue ≠ 0 := by
  constructor
  · exact ne_of_gt domain.1
  · constructor
    · exact ne_of_gt (add_pos_of_pos_of_nonneg domain.1 (by norm_num))
    · exact ne_of_gt
        (add_pos (by norm_num) (div_pos (by norm_num) domain.1))

/--
At `ε = 0`, the retained truncated interacting values reduce to the Gaussian
quartic, quadratic, anomalous-exponent, and thermal-eigenvalue values. This is
a statement about the printed truncations, not a finite-`ε` convergence proof.
-/
theorem zero_epsilon_reduces_truncated_values_to_gaussian_values
    (readout : EpsilonExpansionFormulaReadout T)
    (coefficients :
      readout.EquationsThreeTwentyAndThreeTwentyOneAt)
    (anomalous : readout.EquationThreeThirtyAt)
    (thermal : readout.EquationThreeThirtyTwoAt)
    (zeroEpsilon : readout.epsilonValue = 0) :
    readout.quarticCouplingThroughFirstOrderValue = 0 /\
      readout.quadraticPotentialThroughFirstOrderValue =
        readout.momentumSquaredValue /\
        readout.anomalousExponentThroughSecondOrderValue = 0 /\
          readout.thermalEigenvalueThroughFirstOrderValue = 2 := by
  rcases coefficients with ⟨quartic, quadratic⟩
  unfold EquationThreeThirtyAt at anomalous
  unfold EquationThreeThirtyTwoAt at thermal
  rw [zeroEpsilon] at quartic quadratic anomalous thermal
  norm_num at quartic quadratic anomalous thermal
  have anomalousZero :
      readout.anomalousExponentThroughSecondOrderValue = 0 := by
    calc
      readout.anomalousExponentThroughSecondOrderValue =
          0 * (readout.componentCountValue + 2) /
            (readout.componentCountValue + 8) ^ 2 := anomalous
      _ = 0 := by rw [zero_mul, zero_div]
  exact ⟨quartic, quadratic, anomalousZero, thermal⟩

namespace Countermodels

def formulaTestTypes : WegnerHoughtonTypes where
  Hamiltonian := Unit
  Scale := Unit
  Regulator := Unit
  FlowEquation := Unit
  Sector := Unit
  ProjectedEquation := Unit
  FixedPoint := Unit
  Exponent := Unit
  Expansion := Unit
  Dimension := Unit
  Regime := Unit
  FormulaConfiguration := Unit
  FormulaMode := Unit
  FormulaShellDirection := Unit

noncomputable def wrongNamedEpsilonReadout :
    EpsilonExpansionFormulaReadout formulaTestTypes where
  exactGeneratorEquation := ()
  expansion := ()
  dimension := ()
  gaussianFixedPoint := ()
  interactingFixedPoint := ()
  anomalousExponent := ()
  thermalExponent := ()
  regime := ()
  componentCountValue := 1
  epsilonValue := 1
  dimensionValue := 3
  momentumSquaredValue := 0
  quarticCouplingThroughFirstOrderValue := 0
  quadraticPotentialThroughFirstOrderValue := -(1 / 6 : Real)
  anomalousExponentThroughSecondOrderValue := (1 / 54 : Real)
  thermalEigenvalueThroughFirstOrderValue := (5 / 3 : Real)

def NamedEpsilonExpansionOutputAt
    (readout : EpsilonExpansionFormulaReadout formulaTestTypes) : Prop :=
  readout.FormulaDomainAt /\
    readout.quadraticPotentialThroughFirstOrderValue =
        readout.momentumSquaredValue -
          ((readout.componentCountValue + 2) /
              (2 * (readout.componentCountValue + 8))) *
            readout.epsilonValue /\
      readout.EquationThreeThirtyAt /\
        readout.EquationThreeThirtyTwoAt

/--
The positive-`epsilon` domain, quadratic coefficient, anomalous exponent, and
thermal eigenvalue do not supply the independent quartic coefficient in
equations (3.20)-(3.21).
-/
theorem named_epsilon_output_does_not_supply_printed_coefficient_formulas :
    NamedEpsilonExpansionOutputAt wrongNamedEpsilonReadout /\
      Not wrongNamedEpsilonReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedEpsilonExpansionOutputAt, FormulaDomainAt,
      EquationThreeThirtyAt, EquationThreeThirtyTwoAt,
      wrongNamedEpsilonReadout]
    rfl
  · intro formulas
    have quartic := formulas.2.1.1
    norm_num [wrongNamedEpsilonReadout,
      EquationsThreeTwentyAndThreeTwentyOneAt] at quartic

end Countermodels

end EpsilonExpansionFormulaReadout

/-- Original journal pp. 408-409, equations (4.35)-(4.39), in the exact
infinite-component interacting fixed-point branch. These are not the
separate finite-component `4 - epsilon` truncations. -/
structure LargeNSphericalExponentFormulaReadout
    (T : WegnerHoughtonTypes) where
  exactGeneratorEquation : T.FlowEquation
  expansion : T.Expansion
  dimension : T.Dimension
  interactingFixedPoint : T.FixedPoint
  anomalousExponent : T.Exponent
  thermalExponent : T.Exponent
  correlationLengthExponent : T.Exponent
  specificHeatExponent : T.Exponent
  susceptibilityExponent : T.Exponent
  orderParameterExponent : T.Exponent
  regime : T.Regime
  spatialDimensionValue : Real
  inverseComponentCountValue : Real
  anomalousExponentValue : Real
  thermalEigenvalueValue : Real
  correlationLengthExponentValue : Real
  specificHeatExponentValue : Real
  susceptibilityExponentValue : Real
  orderParameterExponentValue : Real
  modeEigenvalueValueAt : Nat -> Real

namespace LargeNSphericalExponentFormulaReadout

variable {T : WegnerHoughtonTypes}

/-- The attractive interacting fixed point is selected only between the
lower and upper critical dimensions and at exactly infinite spin dimension. -/
def FormulaDomainAt
    (readout : LargeNSphericalExponentFormulaReadout T) : Prop :=
  2 < readout.spatialDimensionValue /\
    readout.spatialDimensionValue < 4 /\
      readout.inverseComponentCountValue = 0

/-- Original p. 408, equation (4.35): `y_m = d - 2m` for positive integer
interacting-fixed-point perturbations. -/
def EquationFourThirtyFiveAt
    (readout : LargeNSphericalExponentFormulaReadout T) : Prop :=
  forall mode : Nat,
    0 < mode ->
      readout.modeEigenvalueValueAt mode =
        readout.spatialDimensionValue - 2 * (mode : Real)

/-- Original p. 408, equation (4.36): the thermal perturbation is `m = 1`
and `nu = 1/y_1 = 1/(d-2)`. -/
def EquationFourThirtySixAt
    (readout : LargeNSphericalExponentFormulaReadout T) : Prop :=
  readout.thermalEigenvalueValue = readout.modeEigenvalueValueAt 1 /\
    readout.correlationLengthExponentValue =
        1 / readout.thermalEigenvalueValue /\
      readout.correlationLengthExponentValue =
        1 / (readout.spatialDimensionValue - 2)

/-- Original p. 409, equation (4.37): `alpha = 2-d nu = (d-4)/(d-2)`. -/
def EquationFourThirtySevenAt
    (readout : LargeNSphericalExponentFormulaReadout T) : Prop :=
  readout.specificHeatExponentValue =
      2 - readout.spatialDimensionValue *
        readout.correlationLengthExponentValue /\
    readout.specificHeatExponentValue =
      (readout.spatialDimensionValue - 4) /
        (readout.spatialDimensionValue - 2)

/-- Original p. 409, equation (4.38), in the exact `eta = 0` branch:
`gamma = nu(2-eta) = 2/(d-2)`. -/
def EquationFourThirtyEightAt
    (readout : LargeNSphericalExponentFormulaReadout T) : Prop :=
  readout.anomalousExponentValue = 0 /\
    readout.susceptibilityExponentValue =
        readout.correlationLengthExponentValue *
          (2 - readout.anomalousExponentValue) /\
      readout.susceptibilityExponentValue =
        2 / (readout.spatialDimensionValue - 2)

/-- Original p. 409, equation (4.39): the order-parameter exponent is
`beta = nu(d-2+eta)/2 = 1/2`. -/
def EquationFourThirtyNineAt
    (readout : LargeNSphericalExponentFormulaReadout T) : Prop :=
  readout.orderParameterExponentValue =
      readout.correlationLengthExponentValue *
          (readout.spatialDimensionValue - 2 +
            readout.anomalousExponentValue) / 2 /\
    readout.orderParameterExponentValue = (1 / 2 : Real)

def SourceFormulaAt
    (readout : LargeNSphericalExponentFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFourThirtyFiveAt /\
      readout.EquationFourThirtySixAt /\
        readout.EquationFourThirtySevenAt /\
          readout.EquationFourThirtyEightAt /\
            readout.EquationFourThirtyNineAt

theorem infinite_component_thermal_eigenvalue_is_positive
    (readout : LargeNSphericalExponentFormulaReadout T)
    (formula : readout.SourceFormulaAt) :
    0 < readout.thermalEigenvalueValue := by
  rw [formula.2.2.1.1, formula.2.1 1 (by norm_num)]
  norm_num
  exact sub_pos.mpr formula.1.1

theorem dimension_three_recovers_spherical_model_critical_indices
    (readout : LargeNSphericalExponentFormulaReadout T)
    (formula : readout.SourceFormulaAt)
    (threeDimensional : readout.spatialDimensionValue = 3) :
    readout.thermalEigenvalueValue = 1 /\
      readout.correlationLengthExponentValue = 1 /\
        readout.specificHeatExponentValue = -1 /\
          readout.susceptibilityExponentValue = 2 /\
            readout.orderParameterExponentValue = (1 / 2 : Real) /\
              readout.anomalousExponentValue = 0 := by
  have thermal := formula.2.2.1.1
  have firstMode := formula.2.1 1 (by norm_num)
  have correlation := formula.2.2.1.2.2
  have specificHeat := formula.2.2.2.1.2
  have susceptibility := formula.2.2.2.2.1.2.2
  rw [threeDimensional] at firstMode correlation specificHeat susceptibility
  norm_num at firstMode correlation specificHeat susceptibility
  rw [firstMode] at thermal
  exact
    ⟨thermal, correlation, specificHeat, susceptibility,
      formula.2.2.2.2.2.2, formula.2.2.2.2.1.1⟩

namespace Countermodels

open EpsilonExpansionFormulaReadout.Countermodels

noncomputable def wrongNamedSphericalExponentReadout :
    LargeNSphericalExponentFormulaReadout formulaTestTypes where
  exactGeneratorEquation := ()
  expansion := ()
  dimension := ()
  interactingFixedPoint := ()
  anomalousExponent := ()
  thermalExponent := ()
  correlationLengthExponent := ()
  specificHeatExponent := ()
  susceptibilityExponent := ()
  orderParameterExponent := ()
  regime := ()
  spatialDimensionValue := 3
  inverseComponentCountValue := 0
  anomalousExponentValue := 0
  thermalEigenvalueValue := 1
  correlationLengthExponentValue := 1
  specificHeatExponentValue := -1
  susceptibilityExponentValue := 1
  orderParameterExponentValue := 1 / 2
  modeEigenvalueValueAt := fun mode => 3 - 2 * (mode : Real)

def NamedInfiniteComponentSphericalAgreementAt
    (readout : LargeNSphericalExponentFormulaReadout formulaTestTypes) :
    Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFourThirtyFiveAt /\
      readout.thermalEigenvalueValue = 1 /\
        readout.correlationLengthExponentValue = 1 /\
          readout.specificHeatExponentValue = -1 /\
            readout.orderParameterExponentValue = (1 / 2 : Real) /\
              readout.anomalousExponentValue = 0

theorem
    named_spherical_model_agreement_does_not_supply_printed_susceptibility_exponent :
    NamedInfiniteComponentSphericalAgreementAt
        wrongNamedSphericalExponentReadout /\
      Not wrongNamedSphericalExponentReadout.SourceFormulaAt := by
  constructor
  · refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · norm_num [FormulaDomainAt, wrongNamedSphericalExponentReadout]
    · intro mode _positive
      rfl
  · intro formula
    have incorrect := formula.2.2.2.2.1.2.1
    norm_num [wrongNamedSphericalExponentReadout] at incorrect

end Countermodels

end LargeNSphericalExponentFormulaReadout

inductive WegnerHoughtonTheory where
  | sharpCutoffRenormalizationGroup
deriving DecidableEq, Repr

inductive WegnerHoughtonWorld where
  | criticalNVectorSystem
deriving DecidableEq, Repr

/--
Typed source tokens for the paper's two shared exact-flow stages. The
sharp-shell full-flow derivation and invariant `n`-vector projection remain
distinct instead of being identified by their neutral shared endpoints.
-/
inductive WegnerHoughtonExactFlowDerivation where
  | sharpShellExactFlow
  | invariantNVectorProjectedFlow
deriving DecidableEq, Repr

inductive WegnerSphericalCorrespondenceDerivation where
  | infiniteComponentDiagonalFixedPointAndExactCriticalIndices
deriving DecidableEq, Repr

/--
Paper-local data and proposition-valued semantics.  The structure contains no
proof of shell integration, exact flow, fixed-point existence, or exponent
agreement.
-/
structure Framework (T : WegnerHoughtonTypes) where
  effectiveHamiltonianAt : T.Scale → T.Hamiltonian
  sharpCutoffRegulatorAt : T.Scale → T.Regulator
  selectedScale : T.Scale
  shellEquation : T.FlowEquation
  exactGeneratorEquation : T.FlowEquation
  nVectorInvariantSector : T.Sector
  exactNVectorEquation : T.ProjectedEquation
  gaussianFixedPoint : T.FixedPoint
  interactingFixedPoint : T.FixedPoint
  anomalousExponent : T.Exponent
  thermalExponent : T.Exponent
  correlationLengthExponent : T.Exponent
  specificHeatExponent : T.Exponent
  susceptibilityExponent : T.Exponent
  orderParameterExponent : T.Exponent
  epsilonExpansion : T.Expansion
  largeNExpansion : T.Expansion
  selectedDimension : T.Dimension
  baseRegime : T.Regime
  epsilonRegime : T.Regime
  largeNRegime : T.Regime

  sharpShellFormulaReadout :
    SharpShellFormulaReadout
      T.FormulaConfiguration T.FormulaMode T.FormulaShellDirection
  formulaHamiltonianFamilyRepresentsAt :
    (Real -> T.FormulaConfiguration -> Real) ->
      (T.Scale -> T.Hamiltonian) -> Prop
  formulaFirstModeDerivativeFamilyRepresentsAt :
    (Real -> T.FormulaConfiguration -> T.FormulaMode -> Real) ->
      (T.Scale -> T.Hamiltonian) -> Prop
  formulaSecondModeDerivativeFamilyRepresentsAt :
    (Real -> T.FormulaConfiguration ->
      T.FormulaMode -> T.FormulaMode -> Real) ->
      (T.Scale -> T.Hamiltonian) -> Prop
  formulaPrimedMomentumDerivativeFamilyRepresentsAt :
    (Real -> T.FormulaConfiguration -> T.FormulaMode -> Real) ->
      (T.Scale -> T.Hamiltonian) -> Prop
  formulaSharpShellModesRepresentSelectedCutoffAt :
    (T.FormulaShellDirection -> T.FormulaMode) -> T.Scale -> Prop
  formulaRetainedConfigurationRepresentsCutoffProjectionAt :
    (T.FormulaConfiguration -> T.FormulaConfiguration) -> T.Scale -> Prop
  formulaAngularIntegralRepresentsUnitShellAt :
    ((T.FormulaShellDirection -> Real) -> Real) -> T.Scale -> Prop
  formulaModeSumRepresentsFourierTraceAt :
    ((T.FormulaMode -> Real) -> Real) -> T.Scale -> Prop
  formulaFourierComponentCountRepresentsAt :
    Real -> T.Scale -> Prop
  formulaSpatialDimensionRepresentsAt :
    Real -> T.Dimension -> Prop
  formulaSolidAngleRepresentsUnitShellAt :
    Real -> T.Scale -> Prop
  formulaAnomalousExponentRepresentsAt :
    Real -> T.Exponent -> Prop
  formulaExactGeneratorEquationRepresentsAt :
    SharpShellFormulaReadout
        T.FormulaConfiguration T.FormulaMode T.FormulaShellDirection ->
      T.FlowEquation -> Prop
  epsilonExpansionFormulaReadout : EpsilonExpansionFormulaReadout T
  epsilonFormulaComponentCountRepresentsAt : Real -> T.Sector -> Prop
  epsilonFormulaValueRepresentsAt : Real -> T.Expansion -> T.Regime -> Prop
  epsilonFormulaDimensionRepresentsAt : Real -> T.Dimension -> Prop
  epsilonFormulaMomentumSquaredRepresentsAt : Real -> T.Expansion -> Prop
  epsilonFormulaQuarticCouplingRepresentsAt : Real -> T.Expansion -> Prop
  epsilonFormulaQuadraticPotentialRepresentsAt : Real -> T.Expansion -> Prop
  epsilonFormulaAnomalousExponentRepresentsAt :
    Real -> T.Exponent -> T.Expansion -> Prop
  epsilonFormulaThermalEigenvalueRepresentsAt :
    Real -> T.Exponent -> T.Expansion -> Prop
  largeNSphericalFormulaReadout : LargeNSphericalExponentFormulaReadout T
  largeNFormulaDimensionRepresentsAt : Real -> T.Dimension -> Prop
  largeNFormulaInverseComponentCountRepresentsAt :
    Real -> T.Expansion -> T.Regime -> Prop
  largeNFormulaModeEigenvaluesRepresentAt :
    (Nat -> Real) -> T.Expansion -> T.Regime -> Prop
  largeNFormulaExponentValueRepresentsAt :
    Real -> T.Exponent -> T.Expansion -> Prop

  modesAboveCutoffEliminatedAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  partitionFunctionDefinedFor : T.Hamiltonian → T.Regime → Prop
  shellEliminationDefinedAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  momentumRenumberingDefinedAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  spatialRescalingDefinedAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  fieldRescalingDefinedAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  infinitesimalCutoffChangeAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  partitionFunctionInvariantUnderStepAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop

  shellExpansionCalculatedAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  infinitesimalCumulantsReduceToTwoDerivativeTermsAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  shellContributionCalculatedAsAt :
    (T.Scale → T.Hamiltonian) → T.Scale →
      T.FlowEquation → T.Regime → Prop
  momentumRescalingContributionCalculatedAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  volumeRescalingContributionCalculatedAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  fieldRescalingContributionCalculatedAt :
    (T.Scale → T.Hamiltonian) → T.Scale → T.Regime → Prop
  contributionsCombineIntoAt :
    T.FlowEquation → T.FlowEquation → T.Regime → Prop
  flowEquationHoldsAt :
    (T.Scale → T.Hamiltonian) → T.FlowEquation → T.Regime → Prop
  flowEquationExactAt :
    (T.Scale → T.Hamiltonian) → T.FlowEquation → T.Regime → Prop
  flowGeneratedByCutoffVariationAt :
    (T.Scale → T.Hamiltonian) → T.FlowEquation →
      T.Scale → T.Regime → Prop
  equationGeneratesRenormalizationGroupAt :
    T.FlowEquation → T.Regime → Prop

  stationaryUnderFlowAt :
    T.FixedPoint → T.FlowEquation → T.Regime → Prop
  nonlinearFixedPointEquationHoldsAt :
    T.FixedPoint → T.FlowEquation → T.Regime → Prop
  magneticFieldScalingCalculatedAt :
    T.FixedPoint → T.Exponent → T.Regime → Prop
  fieldRescalingCoefficientIdentifiedWithAt :
    T.Exponent → T.Regime → Prop

  nVectorProjectionSetupFor :
    (T.Scale → T.Hamiltonian) →
      (T.Scale → T.Regulator) → T.FlowEquation → T.Sector → Prop
  exactNVectorProjectedFlowEquationFor :
    (T.Scale → T.Hamiltonian) →
      (T.Scale → T.Regulator) →
        T.FlowEquation → T.Sector → T.ProjectedEquation → Prop
  nVectorGeneralizationCalculatedAt :
    T.FlowEquation → T.Expansion → T.Regime → Prop
  vertexHierarchyCalculatedAt :
    T.FlowEquation → T.Expansion → T.Regime → Prop
  gaussianFixedPointSolvesAt :
    T.FixedPoint → T.FlowEquation → T.Regime → Prop
  interactingFixedPointSolvesAt :
    T.FixedPoint → T.FlowEquation → T.Regime → Prop
  anomalousExponentCalculatedThroughSecondOrderAt :
    T.Exponent → T.Expansion → T.Regime → Prop
  thermalExponentCalculatedThroughFirstOrderAt :
    T.Exponent → T.Expansion → T.Regime → Prop
  perturbativeExponentsAgreeWithWilsonFisherAt :
    T.Exponent → T.Exponent → T.Expansion → T.Regime → Prop

  largeNLimitSelectedAt : T.Expansion → T.Regime → Prop
  offDiagonalSectorSuppressedAt :
    T.Expansion → T.Regime → Prop
  diagonalHamiltonianEquationClosesAt :
    T.FlowEquation → T.Expansion → T.Regime → Prop
  largeNFixedPointEquationReducedAt :
    T.FlowEquation → T.Expansion → T.Regime → Prop
  cuspSolutionsRejectedAsNonSingleValuedAt :
    T.Expansion → T.Regime → Prop
  smoothPhysicalSolutionsSelectedAt :
    T.Expansion → T.Regime → Prop
  largeNGaussianSolutionCalculatedAt :
    T.FixedPoint → T.Expansion → T.Regime → Prop
  largeNInteractingSolutionCalculatedAt :
    T.FixedPoint → T.Expansion → T.Regime → Prop
  exceptionalEvenDimensionsQualifiedAt :
    T.Dimension → T.Expansion → T.Regime → Prop
  sphericalModelExponentsCalculatedAt :
    T.Exponent → T.Exponent → T.Expansion → T.Regime → Prop
  largeNResultsAgreeWithSphericalModelAt :
    T.Exponent → T.Exponent → T.Expansion → T.Regime → Prop

  finiteCutoffIntegrationExpectedToYieldRecursionsAt :
    T.FlowEquation → T.Regime → Prop
  finiteCutoffRecursionsDerivedInPaperAt :
    T.FlowEquation → T.Regime → Prop

  theoryUsesRegulatedFlowModel :
    WegnerHoughtonTheory →
      ExactRegulatedScaleFlowModel
        T.Hamiltonian T.Scale T.Regulator T.FlowEquation
          T.Sector T.ProjectedEquation →
      Prop
  regulatedFlowModelRepresentsWorld :
    ExactRegulatedScaleFlowModel
        T.Hamiltonian T.Scale T.Regulator T.FlowEquation
          T.Sector T.ProjectedEquation →
      WegnerHoughtonWorld → Prop
  theorySharedClaim :
    WegnerHoughtonTheory →
      ExactRegulatedScaleFlowModel
        T.Hamiltonian T.Scale T.Regulator T.FlowEquation
          T.Sector T.ProjectedEquation →
      ExactRegulatedScaleFlowClaim → Prop
  physicalSharedClaim :
    WegnerHoughtonWorld →
      ExactRegulatedScaleFlowModel
        T.Hamiltonian T.Scale T.Regulator T.FlowEquation
          T.Sector T.ProjectedEquation →
      ExactRegulatedScaleFlowClaim → Prop

namespace Framework

variable {T : WegnerHoughtonTypes}

/--
The real-valued equation readout is tied to the paper's selected effective
Hamiltonian family, its first and second Fourier-mode derivatives, the primed
momentum derivative, the selected unit cutoff shell, its retained-configuration
projection, the angular shell integral, the Fourier trace, and the abstract
exact-generator equation.
Without these bridges an unrelated real identity cannot count as equation
(2.20) for the selected sharp-cutoff system.
-/
def FormulaReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  framework.formulaHamiltonianFamilyRepresentsAt
      framework.sharpShellFormulaReadout.hamiltonianValueAt
      framework.effectiveHamiltonianAt /\
    framework.formulaFirstModeDerivativeFamilyRepresentsAt
        framework.sharpShellFormulaReadout.firstModeDerivativeValueAt
        framework.effectiveHamiltonianAt /\
      framework.formulaSecondModeDerivativeFamilyRepresentsAt
          framework.sharpShellFormulaReadout.secondModeDerivativeValueAt
          framework.effectiveHamiltonianAt /\
        framework.formulaPrimedMomentumDerivativeFamilyRepresentsAt
            framework.sharpShellFormulaReadout.primedMomentumDilationDerivativeValueAt
            framework.effectiveHamiltonianAt /\
          framework.formulaSharpShellModesRepresentSelectedCutoffAt
              framework.sharpShellFormulaReadout.shellModeAt
              framework.selectedScale /\
            framework.formulaRetainedConfigurationRepresentsCutoffProjectionAt
                framework.sharpShellFormulaReadout.retainedConfigurationAt
                framework.selectedScale /\
              framework.formulaAngularIntegralRepresentsUnitShellAt
                  framework.sharpShellFormulaReadout.shellAngularIntegral
                  framework.selectedScale /\
                framework.formulaModeSumRepresentsFourierTraceAt
                    framework.sharpShellFormulaReadout.modeSum
                    framework.selectedScale /\
                  framework.formulaFourierComponentCountRepresentsAt
                      framework.sharpShellFormulaReadout.numberOfFourierComponents
                      framework.selectedScale /\
                    framework.formulaSpatialDimensionRepresentsAt
                        framework.sharpShellFormulaReadout.spatialDimension
                        framework.selectedDimension /\
                      framework.formulaSolidAngleRepresentsUnitShellAt
                          framework.sharpShellFormulaReadout.solidAngle
                          framework.selectedScale /\
                        framework.formulaAnomalousExponentRepresentsAt
                            framework.sharpShellFormulaReadout.anomalousExponent
                            framework.anomalousExponent /\
                          framework.formulaExactGeneratorEquationRepresentsAt
                            framework.sharpShellFormulaReadout
                            framework.exactGeneratorEquation

def EquationTwentyFormulaAt (framework : Framework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.sharpShellFormulaReadout.EquationTwentyAt

/--
The printed perturbative coefficients are tied to the selected invariant
`n`-vector sector, exact generator, expansion, dimension, fixed points, and
exponents. A free real identity cannot count as Wegner and Houghton's
equations (3.20), (3.21), (3.30), and (3.32).
-/
def EpsilonFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  let readout := framework.epsilonExpansionFormulaReadout
  readout.exactGeneratorEquation = framework.exactGeneratorEquation /\
    readout.expansion = framework.epsilonExpansion /\
      readout.dimension = framework.selectedDimension /\
        readout.gaussianFixedPoint = framework.gaussianFixedPoint /\
          readout.interactingFixedPoint = framework.interactingFixedPoint /\
            readout.anomalousExponent = framework.anomalousExponent /\
              readout.thermalExponent = framework.thermalExponent /\
                readout.regime = framework.epsilonRegime /\
                  framework.epsilonFormulaComponentCountRepresentsAt
                    readout.componentCountValue
                      framework.nVectorInvariantSector /\
                    framework.epsilonFormulaValueRepresentsAt
                      readout.epsilonValue framework.epsilonExpansion
                        framework.epsilonRegime /\
                      framework.epsilonFormulaDimensionRepresentsAt
                        readout.dimensionValue framework.selectedDimension /\
                        framework.epsilonFormulaMomentumSquaredRepresentsAt
                          readout.momentumSquaredValue
                            framework.epsilonExpansion /\
                          framework.epsilonFormulaQuarticCouplingRepresentsAt
                            readout.quarticCouplingThroughFirstOrderValue
                              framework.epsilonExpansion /\
                            framework.epsilonFormulaQuadraticPotentialRepresentsAt
                              readout.quadraticPotentialThroughFirstOrderValue
                                framework.epsilonExpansion /\
                              framework.epsilonFormulaAnomalousExponentRepresentsAt
                                readout.anomalousExponentThroughSecondOrderValue
                                  framework.anomalousExponent
                                    framework.epsilonExpansion /\
                                framework.epsilonFormulaThermalEigenvalueRepresentsAt
                                  readout.thermalEigenvalueThroughFirstOrderValue
                                    framework.thermalExponent
                                      framework.epsilonExpansion

def EpsilonExpansionFormulaAt (framework : Framework T) : Prop :=
  framework.EpsilonFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.epsilonExpansionFormulaReadout.SourceFormulaAt

/-- The exact infinite-component exponent values refer to this paper's
selected fixed point, expansion, dimension, exponent objects, and regime;
they cannot be supplied by unrelated numerical coincidences. -/
def LargeNSphericalFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  let readout := framework.largeNSphericalFormulaReadout
  readout.exactGeneratorEquation = framework.exactGeneratorEquation /\
    readout.expansion = framework.largeNExpansion /\
      readout.dimension = framework.selectedDimension /\
        readout.interactingFixedPoint = framework.interactingFixedPoint /\
          readout.anomalousExponent = framework.anomalousExponent /\
            readout.thermalExponent = framework.thermalExponent /\
              readout.correlationLengthExponent =
                  framework.correlationLengthExponent /\
                readout.specificHeatExponent =
                    framework.specificHeatExponent /\
                  readout.susceptibilityExponent =
                      framework.susceptibilityExponent /\
                    readout.orderParameterExponent =
                        framework.orderParameterExponent /\
                      readout.regime = framework.largeNRegime /\
                        framework.largeNFormulaDimensionRepresentsAt
                            readout.spatialDimensionValue
                              framework.selectedDimension /\
                          framework.largeNFormulaInverseComponentCountRepresentsAt
                              readout.inverseComponentCountValue
                                framework.largeNExpansion
                                  framework.largeNRegime /\
                            framework.largeNFormulaModeEigenvaluesRepresentAt
                                readout.modeEigenvalueValueAt
                                  framework.largeNExpansion
                                    framework.largeNRegime /\
                              framework.largeNFormulaExponentValueRepresentsAt
                                  readout.anomalousExponentValue
                                    framework.anomalousExponent
                                      framework.largeNExpansion /\
                                framework.largeNFormulaExponentValueRepresentsAt
                                    readout.thermalEigenvalueValue
                                      framework.thermalExponent
                                        framework.largeNExpansion /\
                                  framework.largeNFormulaExponentValueRepresentsAt
                                      readout.correlationLengthExponentValue
                                        framework.correlationLengthExponent
                                          framework.largeNExpansion /\
                                    framework.largeNFormulaExponentValueRepresentsAt
                                        readout.specificHeatExponentValue
                                          framework.specificHeatExponent
                                            framework.largeNExpansion /\
                                      framework.largeNFormulaExponentValueRepresentsAt
                                          readout.susceptibilityExponentValue
                                            framework.susceptibilityExponent
                                              framework.largeNExpansion /\
                                        framework.largeNFormulaExponentValueRepresentsAt
                                          readout.orderParameterExponentValue
                                            framework.orderParameterExponent
                                              framework.largeNExpansion

def LargeNSphericalExponentFormulaAt
    (framework : Framework T) : Prop :=
  framework.LargeNSphericalFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.largeNSphericalFormulaReadout.SourceFormulaAt

def InfinitesimalRenormalizationSetup
    (framework : Framework T) : Prop :=
  framework.modesAboveCutoffEliminatedAt
      framework.effectiveHamiltonianAt framework.selectedScale
        framework.baseRegime ∧
    framework.partitionFunctionDefinedFor
      (framework.effectiveHamiltonianAt framework.selectedScale)
        framework.baseRegime ∧
    framework.shellEliminationDefinedAt
      framework.effectiveHamiltonianAt framework.selectedScale
        framework.baseRegime ∧
    framework.momentumRenumberingDefinedAt
      framework.effectiveHamiltonianAt framework.selectedScale
        framework.baseRegime ∧
    framework.spatialRescalingDefinedAt
      framework.effectiveHamiltonianAt framework.selectedScale
        framework.baseRegime ∧
    framework.fieldRescalingDefinedAt
      framework.effectiveHamiltonianAt framework.selectedScale
        framework.baseRegime ∧
    framework.infinitesimalCutoffChangeAt
      framework.effectiveHamiltonianAt framework.selectedScale
        framework.baseRegime

/--
The exact output of the shell calculation, including the Appendix A
justification that only the first- and second-derivative terms survive at
infinitesimal shell thickness.
-/
def InfinitesimalShellCalculation
    (framework : Framework T) : Prop :=
  framework.InfinitesimalRenormalizationSetup →
    framework.shellExpansionCalculatedAt
        framework.effectiveHamiltonianAt framework.selectedScale
          framework.baseRegime ∧
      framework.infinitesimalCumulantsReduceToTwoDerivativeTermsAt
        framework.effectiveHamiltonianAt framework.selectedScale
          framework.baseRegime ∧
      framework.shellContributionCalculatedAsAt
        framework.effectiveHamiltonianAt framework.selectedScale
          framework.shellEquation framework.baseRegime ∧
      framework.momentumRescalingContributionCalculatedAt
        framework.effectiveHamiltonianAt framework.selectedScale
          framework.baseRegime ∧
      framework.volumeRescalingContributionCalculatedAt
        framework.effectiveHamiltonianAt framework.selectedScale
          framework.baseRegime ∧
      framework.fieldRescalingContributionCalculatedAt
        framework.effectiveHamiltonianAt framework.selectedScale
          framework.baseRegime ∧
      framework.contributionsCombineIntoAt
        framework.shellEquation framework.exactGeneratorEquation
          framework.baseRegime ∧
      framework.partitionFunctionInvariantUnderStepAt
        framework.effectiveHamiltonianAt framework.selectedScale
          framework.baseRegime ∧
      framework.flowEquationHoldsAt
        framework.effectiveHamiltonianAt framework.exactGeneratorEquation
          framework.baseRegime ∧
      framework.flowEquationExactAt
        framework.effectiveHamiltonianAt framework.exactGeneratorEquation
          framework.baseRegime ∧
      framework.flowGeneratedByCutoffVariationAt
        framework.effectiveHamiltonianAt framework.exactGeneratorEquation
          framework.selectedScale framework.baseRegime ∧
      framework.equationGeneratesRenormalizationGroupAt
        framework.exactGeneratorEquation framework.baseRegime ∧
      framework.EquationTwentyFormulaAt

def ExactGeneratorRouteApplicable
    (framework : Framework T) : Prop :=
  framework.InfinitesimalRenormalizationSetup ∧
    framework.InfinitesimalShellCalculation

def EstablishedExactRenormalizationGenerator
    (framework : Framework T) : Prop :=
  framework.ExactGeneratorRouteApplicable ∧
    framework.partitionFunctionInvariantUnderStepAt
      framework.effectiveHamiltonianAt framework.selectedScale
        framework.baseRegime ∧
    framework.flowEquationHoldsAt
      framework.effectiveHamiltonianAt framework.exactGeneratorEquation
        framework.baseRegime ∧
    framework.flowEquationExactAt
      framework.effectiveHamiltonianAt framework.exactGeneratorEquation
        framework.baseRegime ∧
    framework.flowGeneratedByCutoffVariationAt
      framework.effectiveHamiltonianAt framework.exactGeneratorEquation
        framework.selectedScale framework.baseRegime ∧
    framework.equationGeneratesRenormalizationGroupAt
      framework.exactGeneratorEquation framework.baseRegime

theorem shell_elimination_and_rescaling_establish_exact_rg_generator
    (framework : Framework T)
    (route : framework.ExactGeneratorRouteApplicable) :
    framework.EstablishedExactRenormalizationGenerator := by
  have calculated := route.2 route.1
  rcases calculated with
    ⟨shellExpansion, cumulants, shellContribution, momentum, volume, field,
      combined, invariant, holds, exactFlow, generated, generator, formula⟩
  exact
    ⟨route,
      invariant, holds, exactFlow, generated, generator⟩

/--
The exact shell calculation retains the literal p. 403 equation (2.20), not
merely a named exact-generator output. This projection is intentionally
paper-local: the shared exact-flow adapter below exports only the narrower
repeated scale-flow semantics.
-/
theorem infinitesimal_shell_calculation_retains_equation_twenty_formula
    (framework : Framework T)
    (setup : framework.InfinitesimalRenormalizationSetup)
    (calculation : framework.InfinitesimalShellCalculation) :
    framework.EquationTwentyFormulaAt := by
  rcases calculation setup with
    ⟨shellExpansion, cumulants, shellContribution, momentum, volume, field,
      combined, invariant, holds, exactFlow, generated, generator, formula⟩
  exact formula

theorem established_exact_generator_retains_equation_twenty_formula
    (framework : Framework T)
    (established : framework.EstablishedExactRenormalizationGenerator) :
    framework.EquationTwentyFormulaAt :=
  framework
    |>.infinitesimal_shell_calculation_retains_equation_twenty_formula
      established.1.1 established.1.2

def FixedPointRouteApplicable
    (framework : Framework T) : Prop :=
  framework.EstablishedExactRenormalizationGenerator ∧
    framework.stationaryUnderFlowAt framework.interactingFixedPoint
      framework.exactGeneratorEquation framework.baseRegime ∧
    (framework.stationaryUnderFlowAt framework.interactingFixedPoint
        framework.exactGeneratorEquation framework.baseRegime →
      framework.nonlinearFixedPointEquationHoldsAt
        framework.interactingFixedPoint framework.exactGeneratorEquation
          framework.baseRegime) ∧
    framework.magneticFieldScalingCalculatedAt
      framework.interactingFixedPoint framework.anomalousExponent
        framework.baseRegime ∧
    (framework.magneticFieldScalingCalculatedAt
        framework.interactingFixedPoint framework.anomalousExponent
          framework.baseRegime →
      framework.fieldRescalingCoefficientIdentifiedWithAt
        framework.anomalousExponent framework.baseRegime)

def EstablishedFixedPointAndAnomalousExponent
    (framework : Framework T) : Prop :=
  framework.FixedPointRouteApplicable ∧
    framework.nonlinearFixedPointEquationHoldsAt
      framework.interactingFixedPoint framework.exactGeneratorEquation
        framework.baseRegime ∧
    framework.fieldRescalingCoefficientIdentifiedWithAt
      framework.anomalousExponent framework.baseRegime

theorem stationarity_and_magnetic_scaling_establish_fixed_point_interpretation
    (framework : Framework T)
    (route : framework.FixedPointRouteApplicable) :
    framework.EstablishedFixedPointAndAnomalousExponent :=
  ⟨route, route.2.2.1 route.2.1, route.2.2.2.2 route.2.2.2.1⟩

def NVectorProjectionSetup (framework : Framework T) : Prop :=
  framework.nVectorProjectionSetupFor
    framework.effectiveHamiltonianAt framework.sharpCutoffRegulatorAt
      framework.exactGeneratorEquation framework.nVectorInvariantSector

def NVectorProjectionCalculation (framework : Framework T) : Prop :=
  framework.EstablishedExactRenormalizationGenerator →
    framework.NVectorProjectionSetup →
      framework.exactNVectorProjectedFlowEquationFor
        framework.effectiveHamiltonianAt framework.sharpCutoffRegulatorAt
          framework.exactGeneratorEquation framework.nVectorInvariantSector
            framework.exactNVectorEquation

def NVectorProjectionRouteApplicable (framework : Framework T) : Prop :=
  framework.EstablishedExactRenormalizationGenerator ∧
    framework.NVectorProjectionSetup ∧
      framework.NVectorProjectionCalculation

/--
Raw source premises for the two shared exact-flow stages. The first token
retains the infinitesimal shell setup and calculation. The second retains
those same raw full-flow premises together with the independent invariant
`n`-vector projection setup and calculation; neither branch stores a shared
established endpoint.
-/
def wegnerHoughtonExactFlowDerivationObtains
    (framework : Framework T) :
    WegnerHoughtonExactFlowDerivation -> Prop
  | .sharpShellExactFlow =>
      framework.InfinitesimalRenormalizationSetup ∧
        framework.InfinitesimalShellCalculation
  | .invariantNVectorProjectedFlow =>
      framework.InfinitesimalRenormalizationSetup ∧
        framework.InfinitesimalShellCalculation ∧
          framework.NVectorProjectionSetup ∧
            framework.NVectorProjectionCalculation

def EstablishedExactNVectorProjection (framework : Framework T) : Prop :=
  framework.NVectorProjectionRouteApplicable ∧
    framework.exactNVectorProjectedFlowEquationFor
      framework.effectiveHamiltonianAt framework.sharpCutoffRegulatorAt
        framework.exactGeneratorEquation framework.nVectorInvariantSector
          framework.exactNVectorEquation

theorem invariant_n_vector_reduction_establishes_exact_projected_flow
    (framework : Framework T)
    (route : framework.NVectorProjectionRouteApplicable) :
    framework.EstablishedExactNVectorProjection :=
  ⟨route, route.2.2 route.1 route.2.1⟩

def EpsilonExpansionSetup (framework : Framework T) : Prop :=
  framework.nVectorGeneralizationCalculatedAt
      framework.exactGeneratorEquation framework.epsilonExpansion
        framework.epsilonRegime ∧
    framework.vertexHierarchyCalculatedAt
      framework.exactGeneratorEquation framework.epsilonExpansion
        framework.epsilonRegime

def EpsilonExpansionCalculation (framework : Framework T) : Prop :=
  framework.EpsilonExpansionSetup →
    framework.gaussianFixedPointSolvesAt framework.gaussianFixedPoint
        framework.exactGeneratorEquation framework.epsilonRegime ∧
      framework.interactingFixedPointSolvesAt framework.interactingFixedPoint
        framework.exactGeneratorEquation framework.epsilonRegime ∧
      framework.anomalousExponentCalculatedThroughSecondOrderAt
        framework.anomalousExponent framework.epsilonExpansion
          framework.epsilonRegime ∧
      framework.thermalExponentCalculatedThroughFirstOrderAt
        framework.thermalExponent framework.epsilonExpansion
          framework.epsilonRegime ∧
      framework.perturbativeExponentsAgreeWithWilsonFisherAt
        framework.anomalousExponent framework.thermalExponent
          framework.epsilonExpansion framework.epsilonRegime ∧
        framework.EpsilonExpansionFormulaAt

def EpsilonExpansionRouteApplicable
    (framework : Framework T) : Prop :=
  framework.EstablishedExactNVectorProjection ∧
    framework.EpsilonExpansionSetup ∧
    framework.EpsilonExpansionCalculation

def EstablishedEpsilonExpansionResults
    (framework : Framework T) : Prop :=
  framework.EpsilonExpansionRouteApplicable ∧
    framework.gaussianFixedPointSolvesAt framework.gaussianFixedPoint
      framework.exactGeneratorEquation framework.epsilonRegime ∧
    framework.interactingFixedPointSolvesAt framework.interactingFixedPoint
      framework.exactGeneratorEquation framework.epsilonRegime ∧
    framework.anomalousExponentCalculatedThroughSecondOrderAt
      framework.anomalousExponent framework.epsilonExpansion
        framework.epsilonRegime ∧
    framework.thermalExponentCalculatedThroughFirstOrderAt
      framework.thermalExponent framework.epsilonExpansion
        framework.epsilonRegime ∧
    framework.perturbativeExponentsAgreeWithWilsonFisherAt
      framework.anomalousExponent framework.thermalExponent
        framework.epsilonExpansion framework.epsilonRegime ∧
      framework.EpsilonExpansionFormulaAt

theorem n_vector_vertex_calculation_establishes_epsilon_expansion_results
    (framework : Framework T)
    (route : framework.EpsilonExpansionRouteApplicable) :
    framework.EstablishedEpsilonExpansionResults := by
  have calculation := route.2.2 route.2.1
  exact
    ⟨route,
      calculation.1,
      calculation.2.1,
      calculation.2.2.1,
      calculation.2.2.2.1,
      calculation.2.2.2.2.1,
      calculation.2.2.2.2.2⟩

/--
The controlled vertex calculation retains the printed p. 406 coefficient
package rather than only a named epsilon-expansion result.
-/
theorem epsilon_expansion_calculation_retains_printed_coefficient_formulas
    (framework : Framework T)
    (setup : framework.EpsilonExpansionSetup)
    (calculation : framework.EpsilonExpansionCalculation) :
    framework.EpsilonExpansionFormulaAt :=
  (calculation setup).2.2.2.2.2

def LargeNSetup (framework : Framework T) : Prop :=
  framework.largeNLimitSelectedAt
      framework.largeNExpansion framework.largeNRegime ∧
    framework.offDiagonalSectorSuppressedAt
      framework.largeNExpansion framework.largeNRegime ∧
    framework.diagonalHamiltonianEquationClosesAt
      framework.exactGeneratorEquation framework.largeNExpansion
        framework.largeNRegime ∧
    framework.largeNFixedPointEquationReducedAt
      framework.exactGeneratorEquation framework.largeNExpansion
        framework.largeNRegime

def LargeNFixedPointCalculation (framework : Framework T) : Prop :=
  framework.LargeNSetup →
    framework.cuspSolutionsRejectedAsNonSingleValuedAt
        framework.largeNExpansion framework.largeNRegime ∧
      framework.smoothPhysicalSolutionsSelectedAt
        framework.largeNExpansion framework.largeNRegime ∧
      framework.largeNGaussianSolutionCalculatedAt
        framework.gaussianFixedPoint framework.largeNExpansion
          framework.largeNRegime ∧
      framework.largeNInteractingSolutionCalculatedAt
        framework.interactingFixedPoint framework.largeNExpansion
          framework.largeNRegime ∧
      framework.exceptionalEvenDimensionsQualifiedAt
        framework.selectedDimension framework.largeNExpansion
          framework.largeNRegime ∧
      framework.sphericalModelExponentsCalculatedAt
        framework.anomalousExponent framework.thermalExponent
          framework.largeNExpansion framework.largeNRegime ∧
      framework.largeNResultsAgreeWithSphericalModelAt
        framework.anomalousExponent framework.thermalExponent
          framework.largeNExpansion framework.largeNRegime ∧
        framework.LargeNSphericalExponentFormulaAt

def LargeNRouteApplicable (framework : Framework T) : Prop :=
  framework.EstablishedExactRenormalizationGenerator ∧
    framework.LargeNSetup ∧
    framework.LargeNFixedPointCalculation

def EstablishedLargeNResults (framework : Framework T) : Prop :=
  framework.LargeNRouteApplicable ∧
    framework.cuspSolutionsRejectedAsNonSingleValuedAt
      framework.largeNExpansion framework.largeNRegime ∧
    framework.smoothPhysicalSolutionsSelectedAt
      framework.largeNExpansion framework.largeNRegime ∧
    framework.largeNGaussianSolutionCalculatedAt
      framework.gaussianFixedPoint framework.largeNExpansion
        framework.largeNRegime ∧
    framework.largeNInteractingSolutionCalculatedAt
      framework.interactingFixedPoint framework.largeNExpansion
        framework.largeNRegime ∧
    framework.exceptionalEvenDimensionsQualifiedAt
      framework.selectedDimension framework.largeNExpansion
        framework.largeNRegime ∧
    framework.sphericalModelExponentsCalculatedAt
      framework.anomalousExponent framework.thermalExponent
        framework.largeNExpansion framework.largeNRegime ∧
    framework.largeNResultsAgreeWithSphericalModelAt
      framework.anomalousExponent framework.thermalExponent
        framework.largeNExpansion framework.largeNRegime ∧
      framework.LargeNSphericalExponentFormulaAt

theorem closed_large_n_equation_establishes_spherical_model_results
    (framework : Framework T)
    (route : framework.LargeNRouteApplicable) :
    framework.EstablishedLargeNResults := by
  have calculation := route.2.2 route.2.1
  exact
    ⟨route,
      calculation.1,
      calculation.2.1,
      calculation.2.2.1,
      calculation.2.2.2.1,
      calculation.2.2.2.2.1,
      calculation.2.2.2.2.2.1,
      calculation.2.2.2.2.2.2.1,
      calculation.2.2.2.2.2.2.2⟩

theorem large_n_fixed_point_calculation_retains_printed_spherical_exponents
    (framework : Framework T)
    (setup : framework.LargeNSetup)
    (calculation : framework.LargeNFixedPointCalculation) :
    framework.LargeNSphericalExponentFormulaAt :=
  (calculation setup).2.2.2.2.2.2.2

theorem established_large_n_result_retains_printed_spherical_exponents
    (framework : Framework T)
    (result : framework.EstablishedLargeNResults) :
    framework.LargeNSphericalExponentFormulaAt :=
  result.2.2.2.2.2.2.2.2

theorem established_three_dimensional_large_n_result_has_spherical_indices
    (framework : Framework T)
    (result : framework.EstablishedLargeNResults)
    (threeDimensional :
      framework.largeNSphericalFormulaReadout.spatialDimensionValue = 3) :
    framework.largeNSphericalFormulaReadout.thermalEigenvalueValue = 1 /\
      framework.largeNSphericalFormulaReadout.correlationLengthExponentValue =
          1 /\
        framework.largeNSphericalFormulaReadout.specificHeatExponentValue =
            -1 /\
          framework.largeNSphericalFormulaReadout.susceptibilityExponentValue =
              2 /\
            framework.largeNSphericalFormulaReadout.orderParameterExponentValue =
                (1 / 2 : Real) /\
              framework.largeNSphericalFormulaReadout.anomalousExponentValue =
                0 :=
  framework.largeNSphericalFormulaReadout
    |>.dimension_three_recovers_spherical_model_critical_indices
      (framework.established_large_n_result_retains_printed_spherical_exponents
        result).2
      threeDimensional

/-- The second paper compares an already infinite-component critical
fixed-point observable; this is not Stanley's noncritical thermodynamic
limit and does not establish convergence of finite-component indices. -/
noncomputable def toLargeComponentSphericalCorrespondenceContext
    (framework : Framework T) :
    LargeComponentSphericalCorrespondenceContext
      T.Expansion T.FixedPoint T.Exponent T.Regime where
  selectedVector := framework.largeNExpansion
  selectedSpherical := framework.interactingFixedPoint
  selectedObservable := framework.susceptibilityExponent
  selectedRegime := framework.largeNRegime
  selectedBranch := .infiniteComponentInteractingCriticalFixedPoint
  selectedObservableKind := .limitingCriticalSusceptibilityExponent
  selectedInverseComponentCountValue :=
    framework.largeNSphericalFormulaReadout.inverseComponentCountValue
  validity.validAt := fun descriptions regime =>
    descriptions.1 = framework.largeNExpansion /\
      descriptions.2 = framework.interactingFixedPoint /\
        regime = framework.largeNRegime /\
          framework.largeNLimitSelectedAt descriptions.1 regime
  vectorLimitingObservableValueAt := fun _vector _observable _regime =>
    framework.largeNSphericalFormulaReadout.susceptibilityExponentValue
  sphericalObservableValueAt := fun _spherical _observable _regime =>
    2 /
      (framework.largeNSphericalFormulaReadout.spatialDimensionValue - 2)
  finiteComponentAdmissibleAt := fun count vector regime =>
    0 < count /\
      vector = framework.largeNExpansion /\
        regime = framework.largeNRegime
  vectorFamilySelectedAt := fun vector regime =>
    vector = framework.largeNExpansion /\
      regime = framework.largeNRegime /\
        framework.largeNLimitSelectedAt vector regime /\
          framework.offDiagonalSectorSuppressedAt vector regime
  sphericalReferenceSelectedAt := fun spherical regime =>
    spherical = framework.interactingFixedPoint /\
      regime = framework.largeNRegime /\
        framework.largeNInteractingSolutionCalculatedAt
          spherical framework.largeNExpansion regime
  observableInScopeAt := fun observable vector spherical regime =>
    observable = framework.susceptibilityExponent /\
      vector = framework.largeNExpansion /\
        spherical = framework.interactingFixedPoint /\
          regime = framework.largeNRegime /\
            framework.LargeNSphericalFormulaReadoutRepresentsSelectedPhysicsAt
  branchSupportsObservableAt :=
    fun branch kind observable vector spherical regime =>
      branch = .infiniteComponentInteractingCriticalFixedPoint /\
        kind = .limitingCriticalSusceptibilityExponent /\
          observable = framework.susceptibilityExponent /\
            vector = framework.largeNExpansion /\
              spherical = framework.interactingFixedPoint /\
                regime = framework.largeNRegime /\
                  framework.largeNSphericalFormulaReadout.SourceFormulaAt
  sourceSphericalComparisonCalculatedAt :=
    fun branch kind observable vector spherical regime =>
      branch = .infiniteComponentInteractingCriticalFixedPoint /\
        kind = .limitingCriticalSusceptibilityExponent /\
          observable = framework.susceptibilityExponent /\
            vector = framework.largeNExpansion /\
              spherical = framework.interactingFixedPoint /\
                regime = framework.largeNRegime /\
                  framework.LargeNSphericalExponentFormulaAt /\
                    framework.largeNResultsAgreeWithSphericalModelAt
                      framework.anomalousExponent framework.thermalExponent
                        vector regime

theorem
    exact_large_n_exponents_realize_nonvacuous_large_component_spherical_correspondence
    (framework : Framework T)
    (result : framework.EstablishedLargeNResults) :
    framework.toLargeComponentSphericalCorrespondenceContext
      |>.NonvacuousLargeComponentSphericalCorrespondenceAt := by
  have setup := result.1.2.1
  have formula :=
    framework.established_large_n_result_retains_printed_spherical_exponents
      result
  have interacting := result.2.2.2.2.1
  have sphericalAgreement := result.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, setup.1⟩
    · exact ⟨rfl, rfl, setup.1, setup.2.1⟩
    · exact ⟨rfl, rfl, interacting⟩
    · exact ⟨rfl, rfl, rfl, rfl, formula.1⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, formula.2⟩
    · exact formula.2.1.2.2
    · exact ⟨1, by norm_num, by norm_num, rfl, rfl⟩
  · exact formula.2.2.2.2.2.1.2.2
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, formula, sphericalAgreement⟩

def wegnerSphericalCorrespondenceDerivationObtains
    (framework : Framework T) :
    WegnerSphericalCorrespondenceDerivation -> Prop
  | .infiniteComponentDiagonalFixedPointAndExactCriticalIndices =>
      framework.LargeNRouteApplicable /\
        framework.EstablishedLargeNResults /\
          framework.LargeNSphericalExponentFormulaAt

theorem exact_wegner_large_n_source_realizes_spherical_correspondence_explanation
    (framework : Framework T)
    (route : framework.LargeNRouteApplicable) :
    framework.toLargeComponentSphericalCorrespondenceContext
      |>.SourceStructuralLargeComponentSphericalExplanationAt
        .infiniteComponentDiagonalFixedPointAndExactCriticalIndices
          framework.wegnerSphericalCorrespondenceDerivationObtains := by
  have established :=
    framework.closed_large_n_equation_establishes_spherical_model_results route
  have formula :=
    framework.established_large_n_result_retains_printed_spherical_exponents
      established
  exact
    framework.toLargeComponentSphericalCorrespondenceContext
      |>.source_derivation_and_nonvacuous_large_component_spherical_correspondence_realize_source_explanation
        .infiniteComponentDiagonalFixedPointAndExactCriticalIndices
          framework.wegnerSphericalCorrespondenceDerivationObtains
            ⟨route, established, formula⟩
              (framework
                |>.exact_large_n_exponents_realize_nonvacuous_large_component_spherical_correspondence
                  established)

theorem shared_source_wegner_spherical_route_retains_exact_critical_exponents
    (framework : Framework T)
    (explanation :
      framework.toLargeComponentSphericalCorrespondenceContext
        |>.SourceStructuralLargeComponentSphericalExplanationAt
          .infiniteComponentDiagonalFixedPointAndExactCriticalIndices
            framework.wegnerSphericalCorrespondenceDerivationObtains) :
    framework.LargeNRouteApplicable /\
      framework.EstablishedLargeNResults /\
        framework.LargeNSphericalExponentFormulaAt :=
  framework.toLargeComponentSphericalCorrespondenceContext
    |>.source_structural_large_component_spherical_explanation_exposes_derivation
      (Derivation := WegnerSphericalCorrespondenceDerivation)
      (sourceDerivation :=
        .infiniteComponentDiagonalFixedPointAndExactCriticalIndices)
      (derivationObtains :=
        framework.wegnerSphericalCorrespondenceDerivationObtains)
      explanation

/--
The paper says that integrating the infinitesimal equation will presumably
recover finite recursion formulas.  It does not perform that integration.
-/
def FiniteStepScope (framework : Framework T) : Prop :=
  framework.finiteCutoffIntegrationExpectedToYieldRecursionsAt
      framework.exactGeneratorEquation framework.baseRegime ∧
    ¬framework.finiteCutoffRecursionsDerivedInPaperAt
      framework.exactGeneratorEquation framework.baseRegime

theorem exact_generator_retains_finite_step_integration_as_expectation
    (framework : Framework T)
    (established : framework.EstablishedExactRenormalizationGenerator)
    (scope : framework.FiniteStepScope) :
    framework.flowEquationHoldsAt
        framework.effectiveHamiltonianAt framework.exactGeneratorEquation
          framework.baseRegime ∧
      framework.finiteCutoffIntegrationExpectedToYieldRecursionsAt
        framework.exactGeneratorEquation framework.baseRegime ∧
      ¬framework.finiteCutoffRecursionsDerivedInPaperAt
        framework.exactGeneratorEquation framework.baseRegime :=
  ⟨established.2.2.1, scope.1, scope.2⟩

theorem
    wegner_spherical_correspondence_preserves_exact_critical_and_open_finite_step_scope
    (framework : Framework T)
    (result : framework.EstablishedLargeNResults)
    (scope : framework.FiniteStepScope) :
    (framework.toLargeComponentSphericalCorrespondenceContext
        |>.NonvacuousLargeComponentSphericalCorrespondenceAt) /\
      framework.LargeNSphericalExponentFormulaAt /\
        2 < framework.largeNSphericalFormulaReadout.spatialDimensionValue /\
          framework.largeNSphericalFormulaReadout.spatialDimensionValue < 4 /\
            framework.largeNSphericalFormulaReadout.inverseComponentCountValue =
                0 /\
              Not (framework.finiteCutoffRecursionsDerivedInPaperAt
                framework.exactGeneratorEquation framework.baseRegime) := by
  have formula :=
    framework.established_large_n_result_retains_printed_spherical_exponents
      result
  exact
    ⟨framework
        |>.exact_large_n_exponents_realize_nonvacuous_large_component_spherical_correspondence
          result,
      formula, formula.2.1.1, formula.2.1.2.1, formula.2.1.2.2,
      scope.2⟩

/--
The shared paradigm remembers only the distinction between the exact
infinitesimal generator and an actually integrated finite scale flow.  The
paper's sharp-cutoff construction and its epistemic qualification remain
paper-local.
-/
def toScaleFlowIntegrationContext
    (framework : Framework T) :
    ScaleFlowIntegrationContext
      (T.Scale → T.Hamiltonian) T.FlowEquation where
  exactInfinitesimalGeneratorFor := fun equation family =>
    equation = framework.exactGeneratorEquation ∧
      family = framework.effectiveHamiltonianAt ∧
        framework.EstablishedExactRenormalizationGenerator
  integratedScaleFlowFor := fun equation family =>
    equation = framework.exactGeneratorEquation ∧
      family = framework.effectiveHamiltonianAt ∧
        framework.finiteCutoffRecursionsDerivedInPaperAt
          equation framework.baseRegime

theorem exact_generator_realizes_shared_infinitesimal_scale_generator
    (framework : Framework T)
    (established : framework.EstablishedExactRenormalizationGenerator) :
    framework.toScaleFlowIntegrationContext
      |>.ExactInfinitesimalGeneratorAt
        framework.exactGeneratorEquation
        framework.effectiveHamiltonianAt :=
  ⟨rfl, rfl, established⟩

/--
Pages 401-402 call the equation the RG generator but say only that finite
integration will "presumably" yield recursion formulas.  The shared
integrated-flow conclusion is therefore explicitly false under the paper's
own scope statement.
-/
theorem finite_step_scope_realizes_generator_without_integrated_scale_flow
    (framework : Framework T)
    (established : framework.EstablishedExactRenormalizationGenerator)
    (scope : framework.FiniteStepScope) :
    (framework.toScaleFlowIntegrationContext
      |>.ExactInfinitesimalGeneratorAt
        framework.exactGeneratorEquation
        framework.effectiveHamiltonianAt) ∧
      framework.finiteCutoffIntegrationExpectedToYieldRecursionsAt
        framework.exactGeneratorEquation framework.baseRegime ∧
        ¬(framework.toScaleFlowIntegrationContext
          |>.IntegratedScaleFlowAt
            framework.exactGeneratorEquation
            framework.effectiveHamiltonianAt) := by
  refine
    ⟨framework
      |>.exact_generator_realizes_shared_infinitesimal_scale_generator
        established,
      scope.1, ?_⟩
  intro integrated
  exact scope.2 integrated.2.2

def toSharedExactFlowContext
    (framework : Framework T) :
    ExactRegulatedScaleFlowContext
      T.Hamiltonian T.Scale T.Regulator T.FlowEquation
        T.Sector T.ProjectedEquation where
  selectedDescriptionAt := framework.effectiveHamiltonianAt
  selectedRegulatorAt := framework.sharpCutoffRegulatorAt
  selectedScale := framework.selectedScale
  selectedExactEquation := framework.exactGeneratorEquation
  selectedSector := framework.nVectorInvariantSector
  selectedExactProjectedEquation := framework.exactNVectorEquation
  scaleDependentSetup := fun descriptionAt regulatorAt scale =>
    descriptionAt = framework.effectiveHamiltonianAt ∧
      regulatorAt = framework.sharpCutoffRegulatorAt ∧
        scale = framework.selectedScale ∧
          framework.InfinitesimalRenormalizationSetup
  exactFlowEquationFor := fun descriptionAt regulatorAt scale equation =>
    descriptionAt = framework.effectiveHamiltonianAt ∧
      regulatorAt = framework.sharpCutoffRegulatorAt ∧
        scale = framework.selectedScale ∧
          equation = framework.exactGeneratorEquation ∧
          framework.flowEquationHoldsAt
              descriptionAt equation framework.baseRegime ∧
            framework.flowEquationExactAt
                descriptionAt equation framework.baseRegime ∧
              framework.flowGeneratedByCutoffVariationAt
                descriptionAt equation scale framework.baseRegime
  projectionSetupFor :=
    fun descriptionAt regulatorAt scale equation sector =>
      scale = framework.selectedScale ∧
        framework.nVectorProjectionSetupFor
          descriptionAt regulatorAt equation sector
  exactProjectedFlowEquationFor :=
    fun descriptionAt regulatorAt scale equation sector projectedEquation =>
      scale = framework.selectedScale ∧
        framework.exactNVectorProjectedFlowEquationFor
          descriptionAt regulatorAt equation sector projectedEquation

def sharedExactFlowModel
    (framework : Framework T) :
  ExactRegulatedScaleFlowModel
      T.Hamiltonian T.Scale T.Regulator T.FlowEquation
        T.Sector T.ProjectedEquation :=
  framework.toSharedExactFlowContext.selectedModel

theorem exact_regulated_scale_flow_model_retains_paper_semantics
    (framework : Framework T) :
    framework.toSharedExactFlowContext
      |>.SelectedExactRegulatedScaleFlowSemanticsAt
        framework.sharedExactFlowModel :=
  rfl

def toSharedExactFlowInterpretation
    (framework : Framework T) :
    ExactRegulatedScaleFlowInterpretation
      WegnerHoughtonTheory WegnerHoughtonWorld
      T.Hamiltonian T.Scale T.Regulator T.FlowEquation
        T.Sector T.ProjectedEquation where
  theoryUsesFlowModel := framework.theoryUsesRegulatedFlowModel
  flowModelRepresentsWorld := framework.regulatedFlowModelRepresentsWorld
  theoryClaim := framework.theorySharedClaim
  physicalClaim := framework.physicalSharedClaim

theorem shell_setup_realizes_shared_scale_setup
    (framework : Framework T)
    (setup : framework.InfinitesimalRenormalizationSetup) :
    framework.toSharedExactFlowContext.ScaleDependentSetupAt
      framework.sharedExactFlowModel :=
  ⟨rfl, rfl, rfl, setup⟩

theorem shell_setup_realizes_shared_selected_scale_setup
    (framework : Framework T)
    (setup : framework.InfinitesimalRenormalizationSetup) :
    framework.toSharedExactFlowContext.SelectedScaleDependentSetupAt
      framework.sharedExactFlowModel :=
  ⟨framework.exact_regulated_scale_flow_model_retains_paper_semantics,
    framework.shell_setup_realizes_shared_scale_setup setup⟩

theorem shell_calculation_realizes_shared_exact_flow_calculation
    (framework : Framework T)
    (calculation : framework.InfinitesimalShellCalculation) :
    framework.toSharedExactFlowContext.ExactFlowCalculationAt
      framework.sharedExactFlowModel := by
  intro sharedSetup
  have result := calculation sharedSetup.2.2.2
  rcases result with
    ⟨shellExpansion, cumulants, shellContribution, momentumCalculation,
      volume, fieldCalculation, combined, invariant, holds, exactFlow,
      generated, generator, formula⟩
  exact ⟨rfl, rfl, rfl, rfl, holds, exactFlow, generated⟩

theorem wegner_houghton_inputs_make_shared_exact_flow_route_applicable
    (framework : Framework T)
    (route : framework.ExactGeneratorRouteApplicable) :
    framework.toSharedExactFlowContext.ExactFlowRouteApplicableAt
      framework.sharedExactFlowModel :=
  framework.toSharedExactFlowContext
    |>.setup_and_calculation_make_exact_flow_route_applicable
      framework.exact_regulated_scale_flow_model_retains_paper_semantics
      (framework.shell_setup_realizes_shared_scale_setup route.1)
      (framework
        |>.shell_calculation_realizes_shared_exact_flow_calculation route.2)

/--
The typed sharp-shell source reconstructs the raw shared full-flow route
rather than storing an established exact-flow endpoint.
-/
theorem
    wegner_houghton_exact_flow_source_derivation_makes_shared_route_applicable
    (framework : Framework T)
    (source :
      framework.wegnerHoughtonExactFlowDerivationObtains
        .sharpShellExactFlow) :
    framework.toSharedExactFlowContext.ExactFlowRouteApplicableAt
      framework.sharedExactFlowModel := by
  rcases source with ⟨setup, calculation⟩
  exact
    framework
      |>.wegner_houghton_inputs_make_shared_exact_flow_route_applicable
        ⟨setup, calculation⟩

/-- The raw sharp-shell route realizes the ordinary shared explanation. -/
theorem
    wegner_houghton_inputs_realize_structural_exact_regulated_flow_explanation
    (framework : Framework T)
    (route : framework.ExactGeneratorRouteApplicable) :
    framework.toSharedExactFlowContext
      |>.DirectStructuralExactRegulatedFlowExplanationAt
        framework.sharedExactFlowModel :=
  framework.toSharedExactFlowContext
    |>.applicable_exact_flow_route_realizes_structural_exact_regulated_flow_explanation
      (framework
        |>.wegner_houghton_inputs_make_shared_exact_flow_route_applicable
          route)

/--
The original sharp-shell derivation realizes a source-sensitive shared
full-flow explanation without consuming an established endpoint.
-/
theorem
    wegner_houghton_source_inputs_realize_source_structural_exact_regulated_flow_explanation
    (framework : Framework T)
    (source :
      framework.wegnerHoughtonExactFlowDerivationObtains
        .sharpShellExactFlow) :
    framework.toSharedExactFlowContext
      |>.DirectSourceStructuralExactRegulatedFlowExplanationAt
        framework.sharedExactFlowModel .sharpShellExactFlow
          framework.wegnerHoughtonExactFlowDerivationObtains :=
  framework.toSharedExactFlowContext
    |>.source_derivation_and_applicable_exact_flow_route_realize_source_structural_exact_regulated_flow_explanation
      .sharpShellExactFlow framework.wegnerHoughtonExactFlowDerivationObtains
      source
      (framework
        |>.wegner_houghton_exact_flow_source_derivation_makes_shared_route_applicable
          source)

theorem wegner_houghton_equation_realizes_shared_exact_regulated_scale_flow
    (framework : Framework T)
    (route : framework.ExactGeneratorRouteApplicable) :
    framework.toSharedExactFlowContext
      |>.EstablishedExactRegulatedScaleFlowAt
        framework.sharedExactFlowModel :=
  framework.toSharedExactFlowContext
    |>.applicable_route_establishes_exact_regulated_scale_flow
      (framework
        |>.wegner_houghton_inputs_make_shared_exact_flow_route_applicable
          route)

/--
The completed shared exact-flow endpoint is classified as the paper's
infinitesimal RG generator only through Wegner and Houghton's additional
generator interpretation. This theorem deliberately does not assert an
integrated finite-cutoff recursion.

Primary-source anchor: abstract and pp. 401-402, including the paper's
qualification of finite-step integration as prospective.
-/
theorem wegner_houghton_shared_exact_flow_realizes_exact_infinitesimal_generator
    (framework : Framework T)
    (route : framework.ExactGeneratorRouteApplicable) :
    framework.toScaleFlowIntegrationContext
      |>.ExactInfinitesimalGeneratorAt
        framework.exactGeneratorEquation
          framework.effectiveHamiltonianAt := by
  apply
    framework.toSharedExactFlowContext
      |>.established_exact_regulated_flow_with_scale_generator_semantics_realizes_exact_infinitesimal_generator
        framework.toScaleFlowIntegrationContext
        (framework.wegner_houghton_equation_realizes_shared_exact_regulated_scale_flow
          route)
  intro exactTechnicalFlow
  have localGenerator :=
    framework.shell_elimination_and_rescaling_establish_exact_rg_generator
      route
  exact
    framework.exact_generator_realizes_shared_infinitesimal_scale_generator
      ⟨route,
        localGenerator.2.1,
        exactTechnicalFlow.2.2.2.2.1,
        exactTechnicalFlow.2.2.2.2.2.1,
        exactTechnicalFlow.2.2.2.2.2.2,
        localGenerator.2.2.2.2.2⟩

theorem n_vector_setup_realizes_shared_projection_setup
    (framework : Framework T)
    (setup : framework.NVectorProjectionSetup) :
    framework.toSharedExactFlowContext.ProjectionSetupAt
      framework.sharedExactFlowModel :=
  ⟨rfl, setup⟩

theorem n_vector_calculation_realizes_shared_exact_projection
    (framework : Framework T)
    (flowRoute : framework.ExactGeneratorRouteApplicable)
    (calculation : framework.NVectorProjectionCalculation) :
    framework.toSharedExactFlowContext.ExactProjectionCalculationAt
      framework.sharedExactFlowModel := by
  intro sharedFlow sharedSetup
  rcases sharedFlow.2.2 with
    ⟨_sharedDescription, _sharedRegulator, _sharedScale, _sharedEquation,
      holds, exactFlow, generated⟩
  rcases flowRoute.2 flowRoute.1 with
    ⟨_shellExpansion, _cumulants, _shellContribution, _momentum,
      _volume, _field, _combined, invariant, _cachedHolds,
      _cachedExactFlow, _cachedGenerated, generator, _formula⟩
  have localFlow : framework.EstablishedExactRenormalizationGenerator :=
    ⟨flowRoute, invariant, holds, exactFlow, generated, generator⟩
  exact ⟨rfl, calculation localFlow sharedSetup.2⟩

theorem wegner_houghton_inputs_make_shared_projection_route_applicable
    (framework : Framework T)
    (route : framework.NVectorProjectionRouteApplicable) :
    framework.toSharedExactFlowContext.ExactProjectionRouteApplicableAt
      framework.sharedExactFlowModel := by
  rcases route with ⟨localFlow, setup, calculation⟩
  exact
    framework.toSharedExactFlowContext
      |>.exact_flow_projection_inputs_make_route_applicable
        (framework
          |>.wegner_houghton_equation_realizes_shared_exact_regulated_scale_flow
            localFlow.1)
        (framework.n_vector_setup_realizes_shared_projection_setup setup)
        (framework
          |>.n_vector_calculation_realizes_shared_exact_projection
            localFlow.1 calculation)

/--
The typed invariant-sector source reconstructs the complete shared
projected-flow route from raw full-flow and projection premises.
-/
theorem
    wegner_houghton_projection_source_derivation_makes_shared_route_applicable
    (framework : Framework T)
    (source :
      framework.wegnerHoughtonExactFlowDerivationObtains
        .invariantNVectorProjectedFlow) :
    framework.toSharedExactFlowContext.ExactProjectionRouteApplicableAt
      framework.sharedExactFlowModel := by
  rcases source with
    ⟨flowSetup, flowCalculation, projectionSetup, projectionCalculation⟩
  have localFlow : framework.ExactGeneratorRouteApplicable :=
    ⟨flowSetup, flowCalculation⟩
  exact
    framework
      |>.wegner_houghton_inputs_make_shared_projection_route_applicable
        ⟨framework
            |>.shell_elimination_and_rescaling_establish_exact_rg_generator
              localFlow,
          projectionSetup, projectionCalculation⟩

/-- The raw invariant-sector route realizes the ordinary projected explanation. -/
theorem
    wegner_houghton_projection_inputs_realize_structural_exact_projected_scale_flow_explanation
    (framework : Framework T)
    (route : framework.NVectorProjectionRouteApplicable) :
    framework.toSharedExactFlowContext
      |>.DirectStructuralExactProjectedScaleFlowExplanationAt
        framework.sharedExactFlowModel :=
  framework.toSharedExactFlowContext
    |>.applicable_projection_route_realizes_structural_exact_projected_scale_flow_explanation
      (framework
        |>.wegner_houghton_inputs_make_shared_projection_route_applicable
          route)

/--
The original invariant-sector derivation realizes a source-sensitive
projected-flow explanation without consuming an established endpoint.
-/
theorem
    wegner_houghton_projection_source_inputs_realize_source_structural_exact_projected_scale_flow_explanation
    (framework : Framework T)
    (source :
      framework.wegnerHoughtonExactFlowDerivationObtains
        .invariantNVectorProjectedFlow) :
    framework.toSharedExactFlowContext
      |>.DirectSourceStructuralExactProjectedScaleFlowExplanationAt
        framework.sharedExactFlowModel .invariantNVectorProjectedFlow
          framework.wegnerHoughtonExactFlowDerivationObtains :=
  framework.toSharedExactFlowContext
    |>.source_derivation_and_applicable_projection_route_realize_source_structural_exact_projected_scale_flow_explanation
      .invariantNVectorProjectedFlow
      framework.wegnerHoughtonExactFlowDerivationObtains source
      (framework
        |>.wegner_houghton_projection_source_derivation_makes_shared_route_applicable
          source)

theorem wegner_houghton_n_vector_equation_realizes_shared_exact_projected_flow
    (framework : Framework T)
    (route : framework.NVectorProjectionRouteApplicable) :
    framework.toSharedExactFlowContext
      |>.EstablishedExactProjectedScaleFlowAt
        framework.sharedExactFlowModel :=
  framework.toSharedExactFlowContext
    |>.applicable_projection_establishes_exact_projected_scale_flow
      (framework
        |>.wegner_houghton_inputs_make_shared_projection_route_applicable
          route)

theorem
    wegner_houghton_projection_exhibits_nonvacuous_shared_exact_projected_scale_flow
    (framework : Framework T)
    (route : framework.NVectorProjectionRouteApplicable) :
    framework.sharedExactFlowModel
      |>.NonvacuousExactProjectedScaleFlowAt :=
  framework.toSharedExactFlowContext
    |>.established_projection_exhibits_nonvacuous_exact_projected_scale_flow
      (framework
        |>.wegner_houghton_n_vector_equation_realizes_shared_exact_projected_flow
          route)

/--
The abstract and pp. 401--402 select a sharp-cutoff effective-Hamiltonian
description, actual cutoff scale, and infinitesimal shell setup for critical
`n`-vector systems before the shell calculation is performed. Grounding uses
that selected setup, physical representation, and claim-by-claim
interpretation; it assumes no exact generator equation or projected flow.
-/
theorem wegner_houghton_model_inputs_establish_shared_grounding
    (framework : Framework T)
    (setup : framework.InfinitesimalRenormalizationSetup)
    (modelUse :
      framework.theoryUsesRegulatedFlowModel
        .sharpCutoffRenormalizationGroup framework.sharedExactFlowModel)
    (representation :
      framework.regulatedFlowModelRepresentsWorld
        framework.sharedExactFlowModel .criticalNVectorSystem)
    (theoryTransfer :
      ∀ claim,
        framework.toSharedExactFlowContext.ExactFlowClaimHoldsAt
            framework.sharedExactFlowModel claim →
          framework.theorySharedClaim .sharpCutoffRenormalizationGroup
            framework.sharedExactFlowModel claim)
    (physicalTransfer :
      ∀ claim,
        framework.toSharedExactFlowContext.ExactFlowClaimHoldsAt
            framework.sharedExactFlowModel claim →
          framework.physicalSharedClaim .criticalNVectorSystem
            framework.sharedExactFlowModel claim) :
    framework.toSharedExactFlowContext
      |>.TheoryModelGroundingAt
        framework.toSharedExactFlowInterpretation
        .sharpCutoffRenormalizationGroup .criticalNVectorSystem
          framework.sharedExactFlowModel := by
  apply
    framework.toSharedExactFlowContext
      |>.theory_model_inputs_establish_grounding
        framework.toSharedExactFlowInterpretation
  · exact
      framework.shell_setup_realizes_shared_selected_scale_setup setup
  · exact modelUse
  · exact representation
  · exact theoryTransfer
  · exact physicalTransfer

theorem established_shared_projection_and_grounding_establish_grounded_flow
    (framework : Framework T)
    (established :
      framework.toSharedExactFlowContext
        |>.EstablishedExactProjectedScaleFlowAt
          framework.sharedExactFlowModel)
    (grounding :
      framework.toSharedExactFlowContext
        |>.TheoryModelGroundingAt
          framework.toSharedExactFlowInterpretation
          .sharpCutoffRenormalizationGroup .criticalNVectorSystem
            framework.sharedExactFlowModel) :
    framework.toSharedExactFlowContext
      |>.TheoryModelGroundedExactProjectedScaleFlowAt
        framework.toSharedExactFlowInterpretation
        .sharpCutoffRenormalizationGroup .criticalNVectorSystem
          framework.sharedExactFlowModel := by
  exact
    framework.toSharedExactFlowContext
      |>.established_projection_and_grounding_establish_grounded_result
        framework.toSharedExactFlowInterpretation
        .sharpCutoffRenormalizationGroup .criticalNVectorSystem
          framework.sharedExactFlowModel established grounding

theorem wegner_houghton_projection_establishes_grounded_shared_flow
    (framework : Framework T)
    (route : framework.NVectorProjectionRouteApplicable)
    (modelUse :
      framework.theoryUsesRegulatedFlowModel
        .sharpCutoffRenormalizationGroup framework.sharedExactFlowModel)
    (representation :
      framework.regulatedFlowModelRepresentsWorld
        framework.sharedExactFlowModel .criticalNVectorSystem)
    (theoryTransfer :
      ∀ claim,
        framework.toSharedExactFlowContext.ExactFlowClaimHoldsAt
            framework.sharedExactFlowModel claim →
          framework.theorySharedClaim .sharpCutoffRenormalizationGroup
            framework.sharedExactFlowModel claim)
    (physicalTransfer :
      ∀ claim,
        framework.toSharedExactFlowContext.ExactFlowClaimHoldsAt
            framework.sharedExactFlowModel claim →
          framework.physicalSharedClaim .criticalNVectorSystem
            framework.sharedExactFlowModel claim) :
    framework.toSharedExactFlowContext
      |>.TheoryModelGroundedExactProjectedScaleFlowAt
        framework.toSharedExactFlowInterpretation
        .sharpCutoffRenormalizationGroup .criticalNVectorSystem
          framework.sharedExactFlowModel := by
  have established :=
    framework
      |>.wegner_houghton_n_vector_equation_realizes_shared_exact_projected_flow
        route
  exact
    framework.established_shared_projection_and_grounding_establish_grounded_flow
      established
      (framework
        |>.wegner_houghton_model_inputs_establish_shared_grounding
          route.1.1.1 modelUse representation theoryTransfer physicalTransfer)

theorem grounded_wegner_houghton_flow_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.toSharedExactFlowContext
        |>.TheoryModelGroundedExactProjectedScaleFlowAt
          framework.toSharedExactFlowInterpretation
          .sharpCutoffRenormalizationGroup .criticalNVectorSystem
            framework.sharedExactFlowModel) :
    ∀ claim,
      (framework.toSharedExactFlowContext.toTheoryModelContext
        framework.toSharedExactFlowInterpretation
        |>.theoryEntails
          (ExactRegulatedScaleFlowContext.flowTheoryAt
            .sharpCutoffRenormalizationGroup framework.sharedExactFlowModel)
          claim ()) ∧
        (framework.toSharedExactFlowContext.toTheoryModelContext
          framework.toSharedExactFlowInterpretation
          |>.trueIn
            (ExactRegulatedScaleFlowContext.flowWorldAt
              .criticalNVectorSystem framework.sharedExactFlowModel)
            claim ()) :=
  framework.toSharedExactFlowContext
    |>.grounded_projection_transfers_all_shared_claims
      framework.toSharedExactFlowInterpretation grounded

def CompletePaperResult (framework : Framework T) : Prop :=
  framework.EstablishedExactRenormalizationGenerator ∧
    framework.EstablishedFixedPointAndAnomalousExponent ∧
      framework.EstablishedExactNVectorProjection ∧
        framework.EstablishedEpsilonExpansionResults ∧
          framework.EstablishedLargeNResults ∧
            framework.FiniteStepScope

theorem independent_routes_establish_complete_scoped_result
    (framework : Framework T)
    (exactFlow : framework.EstablishedExactRenormalizationGenerator)
    (fixedPoint : framework.EstablishedFixedPointAndAnomalousExponent)
    (projection : framework.EstablishedExactNVectorProjection)
    (epsilon : framework.EstablishedEpsilonExpansionResults)
    (largeN : framework.EstablishedLargeNResults)
    (scope : framework.FiniteStepScope) :
    framework.CompletePaperResult :=
  ⟨exactFlow, fixedPoint, projection, epsilon, largeN, scope⟩

namespace Countermodels

structure ReducedWegnerRouteReadout where
  generatorDerivativeValue : Real
  generatorRightHandSideValue : Real
  fixedPointDerivativeValue : Real
  componentCountValue : Real
  epsilonValue : Real
  dimensionValue : Real
  momentumSquaredValue : Real
  quarticCouplingValue : Real
  quadraticPotentialValue : Real
  anomalousExponentValue : Real
  thermalEigenvalueValue : Real
  inverseComponentCountValue : Real
  offDiagonalSectorResidual : Real
  largeNFixedPointResidual : Real
  finiteStepCount : Nat
  finiteScaleRatio : Real
  finiteStepRecursionResidual : Real
  selectedSystemIndex : Nat
  selectedRegimeIndex : Nat
  criticalSystemRepresentedAt : Nat → Nat → Prop

def exactGeneratorEstablished
    (readout : ReducedWegnerRouteReadout) : Prop :=
  readout.generatorDerivativeValue = readout.generatorRightHandSideValue

def fixedPointSolutionEstablished
    (readout : ReducedWegnerRouteReadout) : Prop :=
  readout.fixedPointDerivativeValue = 0

def epsilonExpansionEstablished
    (readout : ReducedWegnerRouteReadout) : Prop :=
  0 < readout.componentCountValue /\
    0 < readout.epsilonValue /\
      0 < readout.dimensionValue /\
        readout.epsilonValue = 4 - readout.dimensionValue /\
          readout.quarticCouplingValue =
              readout.epsilonValue /
                (2 * (1 + 8 / readout.componentCountValue)) /\
            readout.quadraticPotentialValue =
                readout.momentumSquaredValue -
                  ((readout.componentCountValue + 2) /
                      (2 * (readout.componentCountValue + 8))) *
                    readout.epsilonValue /\
              readout.anomalousExponentValue =
                  (1 / 2 : Real) * readout.epsilonValue ^ 2 *
                    (readout.componentCountValue + 2) /
                      (readout.componentCountValue + 8) ^ 2 /\
                readout.thermalEigenvalueValue =
                  2 -
                    (readout.componentCountValue + 2) /
                        (readout.componentCountValue + 8) *
                      readout.epsilonValue

def largeNResultEstablished
    (readout : ReducedWegnerRouteReadout) : Prop :=
  readout.inverseComponentCountValue = 0 /\
    readout.offDiagonalSectorResidual = 0 /\
      readout.largeNFixedPointResidual = 0

def finiteStepRecursionEstablished
    (readout : ReducedWegnerRouteReadout) : Prop :=
  0 < readout.finiteStepCount /\
    0 < readout.finiteScaleRatio /\
      readout.finiteScaleRatio ≠ 1 /\
        readout.finiteStepRecursionResidual = 0

def physicalGroundingEstablished
    (readout : ReducedWegnerRouteReadout) : Prop :=
  readout.criticalSystemRepresentedAt
    readout.selectedSystemIndex readout.selectedRegimeIndex

noncomputable def exactWithoutFixedPoint : ReducedWegnerRouteReadout where
  generatorDerivativeValue := 1
  generatorRightHandSideValue := 1
  fixedPointDerivativeValue := 1
  componentCountValue := 1
  epsilonValue := 0
  dimensionValue := 4
  momentumSquaredValue := 0
  quarticCouplingValue := 0
  quadraticPotentialValue := 0
  anomalousExponentValue := 0
  thermalEigenvalueValue := 2
  inverseComponentCountValue := 1
  offDiagonalSectorResidual := 1
  largeNFixedPointResidual := 1
  finiteStepCount := 0
  finiteScaleRatio := 1
  finiteStepRecursionResidual := 1
  selectedSystemIndex := 0
  selectedRegimeIndex := 0
  criticalSystemRepresentedAt := fun system regime => system + regime = 1

theorem exact_flow_does_not_supply_fixed_point_or_exponents :
    exactGeneratorEstablished exactWithoutFixedPoint /\
      Not (fixedPointSolutionEstablished exactWithoutFixedPoint) /\
        Not (epsilonExpansionEstablished exactWithoutFixedPoint) := by
  norm_num [exactGeneratorEstablished, fixedPointSolutionEstablished,
    epsilonExpansionEstablished, exactWithoutFixedPoint]

noncomputable def perturbativeWithoutLargeN : ReducedWegnerRouteReadout where
  generatorDerivativeValue := 1
  generatorRightHandSideValue := 1
  fixedPointDerivativeValue := 0
  componentCountValue := 1
  epsilonValue := 1
  dimensionValue := 3
  momentumSquaredValue := 0
  quarticCouplingValue := (1 / 18 : Real)
  quadraticPotentialValue := -(1 / 6 : Real)
  anomalousExponentValue := (1 / 54 : Real)
  thermalEigenvalueValue := (5 / 3 : Real)
  inverseComponentCountValue := 1
  offDiagonalSectorResidual := 1
  largeNFixedPointResidual := 1
  finiteStepCount := 0
  finiteScaleRatio := 1
  finiteStepRecursionResidual := 1
  selectedSystemIndex := 0
  selectedRegimeIndex := 0
  criticalSystemRepresentedAt := fun system regime => system + regime = 1

theorem epsilon_expansion_does_not_supply_large_n_solution :
    epsilonExpansionEstablished perturbativeWithoutLargeN /\
      Not (largeNResultEstablished perturbativeWithoutLargeN) := by
  norm_num [epsilonExpansionEstablished, largeNResultEstablished,
    perturbativeWithoutLargeN]
  rfl

theorem infinitesimal_generator_does_not_supply_finite_recursion :
    exactGeneratorEstablished perturbativeWithoutLargeN /\
      Not (finiteStepRecursionEstablished perturbativeWithoutLargeN) := by
  norm_num [exactGeneratorEstablished, finiteStepRecursionEstablished,
    perturbativeWithoutLargeN]

theorem technical_results_do_not_supply_physical_grounding :
    fixedPointSolutionEstablished perturbativeWithoutLargeN /\
      Not (physicalGroundingEstablished perturbativeWithoutLargeN) := by
  norm_num [fixedPointSolutionEstablished, physicalGroundingEstablished,
    perturbativeWithoutLargeN]

end Countermodels

end Framework

end PhysicsLogic.Papers.WegnerHoughton1973
