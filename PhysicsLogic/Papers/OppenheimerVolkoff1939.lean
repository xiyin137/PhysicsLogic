import PhysicsLogic.Framework.SelfGravitatingEquilibriumMassLimit
import PhysicsLogic.Paradigm.Idealization
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Oppenheimer and Volkoff 1939

This module parses *On Massive Neutron Cores*. The Einstein-equation
reduction, cold-neutron equation of state, numerical integration, free-energy
stability argument, Tolman comparisons, and high-density extrapolation remain
explicit proposition-valued hypotheses. Checked theorems preserve the
distinction between static equilibrium, stability, a model-dependent mass
limit, and the paper's qualified nonstatic stellar-evolution outlook.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OppenheimerVolkoff1939

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.Idealization
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uCore uMatter uMetric uStressEnergy uEquationOfState uEquationSystem
  uBoundary uCentralParameter uSolution uMass uRadius uFreeEnergy
  uAnalyticSolution uForceModel uProcess

inductive Regime where
  | generalStaticEquilibrium
  | coldIdealNeutronGas
  | highDensityExtrapolation
  | stellarEvolutionOutlook
deriving DecidableEq, Repr

inductive Theory where
  | relativisticColdNeutronCoreModel
deriving DecidableEq, Repr

inductive World where
  | selectedMassiveNeutronCore
deriving DecidableEq, Repr

/-- Oppenheimer--Volkoff's relativistic numerical neutron-core derivation. -/
inductive OppenheimerVolkoffMassLimitDerivation where
  | relativisticHydrostaticsColdNeutronNumericsTurningPointAndQualifiedLimit
deriving DecidableEq, Repr

structure OppenheimerVolkoffTypes where
  Core : Type uCore
  Matter : Type uMatter
  Metric : Type uMetric
  StressEnergy : Type uStressEnergy
  EquationOfState : Type uEquationOfState
  EquationSystem : Type uEquationSystem
  Boundary : Type uBoundary
  CentralParameter : Type uCentralParameter
  Solution : Type uSolution
  Mass : Type uMass
  Radius : Type uRadius
  FreeEnergy : Type uFreeEnergy
  AnalyticSolution : Type uAnalyticSolution
  ForceModel : Type uForceModel
  Process : Type uProcess

/-- Paper-local data selecting the relativistic numerical construction. -/
structure EquilibriumMassConstruction (T : OppenheimerVolkoffTypes) where
  equilibriumEquations : T.EquationSystem
  surfaceBoundary : T.Boundary
  centralParameter : T.CentralParameter
  equilibriumFamily : T.Solution

/-! Original pp. 375-376, equations (3)-(10). The radial coordinate is areal,
and rho is proper energy density in geometrized units, not particle-number
density or rest mass integrated with the proper-volume element. -/
namespace RadialEquilibrium

noncomputable section

structure Fields where
  radialMetricPotential : Real -> Real
  temporalMetricPotential : Real -> Real
  pressure : Real -> Real
  energyDensityFromPressure : Real -> Real

namespace Fields

def energyDensity (fields : Fields) (radius : Real) : Real :=
  fields.energyDensityFromPressure (fields.pressure radius)

/-- Equation (8) defines gravitational enclosed mass from the actual radial metric. -/
def enclosedMass (fields : Fields) (radius : Real) : Real :=
  radius / 2 * (1 - Real.exp (-fields.radialMetricPotential radius))

/-- The source is geometrized proper energy density, not proper rest-mass density. -/
def radialMassProfile (fields : Fields) : SphericalMassProfile where
  enclosedMass := fields.enclosedMass
  gravitationalSourceDensity := fields.energyDensity

def RegularInteriorAt (fields : Fields) (radius : Real) : Prop :=
  0 < radius ∧ 0 < fields.pressure radius ∧ 2 * fields.enclosedMass radius < radius

/-- Exact output of the imported static, isotropic, zero-Lambda Einstein reduction. -/
def EinsteinReductionAt (fields : Fields) (radius : Real) : Prop :=
  DifferentiableAt Real fields.radialMetricPotential radius ∧
    DifferentiableAt Real fields.temporalMetricPotential radius ∧
    DifferentiableAt Real fields.pressure radius ∧
    8 * Real.pi * fields.pressure radius =
      Real.exp (-fields.radialMetricPotential radius) *
        (deriv fields.temporalMetricPotential radius / radius + 1 / radius ^ 2) -
          1 / radius ^ 2 ∧
    8 * Real.pi * fields.energyDensity radius =
      Real.exp (-fields.radialMetricPotential radius) *
        (deriv fields.radialMetricPotential radius / radius - 1 / radius ^ 2) +
          1 / radius ^ 2 ∧
    deriv fields.pressure radius =
      -((fields.pressure radius + fields.energyDensity radius) / 2) *
        deriv fields.temporalMetricPotential radius

/-- Equations (9)-(10) as derivatives of the metric mass and actual pressure. -/
def FirstOrderSystemAt (fields : Fields) (radius : Real) : Prop :=
  HasDerivAt fields.enclosedMass (4 * Real.pi * fields.energyDensity radius * radius ^ 2) radius ∧
    HasDerivAt fields.pressure
      (-((fields.pressure radius + fields.energyDensity radius) /
          (radius * (radius - 2 * fields.enclosedMass radius))) *
        (4 * Real.pi * fields.pressure radius * radius ^ 3 + fields.enclosedMass radius)) radius

theorem metric_mass_retains_static_denominator (fields : Fields) (radius : Real) :
    radius - 2 * fields.enclosedMass radius =
      radius * Real.exp (-fields.radialMetricPotential radius) := by
  unfold enclosedMass
  ring

/-- A finite real metric potential describes only the positive static-metric patch. -/
theorem finite_metric_has_positive_static_denominator (fields : Fields) (radius : Real)
    (positive : 0 < radius) : 0 < radius - 2 * fields.enclosedMass radius := by
  rw [fields.metric_mass_retains_static_denominator]
  exact mul_pos positive (Real.exp_pos _)

theorem equation_eight_recovers_inverse_radial_metric (fields : Fields) (radius : Real)
    (positive : 0 < radius) :
    Real.exp (-fields.radialMetricPotential radius) = 1 - 2 * fields.enclosedMass radius / radius := by
  unfold enclosedMass
  field_simp [ne_of_gt positive]
  ring

theorem metric_mass_has_actual_derivative (fields : Fields) (radius : Real)
    (differentiable : DifferentiableAt Real fields.radialMetricPotential radius) :
    HasDerivAt fields.enclosedMass
      ((1 - Real.exp (-fields.radialMetricPotential radius)) / 2 +
        radius / 2 * Real.exp (-fields.radialMetricPotential radius) *
          deriv fields.radialMetricPotential radius) radius := by
  have derivative := ((hasDerivAt_id radius).div_const 2).mul
    ((hasDerivAt_const radius (1 : Real)).sub differentiable.hasDerivAt.neg.exp)
  convert derivative using 1
  dsimp
  ring

/-- Equation (4), not the name of u, supplies its actual mass-density derivative. -/
theorem einstein_density_equation_derives_mass_balance (fields : Fields) (radius : Real)
    (positive : 0 < radius) (reduction : fields.EinsteinReductionAt radius) :
    HasDerivAt fields.enclosedMass (4 * Real.pi * fields.energyDensity radius * radius ^ 2) radius := by
  have densityEquation := reduction.2.2.2.2.1
  convert fields.metric_mass_has_actual_derivative radius reduction.1 using 1
  field_simp [ne_of_gt positive] at densityEquation ⊢
  nlinarith only [densityEquation]

/-- Eliminate nu' using equation (3) and the metric definition of u. -/
theorem einstein_pressure_equation_determines_temporal_gradient (fields : Fields)
    (radius : Real) (positive : 0 < radius) (reduction : fields.EinsteinReductionAt radius) :
    deriv fields.temporalMetricPotential radius =
      2 * (4 * Real.pi * fields.pressure radius * radius ^ 3 + fields.enclosedMass radius) /
        (radius * (radius - 2 * fields.enclosedMass radius)) := by
  have pressureEquation := reduction.2.2.2.1
  rw [fields.metric_mass_retains_static_denominator]
  unfold enclosedMass
  field_simp [ne_of_gt positive, Real.exp_ne_zero] at pressureEquation ⊢
  nlinarith only [pressureEquation]

/-- Equations (3) and (5) imply the relativistic pressure law with both pressure contributions. -/
theorem einstein_reduction_derives_pressure_balance (fields : Fields) (radius : Real)
    (positive : 0 < radius) (reduction : fields.EinsteinReductionAt radius) :
    HasDerivAt fields.pressure
      (-((fields.pressure radius + fields.energyDensity radius) /
          (radius * (radius - 2 * fields.enclosedMass radius))) *
        (4 * Real.pi * fields.pressure radius * radius ^ 3 + fields.enclosedMass radius)) radius := by
  convert reduction.2.2.1.hasDerivAt using 1
  rw [reduction.2.2.2.2.2,
    fields.einstein_pressure_equation_determines_temporal_gradient radius positive reduction]
  ring

theorem einstein_reduction_establishes_actual_first_order_system (fields : Fields)
    (radius : Real) (positive : 0 < radius) (reduction : fields.EinsteinReductionAt radius) :
    fields.FirstOrderSystemAt radius :=
  ⟨fields.einstein_density_equation_derives_mass_balance radius positive reduction,
    fields.einstein_reduction_derives_pressure_balance radius positive reduction⟩

theorem einstein_reduction_exhibits_nonvacuous_radial_mass_growth (fields : Fields)
    (radius : Real) (positive : 0 < radius) (densityPositive : 0 < fields.energyDensity radius)
    (reduction : fields.EinsteinReductionAt radius) : fields.radialMassProfile.NonvacuousMassGrowthAt radius := by
  apply fields.radialMassProfile.positive_source_and_mass_balance_give_mass_growth
    radius positive densityPositive
  simpa [SphericalMassProfile.MassBalanceAt, radialMassProfile, mul_comm, mul_left_comm, mul_assoc] using
    fields.einstein_density_equation_derives_mass_balance radius positive reduction

/-- With nonnegative enclosed mass and energy density, an interior pressure profile falls outward. -/
theorem physical_first_order_pressure_decreases (fields : Fields) (radius : Real)
    (interior : fields.RegularInteriorAt radius)
    (densityNonnegative : 0 ≤ fields.energyDensity radius)
    (massNonnegative : 0 ≤ fields.enclosedMass radius)
    (system : fields.FirstOrderSystemAt radius) : deriv fields.pressure radius < 0 := by
  rw [system.2.deriv]
  have inertialPositive : 0 < fields.pressure radius + fields.energyDensity radius :=
    add_pos_of_pos_of_nonneg interior.2.1 densityNonnegative
  have denominatorPositive := mul_pos interior.1 (sub_pos.mpr interior.2.2)
  have pressureGravity : 0 <
      4 * Real.pi * fields.pressure radius * radius ^ 3 + fields.enclosedMass radius :=
    add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) interior.2.1)
        (pow_pos interior.1 _)) massNonnegative
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos inertialPositive denominatorPositive))
    pressureGravity

end Fields

namespace Countermodels

/-- Smooth positive local data, deliberately not a neutron-star solution. -/
def massAndConservationFields : Fields where
  radialMetricPotential := fun _ => Real.log 2
  temporalMetricPotential := fun _ => 0
  pressure := fun _ => 1 / (32 * Real.pi)
  energyDensityFromPressure := fun _ => 1 / (16 * Real.pi)

def metricEquationsOnlyFields : Fields :=
  { massAndConservationFields with temporalMetricPotential := fun radius => (3 / 2) * radius }

/-- An affine pressure has exactly the relativistic gradient at r=1, not a global equilibrium claim. -/
def relativisticPointFields : Fields :=
  { metricEquationsOnlyFields with
    pressure := fun radius => 1 / (32 * Real.pi) - 9 / (128 * Real.pi) * (radius - 1) }

theorem diagnostic_inverse_radial_metric : Real.exp (-Real.log 2) = (1 / 2 : Real) := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem diagnostic_mass_is_actual_metric_mass :
    massAndConservationFields.enclosedMass = fun radius => radius / 4 := by
  funext radius
  change radius / 2 * (1 - Real.exp (-Real.log 2)) = radius / 4
  rw [diagnostic_inverse_radial_metric]
  ring

def hasPositiveMassAndPressureConservationAt (fields : Fields) (radius : Real) : Prop :=
  fields.RegularInteriorAt radius ∧ 0 < fields.energyDensity radius ∧
    0 ≤ fields.enclosedMass radius ∧
    HasDerivAt fields.enclosedMass (4 * Real.pi * fields.energyDensity radius * radius ^ 2) radius ∧
    HasDerivAt fields.pressure
      (-((fields.pressure radius + fields.energyDensity radius) / 2) *
        deriv fields.temporalMetricPotential radius) radius

theorem positive_mass_and_pressure_conservation_hold_for_actual_fields :
    hasPositiveMassAndPressureConservationAt massAndConservationFields 1 := by
  have pressurePositive : 0 < massAndConservationFields.pressure 1 :=
    div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)
  have densityPositive : 0 < massAndConservationFields.energyDensity 1 :=
    div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)
  have regular : massAndConservationFields.RegularInteriorAt 1 := by
    refine ⟨by norm_num, pressurePositive, ?_⟩
    rw [diagnostic_mass_is_actual_metric_mass]
    norm_num
  refine ⟨regular, densityPositive, ?_, ?_, ?_⟩
  · rw [diagnostic_mass_is_actual_metric_mass]
    norm_num
  · rw [diagnostic_mass_is_actual_metric_mass]
    convert (hasDerivAt_id (1 : Real)).div_const 4 using 1
    change 4 * Real.pi * (1 / (16 * Real.pi)) * 1 ^ 2 = 1 / 4
    field_simp [Real.pi_ne_zero]
    norm_num
  · have derivative := hasDerivAt_const (1 : Real) (1 / (32 * Real.pi))
    simpa [Fields.energyDensity, massAndConservationFields] using derivative

theorem mass_and_pressure_conservation_do_not_supply_relativistic_pressure_balance :
    hasPositiveMassAndPressureConservationAt massAndConservationFields 1 ∧
      ¬massAndConservationFields.FirstOrderSystemAt 1 := by
  have retained := positive_mass_and_pressure_conservation_hold_for_actual_fields
  refine ⟨retained, ?_⟩
  intro system
  have negative := massAndConservationFields.physical_first_order_pressure_decreases
    1 retained.1 (le_of_lt retained.2.1) retained.2.2.1 system
  simp [massAndConservationFields] at negative

def hasPositiveEinsteinMetricEquationsAt (fields : Fields) (radius : Real) : Prop :=
  fields.RegularInteriorAt radius ∧ 0 < fields.energyDensity radius ∧
    0 ≤ fields.enclosedMass radius ∧
    DifferentiableAt Real fields.radialMetricPotential radius ∧
    DifferentiableAt Real fields.temporalMetricPotential radius ∧
    DifferentiableAt Real fields.pressure radius ∧
    8 * Real.pi * fields.pressure radius =
      Real.exp (-fields.radialMetricPotential radius) *
        (deriv fields.temporalMetricPotential radius / radius + 1 / radius ^ 2) - 1 / radius ^ 2 ∧
    8 * Real.pi * fields.energyDensity radius =
      Real.exp (-fields.radialMetricPotential radius) *
        (deriv fields.radialMetricPotential radius / radius - 1 / radius ^ 2) + 1 / radius ^ 2

theorem temporal_diagnostic_has_actual_gradient (radius : Real) :
    HasDerivAt metricEquationsOnlyFields.temporalMetricPotential (3 / 2) radius := by
  simpa using (hasDerivAt_id radius).const_mul (3 / 2 : Real)

theorem metric_equations_hold_without_pressure_conservation :
    hasPositiveEinsteinMetricEquationsAt metricEquationsOnlyFields 1 ∧
      ¬metricEquationsOnlyFields.EinsteinReductionAt 1 := by
  have retained := positive_mass_and_pressure_conservation_hold_for_actual_fields
  have radialDerivative : HasDerivAt metricEquationsOnlyFields.radialMetricPotential 0 1 :=
    hasDerivAt_const _ _
  have pressureDerivative : HasDerivAt metricEquationsOnlyFields.pressure 0 1 :=
    hasDerivAt_const _ _
  have temporalDerivative := temporal_diagnostic_has_actual_gradient 1
  refine ⟨⟨retained.1, retained.2.1, retained.2.2.1, radialDerivative.differentiableAt,
    temporalDerivative.differentiableAt, pressureDerivative.differentiableAt, ?_, ?_⟩, ?_⟩
  · rw [temporalDerivative.deriv]
    change 8 * Real.pi * (1 / (32 * Real.pi)) =
      Real.exp (-Real.log 2) * ((3 / 2) / 1 + 1 / 1 ^ 2) - 1 / 1 ^ 2
    rw [diagnostic_inverse_radial_metric]
    field_simp [Real.pi_ne_zero]
    norm_num
  · rw [radialDerivative.deriv]
    change 8 * Real.pi * (1 / (16 * Real.pi)) =
      Real.exp (-Real.log 2) * (0 / 1 - 1 / 1 ^ 2) + 1 / 1 ^ 2
    rw [diagnostic_inverse_radial_metric]
    field_simp [Real.pi_ne_zero]
    norm_num
  · intro reduction
    have negative := metricEquationsOnlyFields.physical_first_order_pressure_decreases 1
      retained.1 (le_of_lt retained.2.1) retained.2.2.1
      (metricEquationsOnlyFields.einstein_reduction_establishes_actual_first_order_system
        1 (by norm_num) reduction)
    rw [pressureDerivative.deriv] at negative
    exact lt_irrefl (0 : Real) negative

theorem relativistic_diagnostic_has_actual_pressure_gradient (radius : Real) :
    HasDerivAt relativisticPointFields.pressure (-(9 / (128 * Real.pi))) radius := by
  simpa [relativisticPointFields] using (hasDerivAt_const radius (1 / (32 * Real.pi))).sub
    (((hasDerivAt_id radius).sub_const 1).const_mul (9 / (128 * Real.pi)))

theorem relativistic_diagnostic_satisfies_einstein_reduction :
    relativisticPointFields.EinsteinReductionAt 1 := by
  have metric := metric_equations_hold_without_pressure_conservation.1
  have derivative := relativistic_diagnostic_has_actual_pressure_gradient 1
  have temporalDerivative : HasDerivAt relativisticPointFields.temporalMetricPotential (3 / 2) 1 :=
    temporal_diagnostic_has_actual_gradient 1
  refine ⟨metric.2.2.2.1, metric.2.2.2.2.1, derivative.differentiableAt, ?_, ?_, ?_⟩
  · simpa [relativisticPointFields, metricEquationsOnlyFields, massAndConservationFields] using
      metric.2.2.2.2.2.2.1
  · exact metric.2.2.2.2.2.2.2
  · rw [derivative.deriv, temporalDerivative.deriv]
    change -(9 / (128 * Real.pi)) =
      -(((1 / (32 * Real.pi) - 9 / (128 * Real.pi) * (1 - 1)) +
        1 / (16 * Real.pi)) / 2) * (3 / 2)
    field_simp [Real.pi_ne_zero]
    ring

def hasPositiveRelativisticRadialSystemAt (fields : Fields) (radius : Real) : Prop :=
  fields.RegularInteriorAt radius ∧ 0 < fields.energyDensity radius ∧
    0 < fields.enclosedMass radius ∧ fields.FirstOrderSystemAt radius

/-- This comparison uses the same geometrized mass and density, not a change of units. -/
def hasNewtonianPressureGradientAt (fields : Fields) (radius : Real) : Prop :=
  HasDerivAt fields.pressure (-(fields.enclosedMass radius * fields.energyDensity radius) / radius ^ 2) radius

theorem relativistic_radial_balance_does_not_supply_newtonian_pressure_law :
    hasPositiveRelativisticRadialSystemAt relativisticPointFields 1 ∧
      ¬hasNewtonianPressureGradientAt relativisticPointFields 1 := by
  have retained := positive_mass_and_pressure_conservation_hold_for_actual_fields
  have regular : relativisticPointFields.RegularInteriorAt 1 := by
    simpa [Fields.RegularInteriorAt, relativisticPointFields, metricEquationsOnlyFields,
      massAndConservationFields] using retained.1
  refine ⟨⟨regular, retained.2.1, ?_,
    relativisticPointFields.einstein_reduction_establishes_actual_first_order_system 1
      (by norm_num) relativistic_diagnostic_satisfies_einstein_reduction⟩, ?_⟩
  · change 0 < massAndConservationFields.enclosedMass 1
    rw [diagnostic_mass_is_actual_metric_mass]
    norm_num
  · intro newtonian
    have slopes := (relativistic_diagnostic_has_actual_pressure_gradient 1).unique newtonian
    change -(9 / (128 * Real.pi)) =
      -(massAndConservationFields.enclosedMass 1 * (1 / (16 * Real.pi))) / 1 ^ 2 at slopes
    rw [diagnostic_mass_is_actual_metric_mass] at slopes
    field_simp [Real.pi_ne_zero] at slopes
    norm_num at slopes

end Countermodels

end

end RadialEquilibrium

/-- Original p. 377: dimensional constants before choosing G = c = 1. -/
structure ColdNeutronUnits where
  particleMass : Real
  lightSpeed : Real
  planckConstant : Real
  gravitationalConstant : Real

namespace ColdNeutronUnits

noncomputable section

def PositiveConstants (units : ColdNeutronUnits) : Prop :=
  0 < units.particleMass ∧ 0 < units.lightSpeed ∧
    0 < units.planckConstant ∧ 0 < units.gravitationalConstant

def physicalEOSScale (units : ColdNeutronUnits) : Real :=
  Real.pi * units.particleMass ^ 4 * units.lightSpeed ^ 5 /
    (4 * units.planckConstant ^ 3)

/-- Length-preserving geometrization converts mass to GM/c^2 and action to Gh/c^3. -/
def geometrizedParticleMass (units : ColdNeutronUnits) : Real :=
  units.gravitationalConstant * units.particleMass / units.lightSpeed ^ 2

def geometrizedPlanckConstant (units : ColdNeutronUnits) : Real :=
  units.gravitationalConstant * units.planckConstant / units.lightSpeed ^ 3

def geometrizedMomentum (units : ColdNeutronUnits) (momentum : Real) : Real :=
  units.gravitationalConstant * momentum / units.lightSpeed ^ 3

/-- Energy density, unlike rest-mass density, is multiplied by G/c^4. -/
def geometrizedEOSScale (units : ColdNeutronUnits) : Real :=
  units.gravitationalConstant * units.physicalEOSScale / units.lightSpeed ^ 4

def lengthUnit (units : ColdNeutronUnits) : Real :=
  1 / Real.sqrt (4 * Real.pi * units.geometrizedEOSScale)

def massUnit (units : ColdNeutronUnits) : Real :=
  units.lightSpeed ^ 2 / units.gravitationalConstant * units.lengthUnit

def timeUnit (units : ColdNeutronUnits) : Real :=
  units.lengthUnit / units.lightSpeed

def energyDensityUnit (units : ColdNeutronUnits) : Real :=
  units.massUnit * units.lightSpeed ^ 2 / units.lengthUnit ^ 3

def physicalGravitationalMass (units : ColdNeutronUnits) (geometrizedMass : Real) : Real :=
  units.lightSpeed ^ 2 / units.gravitationalConstant * geometrizedMass

theorem converted_constants_are_positive (units : ColdNeutronUnits)
    (positive : units.PositiveConstants) :
    0 < units.geometrizedParticleMass ∧ 0 < units.geometrizedPlanckConstant ∧
      0 < units.geometrizedEOSScale := by
  rcases positive with ⟨mass, light, planck, gravity⟩
  dsimp [geometrizedParticleMass, geometrizedPlanckConstant,
    geometrizedEOSScale, physicalEOSScale]
  exact ⟨by positivity, by positivity, by positivity⟩

theorem geometrized_eos_scale_uses_converted_constants (units : ColdNeutronUnits)
    (positive : units.PositiveConstants) :
    units.geometrizedEOSScale =
      Real.pi * units.geometrizedParticleMass ^ 4 /
        (4 * units.geometrizedPlanckConstant ^ 3) := by
  rcases positive with ⟨mass, light, planck, gravity⟩
  dsimp [geometrizedEOSScale, physicalEOSScale, geometrizedParticleMass,
    geometrizedPlanckConstant]
  field_simp [ne_of_gt light, ne_of_gt planck, ne_of_gt gravity]

theorem geometrized_momentum_preserves_the_fermi_parameter_ratio (units : ColdNeutronUnits)
    (positive : units.PositiveConstants) (momentum : Real) :
    units.geometrizedMomentum momentum / units.geometrizedParticleMass =
      momentum / (units.particleMass * units.lightSpeed) := by
  dsimp [geometrizedMomentum, geometrizedParticleMass]
  field_simp [ne_of_gt positive.1, ne_of_gt positive.2.1, ne_of_gt positive.2.2.2]

/-- Geometrization here preserves the length unit; final dimensionless volume rescaling is separate. -/
theorem length_preserving_geometrization_preserves_particle_density (units : ColdNeutronUnits)
    (positive : units.PositiveConstants) (momentum : Real) :
    (8 * Real.pi / (3 * units.geometrizedPlanckConstant ^ 3)) *
        (units.geometrizedMomentum momentum) ^ 3 =
      (8 * Real.pi / (3 * units.planckConstant ^ 3)) * momentum ^ 3 := by
  dsimp [geometrizedMomentum, geometrizedPlanckConstant]
  field_simp [ne_of_gt positive.2.1, ne_of_gt positive.2.2.1, ne_of_gt positive.2.2.2]

theorem length_unit_is_positive (units : ColdNeutronUnits)
    (positive : units.PositiveConstants) : 0 < units.lengthUnit := by
  have scale := (units.converted_constants_are_positive positive).2.2
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem length_unit_squared_is_inverse_eos_scale (units : ColdNeutronUnits)
    (positive : units.PositiveConstants) :
    units.lengthUnit ^ 2 = 1 / (4 * Real.pi * units.geometrizedEOSScale) := by
  have scale := (units.converted_constants_are_positive positive).2.2
  dsimp [lengthUnit]
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem length_unit_normalizes_geometrized_eos (units : ColdNeutronUnits)
    (positive : units.PositiveConstants) :
    units.lengthUnit ^ 2 * units.geometrizedEOSScale = 1 / (4 * Real.pi) := by
  rw [units.length_unit_squared_is_inverse_eos_scale positive]
  have scale := (units.converted_constants_are_positive positive).2.2
  field_simp [Real.pi_ne_zero, ne_of_gt scale]

/-- The positive squared form of the original length formula, with Planck h rather than hbar. -/
theorem original_length_and_mass_scales (units : ColdNeutronUnits)
    (positive : units.PositiveConstants) :
    0 < units.lengthUnit ∧ 0 < units.massUnit ∧
      units.lengthUnit ^ 2 = units.planckConstant ^ 3 /
        (Real.pi ^ 2 * units.particleMass ^ 4 * units.lightSpeed *
          units.gravitationalConstant) ∧
      units.massUnit = units.lightSpeed ^ 2 / units.gravitationalConstant * units.lengthUnit := by
  have length := units.length_unit_is_positive positive
  refine ⟨length, ?_, ?_, rfl⟩
  · dsimp [massUnit]
    exact mul_pos (div_pos (sq_pos_of_pos positive.2.1) positive.2.2.2) length
  · rw [units.length_unit_squared_is_inverse_eos_scale positive]
    dsimp [geometrizedEOSScale, physicalEOSScale]
    field_simp [Real.pi_ne_zero, ne_of_gt positive.1, ne_of_gt positive.2.1,
      ne_of_gt positive.2.2.1, ne_of_gt positive.2.2.2]

theorem restored_units_make_light_speed_and_gravity_one (units : ColdNeutronUnits)
    (positive : units.PositiveConstants) :
    units.lightSpeed * units.timeUnit / units.lengthUnit = 1 ∧
      units.gravitationalConstant * units.massUnit * units.timeUnit ^ 2 /
        units.lengthUnit ^ 3 = 1 := by
  have length := ne_of_gt (units.length_unit_is_positive positive)
  dsimp [massUnit, timeUnit]
  constructor <;> field_simp [length, ne_of_gt positive.2.1, ne_of_gt positive.2.2.2]

theorem energy_density_units_give_the_normalized_eos (units : ColdNeutronUnits)
    (positive : units.PositiveConstants) :
    units.physicalEOSScale / units.energyDensityUnit = 1 / (4 * Real.pi) := by
  have length := ne_of_gt (units.length_unit_is_positive positive)
  calc
    units.physicalEOSScale / units.energyDensityUnit =
        units.lengthUnit ^ 2 * units.geometrizedEOSScale := by
      dsimp [energyDensityUnit, massUnit, geometrizedEOSScale]
      field_simp [length, ne_of_gt positive.2.1, ne_of_gt positive.2.2.2]
    _ = _ := units.length_unit_normalizes_geometrized_eos positive

/-- Vary only the particle rest mass, retaining h, c, and G and the same ideal-gas law. -/
def withParticleMassFactor (units : ColdNeutronUnits) (factor : Real) : ColdNeutronUnits :=
  { units with particleMass := factor * units.particleMass }

theorem changing_particle_mass_preserves_positive_constants (units : ColdNeutronUnits)
    (factor : Real) (positive : units.PositiveConstants) (factorPositive : 0 < factor) :
    (units.withParticleMassFactor factor).PositiveConstants :=
  ⟨mul_pos factorPositive positive.1, positive.2⟩

theorem particle_mass_changes_both_units_by_inverse_square (units : ColdNeutronUnits)
    (factor : Real) (positive : units.PositiveConstants) (factorPositive : 0 < factor) :
    (units.withParticleMassFactor factor).lengthUnit = units.lengthUnit / factor ^ 2 ∧
      (units.withParticleMassFactor factor).massUnit = units.massUnit / factor ^ 2 := by
  have changed := units.changing_particle_mass_preserves_positive_constants factor positive factorPositive
  have original := units.original_length_and_mass_scales positive
  have altered := (units.withParticleMassFactor factor).original_length_and_mass_scales changed
  have length : (units.withParticleMassFactor factor).lengthUnit = units.lengthUnit / factor ^ 2 := by
    apply (sq_eq_sq₀ (le_of_lt altered.1)
      (div_nonneg (le_of_lt original.1) (sq_nonneg factor))).mp
    rw [altered.2.2.1, div_pow, original.2.2.1]
    dsimp [withParticleMassFactor]
    field_simp
  refine ⟨length, ?_⟩
  rw [massUnit, length]
  dsimp [withParticleMassFactor, massUnit]
  ring

end

end ColdNeutronUnits

namespace ColdNeutronRescaling

noncomputable section

structure RadialProfile where
  enclosedMass : Real -> Real
  fermiParameter : Real -> Real

def RadialProfile.dimensionlessMass (profile : RadialProfile) (length radius : Real) : Real :=
  profile.enclosedMass (length * radius) / length

def RadialProfile.dimensionlessParameter (profile : RadialProfile) (length radius : Real) : Real :=
  profile.fermiParameter (length * radius)

theorem RadialProfile.rescaled_mass_has_actual_derivative (profile : RadialProfile)
    (length radius rate : Real) (positive : 0 < length)
    (derivative : HasDerivAt profile.enclosedMass rate (length * radius)) :
    HasDerivAt (profile.dimensionlessMass length) rate radius := by
  convert (derivative.comp radius ((hasDerivAt_id radius).const_mul length)).div_const length using 1
  field_simp [ne_of_gt positive]

theorem RadialProfile.rescaled_parameter_has_actual_derivative (profile : RadialProfile)
    (length radius rate : Real)
    (derivative : HasDerivAt profile.fermiParameter rate (length * radius)) :
    HasDerivAt (profile.dimensionlessParameter length) (length * rate) radius := by
  convert derivative.comp radius ((hasDerivAt_id radius).const_mul length) using 1
  ring

def fermiNumerator (parameter : Real) : Real :=
  Real.sinh parameter - 2 * Real.sinh (parameter / 2)

def fermiDenominator (parameter : Real) : Real :=
  Real.cosh parameter - 4 * Real.cosh (parameter / 2) + 3

def geometrizedFermiRate (scale radius mass parameter : Real) : Real :=
  -(4 / (radius * (radius - 2 * mass))) *
    (fermiNumerator parameter / fermiDenominator parameter) *
    ((4 / 3 : Real) * Real.pi * scale * radius ^ 3 *
      (Real.sinh parameter - 8 * Real.sinh (parameter / 2) + 3 * parameter) + mass)

/-- What rescaling equation (17) actually gives; this is not the printed equation (19). -/
def derivedDimensionlessFermiRate (radius mass parameter : Real) : Real :=
  -(4 / (radius * (radius - 2 * mass))) *
    (fermiNumerator parameter / fermiDenominator parameter) *
    ((1 / 3 : Real) * radius ^ 3 *
      (Real.sinh parameter - 8 * Real.sinh (parameter / 2) + 3 * parameter) + mass)

/-- The literal plus-sign right-hand side of the original equation (19). -/
def printedEquationNineteenRate (radius mass parameter : Real) : Real :=
  -(4 / (radius * (radius - 2 * mass))) *
    (fermiNumerator parameter / fermiDenominator parameter) *
    ((1 / 3 : Real) * radius ^ 3 *
      (Real.sinh parameter + 8 * Real.sinh (parameter / 2) + 3 * parameter) + mass)

theorem rescaling_equation_seventeen_preserves_its_pressure_sign
    (length scale radius mass parameter : Real) (positive : 0 < length)
    (normalization : length ^ 2 * scale = 1 / (4 * Real.pi)) :
    length * geometrizedFermiRate scale (length * radius) (length * mass) parameter =
      derivedDimensionlessFermiRate radius mass parameter := by
  have scaled : scale = 1 / (4 * Real.pi * length ^ 2) := by
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (pow_ne_zero 2 (ne_of_gt positive)))).mpr
    have norm := (eq_div_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)).mp normalization
    nlinarith [norm]
  rw [scaled]
  dsimp [geometrizedFermiRate, derivedDimensionlessFermiRate]
  by_cases radial : radius = 0
  · simp [radial]
  by_cases static : radius - 2 * mass = 0
  · have physicalStatic : length * radius - 2 * (length * mass) = 0 := by nlinarith
    simp [static, physicalStatic]
  have physicalStatic : length * radius - 2 * (length * mass) ≠ 0 := by
    rw [show length * radius - 2 * (length * mass) = length * (radius - 2 * mass) by ring]
    exact mul_ne_zero (ne_of_gt positive) static
  field_simp [ne_of_gt positive, Real.pi_ne_zero, radial, static, physicalStatic]

theorem positive_parameter_has_positive_fermi_factor (parameter : Real)
    (positive : 0 < parameter) :
    0 < fermiNumerator parameter ∧ 0 < fermiDenominator parameter := by
  have half : 0 < parameter / 2 := by linarith
  have sinhPositive := Real.sinh_pos_iff.mpr half
  have coshLarge := Real.one_lt_cosh.mpr (ne_of_gt half)
  have double := Real.sinh_two_mul (parameter / 2)
  have doubleCosh := Real.cosh_two_mul (parameter / 2)
  have square := Real.cosh_sq_sub_sinh_sq (parameter / 2)
  rw [show 2 * (parameter / 2) = parameter by ring] at double doubleCosh
  constructor
  · dsimp [fermiNumerator]
    nlinarith [mul_pos sinhPositive (sub_pos.mpr coshLarge)]
  · dsimp [fermiDenominator]
    nlinarith [sq_pos_of_pos (sub_pos.mpr coshLarge)]

theorem printed_equation_nineteen_differs_at_every_positive_static_interior
    (radius mass parameter : Real) (radial : 0 < radius)
    (static : 2 * mass < radius) (positive : 0 < parameter) :
    printedEquationNineteenRate radius mass parameter <
      derivedDimensionlessFermiRate radius mass parameter := by
  have factors := positive_parameter_has_positive_fermi_factor parameter positive
  have common : 0 < (4 / (radius * (radius - 2 * mass))) *
      (fermiNumerator parameter / fermiDenominator parameter) :=
    mul_pos (div_pos (by norm_num) (mul_pos radial (sub_pos.mpr static)))
      (div_pos factors.1 factors.2)
  have halfSinh : 0 < Real.sinh (parameter / 2) :=
    Real.sinh_pos_iff.mpr (by linarith)
  have bracket :
      (1 / 3 : Real) * radius ^ 3 *
          (Real.sinh parameter - 8 * Real.sinh (parameter / 2) + 3 * parameter) + mass <
        (1 / 3 : Real) * radius ^ 3 *
          (Real.sinh parameter + 8 * Real.sinh (parameter / 2) + 3 * parameter) + mass := by
    nlinarith [mul_pos (pow_pos radial 3) halfSinh]
  dsimp [printedEquationNineteenRate, derivedDimensionlessFermiRate]
  nlinarith [mul_pos common (sub_pos.mpr bracket)]

/-- A local physical point and actual source derivatives, not a global stellar solution. -/
def RadialProfile.PositiveLocalSourceSystemAt (profile : RadialProfile)
    (length scale radius : Real) : Prop :=
  let parameter := profile.dimensionlessParameter length radius
  0 < length ∧ 0 < scale ∧ length ^ 2 * scale = 1 / (4 * Real.pi) ∧
    0 < radius ∧ 0 < profile.dimensionlessMass length radius ∧
    2 * profile.dimensionlessMass length radius < radius ∧ 0 < parameter ∧
    0 < Real.sinh parameter - 8 * Real.sinh (parameter / 2) + 3 * parameter ∧
    HasDerivAt profile.enclosedMass
      (4 * Real.pi * (length * radius) ^ 2 * scale * (Real.sinh parameter - parameter))
      (length * radius) ∧
    HasDerivAt profile.fermiParameter
      (geometrizedFermiRate scale (length * radius) (profile.enclosedMass (length * radius)) parameter)
      (length * radius)

def RadialProfile.DerivedSystemAt (profile : RadialProfile) (length radius : Real) : Prop :=
  HasDerivAt (profile.dimensionlessMass length)
    (radius ^ 2 * (Real.sinh (profile.dimensionlessParameter length radius) -
      profile.dimensionlessParameter length radius)) radius ∧
    HasDerivAt (profile.dimensionlessParameter length)
      (derivedDimensionlessFermiRate radius (profile.dimensionlessMass length radius)
        (profile.dimensionlessParameter length radius)) radius

def RadialProfile.PrintedParameterEquationAt (profile : RadialProfile) (length radius : Real) : Prop :=
  HasDerivAt (profile.dimensionlessParameter length)
    (printedEquationNineteenRate radius (profile.dimensionlessMass length radius)
      (profile.dimensionlessParameter length radius)) radius

theorem RadialProfile.actual_source_system_derives_rescaled_derivatives (profile : RadialProfile)
    (length scale radius : Real) (source : profile.PositiveLocalSourceSystemAt length scale radius) :
    profile.DerivedSystemAt length radius := by
  obtain ⟨positive, _, normalized, _, _, _, _, _, massDerivative, parameterDerivative⟩ := source
  constructor
  · convert profile.rescaled_mass_has_actual_derivative length radius _ positive massDerivative using 1
    calc
      radius ^ 2 * (Real.sinh (profile.dimensionlessParameter length radius) -
          profile.dimensionlessParameter length radius) =
        (4 * Real.pi * (length ^ 2 * scale)) * radius ^ 2 *
          (Real.sinh (profile.dimensionlessParameter length radius) -
            profile.dimensionlessParameter length radius) := by
          rw [normalized]
          field_simp [Real.pi_ne_zero]
      _ = _ := by ring
  · have derivative := profile.rescaled_parameter_has_actual_derivative length radius _ parameterDerivative
    have mass : profile.enclosedMass (length * radius) = length * profile.dimensionlessMass length radius := by
      dsimp [RadialProfile.dimensionlessMass]
      field_simp [ne_of_gt positive]
    rw [mass, rescaling_equation_seventeen_preserves_its_pressure_sign length scale radius
      (profile.dimensionlessMass length radius) (profile.dimensionlessParameter length radius)
        positive normalized] at derivative
    exact derivative

theorem RadialProfile.actual_source_system_excludes_printed_parameter_equation (profile : RadialProfile)
    (length scale radius : Real) (source : profile.PositiveLocalSourceSystemAt length scale radius) :
    ¬profile.PrintedParameterEquationAt length radius := by
  have derived := (profile.actual_source_system_derives_rescaled_derivatives length scale radius source).2
  obtain ⟨_, _, _, radial, _, static, parameterPositive, _, _, _⟩ := source
  have discrepancy := printed_equation_nineteen_differs_at_every_positive_static_interior
    radius (profile.dimensionlessMass length radius) (profile.dimensionlessParameter length radius)
      radial static parameterPositive
  intro printed
  rw [←printed.deriv, ←derived.deriv] at discrepancy
  exact lt_irrefl _ discrepancy

def RadialProfile.UnchangedParameterDerivativeAt (profile : RadialProfile) (length radius : Real) : Prop :=
  HasDerivAt (profile.dimensionlessParameter length)
    (deriv profile.fermiParameter (length * radius)) radius

def RadialProfile.UnnormalizedMassDerivativeAt (profile : RadialProfile) (length radius : Real) : Prop :=
  HasDerivAt (fun coordinate => profile.enclosedMass (length * coordinate))
    (deriv (profile.dimensionlessMass length) radius) radius

namespace Countermodels

/-- Smooth affine germs at R=2 with length unit two; they are not whole neutron stars. -/
def nonunitLocalProfile : RadialProfile where
  enclosedMass := fun radius => 1 / 2 + (15 / 8 - Real.log 4) * (radius - 2)
  fermiParameter := fun radius => Real.log 4 + (27 / 2 - 12 * Real.log 4) * (radius - 2)

theorem nonunit_profile_has_actual_derivatives (radius : Real) :
    HasDerivAt nonunitLocalProfile.enclosedMass (15 / 8 - Real.log 4) radius ∧
      HasDerivAt nonunitLocalProfile.fermiParameter (27 / 2 - 12 * Real.log 4) radius := by
  constructor
  · convert (hasDerivAt_const radius (1 / 2 : Real)).add
      (((hasDerivAt_id radius).sub_const 2).const_mul (15 / 8 - Real.log 4)) using 1
    simp
  · convert (hasDerivAt_const radius (Real.log 4)).add
      (((hasDerivAt_id radius).sub_const 2).const_mul (27 / 2 - 12 * Real.log 4)) using 1
    simp

theorem nonunit_profile_has_corresponding_physical_values :
    nonunitLocalProfile.enclosedMass 2 = 1 / 2 ∧
      nonunitLocalProfile.fermiParameter 2 = Real.log 4 ∧
      nonunitLocalProfile.dimensionlessMass 2 1 = 1 / 4 ∧
      nonunitLocalProfile.dimensionlessParameter 2 1 = Real.log 4 := by
  dsimp [nonunitLocalProfile, RadialProfile.dimensionlessMass, RadialProfile.dimensionlessParameter]
  simp only [mul_one, sub_self, mul_zero, add_zero]
  norm_num

theorem logarithmic_parameter_has_exact_hyperbolic_factors :
    Real.sinh (Real.log 4) = 15 / 8 ∧
      Real.sinh (Real.log 4 / 2) = 3 / 4 ∧
      fermiNumerator (Real.log 4) = 3 / 8 ∧ fermiDenominator (Real.log 4) = 1 / 8 := by
  have logFour : Real.log (4 : Real) = 2 * Real.log 2 := by
    rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have half : Real.log (4 : Real) / 2 = Real.log 2 := by rw [logFour]; ring
  have sinhFour : Real.sinh (Real.log (4 : Real)) = 15 / 8 := by
    rw [Real.sinh_log (by norm_num)]
    norm_num
  have sinhHalf : Real.sinh (Real.log (4 : Real) / 2) = 3 / 4 := by
    rw [half, Real.sinh_log (by norm_num)]
    norm_num
  refine ⟨sinhFour, sinhHalf, ?_, ?_⟩
  · norm_num [fermiNumerator, sinhFour, sinhHalf]
  · dsimp [fermiDenominator]
    rw [half, Real.cosh_log (by norm_num), Real.cosh_log (by norm_num)]
    norm_num

theorem logarithmic_parameter_has_positive_pressure_and_density :
    0 < 15 / 8 - Real.log (4 : Real) ∧
      0 < Real.sinh (Real.log 4) - 8 * Real.sinh (Real.log 4 / 2) + 3 * Real.log 4 ∧
      27 / 2 - 12 * Real.log (4 : Real) < 0 := by
  have hyperbolic := logarithmic_parameter_has_exact_hyperbolic_factors
  have logFour : Real.log (4 : Real) = 2 * Real.log 2 := by
    rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [hyperbolic.1, hyperbolic.2.1]
  rw [logFour]
  constructor
  · linarith [Real.log_two_lt_d9]
  constructor <;> linarith [Real.log_two_gt_d9]

theorem nonunit_profile_has_three_distinct_parameter_rates :
    geometrizedFermiRate (1 / (16 * Real.pi)) 2 (1 / 2) (Real.log 4) = 27 / 2 - 12 * Real.log 4 ∧
      derivedDimensionlessFermiRate 1 (1 / 4) (Real.log 4) = 27 - 24 * Real.log 4 ∧
      printedEquationNineteenRate 1 (1 / 4) (Real.log 4) = -69 - 24 * Real.log 4 := by
  have hyperbolic := logarithmic_parameter_has_exact_hyperbolic_factors
  dsimp [geometrizedFermiRate, derivedDimensionlessFermiRate, printedEquationNineteenRate]
  rw [hyperbolic.1, hyperbolic.2.1, hyperbolic.2.2.1, hyperbolic.2.2.2]
  constructor
  · field_simp [Real.pi_ne_zero]
    ring
  constructor <;> ring

theorem nonunit_profile_realizes_the_positive_source_system :
    nonunitLocalProfile.PositiveLocalSourceSystemAt 2 (1 / (16 * Real.pi)) 1 := by
  have values := nonunit_profile_has_corresponding_physical_values
  have rates := nonunit_profile_has_three_distinct_parameter_rates
  have derivatives := nonunit_profile_has_actual_derivatives 2
  have hyperbolic := logarithmic_parameter_has_exact_hyperbolic_factors
  have matter := logarithmic_parameter_has_positive_pressure_and_density
  dsimp [RadialProfile.PositiveLocalSourceSystemAt]
  rw [values.2.2.1, values.2.2.2]
  refine ⟨by norm_num, by positivity, ?_, by norm_num, by norm_num, by norm_num,
    Real.log_pos (by norm_num), matter.2.1, ?_, ?_⟩
  · field_simp [Real.pi_ne_zero]
    norm_num
  · simp only [mul_one, hyperbolic.1]
    convert derivatives.1 using 1
    field_simp [Real.pi_ne_zero]
    ring
  · norm_num only [mul_one]
    rw [values.1, rates.1]
    exact derivatives.2

theorem nonunit_profile_has_actual_rescaled_derivatives :
    HasDerivAt (nonunitLocalProfile.dimensionlessMass 2) (15 / 8 - Real.log 4) 1 ∧
      HasDerivAt (nonunitLocalProfile.dimensionlessParameter 2) (27 - 24 * Real.log 4) 1 := by
  have derivatives := nonunit_profile_has_actual_derivatives (2 * 1)
  constructor
  · exact nonunitLocalProfile.rescaled_mass_has_actual_derivative 2 1 _ (by norm_num) derivatives.1
  · convert nonunitLocalProfile.rescaled_parameter_has_actual_derivative 2 1 _ derivatives.2 using 1
    ring

theorem a_positive_actual_rescaling_does_not_supply_printed_equation_nineteen :
    nonunitLocalProfile.PositiveLocalSourceSystemAt 2 (1 / (16 * Real.pi)) 1 ∧
      ¬nonunitLocalProfile.PrintedParameterEquationAt 2 1 :=
  ⟨nonunit_profile_realizes_the_positive_source_system,
    nonunitLocalProfile.actual_source_system_excludes_printed_parameter_equation
      2 (1 / (16 * Real.pi)) 1 nonunit_profile_realizes_the_positive_source_system⟩

theorem invariant_fermi_parameter_does_not_leave_its_radial_derivative_unchanged :
    nonunitLocalProfile.PositiveLocalSourceSystemAt 2 (1 / (16 * Real.pi)) 1 ∧
      ¬nonunitLocalProfile.UnchangedParameterDerivativeAt 2 1 := by
  refine ⟨nonunit_profile_realizes_the_positive_source_system, ?_⟩
  intro unchanged
  have equality := nonunit_profile_has_actual_rescaled_derivatives.2.unique unchanged
  rw [mul_one, (nonunit_profile_has_actual_derivatives 2).2.deriv] at equality
  linarith [logarithmic_parameter_has_positive_pressure_and_density.2.2]

theorem changing_radius_without_mass_normalization_breaks_the_mass_equation :
    nonunitLocalProfile.PositiveLocalSourceSystemAt 2 (1 / (16 * Real.pi)) 1 ∧
      ¬nonunitLocalProfile.UnnormalizedMassDerivativeAt 2 1 := by
  refine ⟨nonunit_profile_realizes_the_positive_source_system, ?_⟩
  intro unchanged
  have rawDerivative := (nonunit_profile_has_actual_derivatives (2 * 1)).1.comp 1
    ((hasDerivAt_id (1 : Real)).const_mul 2)
  have equality := rawDerivative.unique unchanged
  rw [nonunit_profile_has_actual_rescaled_derivatives.1.deriv] at equality
  linarith [logarithmic_parameter_has_positive_pressure_and_density.1]

def nonunitPhysicalConstants : ColdNeutronUnits where
  particleMass := 1
  lightSpeed := 2
  planckConstant := 1
  gravitationalConstant := 1

theorem nonunit_constants_have_physical_units : nonunitPhysicalConstants.PositiveConstants := by
  norm_num [ColdNeutronUnits.PositiveConstants, nonunitPhysicalConstants]

theorem energy_density_conversion_is_not_rest_mass_conversion :
    nonunitPhysicalConstants.PositiveConstants ∧
      ¬nonunitPhysicalConstants.geometrizedEOSScale =
        nonunitPhysicalConstants.gravitationalConstant * nonunitPhysicalConstants.physicalEOSScale /
          nonunitPhysicalConstants.lightSpeed ^ 2 := by
  refine ⟨nonunit_constants_have_physical_units, ?_⟩
  norm_num [nonunitPhysicalConstants, ColdNeutronUnits.geometrizedEOSScale,
    ColdNeutronUnits.physicalEOSScale]
  nlinarith [Real.pi_pos]

theorem particle_mass_changes_are_not_inverse_linear_length_changes :
    nonunitPhysicalConstants.PositiveConstants ∧
      ¬(nonunitPhysicalConstants.withParticleMassFactor 2).lengthUnit =
        nonunitPhysicalConstants.lengthUnit / 2 := by
  refine ⟨nonunit_constants_have_physical_units, ?_⟩
  have scaling := nonunitPhysicalConstants.particle_mass_changes_both_units_by_inverse_square
    2 nonunit_constants_have_physical_units (by norm_num)
  rw [scaling.1]
  have positive := nonunitPhysicalConstants.length_unit_is_positive nonunit_constants_have_physical_units
  norm_num
  linarith

end Countermodels

end

end ColdNeutronRescaling

/--
Paper-local scalar readout for Physical Review p. 377, equations (11)-(19).
The Fermi-integral calculation remains an explicit input. Actual rescaling
derives the dimensionless system with the pressure sign of (12) and (17).
The conflicting plus-sign equation (19) is a distinct predicate, not an
assumption about the same physical derivative.

The geometrized equations (16)-(17) and the later dimensionless equations
(18)-(19) use separate radial values because the paper changes the length
and mass units between them. The dimensionless Fermi parameter is the same
dimensionless parameter `t` at the corresponding point.
-/
structure ColdNeutronEquationOfStateFormulaReadout
    (T : OppenheimerVolkoffTypes) where
  equationOfState : T.EquationOfState
  matter : T.Matter
  core : T.Core
  equationSystem : T.EquationSystem
  centralParameter : T.CentralParameter
  fermiParameterValue : Real
  maximumMomentumValue : Real
  neutronRestMassValue : Real
  lightSpeedValue : Real
  planckConstantValue : Real
  equationOfStateScaleValue : Real
  densityValue : Real
  pressureValue : Real
  properParticleNumberDensityValue : Real
  geometrizedRadiusValue : Real
  geometrizedEnclosedMassValue : Real
  geometrizedEnclosedMassRadialDerivativeValue : Real
  geometrizedFermiParameterRadialDerivativeValue : Real
  dimensionlessEquationOfStateScaleValue : Real
  dimensionlessRadiusValue : Real
  dimensionlessEnclosedMassValue : Real
  dimensionlessEnclosedMassRadialDerivativeValue : Real
  dimensionlessFermiParameterRadialDerivativeValue : Real

namespace ColdNeutronEquationOfStateFormulaReadout

variable {T : OppenheimerVolkoffTypes}

/--
The physical scales and regular interior points needed to read the printed
quotients. The last condition keeps the `dt/dr` Fermi-factor denominator
away from its surface value at `t = 0`.
-/
def FormulaDomainAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  0 < readout.neutronRestMassValue /\
    0 < readout.lightSpeedValue /\
      0 < readout.planckConstantValue /\
        0 ≤ readout.maximumMomentumValue /\
          0 < readout.geometrizedRadiusValue /\
            2 * readout.geometrizedEnclosedMassValue <
              readout.geometrizedRadiusValue /\
              0 < readout.dimensionlessRadiusValue /\
                2 * readout.dimensionlessEnclosedMassValue <
                  readout.dimensionlessRadiusValue /\
                  Real.cosh readout.fermiParameterValue -
                        4 * Real.cosh (readout.fermiParameterValue / 2) + 3
                      ≠ 0

/--
The stellar endpoint retains positive physical scales and regular radial
geometry, but does not impose the interior-only Fermi-parameter denominator.
That denominator vanishes at the paper's surface value t = 0.
-/
def SurfaceFormulaDomainAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  0 < readout.neutronRestMassValue /\
    0 < readout.lightSpeedValue /\
      0 < readout.planckConstantValue /\
        0 ≤ readout.maximumMomentumValue /\
          0 < readout.geometrizedRadiusValue /\
            2 * readout.geometrizedEnclosedMassValue <
              readout.geometrizedRadiusValue /\
              0 < readout.dimensionlessRadiusValue /\
                2 * readout.dimensionlessEnclosedMassValue <
                  readout.dimensionlessRadiusValue

/--
Original p. 377, equations (11)-(12): the cold ideal-neutron equation of
state is a parametric relation in the Fermi parameter `t`, not an opaque
equation-of-state label.
-/
def EquationsElevenAndTwelveEquationOfStateAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.densityValue =
      readout.equationOfStateScaleValue *
        (Real.sinh readout.fermiParameterValue -
          readout.fermiParameterValue) /\
    readout.pressureValue =
      (1 / 3 : Real) * readout.equationOfStateScaleValue *
        (Real.sinh readout.fermiParameterValue -
          8 * Real.sinh (readout.fermiParameterValue / 2) +
            3 * readout.fermiParameterValue)

/--
Original p. 377, equation (13): the EOS scale is fixed by neutron rest mass,
light speed, and Planck's constant.
-/
def EquationThirteenScaleAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.equationOfStateScaleValue =
    Real.pi * readout.neutronRestMassValue ^ 4 *
        readout.lightSpeedValue ^ 5 /
      (4 * readout.planckConstantValue ^ 3)

/--
Original p. 377, equations (14)-(15): `t` is the logarithmic
maximum-momentum parameter and the proper particle number density is cubic
in that maximum momentum.
-/
def EquationsFourteenAndFifteenFermiParameterAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.fermiParameterValue =
      4 * Real.log
        (readout.maximumMomentumValue /
              (readout.neutronRestMassValue * readout.lightSpeedValue) +
          Real.sqrt
            (1 +
              (readout.maximumMomentumValue /
                (readout.neutronRestMassValue *
                  readout.lightSpeedValue)) ^ 2)) /\
    readout.properParticleNumberDensityValue =
      (8 * Real.pi / (3 * readout.planckConstantValue ^ 3)) *
        readout.maximumMomentumValue ^ 3

/--
Original p. 377, equations (16)-(17), before the final unit choice. The
second bracket retains the paper's `- 8 sinh (t/2)` pressure term.
-/
def EquationsSixteenAndSeventeenGeometrizedSystemAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.geometrizedEnclosedMassRadialDerivativeValue =
      4 * Real.pi * readout.geometrizedRadiusValue ^ 2 *
        readout.equationOfStateScaleValue *
          (Real.sinh readout.fermiParameterValue -
            readout.fermiParameterValue) /\
    readout.geometrizedFermiParameterRadialDerivativeValue =
      -(4 /
          (readout.geometrizedRadiusValue *
            (readout.geometrizedRadiusValue -
              2 * readout.geometrizedEnclosedMassValue))) *
        ((Real.sinh readout.fermiParameterValue -
              2 * Real.sinh (readout.fermiParameterValue / 2)) /
          (Real.cosh readout.fermiParameterValue -
            4 * Real.cosh (readout.fermiParameterValue / 2) + 3)) *
        ((4 / 3 : Real) * Real.pi * readout.equationOfStateScaleValue *
            readout.geometrizedRadiusValue ^ 3 *
            (Real.sinh readout.fermiParameterValue -
              8 * Real.sinh (readout.fermiParameterValue / 2) +
                3 * readout.fermiParameterValue) +
          readout.geometrizedEnclosedMassValue)

/--
Original p. 377, the unit choice immediately preceding equations (18)-(19).
The rescaled system fixes the dimensionless EOS scale to `1 / (4 pi)`.
-/
def DimensionlessUnitChoiceAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.dimensionlessEquationOfStateScaleValue = 1 / (4 * Real.pi)

/--
Original p. 377, equations (18)-(19), after the unit choice. Equation (19)
is retained as printed, including its `+ 8 sinh (t/2)` bracket; this is not
silently replaced by the `- 8 sinh (t/2)` term printed in equations (12) and
(17).
-/
def EquationsEighteenAndNineteenDimensionlessSystemAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.dimensionlessEnclosedMassRadialDerivativeValue =
      readout.dimensionlessRadiusValue ^ 2 *
        (Real.sinh readout.fermiParameterValue -
          readout.fermiParameterValue) /\
    readout.dimensionlessFermiParameterRadialDerivativeValue =
      -(4 /
          (readout.dimensionlessRadiusValue *
            (readout.dimensionlessRadiusValue -
              2 * readout.dimensionlessEnclosedMassValue))) *
        ((Real.sinh readout.fermiParameterValue -
              2 * Real.sinh (readout.fermiParameterValue / 2)) /
          (Real.cosh readout.fermiParameterValue -
            4 * Real.cosh (readout.fermiParameterValue / 2) + 3)) *
        ((1 / 3 : Real) * readout.dimensionlessRadiusValue ^ 3 *
            (Real.sinh readout.fermiParameterValue +
              8 * Real.sinh (readout.fermiParameterValue / 2) +
                3 * readout.fermiParameterValue) +
          readout.dimensionlessEnclosedMassValue)

/-- Equation (18) remains meaningful at the zero-pressure endpoint. -/
def SurfaceMassBalanceAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.dimensionlessEnclosedMassRadialDerivativeValue =
    readout.dimensionlessRadiusValue ^ 2 *
      (Real.sinh readout.fermiParameterValue -
        readout.fermiParameterValue)

/-- The dimensionless system derived from (16)-(17), distinguished from printed (19). -/
def DerivedDimensionlessSystemAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.SurfaceMassBalanceAt ∧
    readout.dimensionlessFermiParameterRadialDerivativeValue =
      ColdNeutronRescaling.derivedDimensionlessFermiRate
        readout.dimensionlessRadiusValue readout.dimensionlessEnclosedMassValue
        readout.fermiParameterValue

/-- These scalar identities must be obtained from a map of the actual radial functions. -/
def RescalingIdentitiesAt (readout : ColdNeutronEquationOfStateFormulaReadout T)
    (length : Real) : Prop :=
  0 < length ∧
    readout.geometrizedRadiusValue = length * readout.dimensionlessRadiusValue ∧
    readout.geometrizedEnclosedMassValue = length * readout.dimensionlessEnclosedMassValue ∧
    readout.dimensionlessEnclosedMassRadialDerivativeValue =
      readout.geometrizedEnclosedMassRadialDerivativeValue ∧
    readout.dimensionlessFermiParameterRadialDerivativeValue =
      length * readout.geometrizedFermiParameterRadialDerivativeValue ∧
    readout.dimensionlessEquationOfStateScaleValue = length ^ 2 * readout.equationOfStateScaleValue

/--
The endpoint assumptions retain the source equations that remain defined at
the surface. Equation (19), whose Fermi-factor denominator is zero there, is
deliberately not asserted.
-/
def SurfaceSourceInputsAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.SurfaceFormulaDomainAt /\
    readout.EquationsElevenAndTwelveEquationOfStateAt /\
      readout.EquationThirteenScaleAt /\
        readout.EquationsFourteenAndFifteenFermiParameterAt /\
          readout.SurfaceMassBalanceAt /\
            readout.fermiParameterValue = 0

/-- Physical consequences of the cold ideal-neutron surface t = 0. -/
def VacuumSurfaceAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.SurfaceFormulaDomainAt /\
    readout.fermiParameterValue = 0 /\
      readout.maximumMomentumValue = 0 /\
        readout.densityValue = 0 /\
          readout.pressureValue = 0 /\
            readout.properParticleNumberDensityValue = 0 /\
              readout.dimensionlessEnclosedMassRadialDerivativeValue = 0 /\
                Real.cosh readout.fermiParameterValue -
                    4 * Real.cosh (readout.fermiParameterValue / 2) + 3 =
                  0

def GeometrizedSourceInputsAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationsElevenAndTwelveEquationOfStateAt /\
      readout.EquationThirteenScaleAt /\
        readout.EquationsFourteenAndFifteenFermiParameterAt /\
          readout.EquationsSixteenAndSeventeenGeometrizedSystemAt

def SourceFormulaAt
    (readout : ColdNeutronEquationOfStateFormulaReadout T) : Prop :=
  readout.GeometrizedSourceInputsAt ∧
    readout.DimensionlessUnitChoiceAt ∧ readout.DerivedDimensionlessSystemAt

theorem actual_rescaling_derives_the_dimensionless_system
    (readout : ColdNeutronEquationOfStateFormulaReadout T) (length : Real)
    (inputs : readout.GeometrizedSourceInputsAt)
    (rescaling : readout.RescalingIdentitiesAt length)
    (unitChoice : readout.DimensionlessUnitChoiceAt) : readout.SourceFormulaAt := by
  rcases rescaling with ⟨positive, radius, mass, massRate, parameterRate, scale⟩
  have normalized : length ^ 2 * readout.equationOfStateScaleValue = 1 / (4 * Real.pi) := by
    rw [←scale]
    exact unitChoice
  have geometrized := inputs.2.2.2.2
  refine ⟨inputs, unitChoice, ?_, ?_⟩
  · change readout.dimensionlessEnclosedMassRadialDerivativeValue = _
    rw [massRate, geometrized.1, radius]
    calc
      4 * Real.pi * (length * readout.dimensionlessRadiusValue) ^ 2 *
          readout.equationOfStateScaleValue *
          (Real.sinh readout.fermiParameterValue - readout.fermiParameterValue) =
        (4 * Real.pi * (length ^ 2 * readout.equationOfStateScaleValue)) *
          readout.dimensionlessRadiusValue ^ 2 *
          (Real.sinh readout.fermiParameterValue - readout.fermiParameterValue) := by ring
      _ = _ := by rw [normalized]; field_simp [Real.pi_ne_zero]
  · rw [parameterRate, geometrized.2, radius, mass]
    exact ColdNeutronRescaling.rescaling_equation_seventeen_preserves_its_pressure_sign
      length readout.equationOfStateScaleValue readout.dimensionlessRadiusValue
      readout.dimensionlessEnclosedMassValue readout.fermiParameterValue positive normalized

theorem equation_fourteen_log_argument_is_positive
    (readout : ColdNeutronEquationOfStateFormulaReadout T)
    (domain : readout.FormulaDomainAt) :
    0 <
      readout.maximumMomentumValue /
            (readout.neutronRestMassValue * readout.lightSpeedValue) +
        Real.sqrt
          (1 +
            (readout.maximumMomentumValue /
              (readout.neutronRestMassValue *
                readout.lightSpeedValue)) ^ 2) := by
  rcases domain with
    ⟨massPositive, lightPositive, _planckPositive, momentumNonnegative,
      _geometrizedRadiusPositive, _geometrizedRegular,
      _dimensionlessRadiusPositive, _dimensionlessRegular,
      _fermiDenominator⟩
  have denominatorPositive :
      0 < readout.neutronRestMassValue * readout.lightSpeedValue :=
    mul_pos massPositive lightPositive
  have ratioNonnegative :
      0 ≤
        readout.maximumMomentumValue /
          (readout.neutronRestMassValue * readout.lightSpeedValue) :=
    div_nonneg momentumNonnegative (le_of_lt denominatorPositive)
  have radicandPositive :
      0 <
        1 +
          (readout.maximumMomentumValue /
            (readout.neutronRestMassValue *
              readout.lightSpeedValue)) ^ 2 := by
    nlinarith [sq_nonneg
      (readout.maximumMomentumValue /
        (readout.neutronRestMassValue * readout.lightSpeedValue))]
  have rootPositive :
      0 <
        Real.sqrt
          (1 +
            (readout.maximumMomentumValue /
              (readout.neutronRestMassValue *
                readout.lightSpeedValue)) ^ 2) :=
    Real.sqrt_pos.2 radicandPositive
  linarith

theorem equation_thirteen_gives_positive_eos_scale
    (readout : ColdNeutronEquationOfStateFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (formula : readout.EquationThirteenScaleAt) :
    0 < readout.equationOfStateScaleValue := by
  rcases domain with
    ⟨massPositive, lightPositive, planckPositive, _momentumNonnegative,
      _geometrizedRadiusPositive, _geometrizedRegular,
      _dimensionlessRadiusPositive, _dimensionlessRegular,
      _fermiDenominator⟩
  rw [formula]
  positivity

theorem positive_energy_density_selects_positive_fermi_parameter
    (readout : ColdNeutronEquationOfStateFormulaReadout T)
    (source : readout.SourceFormulaAt) (densityPositive : 0 < readout.densityValue) :
    0 < readout.fermiParameterValue := by
  have scalePositive := readout.equation_thirteen_gives_positive_eos_scale source.1.1 source.1.2.2.1
  have density := source.1.2.1.1
  have shapePositive : 0 < Real.sinh readout.fermiParameterValue - readout.fermiParameterValue := by
    by_contra notPositive
    have nonpositive := mul_nonpos_of_nonneg_of_nonpos (le_of_lt scalePositive) (le_of_not_gt notPositive)
    rw [←density] at nonpositive
    exact (not_le_of_gt densityPositive) nonpositive
  exact Real.self_lt_sinh_iff.mp (sub_pos.mp shapePositive)

/-- The mismatch is a checked physical obstruction, not a silently corrected source quotation. -/
theorem rescaled_positive_density_excludes_printed_equation_nineteen
    (readout : ColdNeutronEquationOfStateFormulaReadout T)
    (source : readout.SourceFormulaAt) (densityPositive : 0 < readout.densityValue) :
    ¬readout.EquationsEighteenAndNineteenDimensionlessSystemAt := by
  have parameterPositive := readout.positive_energy_density_selects_positive_fermi_parameter source densityPositive
  obtain ⟨_, _, _, _, _, _, radial, static, _⟩ := source.1.1
  have discrepancy := ColdNeutronRescaling.printed_equation_nineteen_differs_at_every_positive_static_interior
    readout.dimensionlessRadiusValue readout.dimensionlessEnclosedMassValue readout.fermiParameterValue
      radial static parameterPositive
  intro printed
  have actualRate := source.2.2.2
  have printedRate := printed.2
  change readout.dimensionlessFermiParameterRadialDerivativeValue =
    ColdNeutronRescaling.printedEquationNineteenRate readout.dimensionlessRadiusValue
      readout.dimensionlessEnclosedMassValue readout.fermiParameterValue at printedRate
  rw [←actualRate, printedRate] at discrepancy
  exact (lt_irrefl _ discrepancy)

theorem equation_fifteen_gives_nonnegative_particle_density
    (readout : ColdNeutronEquationOfStateFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (formula : readout.EquationsFourteenAndFifteenFermiParameterAt) :
    0 ≤ readout.properParticleNumberDensityValue := by
  rcases domain with
    ⟨_massPositive, _lightPositive, planckPositive, momentumNonnegative,
      _geometrizedRadiusPositive, _geometrizedRegular,
      _dimensionlessRadiusPositive, _dimensionlessRegular,
      _fermiDenominator⟩
  rw [formula.2]
  positivity

theorem equation_eighteen_gives_zero_mass_derivative_at_zero_parameter
    (readout : ColdNeutronEquationOfStateFormulaReadout T)
    (formula : readout.SurfaceMassBalanceAt)
    (zeroParameter : readout.fermiParameterValue = 0) :
    readout.dimensionlessEnclosedMassRadialDerivativeValue = 0 := by
  rw [formula, zeroParameter]
  simp

/--
Equation (14) identifies the zero-Fermi-parameter surface with zero maximum
Fermi momentum; positive mass and light speed exclude a degenerate quotient.
-/
theorem equation_fourteen_zero_parameter_iff_zero_maximum_momentum
    (readout : ColdNeutronEquationOfStateFormulaReadout T)
    (massPositive : 0 < readout.neutronRestMassValue)
    (lightPositive : 0 < readout.lightSpeedValue)
    (momentumNonnegative : 0 ≤ readout.maximumMomentumValue)
    (formula : readout.EquationsFourteenAndFifteenFermiParameterAt) :
    readout.fermiParameterValue = 0 ↔ readout.maximumMomentumValue = 0 := by
  constructor
  · intro zeroParameter
    let ratio : Real :=
      readout.maximumMomentumValue /
        (readout.neutronRestMassValue * readout.lightSpeedValue)
    have denominatorPositive :
        0 < readout.neutronRestMassValue * readout.lightSpeedValue :=
      mul_pos massPositive lightPositive
    have ratioNonnegative : 0 ≤ ratio := by
      exact div_nonneg momentumNonnegative (le_of_lt denominatorPositive)
    have radicandPositive : 0 < 1 + ratio ^ 2 := by
      nlinarith [sq_nonneg ratio]
    have rootPositive : 0 < Real.sqrt (1 + ratio ^ 2) :=
      Real.sqrt_pos.2 radicandPositive
    have argumentPositive :
        0 < ratio + Real.sqrt (1 + ratio ^ 2) := by
      linarith
    have parameterFormula :
        readout.fermiParameterValue =
          4 * Real.log (ratio + Real.sqrt (1 + ratio ^ 2)) := by
      exact formula.1
    have logZero :
        Real.log (ratio + Real.sqrt (1 + ratio ^ 2)) = 0 := by
      rw [parameterFormula] at zeroParameter
      linarith
    have argumentOne :
        ratio + Real.sqrt (1 + ratio ^ 2) = 1 :=
      Real.eq_one_of_pos_of_log_eq_zero argumentPositive logZero
    have rootSquare :
        (Real.sqrt (1 + ratio ^ 2)) ^ 2 = 1 + ratio ^ 2 :=
      Real.sq_sqrt (le_of_lt radicandPositive)
    have ratioZero : ratio = 0 := by
      nlinarith [rootSquare]
    rcases
      (div_eq_zero_iff.mp
        (show
          readout.maximumMomentumValue /
              (readout.neutronRestMassValue * readout.lightSpeedValue) =
            0 from ratioZero)) with momentumZero | denominatorZero
    · exact momentumZero
    · exact (ne_of_gt denominatorPositive denominatorZero).elim
  · intro momentumZero
    rw [formula.1, momentumZero]
    norm_num

/--
The Fermi-factor denominator appearing in equations (17) and (19) is zero
at the actual surface. Interior regularity therefore does not extend there.
-/
theorem zero_parameter_makes_radial_fermi_denominator_vanish
    (readout : ColdNeutronEquationOfStateFormulaReadout T)
    (zeroParameter : readout.fermiParameterValue = 0) :
    Real.cosh readout.fermiParameterValue -
          4 * Real.cosh (readout.fermiParameterValue / 2) + 3 =
        0 := by
  rw [zeroParameter]
  simp
  norm_num

/--
The surface endpoint is a derived consequence of the printed cold-neutron
equations, not a separately assumed collection of zero-valued outputs.
-/
theorem surface_source_inputs_derive_vacuum_boundary
    (readout : ColdNeutronEquationOfStateFormulaReadout T)
    (inputs : readout.SurfaceSourceInputsAt) :
    readout.VacuumSurfaceAt := by
  rcases inputs with
    ⟨domain, equationOfState, _scale, fermiParameter,
      massBalance, zeroParameter⟩
  have zeroMomentum : readout.maximumMomentumValue = 0 :=
    (readout.equation_fourteen_zero_parameter_iff_zero_maximum_momentum
      domain.1 domain.2.1 domain.2.2.2.1 fermiParameter).mp zeroParameter
  have zeroDensity : readout.densityValue = 0 := by
    rw [equationOfState.1, zeroParameter]
    norm_num
  have zeroPressure : readout.pressureValue = 0 := by
    rw [equationOfState.2, zeroParameter]
    simp
  have zeroParticleDensity : readout.properParticleNumberDensityValue = 0 := by
    rw [fermiParameter.2, zeroMomentum]
    norm_num
  have zeroMassDerivative :
      readout.dimensionlessEnclosedMassRadialDerivativeValue = 0 := by
    rw [massBalance, zeroParameter]
    norm_num
  exact
    ⟨domain, zeroParameter, zeroMomentum, zeroDensity, zeroPressure,
      zeroParticleDensity, zeroMassDerivative,
      readout.zero_parameter_makes_radial_fermi_denominator_vanish
        zeroParameter⟩

namespace Countermodels

def formulaTestTypes : OppenheimerVolkoffTypes where
  Core := Unit
  Matter := Unit
  Metric := Unit
  StressEnergy := Unit
  EquationOfState := Unit
  EquationSystem := Unit
  Boundary := Unit
  CentralParameter := Unit
  Solution := Unit
  Mass := Unit
  Radius := Unit
  FreeEnergy := Unit
  AnalyticSolution := Unit
  ForceModel := Unit
  Process := Unit

noncomputable def wrongNamedColdNeutronEquationOfStateReadout :
    ColdNeutronEquationOfStateFormulaReadout formulaTestTypes where
  equationOfState := ()
  matter := ()
  core := ()
  equationSystem := ()
  centralParameter := ()
  fermiParameterValue := Real.log 4
  maximumMomentumValue := 0
  neutronRestMassValue := 1
  lightSpeedValue := 1
  planckConstantValue := 1
  equationOfStateScaleValue := 1
  densityValue := 1
  pressureValue := 0
  properParticleNumberDensityValue := 0
  geometrizedRadiusValue := 1
  geometrizedEnclosedMassValue := 0
  geometrizedEnclosedMassRadialDerivativeValue := 0
  geometrizedFermiParameterRadialDerivativeValue := 0
  dimensionlessEquationOfStateScaleValue := 0
  dimensionlessRadiusValue := 1
  dimensionlessEnclosedMassValue := 0
  dimensionlessEnclosedMassRadialDerivativeValue := 0
  dimensionlessFermiParameterRadialDerivativeValue := 0

def NamedColdNeutronEquationOfStateOutputAt
    (readout :
      ColdNeutronEquationOfStateFormulaReadout formulaTestTypes) : Prop :=
  readout.FormulaDomainAt

/--
A regular cold-neutron Fermi-parameter setup does not supply the printed
density, pressure, scale, momentum, particle-density, or radial formulas.
-/
theorem named_cold_neutron_equation_of_state_does_not_supply_printed_formulas :
    NamedColdNeutronEquationOfStateOutputAt
        wrongNamedColdNeutronEquationOfStateReadout /\
      Not wrongNamedColdNeutronEquationOfStateReadout.SourceFormulaAt := by
  constructor
  · have logFour : Real.log (4 : Real) = 2 * Real.log 2 := by
      rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have coshFour :
        Real.cosh (Real.log (4 : Real)) = (17 : Real) / 8 := by
      rw [Real.cosh_log (by norm_num)]
      norm_num
    have coshTwo :
        Real.cosh (Real.log (2 : Real)) = (5 : Real) / 4 := by
      rw [Real.cosh_log (by norm_num)]
      norm_num
    have denominator :
        Real.cosh (Real.log (4 : Real)) -
              4 * Real.cosh (Real.log (4 : Real) / 2) + 3 ≠
            0 := by
      rw [coshFour, logFour]
      have half : 2 * Real.log (2 : Real) / 2 = Real.log 2 := by ring
      rw [half, coshTwo]
      norm_num
    norm_num [NamedColdNeutronEquationOfStateOutputAt, FormulaDomainAt,
      wrongNamedColdNeutronEquationOfStateReadout, denominator]
  · intro formulas
    have unitChoice := formulas.2.1
    norm_num [wrongNamedColdNeutronEquationOfStateReadout,
      DimensionlessUnitChoiceAt] at unitChoice

/--
The cold-neutron surface is physically regular in its geometry and scales
while the interior Fermi-parameter derivative formula is undefined.
-/
noncomputable def zeroFermiVacuumSurfaceReadout :
    ColdNeutronEquationOfStateFormulaReadout formulaTestTypes where
  equationOfState := ()
  matter := ()
  core := ()
  equationSystem := ()
  centralParameter := ()
  fermiParameterValue := 0
  maximumMomentumValue := 0
  neutronRestMassValue := 1
  lightSpeedValue := 1
  planckConstantValue := 1
  equationOfStateScaleValue := Real.pi / 4
  densityValue := 0
  pressureValue := 0
  properParticleNumberDensityValue := 0
  geometrizedRadiusValue := 1
  geometrizedEnclosedMassValue := 0
  geometrizedEnclosedMassRadialDerivativeValue := 0
  geometrizedFermiParameterRadialDerivativeValue := 0
  dimensionlessEquationOfStateScaleValue := 1 / (4 * Real.pi)
  dimensionlessRadiusValue := 1
  dimensionlessEnclosedMassValue := 0
  dimensionlessEnclosedMassRadialDerivativeValue := 0
  dimensionlessFermiParameterRadialDerivativeValue := 0

theorem physical_vacuum_surface_is_not_a_regular_fermi_interior :
    zeroFermiVacuumSurfaceReadout.SurfaceSourceInputsAt /\
      Not zeroFermiVacuumSurfaceReadout.FormulaDomainAt := by
  constructor
  · norm_num [SurfaceSourceInputsAt, SurfaceFormulaDomainAt,
      EquationsElevenAndTwelveEquationOfStateAt, EquationThirteenScaleAt,
      EquationsFourteenAndFifteenFermiParameterAt, SurfaceMassBalanceAt,
      zeroFermiVacuumSurfaceReadout]
  · intro regularInterior
    rcases regularInterior with
      ⟨_mass, _light, _planck, _momentum, _geometrizedRadius,
        _geometrizedRegular, _dimensionlessRadius, _dimensionlessRegular,
        denominatorNonzero⟩
    apply denominatorNonzero
    norm_num [zeroFermiVacuumSurfaceReadout]

end Countermodels

end ColdNeutronEquationOfStateFormulaReadout

/-!
Journal pp. 378-380 distinguish the gravitational mass of an equilibrium
from the rest mass obtained by counting its fixed number of neutrons. The
source describes their difference as approximately ten percent; it does not
give an exact ten-percent identity.
-/
structure GravitationalBindingMassReadout where
  gravitationalMassSolarValue : Real
  properRestMassSolarValue : Real
  properParticleNumberValue : Real
  neutronRestMassSolarValue : Real
  bindingMassDeficitSolarValue : Real
  fractionalExcessApproximationToleranceValue : Real

namespace GravitationalBindingMassReadout

def FixedParticleNumberRestMassAt
    (readout : GravitationalBindingMassReadout) : Prop :=
  0 < readout.gravitationalMassSolarValue ∧
    0 < readout.properParticleNumberValue ∧
      0 < readout.neutronRestMassSolarValue ∧
        readout.properRestMassSolarValue =
          readout.properParticleNumberValue *
            readout.neutronRestMassSolarValue

def PositiveBindingMassDeficitAt
    (readout : GravitationalBindingMassReadout) : Prop :=
  readout.bindingMassDeficitSolarValue =
      readout.properRestMassSolarValue -
        readout.gravitationalMassSolarValue ∧
    0 < readout.bindingMassDeficitSolarValue

def ApproximatelyTenPercentRestMassExcessAt
    (readout : GravitationalBindingMassReadout) : Prop :=
  0 < readout.fractionalExcessApproximationToleranceValue ∧
    readout.fractionalExcessApproximationToleranceValue <
        (1 / 10 : Real) ∧
      |readout.bindingMassDeficitSolarValue /
          readout.gravitationalMassSolarValue -
            (1 / 10 : Real)| <
        readout.fractionalExcessApproximationToleranceValue

def SourceValueAt
    (readout : GravitationalBindingMassReadout) : Prop :=
  readout.FixedParticleNumberRestMassAt ∧
    readout.PositiveBindingMassDeficitAt ∧
      readout.ApproximatelyTenPercentRestMassExcessAt

theorem source_value_distinguishes_rest_mass_from_gravitational_mass
    (readout : GravitationalBindingMassReadout)
    (source : readout.SourceValueAt) :
    0 < readout.gravitationalMassSolarValue ∧
      readout.gravitationalMassSolarValue <
          readout.properRestMassSolarValue ∧
        0 < readout.bindingMassDeficitSolarValue := by
  obtain ⟨domain, deficit, _approximation⟩ := source
  refine ⟨domain.1, ?_, deficit.2⟩
  linarith [deficit.1, deficit.2]

namespace Countermodels

noncomputable def exactTenPercentBindingSource :
    GravitationalBindingMassReadout where
  gravitationalMassSolarValue := 71 / 100
  properRestMassSolarValue := 781 / 1000
  properParticleNumberValue := 781
  neutronRestMassSolarValue := 1 / 1000
  bindingMassDeficitSolarValue := 71 / 1000
  fractionalExcessApproximationToleranceValue := 1 / 50

noncomputable def approximateNonexactBindingSource :
    GravitationalBindingMassReadout :=
  { exactTenPercentBindingSource with
    properRestMassSolarValue := 78 / 100
    properParticleNumberValue := 780
    bindingMassDeficitSolarValue := 7 / 100 }

def ExactTenPercentRestMassExcessAt
    (readout : GravitationalBindingMassReadout) : Prop :=
  readout.properRestMassSolarValue =
    (11 / 10 : Real) * readout.gravitationalMassSolarValue

theorem approximate_binding_excess_does_not_imply_exact_ten_percent :
    exactTenPercentBindingSource.SourceValueAt ∧
      approximateNonexactBindingSource.SourceValueAt ∧
        ExactTenPercentRestMassExcessAt exactTenPercentBindingSource ∧
          ¬ExactTenPercentRestMassExcessAt approximateNonexactBindingSource ∧
            exactTenPercentBindingSource.gravitationalMassSolarValue =
              approximateNonexactBindingSource.gravitationalMassSolarValue := by
  norm_num [SourceValueAt, FixedParticleNumberRestMassAt,
    PositiveBindingMassDeficitAt,
    ApproximatelyTenPercentRestMassExcessAt,
    ExactTenPercentRestMassExcessAt, exactTenPercentBindingSource,
    approximateNonexactBindingSource]

noncomputable def conflatedRestAndGravitationalMass :
    GravitationalBindingMassReadout :=
  { exactTenPercentBindingSource with
    properRestMassSolarValue := 71 / 100
    properParticleNumberValue := 710
    bindingMassDeficitSolarValue := 0 }

noncomputable def positiveRestMassWithoutParticleNumber :
    GravitationalBindingMassReadout :=
  { exactTenPercentBindingSource with properParticleNumberValue := 0 }

noncomputable def positiveRestMassWithoutNeutronRestMass :
    GravitationalBindingMassReadout :=
  { exactTenPercentBindingSource with neutronRestMassSolarValue := 0 }

noncomputable def positiveMassesWithWrongBindingDeficit :
    GravitationalBindingMassReadout :=
  { exactTenPercentBindingSource with
    bindingMassDeficitSolarValue := 1 / 100 }

noncomputable def positiveBindingWithoutApproximationTolerance :
    GravitationalBindingMassReadout :=
  { exactTenPercentBindingSource with
    fractionalExcessApproximationToleranceValue := 0 }

theorem positive_rest_mass_does_not_supply_positive_binding_deficit :
    conflatedRestAndGravitationalMass.FixedParticleNumberRestMassAt ∧
      ¬conflatedRestAndGravitationalMass.PositiveBindingMassDeficitAt := by
  norm_num [FixedParticleNumberRestMassAt, PositiveBindingMassDeficitAt,
    conflatedRestAndGravitationalMass, exactTenPercentBindingSource]

theorem positive_gravitational_mass_does_not_supply_fixed_particle_number :
    0 < positiveRestMassWithoutParticleNumber.gravitationalMassSolarValue ∧
      0 < positiveRestMassWithoutParticleNumber.properRestMassSolarValue ∧
        ¬positiveRestMassWithoutParticleNumber.FixedParticleNumberRestMassAt := by
  norm_num [FixedParticleNumberRestMassAt,
    positiveRestMassWithoutParticleNumber, exactTenPercentBindingSource]

theorem positive_gravitational_mass_does_not_supply_neutron_rest_mass :
    0 < positiveRestMassWithoutNeutronRestMass.gravitationalMassSolarValue ∧
      0 < positiveRestMassWithoutNeutronRestMass.properRestMassSolarValue ∧
        ¬positiveRestMassWithoutNeutronRestMass.FixedParticleNumberRestMassAt := by
  norm_num [FixedParticleNumberRestMassAt,
    positiveRestMassWithoutNeutronRestMass, exactTenPercentBindingSource]

theorem positive_masses_do_not_determine_the_binding_mass_deficit :
    positiveMassesWithWrongBindingDeficit.FixedParticleNumberRestMassAt ∧
      0 < positiveMassesWithWrongBindingDeficit.bindingMassDeficitSolarValue ∧
        ¬positiveMassesWithWrongBindingDeficit.PositiveBindingMassDeficitAt := by
  norm_num [FixedParticleNumberRestMassAt, PositiveBindingMassDeficitAt,
    positiveMassesWithWrongBindingDeficit, exactTenPercentBindingSource]

theorem positive_binding_does_not_supply_its_approximation_tolerance :
    positiveBindingWithoutApproximationTolerance.PositiveBindingMassDeficitAt ∧
      ¬positiveBindingWithoutApproximationTolerance.ApproximatelyTenPercentRestMassExcessAt := by
  norm_num [PositiveBindingMassDeficitAt,
    ApproximatelyTenPercentRestMassExcessAt,
    positiveBindingWithoutApproximationTolerance,
    exactTenPercentBindingSource]

open PhysicsLogic.Framework.SelfGravitatingMassLimitContext.Countermodels in
theorem paper_binding_mass_witnesses_realize_shared_stellar_source_witnesses :
    exactTenPercentBindingSource.SourceValueAt ∧
      approximateNonexactBindingSource.SourceValueAt ∧
        PhysicalOppenheimerVolkoffTurningPointAt
            physicalOppenheimerVolkoff1939NeutronCoreReadout ∧
          PhysicalOppenheimerVolkoffTurningPointAt
              physicalOppenheimerVolkoffApproximateNonexactBindingReadout ∧
            exactTenPercentBindingSource.gravitationalMassSolarValue =
                physicalOppenheimerVolkoff1939NeutronCoreReadout.numericalMaximumMassSolarValue ∧
              exactTenPercentBindingSource.properRestMassSolarValue =
                  physicalOppenheimerVolkoff1939NeutronCoreReadout.maximumRestMassSolarValue ∧
                exactTenPercentBindingSource.bindingMassDeficitSolarValue =
                    physicalOppenheimerVolkoff1939NeutronCoreReadout.maximumBindingMassDeficitSolarValue ∧
                  approximateNonexactBindingSource.gravitationalMassSolarValue =
                      physicalOppenheimerVolkoffApproximateNonexactBindingReadout.numericalMaximumMassSolarValue ∧
                    approximateNonexactBindingSource.properRestMassSolarValue =
                        physicalOppenheimerVolkoffApproximateNonexactBindingReadout.maximumRestMassSolarValue ∧
                      approximateNonexactBindingSource.bindingMassDeficitSolarValue =
                          physicalOppenheimerVolkoffApproximateNonexactBindingReadout.maximumBindingMassDeficitSolarValue ∧
                        ¬ExactTenPercentRestMassExcessAt
                          approximateNonexactBindingSource := by
  obtain ⟨paperExact, paperApproximate, _exact, notExact, _⟩ :=
    approximate_binding_excess_does_not_imply_exact_ten_percent
  obtain ⟨sharedExact, sharedApproximate, _⟩ :=
    oppenheimer_volkoff_binding_excess_is_approximate_not_exact
  refine ⟨paperExact, paperApproximate, sharedExact, sharedApproximate,
    ?_, ?_, ?_, ?_, ?_, ?_, notExact⟩ <;>
    norm_num [exactTenPercentBindingSource, approximateNonexactBindingSource,
      physicalOppenheimerVolkoffApproximateNonexactBindingReadout,
      physicalOppenheimerVolkoff1939NeutronCoreReadout,
      physicalChandrasekhar1931WhiteDwarfReadout]

end Countermodels

end GravitationalBindingMassReadout

/-!
Paper-local selected data and proposition-valued relations. No proposition is
stored as proof-bearing data.
-/
structure Framework (T : OppenheimerVolkoffTypes) where
  selectedCore : T.Core
  coldNeutronMatter : T.Matter
  staticSphericalMetric : T.Metric
  perfectFluidStressEnergy : T.StressEnergy
  relativisticEquilibriumEquations : T.EquationSystem
  exteriorSchwarzschildMetric : T.Metric
  surfaceBoundary : T.Boundary
  coldNeutronEquationOfState : T.EquationOfState
  selectedCentralParameter : T.CentralParameter
  equilibriumFamily : T.Solution
  quasiNewtonianSolution : T.Solution
  condensedSolution : T.Solution
  singularSolution : T.Solution
  limitingMass : T.Mass
  fixedParticleNumberRestMass : T.Mass
  repulsiveForceUpperMassBound : T.Mass
  minimumCoreMass : T.Mass
  ordinaryStarThresholdMass : T.Mass
  limitingRadius : T.Radius
  freeEnergyFunctional : T.FreeEnergy
  tolmanSolutionIV : T.AnalyticSolution
  tolmanSolutionVI : T.AnalyticSolution
  highDensityRepulsiveModel : T.ForceModel
  indefiniteContractionProcess : T.Process

  validity : ValidityContext T.Core Regime
  coldNeutronEquationOfStateFormulaReadout :
    ColdNeutronEquationOfStateFormulaReadout T
  coldNeutronSurfaceFormulaReadout :
    ColdNeutronEquationOfStateFormulaReadout T
  coldNeutronUnits : ColdNeutronUnits
  gravitationalBindingMassReadout : GravitationalBindingMassReadout
  surfaceRadiusValueAt : T.Boundary -> Real
  massInSolarUnitsValueAt : T.Mass -> Real
  properParticleNumberValueAt : T.Solution -> T.Core -> Real
  neutronRestMassInSolarUnitsValueAt : T.Matter -> Real
  pressureValueAt :
    T.EquationSystem -> T.EquationOfState -> Real -> Real
  densityFromPressureValueAt : T.EquationOfState -> Real -> Real
  equationSystemMetricAt : T.EquationSystem -> T.Metric
  radialMetricPotentialValueAt : T.Metric -> Real -> Real
  temporalMetricPotentialValueAt : T.Metric -> Real -> Real
  fermiParameterValueAt :
    T.EquationSystem -> T.EquationOfState -> Real -> Real
  physicalMaximumFermiMomentumValueAt : T.Matter -> T.Core -> Real -> Real
  properParticleNumberDensityValueAt : T.Matter -> T.Core -> Real -> Real
  neutronRestMassValueAt : T.Matter -> Real
  lightSpeedValue : Real
  planckConstantValue : Real
  equationOfStateScaleValueAt : T.EquationOfState -> Real

  physicalCore : T.Core -> Prop
  neutronCoreAt : T.Core -> Regime -> Prop
  generalRelativitySelectedAt : T.Core -> Regime -> Prop
  staticAt : T.Core -> T.Metric -> Regime -> Prop
  sphericallySymmetricAt : T.Metric -> T.Core -> Regime -> Prop
  noMassMotionAt : T.Matter -> T.Core -> Regime -> Prop
  noTransverseStressAt : T.StressEnergy -> T.Core -> Regime -> Prop
  isotropicPerfectFluidAt : T.StressEnergy -> T.Matter -> T.Core -> Regime -> Prop
  cosmologicalConstantZeroAt : T.Core -> Regime -> Prop

  metricAndStressEnergyInsertedIntoEinsteinEquationsAt :
    T.Metric -> T.StressEnergy -> T.Core -> Regime -> Prop
  zeroPressureDefinesBoundaryAt :
    T.Boundary -> T.EquationOfState -> T.Core -> Regime -> Prop
  exteriorVacuumIsSchwarzschildAt :
    T.Metric -> T.Boundary -> T.Core -> Regime -> Prop
  interiorExteriorMatchedContinuouslyAt :
    T.Metric -> T.Metric -> T.Boundary -> T.Core -> Regime -> Prop
  boundaryValueDeterminesDistantMassAt :
    T.EquationSystem -> T.Boundary -> T.Mass -> T.Core -> Regime -> Prop
  regularCentralInitialConditionsRequiredAt :
    T.CentralParameter -> T.EquationSystem -> T.Core -> Regime -> Prop

  noEnergyGenerationAt : T.Core -> Regime -> Prop
  noRadiationAt : T.Core -> Regime -> Prop
  coldDegenerateFermiGasAt : T.Matter -> T.Core -> Regime -> Prop
  thermalEnergyNeglectedAt : T.Matter -> T.Core -> Regime -> Prop
  interparticleForcesNeglectedAt : T.Matter -> T.Core -> Regime -> Prop
  neutronRestMassSelectedAt : T.Matter -> T.Core -> Regime -> Prop
  parametricFermiEquationOfStateCalculatedAt :
    T.EquationOfState -> T.Matter -> T.Core -> Regime -> Prop
  energyDensityIncludesRestAndKineticEnergyAt :
    T.EquationOfState -> T.Matter -> T.Core -> Regime -> Prop
  analyticIntegrationUnavailableAt :
    T.EquationSystem -> T.EquationOfState -> T.Core -> Regime -> Prop
  numericalIntegrationRunsFromCenterToZeroPressureAt :
    T.CentralParameter -> T.EquationSystem -> T.Boundary ->
      T.Solution -> T.Core -> Regime -> Prop
  solutionMassAndRadiusCalculatedAt :
    T.Solution -> T.Mass -> T.Radius -> T.Core -> Regime -> Prop
  singularInfiniteCentralPressureSolutionCalculatedAt :
    T.Solution -> T.EquationSystem -> T.Core -> Regime -> Prop
  totalParticleNumberFiniteAt : T.Solution -> T.Core -> Regime -> Prop

  massCurveCalculatedFromCentralParameterAt :
    T.Solution -> T.CentralParameter -> T.Core -> Regime -> Prop
  coldNeutronEquilibriumMassSupportedAt :
    T.Mass -> T.Core -> Regime -> Prop
  massInitiallyIncreasesThenReachesMaximumAndDropsAt :
    T.Solution -> T.Mass -> T.Core -> Regime -> Prop
  oneEquilibriumBelowLowerMassAt :
    T.Solution -> T.Mass -> T.Core -> Regime -> Prop
  twoEquilibriaInIntermediateMassRangeAt :
    T.Solution -> T.Solution -> T.Mass -> T.Core -> Regime -> Prop
  criticalCentralDensityAboveNuclearDensityAt :
    T.CentralParameter -> T.Core -> Regime -> Prop

  freeEnergyAtFixedParticleNumberSelectedAt :
    T.FreeEnergy -> T.Solution -> T.Core -> Regime -> Prop
  lowDensityBranchExpectedToMatchNonrelativisticPolytropeAt :
    T.Solution -> T.FreeEnergy -> T.Core -> Regime -> Prop
  nonrelativisticPolytropeHasStableMinimumAt :
    T.Solution -> T.FreeEnergy -> T.Core -> Regime -> Prop
  fixedParticleNumberFreeEnergyCurveContinuousInCentralParameterAt :
    T.FreeEnergy -> T.CentralParameter -> T.Solution -> T.Core -> Regime ->
      Prop
  secondEquilibriumPositionAt :
    T.Solution -> T.FreeEnergy -> T.CentralParameter -> T.Core -> Regime ->
      Prop
  condensedBranchIsMaximumOrInflectionAt :
    T.Solution -> T.FreeEnergy -> T.Core -> Regime -> Prop
  quasiNewtonianBranchIsLocalMinimumAt :
    T.Solution -> T.FreeEnergy -> T.Core -> Regime -> Prop
  condensedBranchIsNotLocalMinimumAt :
    T.Solution -> T.FreeEnergy -> T.Core -> Regime -> Prop
  quasiNewtonianBranchStableAt : T.Solution -> T.Core -> Regime -> Prop
  condensedBranchUnstableAt : T.Solution -> T.Core -> Regime -> Prop
  singularSolutionUnstableAt : T.Solution -> T.Core -> Regime -> Prop

  tolmanSolutionIVSelectedAt :
    T.AnalyticSolution -> T.Core -> Regime -> Prop
  tolmanSolutionIVHasComparableEquationOfStateAt :
    T.AnalyticSolution -> T.EquationOfState -> T.Core -> Regime -> Prop
  tolmanSolutionIVHasFiniteMaximumMassAt :
    T.AnalyticSolution -> T.Mass -> T.Core -> Regime -> Prop
  tolmanSolutionIVConfirmsOrderOfMagnitudeAt :
    T.AnalyticSolution -> T.Mass -> T.Core -> Regime -> Prop
  tolmanSolutionVISelectedAt :
    T.AnalyticSolution -> T.Core -> Regime -> Prop
  tolmanSolutionVIMatchesSingularHighDensityBehaviorAt :
    T.AnalyticSolution -> T.Solution -> T.EquationOfState ->
      T.Core -> Regime -> Prop

  minimumStableNeutronCoreMassEstimatedAt :
    T.Mass -> T.Core -> Regime -> Prop
  ordinaryMatterCollapseThresholdImportedAt :
    T.Mass -> T.Core -> Regime -> Prop
  idealNeutronCoreRangeLimitedAt :
    T.Mass -> T.Mass -> T.Mass -> T.Core -> Regime -> Prop
  highDensityFermiEquationOfStateUncertainAt :
    T.EquationOfState -> T.Core -> Regime -> Prop
  attractiveNuclearForcesFacilitateContractionAt :
    T.Matter -> T.Core -> Regime -> Prop
  repulsiveHighDensityForcesCouldRaisePressureAt :
    T.ForceModel -> T.Core -> Regime -> Prop
  repulsiveForcesRelaxLimitFromToAt :
    T.Mass -> T.Mass -> T.ForceModel -> T.Core -> Regime -> Prop
  positiveEnergyPressureBoundRetainsFiniteMassLimitAt :
    T.ForceModel -> T.Mass -> T.Core -> Regime -> Prop
  staticModelDoesNotDetermineNonstaticEvolutionAt :
    T.Core -> Regime -> Prop
  nonstaticSolutionsRequiredForLongTimeBehaviorAt :
    T.Core -> Regime -> Prop
  indefiniteContractionExpectedAt :
    T.Process -> T.Core -> Regime -> Prop
  contractionSlowsForDistantObserverAt :
    T.Process -> T.Core -> Regime -> Prop
  blackHoleOrHorizonConclusionEstablishedAt : T.Core -> Prop

  theoryUsesCore : Theory -> T.Core -> Prop
  coreRepresentsWorld : T.Core -> World -> Prop

namespace Framework

variable {T : OppenheimerVolkoffTypes}

/-- The equation system selects a metric; the EOS supplies proper energy density as rho(p). -/
def radialFieldsAt (framework : Framework T) (equations : T.EquationSystem)
    (equationOfState : T.EquationOfState) : RadialEquilibrium.Fields where
  radialMetricPotential := framework.radialMetricPotentialValueAt (framework.equationSystemMetricAt equations)
  temporalMetricPotential := framework.temporalMetricPotentialValueAt (framework.equationSystemMetricAt equations)
  pressure := framework.pressureValueAt equations equationOfState
  energyDensityFromPressure := framework.densityFromPressureValueAt equationOfState

/-- Equation (8); enclosed gravitational mass is no longer an independently assigned function. -/
noncomputable def enclosedMassValueAt (framework : Framework T)
    (equations : T.EquationSystem) (radius : Real) : Real :=
  radius / 2 * (1 - Real.exp
    (-framework.radialMetricPotentialValueAt (framework.equationSystemMetricAt equations) radius))

/-- Both dimensionless fields are computed from the same physical profiles and length unit. -/
noncomputable def neutronRadialProfileAt (framework : Framework T)
    (equations : T.EquationSystem) (equationOfState : T.EquationOfState) :
    ColdNeutronRescaling.RadialProfile where
  enclosedMass := framework.enclosedMassValueAt equations
  fermiParameter := framework.fermiParameterValueAt equations equationOfState

noncomputable def dimensionlessEnclosedMassValueAt (framework : Framework T)
    (equations : T.EquationSystem) (radius : Real) : Real :=
  framework.enclosedMassValueAt equations (framework.coldNeutronUnits.lengthUnit * radius) /
    framework.coldNeutronUnits.lengthUnit

noncomputable def dimensionlessFermiParameterValueAt (framework : Framework T)
    (equations : T.EquationSystem) (equationOfState : T.EquationOfState) (radius : Real) : Real :=
  framework.fermiParameterValueAt equations equationOfState
    (framework.coldNeutronUnits.lengthUnit * radius)

noncomputable def dimensionlessEquationOfStateScaleValueAt (framework : Framework T)
    (equationOfState : T.EquationOfState) : Real :=
  framework.coldNeutronUnits.lengthUnit ^ 2 * framework.equationOfStateScaleValueAt equationOfState

noncomputable def dimensionlessSurfaceRadiusValueAt (framework : Framework T)
    (boundary : T.Boundary) : Real :=
  framework.surfaceRadiusValueAt boundary / framework.coldNeutronUnits.lengthUnit

noncomputable def maximumFermiMomentumValueAt (framework : Framework T)
    (matter : T.Matter) (core : T.Core) (radius : Real) : Real :=
  framework.coldNeutronUnits.geometrizedMomentum
    (framework.physicalMaximumFermiMomentumValueAt matter core radius)

/-- The selected EOS constants are represented in the same G = c = 1 system as the metric. -/
def ColdNeutronUnitRepresentationAt (framework : Framework T) : Prop :=
  framework.coldNeutronUnits.PositiveConstants ∧
    framework.lightSpeedValue = 1 ∧
    framework.planckConstantValue = framework.coldNeutronUnits.geometrizedPlanckConstant ∧
    framework.neutronRestMassValueAt framework.coldNeutronMatter =
      framework.coldNeutronUnits.geometrizedParticleMass

noncomputable def metricPotentialDerivativeValueAt (framework : Framework T)
    (metric : T.Metric) (radius : Real) : Real :=
  deriv (framework.temporalMetricPotentialValueAt metric) radius

noncomputable def pressureRadialDerivativeValueAt (framework : Framework T)
    (equations : T.EquationSystem) (equationOfState : T.EquationOfState) (radius : Real) : Real :=
  deriv (framework.pressureValueAt equations equationOfState) radius

noncomputable def enclosedMassRadialDerivativeValueAt (framework : Framework T)
    (equations : T.EquationSystem) (radius : Real) : Real :=
  deriv (framework.enclosedMassValueAt equations) radius

noncomputable def fermiParameterRadialDerivativeValueAt (framework : Framework T)
    (equations : T.EquationSystem) (equationOfState : T.EquationOfState) (radius : Real) : Real :=
  deriv (framework.fermiParameterValueAt equations equationOfState) radius

noncomputable def dimensionlessEnclosedMassRadialDerivativeValueAt (framework : Framework T)
    (equations : T.EquationSystem) (radius : Real) : Real :=
  deriv (framework.dimensionlessEnclosedMassValueAt equations) radius

noncomputable def dimensionlessFermiParameterRadialDerivativeValueAt (framework : Framework T)
    (equations : T.EquationSystem) (equationOfState : T.EquationOfState) (radius : Real) : Real :=
  deriv (framework.dimensionlessFermiParameterValueAt equations equationOfState) radius

/-- Journal p. 378, Table I: the largest tabulated gravitational mass. -/
noncomputable def reportedNumericalMaximumNeutronCoreMassSolar : Real :=
  (71 : Real) / 100

/-- Journal p. 380: the separately rounded maximum-mass discussion. -/
noncomputable def reportedRoundedMaximumNeutronCoreMassSolar : Real :=
  (7 : Real) / 10

/-- Pages 378-380 distinguish fixed-particle rest mass from distant mass. -/
def SelectedGravitationalBindingMassAt
    (framework : Framework T) : Prop :=
  framework.gravitationalBindingMassReadout.gravitationalMassSolarValue =
      framework.massInSolarUnitsValueAt framework.limitingMass ∧
    framework.gravitationalBindingMassReadout.properRestMassSolarValue =
        framework.massInSolarUnitsValueAt
          framework.fixedParticleNumberRestMass ∧
      framework.gravitationalBindingMassReadout.properParticleNumberValue =
          framework.properParticleNumberValueAt
            framework.equilibriumFamily framework.selectedCore ∧
        framework.gravitationalBindingMassReadout.neutronRestMassSolarValue =
            framework.neutronRestMassInSolarUnitsValueAt
              framework.coldNeutronMatter ∧
          framework.gravitationalBindingMassReadout.SourceValueAt

/-- The ideal cold-neutron maximum is attained and bounds its own model family. -/
def noStaticEquilibriumAboveLimitAt
    (framework : Framework T)
    (mass : T.Mass) (core : T.Core) (regime : Regime) : Prop :=
  0 < framework.massInSolarUnitsValueAt mass ∧
    framework.coldNeutronEquilibriumMassSupportedAt mass core regime ∧
      ∀ candidate,
        framework.coldNeutronEquilibriumMassSupportedAt
            candidate core regime →
          0 < framework.massInSolarUnitsValueAt candidate ∧
            framework.massInSolarUnitsValueAt candidate ≤
              framework.massInSolarUnitsValueAt mass

/-- Table I's 0.71 solar masses is not the rounded 0.7 in the prose. -/
def maximumMassNumericallyAboutPointSevenSolarAt
    (framework : Framework T)
    (mass : T.Mass) (core : T.Core) (regime : Regime) : Prop :=
  framework.coldNeutronEquilibriumMassSupportedAt mass core regime ∧
    framework.massInSolarUnitsValueAt mass =
        reportedNumericalMaximumNeutronCoreMassSolar ∧
      framework.massInSolarUnitsValueAt mass -
          reportedRoundedMaximumNeutronCoreMassSolar = (1 : Real) / 100

def validityContext (framework : Framework T) :
    ValidityContext T.Core Regime :=
  framework.validity

/-! ## Source-level relativistic hydrostatic equations -/

/--
The regular interior domain used for the displayed first-order equations.
Paper p. 376 states that the matter interior has positive pressure and uses
the static metric relation e^-lambda = 1 - 2u/r; the strict inequality
keeps the denominator in equation (10) away from the null/singular boundary.
-/
def RegularInteriorPointAt
    (framework : Framework T) (equations : T.EquationSystem)
    (equationOfState : T.EquationOfState) (radius : Real) : Prop :=
  0 < radius ∧
    0 < framework.pressureValueAt equations equationOfState radius ∧
      2 * framework.enclosedMassValueAt equations radius < radius

/--
The imported tensor reduction supplies equations (3)-(5) and differentiability
for the selected EOS, together with the actual equation-system/metric binding.
It does not supply the subsequent equations (9)-(10).
-/
def einsteinEquationsReduceToStaticSystemAt (framework : Framework T)
    (metric : T.Metric) (_stressEnergy : T.StressEnergy)
    (equations : T.EquationSystem) (_core : T.Core) (_regime : Regime) : Prop :=
  framework.equationSystemMetricAt equations = metric ∧
    ∀ radius : Real,
      framework.RegularInteriorPointAt equations framework.coldNeutronEquationOfState radius ->
        (framework.radialFieldsAt equations framework.coldNeutronEquationOfState).EinsteinReductionAt radius

/--
Original p. 375, equation (5), with actual pressure and temporal-metric derivatives.
-/
def hydrostaticPressureEquationCalculatedAt
    (framework : Framework T) (equations : T.EquationSystem)
    (equationOfState : T.EquationOfState) (_core : T.Core)
    (_regime : Regime) : Prop :=
  ∀ radius : Real,
    framework.RegularInteriorPointAt equations equationOfState radius ->
      framework.pressureRadialDerivativeValueAt
          equations equationOfState radius =
        -((framework.pressureValueAt equations equationOfState radius +
              framework.densityFromPressureValueAt equationOfState
                (framework.pressureValueAt
                  equations equationOfState radius)) / 2) *
          framework.metricPotentialDerivativeValueAt
            (framework.equationSystemMetricAt equations) radius

/--
Original p. 376, equations (9) and (10), in the paper's geometrized units.
The first equality is du/dr = 4 pi rho(p) r^2; the second is the coupled
relativistic pressure equation with the r (r - 2u) denominator.
-/
def equilibriumSystemRewrittenAsTwoFirstOrderEquationsAt
    (framework : Framework T) (equations : T.EquationSystem)
    (equationOfState : T.EquationOfState) (_core : T.Core)
    (_regime : Regime) : Prop :=
  ∀ radius : Real,
    framework.RegularInteriorPointAt equations equationOfState radius ->
      framework.enclosedMassRadialDerivativeValueAt equations radius =
          4 * Real.pi *
            framework.densityFromPressureValueAt equationOfState
              (framework.pressureValueAt equations equationOfState radius) *
              radius ^ 2 ∧
        framework.pressureRadialDerivativeValueAt
            equations equationOfState radius =
          -((framework.pressureValueAt equations equationOfState radius +
                framework.densityFromPressureValueAt equationOfState
                  (framework.pressureValueAt
                    equations equationOfState radius)) /
              (radius *
                (radius -
                  2 * framework.enclosedMassValueAt equations radius))) *
            (4 * Real.pi *
                framework.pressureValueAt
                  equations equationOfState radius * radius ^ 3 +
              framework.enclosedMassValueAt equations radius)

/-! ## Static spherical relativistic equilibrium -/

def RelativisticEquilibriumSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
      framework.selectedCore .generalStaticEquilibrium ∧
    framework.physicalCore framework.selectedCore ∧
      framework.neutronCoreAt
        framework.selectedCore .generalStaticEquilibrium ∧
        framework.generalRelativitySelectedAt
          framework.selectedCore .generalStaticEquilibrium ∧
          framework.staticAt
            framework.selectedCore framework.staticSphericalMetric
              .generalStaticEquilibrium ∧
            framework.sphericallySymmetricAt
              framework.staticSphericalMetric framework.selectedCore
                .generalStaticEquilibrium ∧
              framework.noMassMotionAt
                framework.coldNeutronMatter framework.selectedCore
                  .generalStaticEquilibrium ∧
                framework.noTransverseStressAt
                  framework.perfectFluidStressEnergy framework.selectedCore
                    .generalStaticEquilibrium ∧
                  framework.isotropicPerfectFluidAt
                    framework.perfectFluidStressEnergy
                      framework.coldNeutronMatter framework.selectedCore
                        .generalStaticEquilibrium ∧
                    framework.cosmologicalConstantZeroAt
                      framework.selectedCore .generalStaticEquilibrium

def RelativisticEquilibriumCalculation (framework : Framework T) : Prop :=
  framework.RelativisticEquilibriumSetup ->
    framework.metricAndStressEnergyInsertedIntoEinsteinEquationsAt
        framework.staticSphericalMetric framework.perfectFluidStressEnergy
          framework.selectedCore .generalStaticEquilibrium ∧
      framework.einsteinEquationsReduceToStaticSystemAt
          framework.staticSphericalMetric framework.perfectFluidStressEnergy
            framework.relativisticEquilibriumEquations framework.selectedCore
              .generalStaticEquilibrium ∧
        framework.zeroPressureDefinesBoundaryAt
              framework.surfaceBoundary framework.coldNeutronEquationOfState
                framework.selectedCore .generalStaticEquilibrium ∧
            framework.exteriorVacuumIsSchwarzschildAt
                framework.exteriorSchwarzschildMetric framework.surfaceBoundary
                  framework.selectedCore .generalStaticEquilibrium ∧
              framework.interiorExteriorMatchedContinuouslyAt
                  framework.staticSphericalMetric
                    framework.exteriorSchwarzschildMetric
                      framework.surfaceBoundary framework.selectedCore
                        .generalStaticEquilibrium ∧
                framework.boundaryValueDeterminesDistantMassAt
                    framework.relativisticEquilibriumEquations
                      framework.surfaceBoundary framework.limitingMass
                        framework.selectedCore .generalStaticEquilibrium ∧
                  framework.regularCentralInitialConditionsRequiredAt
                      framework.selectedCentralParameter
                        framework.relativisticEquilibriumEquations
                          framework.selectedCore .generalStaticEquilibrium

def EstablishedRelativisticEquilibriumSystem
    (framework : Framework T) : Prop :=
  framework.RelativisticEquilibriumSetup ∧
    framework.RelativisticEquilibriumCalculation ∧
      framework.einsteinEquationsReduceToStaticSystemAt
          framework.staticSphericalMetric framework.perfectFluidStressEnergy
            framework.relativisticEquilibriumEquations framework.selectedCore
              .generalStaticEquilibrium ∧
        framework.hydrostaticPressureEquationCalculatedAt
          framework.relativisticEquilibriumEquations
            framework.coldNeutronEquationOfState framework.selectedCore
              .generalStaticEquilibrium ∧
          framework.zeroPressureDefinesBoundaryAt
              framework.surfaceBoundary framework.coldNeutronEquationOfState
                framework.selectedCore .generalStaticEquilibrium ∧
            framework.interiorExteriorMatchedContinuouslyAt
                framework.staticSphericalMetric
                  framework.exteriorSchwarzschildMetric framework.surfaceBoundary
                    framework.selectedCore .generalStaticEquilibrium ∧
              framework.equilibriumSystemRewrittenAsTwoFirstOrderEquationsAt
                framework.relativisticEquilibriumEquations
                  framework.coldNeutronEquationOfState framework.selectedCore
                    .generalStaticEquilibrium

/--
The original pp. 375-376 value-level package: equation (5)'s
metric-potential pressure relation together with the regular-interior
equations (9)-(10). This is a separate proposition so the source map can
expose the printed hydrostatic content without treating a named equilibrium
system as if it already supplied the equations.
-/
def RelativisticHydrostaticFormulaPackageAt
    (framework : Framework T) : Prop :=
  (∀ radius : Real,
    framework.RegularInteriorPointAt
        framework.relativisticEquilibriumEquations
          framework.coldNeutronEquationOfState radius ->
      framework.pressureRadialDerivativeValueAt
          framework.relativisticEquilibriumEquations
            framework.coldNeutronEquationOfState radius =
        -((framework.pressureValueAt
              framework.relativisticEquilibriumEquations
                framework.coldNeutronEquationOfState radius +
            framework.densityFromPressureValueAt
              framework.coldNeutronEquationOfState
                (framework.pressureValueAt
                  framework.relativisticEquilibriumEquations
                    framework.coldNeutronEquationOfState radius)) / 2) *
          framework.metricPotentialDerivativeValueAt
            framework.staticSphericalMetric radius) ∧
    (∀ radius : Real,
      framework.RegularInteriorPointAt
          framework.relativisticEquilibriumEquations
            framework.coldNeutronEquationOfState radius ->
        framework.enclosedMassRadialDerivativeValueAt
            framework.relativisticEquilibriumEquations radius =
            4 * Real.pi *
              framework.densityFromPressureValueAt
                framework.coldNeutronEquationOfState
                  (framework.pressureValueAt
                    framework.relativisticEquilibriumEquations
                      framework.coldNeutronEquationOfState radius) *
                radius ^ 2 ∧
          framework.pressureRadialDerivativeValueAt
              framework.relativisticEquilibriumEquations
                framework.coldNeutronEquationOfState radius =
            -((framework.pressureValueAt
                  framework.relativisticEquilibriumEquations
                    framework.coldNeutronEquationOfState radius +
                framework.densityFromPressureValueAt
                  framework.coldNeutronEquationOfState
                    (framework.pressureValueAt
                      framework.relativisticEquilibriumEquations
                        framework.coldNeutronEquationOfState radius)) /
                (radius *
                  (radius -
                    2 * framework.enclosedMassValueAt
                      framework.relativisticEquilibriumEquations radius))) *
              (4 * Real.pi *
                  framework.pressureValueAt
                    framework.relativisticEquilibriumEquations
                      framework.coldNeutronEquationOfState radius *
                    radius ^ 3 +
                framework.enclosedMassValueAt
                  framework.relativisticEquilibriumEquations radius))

theorem einstein_equations_establish_relativistic_hydrostatic_system
    (framework : Framework T)
    (setup : framework.RelativisticEquilibriumSetup)
    (calculation : framework.RelativisticEquilibriumCalculation) :
    framework.EstablishedRelativisticEquilibriumSystem := by
  rcases calculation setup with
    ⟨_inserted, equations, boundary, _exterior, matching, _mass, _central⟩
  have pressure : framework.hydrostaticPressureEquationCalculatedAt
      framework.relativisticEquilibriumEquations framework.coldNeutronEquationOfState
        framework.selectedCore .generalStaticEquilibrium := by
    intro radius interior
    exact (equations.2 radius interior).2.2.2.2.2
  have firstOrder : framework.equilibriumSystemRewrittenAsTwoFirstOrderEquationsAt
      framework.relativisticEquilibriumEquations framework.coldNeutronEquationOfState
        framework.selectedCore .generalStaticEquilibrium := by
    intro radius interior
    have actual := (framework.radialFieldsAt framework.relativisticEquilibriumEquations
      framework.coldNeutronEquationOfState).einstein_reduction_establishes_actual_first_order_system
        radius interior.1 (equations.2 radius interior)
    exact ⟨actual.1.deriv, actual.2.deriv⟩
  exact
    ⟨setup, calculation, equations, pressure, boundary, matching, firstOrder⟩

/--
Equations (5), (9), and (10) remain visible after the relativistic
equilibrium result is packaged; the first-order rewrite does not erase the
earlier metric-potential pressure relation.
-/
theorem equations_five_nine_and_ten_retain_relativistic_hydrostatic_values
    (framework : Framework T)
    (equilibrium : framework.EstablishedRelativisticEquilibriumSystem) :
    framework.RelativisticHydrostaticFormulaPackageAt := by
  unfold RelativisticHydrostaticFormulaPackageAt
  rcases equilibrium with
    ⟨_setup, _calculation, _equations, pressure, _boundary, _matching,
      firstOrder⟩
  constructor
  · simpa [hydrostaticPressureEquationCalculatedAt, _equations.1] using pressure
  · simpa [equilibriumSystemRewrittenAsTwoFirstOrderEquationsAt] using
      firstOrder

/-- The published formula package has actual differentiable radial fields behind every derivative. -/
theorem established_equilibrium_retains_actual_radial_system
    (framework : Framework T) (equilibrium : framework.EstablishedRelativisticEquilibriumSystem)
    (radius : Real)
    (interior : framework.RegularInteriorPointAt framework.relativisticEquilibriumEquations
      framework.coldNeutronEquationOfState radius) :
    (framework.radialFieldsAt framework.relativisticEquilibriumEquations
      framework.coldNeutronEquationOfState).FirstOrderSystemAt radius := by
  have reduction := equilibrium.2.2.1.2 radius interior
  exact (framework.radialFieldsAt framework.relativisticEquilibriumEquations
    framework.coldNeutronEquationOfState).einstein_reduction_establishes_actual_first_order_system
      radius interior.1 reduction

/-! ## Cold-neutron equation of state and numerical family -/

/-- An actual matter-interior point and differentiable Fermi/rescaled fields, not only report labels. -/
def SelectedPhysicalInteriorFieldsAt (framework : Framework T) : Prop :=
  let readout := framework.coldNeutronEquationOfStateFormulaReadout
  framework.RegularInteriorPointAt framework.relativisticEquilibriumEquations
    framework.coldNeutronEquationOfState readout.geometrizedRadiusValue ∧
    0 < (framework.radialFieldsAt framework.relativisticEquilibriumEquations
      framework.coldNeutronEquationOfState).energyDensity readout.geometrizedRadiusValue ∧
    DifferentiableAt Real (framework.fermiParameterValueAt
      framework.relativisticEquilibriumEquations framework.coldNeutronEquationOfState)
        readout.geometrizedRadiusValue ∧
    DifferentiableAt Real (framework.dimensionlessEnclosedMassValueAt
      framework.relativisticEquilibriumEquations) readout.dimensionlessRadiusValue ∧
    DifferentiableAt Real (framework.dimensionlessFermiParameterValueAt
      framework.relativisticEquilibriumEquations framework.coldNeutronEquationOfState)
        readout.dimensionlessRadiusValue

/--
The p. 377 scalar readout is attached to the selected neutron matter,
equation of state, equilibrium system, central parameter, and the framework's
value maps. The geometrized and dimensionless radial values remain distinct
because the paper rescales units between equations (17) and (18).
-/
def ColdNeutronEquationOfStateFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  let readout := framework.coldNeutronEquationOfStateFormulaReadout
  readout.equationOfState = framework.coldNeutronEquationOfState /\
    readout.matter = framework.coldNeutronMatter /\
      readout.core = framework.selectedCore /\
        readout.equationSystem =
          framework.relativisticEquilibriumEquations /\
          readout.centralParameter = framework.selectedCentralParameter /\
            readout.densityValue =
              framework.densityFromPressureValueAt
                framework.coldNeutronEquationOfState
                  (framework.pressureValueAt
                    framework.relativisticEquilibriumEquations
                      framework.coldNeutronEquationOfState
                        readout.geometrizedRadiusValue) /\
              readout.pressureValue =
                framework.pressureValueAt
                  framework.relativisticEquilibriumEquations
                    framework.coldNeutronEquationOfState
                      readout.geometrizedRadiusValue /\
                readout.geometrizedEnclosedMassValue =
                  framework.enclosedMassValueAt
                    framework.relativisticEquilibriumEquations
                      readout.geometrizedRadiusValue /\
                  readout.geometrizedEnclosedMassRadialDerivativeValue =
                    framework.enclosedMassRadialDerivativeValueAt
                      framework.relativisticEquilibriumEquations
                        readout.geometrizedRadiusValue /\
                    readout.fermiParameterValue =
                      framework.fermiParameterValueAt
                        framework.relativisticEquilibriumEquations
                          framework.coldNeutronEquationOfState
                            readout.geometrizedRadiusValue /\
                      readout.geometrizedFermiParameterRadialDerivativeValue =
                        framework.fermiParameterRadialDerivativeValueAt
                          framework.relativisticEquilibriumEquations
                            framework.coldNeutronEquationOfState
                              readout.geometrizedRadiusValue /\
                        readout.dimensionlessEnclosedMassValue =
                          framework.dimensionlessEnclosedMassValueAt
                            framework.relativisticEquilibriumEquations
                              readout.dimensionlessRadiusValue /\
                          readout.dimensionlessEnclosedMassRadialDerivativeValue =
                            framework.dimensionlessEnclosedMassRadialDerivativeValueAt
                              framework.relativisticEquilibriumEquations
                                readout.dimensionlessRadiusValue /\
                            readout.fermiParameterValue =
                              framework.dimensionlessFermiParameterValueAt
                                framework.relativisticEquilibriumEquations
                                  framework.coldNeutronEquationOfState
                                    readout.dimensionlessRadiusValue /\
                              readout.dimensionlessFermiParameterRadialDerivativeValue =
                                framework.dimensionlessFermiParameterRadialDerivativeValueAt
                                  framework.relativisticEquilibriumEquations
                                    framework.coldNeutronEquationOfState
                                      readout.dimensionlessRadiusValue /\
                                readout.maximumMomentumValue =
                                  framework.maximumFermiMomentumValueAt
                                    framework.coldNeutronMatter
                                      framework.selectedCore
                                        readout.geometrizedRadiusValue /\
                                  readout.properParticleNumberDensityValue =
                                    framework.properParticleNumberDensityValueAt
                                      framework.coldNeutronMatter
                                        framework.selectedCore
                                          readout.geometrizedRadiusValue /\
                                    readout.neutronRestMassValue =
                                      framework.neutronRestMassValueAt
                                        framework.coldNeutronMatter /\
                                      readout.lightSpeedValue =
                                        framework.lightSpeedValue /\
                                        readout.planckConstantValue =
                                          framework.planckConstantValue /\
                                          readout.equationOfStateScaleValue =
                                            framework.equationOfStateScaleValueAt
                                              framework.coldNeutronEquationOfState /\
                                            readout.dimensionlessEquationOfStateScaleValue =
                                              framework.dimensionlessEquationOfStateScaleValueAt
                                                framework.coldNeutronEquationOfState /\
                                              framework.SelectedPhysicalInteriorFieldsAt ∧
                                                readout.geometrizedRadiusValue =
                                                  framework.coldNeutronUnits.lengthUnit *
                                                    readout.dimensionlessRadiusValue

theorem selected_formula_attachment_retains_actual_physical_interior
    (framework : Framework T)
    (attachment : framework.ColdNeutronEquationOfStateFormulaReadoutRepresentsSelectedPhysicsAt) :
    framework.SelectedPhysicalInteriorFieldsAt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, interior, _⟩ := attachment
  exact interior

/-- The common mass profile is built from the selected metric and actual energy-density function. -/
noncomputable def selectedRadialMassProfile (framework : Framework T) : SphericalMassProfile :=
  (framework.radialFieldsAt framework.relativisticEquilibriumEquations
    framework.coldNeutronEquationOfState).radialMassProfile

def SelectedColdNeutronEquationOfStateFormulaPackageAt
    (framework : Framework T) : Prop :=
  framework.ColdNeutronEquationOfStateFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.coldNeutronEquationOfStateFormulaReadout.SourceFormulaAt

/-- The raw calculation supplies the physical EOS and equations (16)-(17), not their rescaled output. -/
def SelectedColdNeutronEquationOfStateSourceInputsAt (framework : Framework T) : Prop :=
  framework.ColdNeutronEquationOfStateFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.coldNeutronEquationOfStateFormulaReadout.GeometrizedSourceInputsAt

theorem selected_physical_fields_derive_actual_rescaling
    (framework : Framework T) (equilibrium : framework.EstablishedRelativisticEquilibriumSystem)
    (units : framework.ColdNeutronUnitRepresentationAt)
    (inputs : framework.SelectedColdNeutronEquationOfStateSourceInputsAt) :
    framework.coldNeutronEquationOfStateFormulaReadout.RescalingIdentitiesAt
        framework.coldNeutronUnits.lengthUnit ∧
      framework.coldNeutronEquationOfStateFormulaReadout.DimensionlessUnitChoiceAt := by
  let readout := framework.coldNeutronEquationOfStateFormulaReadout
  let profile := framework.neutronRadialProfileAt framework.relativisticEquilibriumEquations
    framework.coldNeutronEquationOfState
  obtain ⟨_, _, _, _, _, _, _, mass, massRate, _, parameterRate, dimensionlessMass,
    dimensionlessMassRate, _, dimensionlessParameterRate, _, _, restMass, light,
    planck, scale, dimensionlessScale, interior, correspondingPoint⟩ := inputs.1
  have lengthPositive := framework.coldNeutronUnits.length_unit_is_positive units.1
  have selectedScale : framework.equationOfStateScaleValueAt framework.coldNeutronEquationOfState =
      framework.coldNeutronUnits.geometrizedEOSScale := by
    have formula := inputs.2.2.2.1
    change readout.equationOfStateScaleValue = Real.pi * readout.neutronRestMassValue ^ 4 *
      readout.lightSpeedValue ^ 5 / (4 * readout.planckConstantValue ^ 3) at formula
    rw [scale, restMass, light, planck, units.2.1, units.2.2.1, units.2.2.2] at formula
    rw [framework.coldNeutronUnits.geometrized_eos_scale_uses_converted_constants units.1]
    simpa only [one_pow, mul_one] using formula
  have actual := framework.established_equilibrium_retains_actual_radial_system
    equilibrium readout.geometrizedRadiusValue interior.1
  have massDerivative : HasDerivAt profile.enclosedMass readout.geometrizedEnclosedMassRadialDerivativeValue
      (framework.coldNeutronUnits.lengthUnit * readout.dimensionlessRadiusValue) := by
    rw [←correspondingPoint, massRate]
    exact actual.1.differentiableAt.hasDerivAt
  have parameterDerivative : HasDerivAt profile.fermiParameter readout.geometrizedFermiParameterRadialDerivativeValue
      (framework.coldNeutronUnits.lengthUnit * readout.dimensionlessRadiusValue) := by
    rw [←correspondingPoint, parameterRate]
    exact interior.2.2.1.hasDerivAt
  have massRescaled := profile.rescaled_mass_has_actual_derivative
    _ _ _ lengthPositive massDerivative
  have parameterRescaled := profile.rescaled_parameter_has_actual_derivative
    _ _ _ parameterDerivative
  refine ⟨⟨lengthPositive, correspondingPoint, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [mass, dimensionlessMass, correspondingPoint]
    change framework.enclosedMassValueAt framework.relativisticEquilibriumEquations
      (framework.coldNeutronUnits.lengthUnit * readout.dimensionlessRadiusValue) =
        framework.coldNeutronUnits.lengthUnit *
          (framework.enclosedMassValueAt framework.relativisticEquilibriumEquations
            (framework.coldNeutronUnits.lengthUnit * readout.dimensionlessRadiusValue) /
              framework.coldNeutronUnits.lengthUnit)
    field_simp [ne_of_gt lengthPositive]
  · rw [dimensionlessMassRate]
    exact massRescaled.deriv
  · rw [dimensionlessParameterRate]
    exact parameterRescaled.deriv
  · rw [dimensionlessScale, scale]
    rfl
  · change readout.dimensionlessEquationOfStateScaleValue = 1 / (4 * Real.pi)
    rw [dimensionlessScale]
    change framework.coldNeutronUnits.lengthUnit ^ 2 *
      framework.equationOfStateScaleValueAt framework.coldNeutronEquationOfState = _
    rw [selectedScale]
    exact framework.coldNeutronUnits.length_unit_normalizes_geometrized_eos units.1

theorem selected_units_and_inputs_derive_formula_package
    (framework : Framework T) (equilibrium : framework.EstablishedRelativisticEquilibriumSystem)
    (units : framework.ColdNeutronUnitRepresentationAt)
    (inputs : framework.SelectedColdNeutronEquationOfStateSourceInputsAt) :
    framework.SelectedColdNeutronEquationOfStateFormulaPackageAt := by
  have rescaling := framework.selected_physical_fields_derive_actual_rescaling equilibrium units inputs
  exact ⟨inputs.1, framework.coldNeutronEquationOfStateFormulaReadout
    |>.actual_rescaling_derives_the_dimensionless_system framework.coldNeutronUnits.lengthUnit
      inputs.2 rescaling.1 rescaling.2⟩

/--
The endpoint is represented by its own surface-indexed readout; the selected
regular interior readout cannot represent this point because its Fermi-factor
denominator is required to be nonzero.
-/
def ColdNeutronSurfaceReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  let readout := framework.coldNeutronSurfaceFormulaReadout
  readout.equationOfState = framework.coldNeutronEquationOfState /\
    readout.matter = framework.coldNeutronMatter /\
      readout.core = framework.selectedCore /\
        readout.equationSystem =
            framework.relativisticEquilibriumEquations /\
          readout.centralParameter = framework.selectedCentralParameter /\
            readout.geometrizedRadiusValue =
                framework.surfaceRadiusValueAt framework.surfaceBoundary /\
              readout.dimensionlessRadiusValue =
                  framework.dimensionlessSurfaceRadiusValueAt
                    framework.surfaceBoundary /\
                readout.pressureValue =
                    framework.pressureValueAt
                      framework.relativisticEquilibriumEquations
                        framework.coldNeutronEquationOfState
                          readout.geometrizedRadiusValue /\
                  readout.densityValue =
                      framework.densityFromPressureValueAt
                        framework.coldNeutronEquationOfState
                          readout.pressureValue /\
                    readout.fermiParameterValue =
                        framework.fermiParameterValueAt
                          framework.relativisticEquilibriumEquations
                            framework.coldNeutronEquationOfState
                              readout.geometrizedRadiusValue /\
                      readout.geometrizedEnclosedMassValue =
                          framework.enclosedMassValueAt
                            framework.relativisticEquilibriumEquations
                              readout.geometrizedRadiusValue /\
                        readout.dimensionlessEnclosedMassValue =
                            framework.dimensionlessEnclosedMassValueAt
                              framework.relativisticEquilibriumEquations
                                readout.dimensionlessRadiusValue /\
                          readout.dimensionlessEnclosedMassRadialDerivativeValue =
                              framework.dimensionlessEnclosedMassRadialDerivativeValueAt
                                framework.relativisticEquilibriumEquations
                                  readout.dimensionlessRadiusValue /\
                            readout.maximumMomentumValue =
                                framework.maximumFermiMomentumValueAt
                                  framework.coldNeutronMatter
                                    framework.selectedCore
                                      readout.geometrizedRadiusValue /\
                              readout.properParticleNumberDensityValue =
                                  framework.properParticleNumberDensityValueAt
                                    framework.coldNeutronMatter
                                      framework.selectedCore
                                        readout.geometrizedRadiusValue /\
                                readout.neutronRestMassValue =
                                    framework.neutronRestMassValueAt
                                      framework.coldNeutronMatter /\
                                  readout.lightSpeedValue =
                                      framework.lightSpeedValue /\
                                    readout.planckConstantValue =
                                        framework.planckConstantValue /\
                                      readout.equationOfStateScaleValue =
                                        framework.equationOfStateScaleValueAt
                                          framework.coldNeutronEquationOfState /\
                                        DifferentiableAt Real (framework.dimensionlessEnclosedMassValueAt
                                          framework.relativisticEquilibriumEquations)
                                            readout.dimensionlessRadiusValue

def SelectedColdNeutronSurfaceSourceInputsAt
    (framework : Framework T) : Prop :=
  framework.ColdNeutronSurfaceReadoutRepresentsSelectedPhysicsAt /\
    framework.coldNeutronSurfaceFormulaReadout.SurfaceSourceInputsAt

def SelectedColdNeutronVacuumSurfaceAt
    (framework : Framework T) : Prop :=
  framework.ColdNeutronSurfaceReadoutRepresentsSelectedPhysicsAt /\
    framework.coldNeutronSurfaceFormulaReadout.VacuumSurfaceAt

def ColdNeutronIntegrationLocalSetup
    (framework : Framework T) : Prop :=
  framework.validity.validAt
      framework.selectedCore .coldIdealNeutronGas ∧
    framework.noEnergyGenerationAt
        framework.selectedCore .coldIdealNeutronGas ∧
      framework.noRadiationAt
          framework.selectedCore .coldIdealNeutronGas ∧
        framework.coldDegenerateFermiGasAt
            framework.coldNeutronMatter framework.selectedCore
              .coldIdealNeutronGas ∧
          framework.thermalEnergyNeglectedAt
              framework.coldNeutronMatter framework.selectedCore
                .coldIdealNeutronGas ∧
            framework.interparticleForcesNeglectedAt
                framework.coldNeutronMatter framework.selectedCore
                  .coldIdealNeutronGas ∧
              framework.neutronRestMassSelectedAt
                framework.coldNeutronMatter framework.selectedCore
                  .coldIdealNeutronGas

def ColdNeutronIntegrationSetup (framework : Framework T) : Prop :=
  framework.EstablishedRelativisticEquilibriumSystem ∧
    framework.ColdNeutronIntegrationLocalSetup

def ColdNeutronIntegrationCalculation (framework : Framework T) : Prop :=
  framework.ColdNeutronIntegrationSetup ->
    framework.parametricFermiEquationOfStateCalculatedAt
        framework.coldNeutronEquationOfState framework.coldNeutronMatter
          framework.selectedCore .coldIdealNeutronGas ∧
      framework.energyDensityIncludesRestAndKineticEnergyAt
          framework.coldNeutronEquationOfState framework.coldNeutronMatter
            framework.selectedCore .coldIdealNeutronGas ∧
        framework.ColdNeutronUnitRepresentationAt ∧
          framework.analyticIntegrationUnavailableAt
              framework.relativisticEquilibriumEquations
                framework.coldNeutronEquationOfState framework.selectedCore
                  .coldIdealNeutronGas ∧
            framework.numericalIntegrationRunsFromCenterToZeroPressureAt
                framework.selectedCentralParameter
                  framework.relativisticEquilibriumEquations
                    framework.surfaceBoundary framework.equilibriumFamily
                      framework.selectedCore .coldIdealNeutronGas ∧
              framework.solutionMassAndRadiusCalculatedAt
                  framework.equilibriumFamily framework.limitingMass
                    framework.limitingRadius framework.selectedCore
                      .coldIdealNeutronGas ∧
                framework.singularInfiniteCentralPressureSolutionCalculatedAt
                    framework.singularSolution
                      framework.relativisticEquilibriumEquations
                        framework.selectedCore .coldIdealNeutronGas ∧
                  framework.totalParticleNumberFiniteAt
                    framework.singularSolution framework.selectedCore
                      .coldIdealNeutronGas /\
                    framework.SelectedColdNeutronEquationOfStateSourceInputsAt /\
                      framework.SelectedColdNeutronSurfaceSourceInputsAt

def EstablishedColdNeutronEquilibriumFamily
    (framework : Framework T) : Prop :=
  framework.ColdNeutronIntegrationSetup ∧
    framework.ColdNeutronIntegrationCalculation ∧
      framework.parametricFermiEquationOfStateCalculatedAt
          framework.coldNeutronEquationOfState framework.coldNeutronMatter
            framework.selectedCore .coldIdealNeutronGas ∧
        framework.energyDensityIncludesRestAndKineticEnergyAt
            framework.coldNeutronEquationOfState framework.coldNeutronMatter
              framework.selectedCore .coldIdealNeutronGas ∧
          framework.numericalIntegrationRunsFromCenterToZeroPressureAt
              framework.selectedCentralParameter
                framework.relativisticEquilibriumEquations
                  framework.surfaceBoundary framework.equilibriumFamily
                    framework.selectedCore .coldIdealNeutronGas ∧
            framework.totalParticleNumberFiniteAt
              framework.singularSolution framework.selectedCore
                .coldIdealNeutronGas /\
              framework.SelectedColdNeutronEquationOfStateFormulaPackageAt /\
                framework.SelectedColdNeutronSurfaceSourceInputsAt /\
                  framework.selectedRadialMassProfile.NonvacuousMassGrowthAt
                    framework.coldNeutronEquationOfStateFormulaReadout.geometrizedRadiusValue

theorem cold_neutron_equation_of_state_and_numerics_establish_equilibrium_family
    (framework : Framework T)
    (setup : framework.ColdNeutronIntegrationSetup)
    (calculation : framework.ColdNeutronIntegrationCalculation) :
    framework.EstablishedColdNeutronEquilibriumFamily := by
  rcases calculation setup with
    ⟨equationOfState, energyDensity, unitRepresentation, _noAnalytic, numerical,
      _massRadius, _singular, finiteParticles, formulaInputs,
      surfaceInputs⟩
  have formulaPackage := framework.selected_units_and_inputs_derive_formula_package
    setup.1 unitRepresentation formulaInputs
  have interior := framework.selected_formula_attachment_retains_actual_physical_interior formulaPackage.1
  have reduction := setup.1.2.2.1.2
    framework.coldNeutronEquationOfStateFormulaReadout.geometrizedRadiusValue interior.1
  have growth := (framework.radialFieldsAt framework.relativisticEquilibriumEquations
    framework.coldNeutronEquationOfState).einstein_reduction_exhibits_nonvacuous_radial_mass_growth
      _ interior.1.1 interior.2.1 reduction
  exact
    ⟨setup, calculation, equationOfState, energyDensity, numerical,
      finiteParticles, formulaPackage, surfaceInputs, growth⟩

/-- The cold-neutron main conclusion consumes the shared actual mass-growth result at its selected interior. -/
theorem neutron_family_exhibits_nonvacuous_radial_mass_growth
    (framework : Framework T) (family : framework.EstablishedColdNeutronEquilibriumFamily) :
    framework.selectedRadialMassProfile.NonvacuousMassGrowthAt
      framework.coldNeutronEquationOfStateFormulaReadout.geometrizedRadiusValue :=
  family.2.2.2.2.2.2.2.2

/-- The paper's a and b are derived from represented physical constants, not an opaque scale claim. -/
theorem neutron_family_derives_original_length_and_mass_units
    (framework : Framework T) (family : framework.EstablishedColdNeutronEquilibriumFamily) :
    let units := framework.coldNeutronUnits
    0 < units.lengthUnit ∧ 0 < units.massUnit ∧
      units.lengthUnit ^ 2 = units.planckConstant ^ 3 /
        (Real.pi ^ 2 * units.particleMass ^ 4 * units.lightSpeed * units.gravitationalConstant) ∧
      units.massUnit = units.lightSpeed ^ 2 / units.gravitationalConstant * units.lengthUnit := by
  have represented := (family.2.1 family.1).2.2.1
  exact framework.coldNeutronUnits.original_length_and_mass_scales represented.1

theorem neutron_family_retains_dimensional_momentum_and_particle_density
    (framework : Framework T) (family : framework.EstablishedColdNeutronEquilibriumFamily) :
    let readout := framework.coldNeutronEquationOfStateFormulaReadout
    let units := framework.coldNeutronUnits
    let momentum := framework.physicalMaximumFermiMomentumValueAt
      framework.coldNeutronMatter framework.selectedCore readout.geometrizedRadiusValue
    readout.fermiParameterValue = 4 * Real.log
      (momentum / (units.particleMass * units.lightSpeed) +
        Real.sqrt (1 + (momentum / (units.particleMass * units.lightSpeed)) ^ 2)) ∧
      readout.properParticleNumberDensityValue =
        (8 * Real.pi / (3 * units.planckConstant ^ 3)) * momentum ^ 3 := by
  have units := (family.2.1 family.1).2.2.1
  have formulas := family.2.2.2.2.2.2.1.2.1.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, momentum,
    _, mass, light, planck, _, _, _, _⟩ := family.2.2.2.2.2.2.1.1
  dsimp
  constructor
  · rw [formulas.1, momentum, mass, light, units.2.1, units.2.2.2, mul_one]
    change 4 * Real.log
      ((framework.coldNeutronUnits.geometrizedMomentum _) /
          framework.coldNeutronUnits.geometrizedParticleMass +
        Real.sqrt (1 + ((framework.coldNeutronUnits.geometrizedMomentum _) /
          framework.coldNeutronUnits.geometrizedParticleMass) ^ 2)) = _
    rw [framework.coldNeutronUnits.geometrized_momentum_preserves_the_fermi_parameter_ratio units.1]
  · rw [formulas.2, momentum, planck, units.2.2.1]
    exact framework.coldNeutronUnits.length_preserving_geometrization_preserves_particle_density units.1 _

theorem neutron_family_retains_actual_unit_map
    (framework : Framework T) (family : framework.EstablishedColdNeutronEquilibriumFamily) :
    framework.coldNeutronEquationOfStateFormulaReadout.RescalingIdentitiesAt
        framework.coldNeutronUnits.lengthUnit ∧
      framework.coldNeutronEquationOfStateFormulaReadout.DimensionlessUnitChoiceAt := by
  obtain ⟨_, _, represented, _, _, _, _, _, inputs, _⟩ := family.2.1 family.1
  exact framework.selected_physical_fields_derive_actual_rescaling family.1.1 represented inputs

/-- Restoring dimensional gravitational mass does not identify it with proper rest mass or a table label. -/
theorem neutron_family_restores_dimensional_radius_and_gravitational_mass
    (framework : Framework T) (family : framework.EstablishedColdNeutronEquilibriumFamily) :
    let readout := framework.coldNeutronEquationOfStateFormulaReadout
    let units := framework.coldNeutronUnits
    readout.geometrizedRadiusValue = units.lengthUnit * readout.dimensionlessRadiusValue ∧
      units.physicalGravitationalMass readout.geometrizedEnclosedMassValue =
        units.massUnit * readout.dimensionlessEnclosedMassValue := by
  obtain ⟨_, radius, mass, _, _, _⟩ := (framework.neutron_family_retains_actual_unit_map family).1
  refine ⟨radius, ?_⟩
  dsimp [ColdNeutronUnits.physicalGravitationalMass, ColdNeutronUnits.massUnit]
  rw [mass]
  ring

theorem neutron_family_exposes_printed_equation_nineteen_discrepancy
    (framework : Framework T) (family : framework.EstablishedColdNeutronEquilibriumFamily) :
    framework.coldNeutronEquationOfStateFormulaReadout.DerivedDimensionlessSystemAt ∧
      ¬framework.coldNeutronEquationOfStateFormulaReadout.EquationsEighteenAndNineteenDimensionlessSystemAt := by
  have source := family.2.2.2.2.2.2.1.2
  have attachment := family.2.2.2.2.2.2.1.1
  have interior := framework.selected_formula_attachment_retains_actual_physical_interior attachment
  have density := attachment.2.2.2.2.2.1
  have densityPositive : 0 < framework.coldNeutronEquationOfStateFormulaReadout.densityValue := by
    rw [density]
    exact interior.2.1
  exact ⟨source.2.2, framework.coldNeutronEquationOfStateFormulaReadout
    |>.rescaled_positive_density_excludes_printed_equation_nineteen source densityPositive⟩

/-- Every retained interior rate is a derivative of its selected function at the stated radial point. -/
theorem neutron_family_retains_actual_fermi_and_rescaled_mass_derivatives
    (framework : Framework T) (family : framework.EstablishedColdNeutronEquilibriumFamily) :
    let readout := framework.coldNeutronEquationOfStateFormulaReadout
    HasDerivAt (framework.enclosedMassValueAt framework.relativisticEquilibriumEquations)
      readout.geometrizedEnclosedMassRadialDerivativeValue readout.geometrizedRadiusValue ∧
    HasDerivAt (framework.fermiParameterValueAt
      framework.relativisticEquilibriumEquations framework.coldNeutronEquationOfState)
      readout.geometrizedFermiParameterRadialDerivativeValue readout.geometrizedRadiusValue ∧
    HasDerivAt (framework.dimensionlessEnclosedMassValueAt framework.relativisticEquilibriumEquations)
      readout.dimensionlessEnclosedMassRadialDerivativeValue readout.dimensionlessRadiusValue ∧
    HasDerivAt (framework.dimensionlessFermiParameterValueAt
      framework.relativisticEquilibriumEquations framework.coldNeutronEquationOfState)
      readout.dimensionlessFermiParameterRadialDerivativeValue readout.dimensionlessRadiusValue := by
  obtain ⟨_, _, _, _, _, _, _, _, massRate, _, fermiRate, _, dimensionlessMassRate,
    _, dimensionlessFermiRate, _, _, _, _, _, _, _, interior, _⟩ := family.2.2.2.2.2.2.1.1
  have actual := framework.established_equilibrium_retains_actual_radial_system
    family.1.1 _ interior.1
  dsimp
  constructor
  · rw [massRate]
    exact actual.1.differentiableAt.hasDerivAt
  constructor
  · rw [fermiRate]
    exact interior.2.2.1.hasDerivAt
  constructor
  · rw [dimensionlessMassRate]
    exact interior.2.2.2.1.hasDerivAt
  · rw [dimensionlessFermiRate]
    exact interior.2.2.2.2.hasDerivAt

/--
The raw cold-neutron inputs derive the rescaled system. The opposite pressure
sign printed in (19) is not silently assumed of the actual radial derivative.
-/
theorem
    cold_neutron_calculation_derives_rescaled_formula_package
    (framework : Framework T)
    (setup : framework.ColdNeutronIntegrationSetup)
    (calculation : framework.ColdNeutronIntegrationCalculation) :
    framework.SelectedColdNeutronEquationOfStateFormulaPackageAt := by
  rcases calculation setup with
    ⟨_equationOfState, _energyDensity, unitRepresentation, _noAnalytic, _numerical,
      _massRadius, _singular, _finiteParticles, formulaInputs,
      _surfaceInputs⟩
  exact framework.selected_units_and_inputs_derive_formula_package setup.1 unitRepresentation formulaInputs

/--
The selected stellar surface is obtained from its own source equations and
physical representation; the imported integration does not assume its final
zero-density, zero-pressure, zero-momentum, or zero-particle-density result.
-/
theorem cold_neutron_family_derives_vacuum_surface
    (framework : Framework T)
    (family : framework.EstablishedColdNeutronEquilibriumFamily) :
    framework.SelectedColdNeutronVacuumSurfaceAt := by
  rcases family with
    ⟨_setup, _calculation, _equationOfState, _energyDensity, _numerical,
      _finiteParticles, _formulaPackage, surfaceInputs, _growth⟩
  exact
    ⟨surfaceInputs.1,
      framework.coldNeutronSurfaceFormulaReadout
        |>.surface_source_inputs_derive_vacuum_boundary surfaceInputs.2⟩

/-- The zero surface mass slope is an actual derivative, not Lean's default derivative of a nonsmooth map. -/
theorem neutron_vacuum_surface_has_actual_zero_dimensionless_mass_derivative
    (framework : Framework T) (family : framework.EstablishedColdNeutronEquilibriumFamily) :
    HasDerivAt (framework.dimensionlessEnclosedMassValueAt framework.relativisticEquilibriumEquations)
      0 framework.coldNeutronSurfaceFormulaReadout.dimensionlessRadiusValue := by
  have surface := framework.cold_neutron_family_derives_vacuum_surface family
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, massRate, _, _, _, _, _, _, differentiable⟩ := surface.1
  obtain ⟨_, _, _, _, _, _, zeroMassRate, _⟩ := surface.2
  have derivative := differentiable.hasDerivAt
  rw [massRate] at zeroMassRate
  change deriv (framework.dimensionlessEnclosedMassValueAt framework.relativisticEquilibriumEquations)
    framework.coldNeutronSurfaceFormulaReadout.dimensionlessRadiusValue = 0 at zeroMassRate
  rw [zeroMassRate] at derivative
  exact derivative

/-! ## Numerical mass curve and equilibrium multiplicity -/

def EquilibriumMassCurveCalculation (framework : Framework T) : Prop :=
  framework.EstablishedColdNeutronEquilibriumFamily ->
    framework.massCurveCalculatedFromCentralParameterAt
        framework.equilibriumFamily framework.selectedCentralParameter
          framework.selectedCore .coldIdealNeutronGas ∧
      framework.massInitiallyIncreasesThenReachesMaximumAndDropsAt
          framework.equilibriumFamily framework.limitingMass
            framework.selectedCore .coldIdealNeutronGas ∧
        framework.oneEquilibriumBelowLowerMassAt
            framework.quasiNewtonianSolution framework.minimumCoreMass
              framework.selectedCore .coldIdealNeutronGas ∧
          framework.twoEquilibriaInIntermediateMassRangeAt
              framework.quasiNewtonianSolution framework.condensedSolution
                framework.limitingMass framework.selectedCore
                  .coldIdealNeutronGas ∧
            framework.noStaticEquilibriumAboveLimitAt
                framework.limitingMass framework.selectedCore
                  .coldIdealNeutronGas ∧
              framework.maximumMassNumericallyAboutPointSevenSolarAt
                  framework.limitingMass framework.selectedCore
                    .coldIdealNeutronGas ∧
                framework.criticalCentralDensityAboveNuclearDensityAt
                  framework.selectedCentralParameter framework.selectedCore
                    .coldIdealNeutronGas ∧
                  framework.SelectedGravitationalBindingMassAt

def EstablishedEquilibriumMassCurve (framework : Framework T) : Prop :=
  framework.EstablishedColdNeutronEquilibriumFamily ∧
    framework.EquilibriumMassCurveCalculation ∧
      framework.massInitiallyIncreasesThenReachesMaximumAndDropsAt
          framework.equilibriumFamily framework.limitingMass
            framework.selectedCore .coldIdealNeutronGas ∧
        framework.oneEquilibriumBelowLowerMassAt
            framework.quasiNewtonianSolution framework.minimumCoreMass
              framework.selectedCore .coldIdealNeutronGas ∧
          framework.twoEquilibriaInIntermediateMassRangeAt
              framework.quasiNewtonianSolution framework.condensedSolution
                framework.limitingMass framework.selectedCore
                  .coldIdealNeutronGas ∧
            framework.noStaticEquilibriumAboveLimitAt
                framework.limitingMass framework.selectedCore
                  .coldIdealNeutronGas ∧
              framework.maximumMassNumericallyAboutPointSevenSolarAt
                framework.limitingMass framework.selectedCore
                  .coldIdealNeutronGas

theorem numerical_family_establishes_mass_curve_and_static_limit
    (framework : Framework T)
    (family : framework.EstablishedColdNeutronEquilibriumFamily)
    (calculation : framework.EquilibriumMassCurveCalculation) :
    framework.EstablishedEquilibriumMassCurve := by
  rcases calculation family with
    ⟨_curve, turningPoint, one, two, none, numerical, _density, _binding⟩
  exact ⟨family, calculation, turningPoint, one, two, none, numerical⟩

/-- Table I's supported maximum bounds every equilibrium in the same model. -/
theorem numerical_mass_curve_retains_attained_universal_solar_mass_bound
    (framework : Framework T)
    (curve : framework.EstablishedEquilibriumMassCurve) :
    framework.coldNeutronEquilibriumMassSupportedAt
        framework.limitingMass framework.selectedCore
          .coldIdealNeutronGas ∧
      framework.massInSolarUnitsValueAt framework.limitingMass =
          reportedNumericalMaximumNeutronCoreMassSolar ∧
        ∀ candidate,
          framework.coldNeutronEquilibriumMassSupportedAt
              candidate framework.selectedCore .coldIdealNeutronGas →
            0 < framework.massInSolarUnitsValueAt candidate ∧
              framework.massInSolarUnitsValueAt candidate ≤
                reportedNumericalMaximumNeutronCoreMassSolar := by
  rcases curve with
    ⟨_family, _calculation, _turning, _one, _two, noStatic, numerical⟩
  refine ⟨noStatic.2.1, numerical.2.1, ?_⟩
  intro candidate supported
  obtain ⟨positive, bound⟩ := noStatic.2.2 candidate supported
  rw [numerical.2.1] at bound
  exact ⟨positive, bound⟩

/-- The numerical table and rounded discussion remain distinguishable values. -/
theorem numerical_mass_curve_distinguishes_table_maximum_from_rounded_prose
    (framework : Framework T)
    (curve : framework.EstablishedEquilibriumMassCurve) :
    framework.massInSolarUnitsValueAt framework.limitingMass =
        reportedNumericalMaximumNeutronCoreMassSolar ∧
      reportedRoundedMaximumNeutronCoreMassSolar <
          framework.massInSolarUnitsValueAt framework.limitingMass ∧
        framework.massInSolarUnitsValueAt framework.limitingMass -
            reportedRoundedMaximumNeutronCoreMassSolar =
          (1 : Real) / 100 := by
  rcases curve with
    ⟨_family, _calculation, _turning, _one, _two, _none, numerical⟩
  refine ⟨numerical.2.1, ?_, numerical.2.2⟩
  rw [numerical.2.1]
  norm_num [reportedNumericalMaximumNeutronCoreMassSolar,
    reportedRoundedMaximumNeutronCoreMassSolar]

/-- The attained mass curve retains the same core's greater proper rest mass. -/
theorem numerical_mass_curve_retains_positive_gravitational_binding_deficit
    (framework : Framework T)
    (curve : framework.EstablishedEquilibriumMassCurve) :
    framework.SelectedGravitationalBindingMassAt ∧
      framework.massInSolarUnitsValueAt framework.limitingMass <
        framework.massInSolarUnitsValueAt
          framework.fixedParticleNumberRestMass := by
  have calculation := curve.2.1 curve.1
  obtain ⟨_massCurve, _turning, _one, _two, _none, _numerical,
    _density, binding⟩ := calculation
  obtain ⟨gravitational, rest, _number, _neutron, source⟩ := binding
  have difference :=
    framework.gravitationalBindingMassReadout
      |>.source_value_distinguishes_rest_mass_from_gravitational_mass source
  refine ⟨⟨gravitational, rest, _number, _neutron, source⟩, ?_⟩
  simpa [gravitational, rest] using difference.2.1

/-! ## Stability is a separate free-energy route -/

def StabilityLocalSetup (framework : Framework T) : Prop :=
  framework.freeEnergyAtFixedParticleNumberSelectedAt
    framework.freeEnergyFunctional framework.equilibriumFamily
      framework.selectedCore .coldIdealNeutronGas ∧
    framework.lowDensityBranchExpectedToMatchNonrelativisticPolytropeAt
      framework.quasiNewtonianSolution framework.freeEnergyFunctional
        framework.selectedCore .coldIdealNeutronGas

def StabilitySetup (framework : Framework T) : Prop :=
  framework.EstablishedEquilibriumMassCurve ∧
    framework.StabilityLocalSetup

def LowDensityMinimumTransfer (framework : Framework T) : Prop :=
  framework.lowDensityBranchExpectedToMatchNonrelativisticPolytropeAt
      framework.quasiNewtonianSolution framework.freeEnergyFunctional
        framework.selectedCore .coldIdealNeutronGas ->
    framework.nonrelativisticPolytropeHasStableMinimumAt
        framework.quasiNewtonianSolution framework.freeEnergyFunctional
          framework.selectedCore .coldIdealNeutronGas ->
      framework.quasiNewtonianBranchIsLocalMinimumAt
        framework.quasiNewtonianSolution framework.freeEnergyFunctional
          framework.selectedCore .coldIdealNeutronGas

def ContinuityClassifiesSecondEquilibrium (framework : Framework T) : Prop :=
  framework.fixedParticleNumberFreeEnergyCurveContinuousInCentralParameterAt
      framework.freeEnergyFunctional framework.selectedCentralParameter
        framework.equilibriumFamily framework.selectedCore
          .coldIdealNeutronGas ->
    framework.quasiNewtonianBranchIsLocalMinimumAt
        framework.quasiNewtonianSolution framework.freeEnergyFunctional
          framework.selectedCore .coldIdealNeutronGas ->
      framework.secondEquilibriumPositionAt
          framework.condensedSolution framework.freeEnergyFunctional
            framework.selectedCentralParameter framework.selectedCore
              .coldIdealNeutronGas ->
        framework.condensedBranchIsMaximumOrInflectionAt
            framework.condensedSolution framework.freeEnergyFunctional
              framework.selectedCore .coldIdealNeutronGas ∧
          framework.condensedBranchIsNotLocalMinimumAt
            framework.condensedSolution framework.freeEnergyFunctional
              framework.selectedCore .coldIdealNeutronGas

def StabilityCalculation (framework : Framework T) : Prop :=
  framework.StabilitySetup ->
    framework.nonrelativisticPolytropeHasStableMinimumAt
        framework.quasiNewtonianSolution framework.freeEnergyFunctional
          framework.selectedCore .coldIdealNeutronGas ∧
      framework.LowDensityMinimumTransfer ∧
        framework.fixedParticleNumberFreeEnergyCurveContinuousInCentralParameterAt
            framework.freeEnergyFunctional framework.selectedCentralParameter
              framework.equilibriumFamily framework.selectedCore
                .coldIdealNeutronGas ∧
          framework.secondEquilibriumPositionAt
              framework.condensedSolution framework.freeEnergyFunctional
                framework.selectedCentralParameter framework.selectedCore
                  .coldIdealNeutronGas ∧
            framework.ContinuityClassifiesSecondEquilibrium ∧
              framework.quasiNewtonianBranchStableAt
                  framework.quasiNewtonianSolution framework.selectedCore
                    .coldIdealNeutronGas ∧
                framework.condensedBranchUnstableAt
                    framework.condensedSolution framework.selectedCore
                      .coldIdealNeutronGas ∧
                  framework.singularSolutionUnstableAt
                    framework.singularSolution framework.selectedCore
                      .coldIdealNeutronGas

def EstablishedStabilityClassification (framework : Framework T) : Prop :=
  framework.StabilitySetup ∧
    framework.StabilityCalculation ∧
      framework.nonrelativisticPolytropeHasStableMinimumAt
          framework.quasiNewtonianSolution framework.freeEnergyFunctional
            framework.selectedCore .coldIdealNeutronGas ∧
        framework.fixedParticleNumberFreeEnergyCurveContinuousInCentralParameterAt
            framework.freeEnergyFunctional framework.selectedCentralParameter
              framework.equilibriumFamily framework.selectedCore
                .coldIdealNeutronGas ∧
          framework.secondEquilibriumPositionAt
              framework.condensedSolution framework.freeEnergyFunctional
                framework.selectedCentralParameter framework.selectedCore
                  .coldIdealNeutronGas ∧
            framework.quasiNewtonianBranchIsLocalMinimumAt
                framework.quasiNewtonianSolution framework.freeEnergyFunctional
                  framework.selectedCore .coldIdealNeutronGas ∧
              framework.condensedBranchIsMaximumOrInflectionAt
                  framework.condensedSolution framework.freeEnergyFunctional
                    framework.selectedCore .coldIdealNeutronGas ∧
                framework.condensedBranchIsNotLocalMinimumAt
                    framework.condensedSolution framework.freeEnergyFunctional
                      framework.selectedCore .coldIdealNeutronGas ∧
                  framework.quasiNewtonianBranchStableAt
                      framework.quasiNewtonianSolution framework.selectedCore
                        .coldIdealNeutronGas ∧
                    framework.condensedBranchUnstableAt
                        framework.condensedSolution framework.selectedCore
                          .coldIdealNeutronGas ∧
                      framework.singularSolutionUnstableAt
                        framework.singularSolution framework.selectedCore
                          .coldIdealNeutronGas

theorem free_energy_route_classifies_stable_and_unstable_branches
    (framework : Framework T)
    (setup : framework.StabilitySetup)
    (calculation : framework.StabilityCalculation) :
    framework.EstablishedStabilityClassification := by
  rcases calculation setup with
    ⟨nonrelativisticMinimum, minimumTransfer, continuousCurve,
      secondEquilibrium, secondRule, stable, unstable, singular⟩
  have firstMinimum :=
    minimumTransfer setup.2.2 nonrelativisticMinimum
  have secondShape :=
    secondRule continuousCurve firstMinimum secondEquilibrium
  exact
    ⟨setup, calculation, nonrelativisticMinimum, continuousCurve,
      secondEquilibrium, firstMinimum, secondShape.1, secondShape.2,
      stable, unstable, singular⟩

theorem stability_classification_retains_continuity_based_second_equilibrium
    (framework : Framework T)
    (result : framework.EstablishedStabilityClassification) :
    framework.lowDensityBranchExpectedToMatchNonrelativisticPolytropeAt
        framework.quasiNewtonianSolution framework.freeEnergyFunctional
          framework.selectedCore .coldIdealNeutronGas ∧
      framework.nonrelativisticPolytropeHasStableMinimumAt
          framework.quasiNewtonianSolution framework.freeEnergyFunctional
            framework.selectedCore .coldIdealNeutronGas ∧
        framework.fixedParticleNumberFreeEnergyCurveContinuousInCentralParameterAt
            framework.freeEnergyFunctional framework.selectedCentralParameter
              framework.equilibriumFamily framework.selectedCore
                .coldIdealNeutronGas ∧
          framework.secondEquilibriumPositionAt
              framework.condensedSolution framework.freeEnergyFunctional
                framework.selectedCentralParameter framework.selectedCore
                  .coldIdealNeutronGas ∧
            framework.quasiNewtonianBranchIsLocalMinimumAt
                framework.quasiNewtonianSolution framework.freeEnergyFunctional
                  framework.selectedCore .coldIdealNeutronGas ∧
              framework.condensedBranchIsMaximumOrInflectionAt
                  framework.condensedSolution framework.freeEnergyFunctional
                    framework.selectedCore .coldIdealNeutronGas ∧
                framework.condensedBranchIsNotLocalMinimumAt
                  framework.condensedSolution framework.freeEnergyFunctional
                    framework.selectedCore .coldIdealNeutronGas := by
  rcases result with
    ⟨setup, _calculation, nonrelativisticMinimum, continuousCurve,
      secondEquilibrium, firstMinimum, maximumOrInflection, notMinimum,
      _stable, _unstable, _singular⟩
  exact
    ⟨setup.2.2, nonrelativisticMinimum, continuousCurve,
      secondEquilibrium, firstMinimum, maximumOrInflection, notMinimum⟩

/-! ## Independent analytic comparisons with Tolman solutions -/

def TolmanComparisonLocalSetup (framework : Framework T) : Prop :=
  framework.tolmanSolutionIVSelectedAt
      framework.tolmanSolutionIV framework.selectedCore
        .coldIdealNeutronGas ∧
    framework.tolmanSolutionVISelectedAt
      framework.tolmanSolutionVI framework.selectedCore
        .coldIdealNeutronGas

def TolmanComparisonSetup (framework : Framework T) : Prop :=
  framework.EstablishedEquilibriumMassCurve ∧
    framework.TolmanComparisonLocalSetup

def TolmanComparisonCalculation (framework : Framework T) : Prop :=
  framework.TolmanComparisonSetup ->
    framework.tolmanSolutionIVHasComparableEquationOfStateAt
        framework.tolmanSolutionIV framework.coldNeutronEquationOfState
          framework.selectedCore .coldIdealNeutronGas ∧
      framework.tolmanSolutionIVHasFiniteMaximumMassAt
          framework.tolmanSolutionIV framework.limitingMass
            framework.selectedCore .coldIdealNeutronGas ∧
        framework.tolmanSolutionIVConfirmsOrderOfMagnitudeAt
            framework.tolmanSolutionIV framework.limitingMass
              framework.selectedCore .coldIdealNeutronGas ∧
          framework.tolmanSolutionVIMatchesSingularHighDensityBehaviorAt
            framework.tolmanSolutionVI framework.singularSolution
              framework.coldNeutronEquationOfState framework.selectedCore
                .coldIdealNeutronGas

def EstablishedTolmanComparison (framework : Framework T) : Prop :=
  framework.TolmanComparisonSetup ∧
    framework.TolmanComparisonCalculation ∧
      framework.tolmanSolutionIVHasFiniteMaximumMassAt
          framework.tolmanSolutionIV framework.limitingMass
            framework.selectedCore .coldIdealNeutronGas ∧
        framework.tolmanSolutionIVConfirmsOrderOfMagnitudeAt
            framework.tolmanSolutionIV framework.limitingMass
              framework.selectedCore .coldIdealNeutronGas ∧
          framework.tolmanSolutionVIMatchesSingularHighDensityBehaviorAt
            framework.tolmanSolutionVI framework.singularSolution
              framework.coldNeutronEquationOfState framework.selectedCore
                .coldIdealNeutronGas

theorem tolman_solutions_qualitatively_confirm_mass_limit_and_singular_branch
    (framework : Framework T)
    (setup : framework.TolmanComparisonSetup)
    (calculation : framework.TolmanComparisonCalculation) :
    framework.EstablishedTolmanComparison := by
  rcases calculation setup with
    ⟨_comparable, finiteLimit, order, singular⟩
  exact ⟨setup, calculation, finiteLimit, order, singular⟩

/-! ## Qualified application to actual stellar matter -/

def StellarMatterScopeLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
    framework.selectedCore .highDensityExtrapolation

def StellarMatterScopeSetup (framework : Framework T) : Prop :=
  framework.EstablishedEquilibriumMassCurve ∧
    framework.EstablishedStabilityClassification ∧
      framework.EstablishedTolmanComparison ∧
        framework.StellarMatterScopeLocalSetup

def StellarMatterScopeAssessment (framework : Framework T) : Prop :=
  framework.StellarMatterScopeSetup ->
    framework.minimumStableNeutronCoreMassEstimatedAt
        framework.minimumCoreMass framework.selectedCore
          .highDensityExtrapolation ∧
      framework.ordinaryMatterCollapseThresholdImportedAt
          framework.ordinaryStarThresholdMass framework.selectedCore
            .highDensityExtrapolation ∧
        framework.idealNeutronCoreRangeLimitedAt
            framework.minimumCoreMass framework.limitingMass
              framework.ordinaryStarThresholdMass framework.selectedCore
                .highDensityExtrapolation ∧
          framework.highDensityFermiEquationOfStateUncertainAt
              framework.coldNeutronEquationOfState framework.selectedCore
                .highDensityExtrapolation ∧
            framework.attractiveNuclearForcesFacilitateContractionAt
                framework.coldNeutronMatter framework.selectedCore
                  .highDensityExtrapolation ∧
              framework.repulsiveHighDensityForcesCouldRaisePressureAt
                  framework.highDensityRepulsiveModel framework.selectedCore
                    .highDensityExtrapolation ∧
                framework.repulsiveForcesRelaxLimitFromToAt
                    framework.limitingMass
                      framework.repulsiveForceUpperMassBound
                        framework.highDensityRepulsiveModel
                          framework.selectedCore .highDensityExtrapolation ∧
                  framework.positiveEnergyPressureBoundRetainsFiniteMassLimitAt
                      framework.highDensityRepulsiveModel
                        framework.repulsiveForceUpperMassBound
                          framework.selectedCore .highDensityExtrapolation ∧
                  framework.staticModelDoesNotDetermineNonstaticEvolutionAt
                      framework.selectedCore .stellarEvolutionOutlook ∧
                    framework.nonstaticSolutionsRequiredForLongTimeBehaviorAt
                        framework.selectedCore .stellarEvolutionOutlook ∧
                      framework.indefiniteContractionExpectedAt
                          framework.indefiniteContractionProcess
                            framework.selectedCore .stellarEvolutionOutlook ∧
                        framework.contractionSlowsForDistantObserverAt
                          framework.indefiniteContractionProcess
                            framework.selectedCore .stellarEvolutionOutlook ∧
                          ¬framework.blackHoleOrHorizonConclusionEstablishedAt
                            framework.selectedCore

def EstablishedQualifiedStellarMatterConclusion
    (framework : Framework T) : Prop :=
  framework.StellarMatterScopeSetup ∧
    framework.StellarMatterScopeAssessment ∧
      framework.idealNeutronCoreRangeLimitedAt
          framework.minimumCoreMass framework.limitingMass
            framework.ordinaryStarThresholdMass framework.selectedCore
              .highDensityExtrapolation ∧
        framework.highDensityFermiEquationOfStateUncertainAt
            framework.coldNeutronEquationOfState framework.selectedCore
              .highDensityExtrapolation ∧
          framework.repulsiveForcesRelaxLimitFromToAt
              framework.limitingMass framework.repulsiveForceUpperMassBound
                framework.highDensityRepulsiveModel framework.selectedCore
                  .highDensityExtrapolation ∧
            framework.positiveEnergyPressureBoundRetainsFiniteMassLimitAt
                framework.highDensityRepulsiveModel
                  framework.repulsiveForceUpperMassBound
                    framework.selectedCore .highDensityExtrapolation ∧
              framework.nonstaticSolutionsRequiredForLongTimeBehaviorAt
                  framework.selectedCore .stellarEvolutionOutlook ∧
                framework.indefiniteContractionExpectedAt
                    framework.indefiniteContractionProcess
                      framework.selectedCore .stellarEvolutionOutlook ∧
                  ¬framework.blackHoleOrHorizonConclusionEstablishedAt
                    framework.selectedCore

theorem model_limit_and_caveats_yield_qualified_contraction_outlook
    (framework : Framework T)
    (setup : framework.StellarMatterScopeSetup)
    (assessment : framework.StellarMatterScopeAssessment) :
    framework.EstablishedQualifiedStellarMatterConclusion := by
  rcases assessment setup with
    ⟨_minimum, _ordinaryThreshold, range, uncertainty, _attraction,
      _repulsion, relaxedBound, finiteBound, _staticScope, nonstatic,
      contraction, _slowing, noHorizon⟩
  exact
    ⟨setup, assessment, range, uncertainty, relaxedBound, finiteBound,
      nonstatic, contraction, noHorizon⟩

/-!
## Translated de-idealization of the mass bound

The cold ideal gas and the extreme repulsive-force model retain different
mass-bound parameters.  The source supports finiteness after the specified
pressure correction, not identity with the numerical `0.7`-solar-mass limit.
-/

def toRepulsiveForceTranslatedDeidealizationContext
    (framework : Framework T) :
    TranslatedDeidealizationContext
      T.EquationOfState T.ForceModel T.Mass T.Mass Regime where
  idealHas := fun equationOfState mass regime =>
    equationOfState = framework.coldNeutronEquationOfState ∧
      mass = framework.limitingMass ∧
        regime = .highDensityExtrapolation ∧
          framework.noStaticEquilibriumAboveLimitAt
            mass framework.selectedCore .coldIdealNeutronGas
  deidealizesTo :=
    fun equationOfState forceModel sourceRegime targetRegime =>
    equationOfState = framework.coldNeutronEquationOfState ∧
      forceModel = framework.highDensityRepulsiveModel ∧
        sourceRegime = .highDensityExtrapolation ∧
          targetRegime = .highDensityExtrapolation ∧
          framework.highDensityFermiEquationOfStateUncertainAt
              equationOfState framework.selectedCore targetRegime ∧
            framework.repulsiveHighDensityForcesCouldRaisePressureAt
              forceModel framework.selectedCore targetRegime
  propertyTranslation :=
    fun idealBound concreteBound sourceRegime targetRegime =>
    idealBound = framework.limitingMass ∧
      concreteBound = framework.repulsiveForceUpperMassBound ∧
        sourceRegime = .highDensityExtrapolation ∧
          targetRegime = .highDensityExtrapolation ∧
          framework.repulsiveForcesRelaxLimitFromToAt
            idealBound concreteBound framework.highDensityRepulsiveModel
              framework.selectedCore targetRegime
  concreteHas := fun forceModel mass regime =>
    forceModel = framework.highDensityRepulsiveModel ∧
      mass = framework.repulsiveForceUpperMassBound ∧
        regime = .highDensityExtrapolation ∧
          framework.positiveEnergyPressureBoundRetainsFiniteMassLimitAt
            forceModel mass framework.selectedCore regime

theorem stellar_scope_realizes_robust_translated_finite_mass_bound
    (framework : Framework T)
    (setup : framework.StellarMatterScopeSetup)
    (assessment : framework.StellarMatterScopeAssessment) :
    framework.toRepulsiveForceTranslatedDeidealizationContext
      |>.PropertyRobustUnderDeidealizationAt
        framework.coldNeutronEquationOfState framework.limitingMass
          framework.repulsiveForceUpperMassBound
            .highDensityExtrapolation .highDensityExtrapolation := by
  rcases setup.1 with
    ⟨_massSetup, _massCalculation, _turningPoint, _one, _two,
      idealFiniteBound, _numericalValue⟩
  rcases assessment setup with
    ⟨_minimum, _ordinaryThreshold, _range, _uncertainty, _attraction,
      _repulsion, relaxedBound, finiteBound, _staticScope, _nonstatic,
      _contraction, _slowing, _noHorizon⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, idealFiniteBound⟩
  · exact ⟨rfl, rfl, rfl, rfl, relaxedBound⟩
  · intro forceModel deidealizes
    rcases deidealizes with
      ⟨_idealEquation, forceEquality, _sourceRegime, _targetRegime,
        _uncertain, _repulsive⟩
    subst forceModel
    exact ⟨rfl, rfl, rfl, finiteBound⟩

theorem selected_repulsive_force_model_retains_translated_finite_mass_bound
    (framework : Framework T)
    (setup : framework.StellarMatterScopeSetup)
    (assessment : framework.StellarMatterScopeAssessment) :
    framework.toRepulsiveForceTranslatedDeidealizationContext
      |>.SelectedDeidealizationTransferAt
        framework.coldNeutronEquationOfState
          framework.highDensityRepulsiveModel framework.limitingMass
            framework.repulsiveForceUpperMassBound
              .highDensityExtrapolation .highDensityExtrapolation := by
  rcases assessment setup with
    ⟨_minimum, _ordinaryThreshold, _range, uncertainty, _attraction,
      repulsion, _relaxedBound, _finiteBound, _staticScope, _nonstatic,
      _contraction, _slowing, _noHorizon⟩
  have deidealizes :
      framework.toRepulsiveForceTranslatedDeidealizationContext
        |>.deidealizesTo framework.coldNeutronEquationOfState
          framework.highDensityRepulsiveModel .highDensityExtrapolation
            .highDensityExtrapolation :=
    ⟨rfl, rfl, rfl, rfl, uncertainty, repulsion⟩
  exact
    robust_translated_deidealization_reaches_selected_transfer
      framework.toRepulsiveForceTranslatedDeidealizationContext
      framework.coldNeutronEquationOfState
      framework.highDensityRepulsiveModel framework.limitingMass
      framework.repulsiveForceUpperMassBound .highDensityExtrapolation
      .highDensityExtrapolation
      (framework.stellar_scope_realizes_robust_translated_finite_mass_bound
        setup assessment)
      deidealizes

def CompleteScopedResult (framework : Framework T) : Prop :=
  framework.EstablishedRelativisticEquilibriumSystem ∧
    framework.EstablishedColdNeutronEquilibriumFamily ∧
      framework.EstablishedEquilibriumMassCurve ∧
        framework.EstablishedStabilityClassification ∧
          framework.EstablishedTolmanComparison ∧
            framework.EstablishedQualifiedStellarMatterConclusion

/-- The final paper result retains the attained, model-scoped Table I bound. -/
theorem complete_result_retains_attained_universal_solar_mass_bound
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.coldNeutronEquilibriumMassSupportedAt
        framework.limitingMass framework.selectedCore
          .coldIdealNeutronGas ∧
      framework.massInSolarUnitsValueAt framework.limitingMass =
          reportedNumericalMaximumNeutronCoreMassSolar ∧
        ∀ candidate,
          framework.coldNeutronEquilibriumMassSupportedAt
              candidate framework.selectedCore .coldIdealNeutronGas →
            0 < framework.massInSolarUnitsValueAt candidate ∧
              framework.massInSolarUnitsValueAt candidate ≤
                reportedNumericalMaximumNeutronCoreMassSolar :=
  framework.numerical_mass_curve_retains_attained_universal_solar_mass_bound
    complete.2.2.1

theorem independent_routes_establish_complete_scoped_result
    (framework : Framework T)
    (equilibrium : framework.EstablishedRelativisticEquilibriumSystem)
    (family : framework.EstablishedColdNeutronEquilibriumFamily)
    (massCurve : framework.EstablishedEquilibriumMassCurve)
    (stability : framework.EstablishedStabilityClassification)
    (tolman : framework.EstablishedTolmanComparison)
    (scope : framework.EstablishedQualifiedStellarMatterConclusion) :
    framework.CompleteScopedResult :=
  ⟨equilibrium, family, massCurve, stability, tolman, scope⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesCore
      .relativisticColdNeutronCoreModel framework.selectedCore ∧
    framework.coreRepresentsWorld
      framework.selectedCore .selectedMassiveNeutronCore

def TheoryModelGroundedCompleteScopedResult
    (framework : Framework T) : Prop :=
  framework.CompleteScopedResult ∧ framework.TheoryModelGrounding

theorem complete_result_and_grounding_establish_grounded_assessment
    (framework : Framework T)
    (complete : framework.CompleteScopedResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.TheoryModelGroundedCompleteScopedResult :=
  ⟨complete, grounding⟩

/--
The source-native setup boundary for grounding the selected cold-neutron-core
mass-limit model. It retains the static spherical perfect-fluid GR setup and
the cold, nonradiating, noninteracting neutron matter assumptions. Deriving
the hydrostatic equations, calculating the Fermi equation of state, numerical
integration, the turning-point mass, high-density scope, and absence of static
solutions above the limit remain outputs.
-/
def SelectedColdNeutronEquilibriumSetup
    (framework : Framework T) : Prop :=
  framework.validity.validAt
      framework.selectedCore .generalStaticEquilibrium ∧
    framework.validity.validAt
        framework.selectedCore .coldIdealNeutronGas ∧
      framework.physicalCore framework.selectedCore ∧
        framework.neutronCoreAt
            framework.selectedCore .generalStaticEquilibrium ∧
          framework.generalRelativitySelectedAt
              framework.selectedCore .generalStaticEquilibrium ∧
            framework.staticAt
                framework.selectedCore framework.staticSphericalMetric
                  .generalStaticEquilibrium ∧
              framework.sphericallySymmetricAt
                  framework.staticSphericalMetric framework.selectedCore
                    .generalStaticEquilibrium ∧
                framework.noMassMotionAt
                    framework.coldNeutronMatter framework.selectedCore
                      .generalStaticEquilibrium ∧
                  framework.noTransverseStressAt
                      framework.perfectFluidStressEnergy framework.selectedCore
                        .generalStaticEquilibrium ∧
                    framework.isotropicPerfectFluidAt
                        framework.perfectFluidStressEnergy
                          framework.coldNeutronMatter framework.selectedCore
                            .generalStaticEquilibrium ∧
                      framework.cosmologicalConstantZeroAt
                          framework.selectedCore .generalStaticEquilibrium ∧
                        framework.noEnergyGenerationAt
                            framework.selectedCore .coldIdealNeutronGas ∧
                          framework.noRadiationAt
                              framework.selectedCore .coldIdealNeutronGas ∧
                            framework.coldDegenerateFermiGasAt
                                framework.coldNeutronMatter
                                  framework.selectedCore
                                    .coldIdealNeutronGas ∧
                              framework.thermalEnergyNeglectedAt
                                  framework.coldNeutronMatter
                                    framework.selectedCore
                                      .coldIdealNeutronGas ∧
                                framework.interparticleForcesNeglectedAt
                                    framework.coldNeutronMatter
                                      framework.selectedCore
                                        .coldIdealNeutronGas ∧
                                  framework.neutronRestMassSelectedAt
                                    framework.coldNeutronMatter
                                      framework.selectedCore
                                        .coldIdealNeutronGas

theorem established_equilibrium_family_exposes_selected_cold_neutron_setup
    (framework : Framework T)
    (family : framework.EstablishedColdNeutronEquilibriumFamily) :
    framework.SelectedColdNeutronEquilibriumSetup := by
  rcases family.1 with ⟨equilibrium, coldSetup⟩
  rcases equilibrium.1 with
    ⟨validGeneral, physical, neutronCore, relativity, static, spherical,
      noMotion, noTransverseStress, perfectFluid, zeroCosmologicalConstant⟩
  rcases coldSetup with
    ⟨validCold, noEnergy, noRadiation, coldFermi, thermalNeglected,
      forcesNeglected, neutronMass⟩
  exact
    ⟨validGeneral, validCold, physical, neutronCore, relativity, static,
      spherical, noMotion, noTransverseStress, perfectFluid,
      zeroCosmologicalConstant, noEnergy, noRadiation, coldFermi,
      thermalNeglected, forcesNeglected, neutronMass⟩

/-! ## Shared self-gravitating equilibrium mass-limit component -/

def selectedEquilibriumMassConstruction
    (framework : Framework T) : EquilibriumMassConstruction T where
  equilibriumEquations := framework.relativisticEquilibriumEquations
  surfaceBoundary := framework.surfaceBoundary
  centralParameter := framework.selectedCentralParameter
  equilibriumFamily := framework.equilibriumFamily

def selectedSelfGravitatingMassLimitContext
    (framework : Framework T) :
    SelfGravitatingMassLimitContext
      T.Core T.Matter T.Metric T.EquationOfState
        (EquilibriumMassConstruction T) T.Mass Regime where
  selectedBody := framework.selectedCore
  selectedMatter := framework.coldNeutronMatter
  selectedGravity := framework.staticSphericalMetric
  selectedEquationOfState := framework.coldNeutronEquationOfState
  selectedConstruction := framework.selectedEquilibriumMassConstruction
  selectedMassLimit := framework.limitingMass
  selectedRegime := .coldIdealNeutronGas
  validity := framework.validity
  physicalBody := framework.physicalCore
  coldDegeneracyPressureSupportAt := fun matter core regime =>
    matter = framework.coldNeutronMatter ∧
      core = framework.selectedCore ∧
        regime = .coldIdealNeutronGas ∧
          framework.noEnergyGenerationAt core regime ∧
            framework.noRadiationAt core regime ∧
              framework.coldDegenerateFermiGasAt matter core regime ∧
                framework.thermalEnergyNeglectedAt matter core regime ∧
                  framework.interparticleForcesNeglectedAt matter core regime
  gravityDescriptionSelectedAt := fun metric core regime =>
    metric = framework.staticSphericalMetric ∧
      core = framework.selectedCore ∧
        regime = .coldIdealNeutronGas ∧
          framework.generalRelativitySelectedAt
              core .generalStaticEquilibrium ∧
            framework.neutronCoreAt core .generalStaticEquilibrium ∧
              framework.staticAt
                  core metric .generalStaticEquilibrium ∧
                framework.sphericallySymmetricAt
                  metric core .generalStaticEquilibrium
  equationOfStateSelectedAt := fun equation matter core regime =>
    equation = framework.coldNeutronEquationOfState ∧
      matter = framework.coldNeutronMatter ∧
        core = framework.selectedCore ∧
          regime = .coldIdealNeutronGas ∧
            framework.coldDegenerateFermiGasAt matter core regime ∧
              framework.neutronRestMassSelectedAt matter core regime
  equilibriumConstructionSelectedAt :=
    fun construction metric equation core regime =>
      construction = framework.selectedEquilibriumMassConstruction ∧
        metric = framework.staticSphericalMetric ∧
          equation = framework.coldNeutronEquationOfState ∧
            core = framework.selectedCore ∧
              regime = .coldIdealNeutronGas ∧
                framework.noMassMotionAt
                    framework.coldNeutronMatter core
                      .generalStaticEquilibrium ∧
                  framework.noTransverseStressAt
                      framework.perfectFluidStressEnergy core
                        .generalStaticEquilibrium ∧
                    framework.isotropicPerfectFluidAt
                        framework.perfectFluidStressEnergy
                          framework.coldNeutronMatter core
                            .generalStaticEquilibrium ∧
                      framework.cosmologicalConstantZeroAt
                        core .generalStaticEquilibrium
  equationOfStateCalculatedAt := fun equation matter core regime =>
    equation = framework.coldNeutronEquationOfState ∧
      matter = framework.coldNeutronMatter ∧
        core = framework.selectedCore ∧
          regime = .coldIdealNeutronGas ∧
            framework.parametricFermiEquationOfStateCalculatedAt
                equation matter core regime ∧
              framework.energyDensityIncludesRestAndKineticEnergyAt
                equation matter core regime
  equilibriumMassCalculatedAt := fun construction mass core regime =>
    construction = framework.selectedEquilibriumMassConstruction ∧
      mass = framework.limitingMass ∧
        core = framework.selectedCore ∧
          regime = .coldIdealNeutronGas ∧
            framework.metricAndStressEnergyInsertedIntoEinsteinEquationsAt
                framework.staticSphericalMetric
                  framework.perfectFluidStressEnergy core
                    .generalStaticEquilibrium ∧
              framework.einsteinEquationsReduceToStaticSystemAt
                  framework.staticSphericalMetric
                    framework.perfectFluidStressEnergy
                      construction.equilibriumEquations core
                        .generalStaticEquilibrium ∧
                framework.hydrostaticPressureEquationCalculatedAt
                    construction.equilibriumEquations
                      framework.coldNeutronEquationOfState core
                        .generalStaticEquilibrium ∧
                  framework.zeroPressureDefinesBoundaryAt
                      construction.surfaceBoundary
                        framework.coldNeutronEquationOfState core
                          .generalStaticEquilibrium ∧
                    framework.exteriorVacuumIsSchwarzschildAt
                        framework.exteriorSchwarzschildMetric
                          construction.surfaceBoundary core
                            .generalStaticEquilibrium ∧
                      framework.interiorExteriorMatchedContinuouslyAt
                          framework.staticSphericalMetric
                            framework.exteriorSchwarzschildMetric
                              construction.surfaceBoundary core
                                .generalStaticEquilibrium ∧
                        framework.boundaryValueDeterminesDistantMassAt
                            construction.equilibriumEquations
                              construction.surfaceBoundary mass core
                                .generalStaticEquilibrium ∧
                          framework.equilibriumSystemRewrittenAsTwoFirstOrderEquationsAt
                              construction.equilibriumEquations
                                framework.coldNeutronEquationOfState core
                                  .generalStaticEquilibrium ∧
                            framework.regularCentralInitialConditionsRequiredAt
                                construction.centralParameter
                                  construction.equilibriumEquations core
                                    .generalStaticEquilibrium ∧
                              framework.numericalIntegrationRunsFromCenterToZeroPressureAt
                                  construction.centralParameter
                                    construction.equilibriumEquations
                                      construction.surfaceBoundary
                                        construction.equilibriumFamily core
                                          regime ∧
                                framework.massInitiallyIncreasesThenReachesMaximumAndDropsAt
                                  construction.equilibriumFamily mass core regime
  finiteEquilibriumMassLimitCalculatedAt := fun mass core regime =>
    mass = framework.limitingMass ∧
      core = framework.selectedCore ∧
        regime = .coldIdealNeutronGas ∧
          framework.maximumMassNumericallyAboutPointSevenSolarAt
            mass core regime
  maximumEquilibriumMassInterpretedAt := fun mass core regime =>
    mass = framework.limitingMass ∧
      core = framework.selectedCore ∧
        regime = .coldIdealNeutronGas ∧
          framework.noStaticEquilibriumAboveLimitAt mass core regime
  modelScopeRetainedAt := fun mass core regime =>
    mass = framework.limitingMass ∧
      core = framework.selectedCore ∧
        regime = .coldIdealNeutronGas ∧
          framework.highDensityFermiEquationOfStateUncertainAt
              framework.coldNeutronEquationOfState core
                .highDensityExtrapolation ∧
            ¬framework.blackHoleOrHorizonConclusionEstablishedAt core

def selectedSelfGravitatingMassLimitModel
    (framework : Framework T) :
    SelfGravitatingMassLimitModel
      T.Core T.Matter T.Metric T.EquationOfState
        (EquilibriumMassConstruction T) T.Mass Regime :=
  framework.selectedSelfGravitatingMassLimitContext
    |>.selectedModel

theorem self_gravitating_mass_limit_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.SelectedMassLimitSemanticsAt
        framework.selectedSelfGravitatingMassLimitModel :=
  rfl

theorem paper_inputs_make_shared_selected_equilibrium_limit_setup
    (framework : Framework T)
    (setup : framework.SelectedColdNeutronEquilibriumSetup) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.SelectedEquilibriumLimitSetupAt
        framework.selectedSelfGravitatingMassLimitModel := by
  rcases setup with
    ⟨_validGeneral, validCold, physical, neutronCore, relativity, static,
      spherical, noMotion, noTransverseStress, perfectFluid,
      zeroCosmologicalConstant, noEnergy, noRadiation, coldFermi,
      thermalNeglected, forcesNeglected, neutronMass⟩
  exact
    ⟨framework.self_gravitating_mass_limit_model_retains_paper_semantics,
      ⟨physical, validCold,
        ⟨rfl, rfl, rfl, noEnergy, noRadiation, coldFermi, thermalNeglected,
          forcesNeglected⟩,
        ⟨rfl, rfl, rfl, relativity, neutronCore, static, spherical⟩,
        ⟨rfl, rfl, rfl, rfl, coldFermi, neutronMass⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, noMotion, noTransverseStress, perfectFluid,
          zeroCosmologicalConstant⟩⟩⟩

def selectedSelfGravitatingMassLimitInterpretation
    (framework : Framework T) :
    SelfGravitatingMassLimitInterpretation
      Theory World T.Core T.Matter T.Metric T.EquationOfState
        (EquilibriumMassConstruction T) T.Mass Regime where
  theoryUsesMassLimitModel := fun theory model =>
    theory = .relativisticColdNeutronCoreModel ∧
      framework.theoryUsesCore theory model.body
  massLimitModelRepresentsWorld := fun model world =>
    world = .selectedMassiveNeutronCore ∧
      framework.coreRepresentsWorld model.body world
  theoryClaim := fun theory model claim =>
    theory = .relativisticColdNeutronCoreModel ∧
      (framework.selectedSelfGravitatingMassLimitContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedMassiveNeutronCore ∧
      (framework.selectedSelfGravitatingMassLimitContext
        |>.SharedClaimHoldsAt model claim)

theorem neutron_core_limit_makes_shared_mass_limit_route_applicable
    (framework : Framework T)
    (scope : framework.EstablishedQualifiedStellarMatterConclusion) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.EquilibriumMassLimitRouteApplicableAt
        framework.selectedSelfGravitatingMassLimitModel := by
  rcases scope with
    ⟨scopeSetup, _scopeAssessment, _range, uncertainty, _relaxedBound,
      _finiteBound, _nonstatic, _contraction, noHorizon⟩
  have massCurve : framework.EstablishedEquilibriumMassCurve := scopeSetup.1
  have family : framework.EstablishedColdNeutronEquilibriumFamily :=
    massCurve.1
  have equilibrium : framework.EstablishedRelativisticEquilibriumSystem :=
    family.1.1
  obtain ⟨inserted, equations, boundary, exterior, matching, distantMass, central⟩ :=
    equilibrium.2.1 equilibrium.1
  have selectedSetup :=
    framework.paper_inputs_make_shared_selected_equilibrium_limit_setup
      (framework
        |>.established_equilibrium_family_exposes_selected_cold_neutron_setup
          family)
  have calculation :
      framework.selectedSelfGravitatingMassLimitContext
        |>.EquilibriumLimitCalculationAt
          framework.selectedSelfGravitatingMassLimitModel := by
    intro _selectedSetup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, family.2.2.1, family.2.2.2.1⟩,
        ⟨rfl, rfl, rfl, rfl, inserted, equations, equilibrium.2.2.2.1,
          boundary, exterior, matching, distantMass, equilibrium.2.2.2.2.2.2, central,
          family.2.2.2.2.1, massCurve.2.2.1⟩,
        ⟨rfl, rfl, rfl, massCurve.2.2.2.2.2.2⟩,
        ⟨rfl, rfl, rfl, uncertainty, noHorizon⟩⟩
  have interpretationBridge :
      framework.selectedSelfGravitatingMassLimitContext
        |>.MaximumEquilibriumInterpretationBridgeAt
          framework.selectedSelfGravitatingMassLimitModel := by
    intro _setup _massCalculation _finiteLimit _scope
    exact ⟨rfl, rfl, rfl, massCurve.2.2.2.2.2.1⟩
  exact
    framework.selectedSelfGravitatingMassLimitContext
      |>.setup_calculation_and_interpretation_make_mass_limit_route_applicable
        selectedSetup.1 selectedSetup.2 calculation interpretationBridge

theorem neutron_core_route_establishes_shared_mass_limit
    (framework : Framework T)
    (scope : framework.EstablishedQualifiedStellarMatterConclusion) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.EstablishedSelfGravitatingEquilibriumMassLimitAt
        framework.selectedSelfGravitatingMassLimitModel :=
  framework.selectedSelfGravitatingMassLimitContext
    |>.applicable_route_establishes_self_gravitating_equilibrium_mass_limit
      (framework.neutron_core_limit_makes_shared_mass_limit_route_applicable
        scope)

/--
The cold-neutron equation of state, relativistic equilibrium family,
turning-point mass curve, retained high-density qualifications, and explicit
absence of static solutions above the selected limit directly realize the
shared structural explanation. No collapse trajectory, horizon, or universal
actual-matter bound is added.
-/
theorem neutron_core_limit_realizes_structural_mass_limit_explanation
    (framework : Framework T)
    (scope : framework.EstablishedQualifiedStellarMatterConclusion) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.RouteStructuralMassLimitExplanationAt
        framework.selectedSelfGravitatingMassLimitModel :=
  framework.selectedSelfGravitatingMassLimitContext
    |>.applicable_route_realizes_structural_mass_limit_explanation
      (framework.neutron_core_limit_makes_shared_mass_limit_route_applicable
        scope)

/--
Raw paper-local contracts realizing the Oppenheimer--Volkoff source token.
The relativistic equilibrium reduction precedes cold-neutron numerical
integration and the turning-point mass curve; stability, Tolman comparison,
and high-density qualifications enter the final static-limit assessment.
-/
def OppenheimerVolkoffMassLimitDerivationObtains
    (framework : Framework T) : OppenheimerVolkoffMassLimitDerivation -> Prop
  | .relativisticHydrostaticsColdNeutronNumericsTurningPointAndQualifiedLimit =>
      framework.RelativisticEquilibriumSetup ∧
        framework.RelativisticEquilibriumCalculation ∧
          framework.ColdNeutronIntegrationLocalSetup ∧
            framework.ColdNeutronIntegrationCalculation ∧
              framework.EquilibriumMassCurveCalculation ∧
                framework.EstablishedStabilityClassification ∧
                  framework.EstablishedTolmanComparison ∧
                    framework.StellarMatterScopeLocalSetup ∧
                      framework.StellarMatterScopeAssessment

/--
The Oppenheimer--Volkoff source stages make the shared mass-limit route
applicable without accepting a shared established or nonvacuous endpoint.
-/
theorem neutron_core_source_inputs_make_shared_mass_limit_route_applicable
    (framework : Framework T)
    (equilibriumSetup : framework.RelativisticEquilibriumSetup)
    (equilibriumCalculation : framework.RelativisticEquilibriumCalculation)
    (neutronSetup : framework.ColdNeutronIntegrationLocalSetup)
    (neutronCalculation : framework.ColdNeutronIntegrationCalculation)
    (massCurveCalculation : framework.EquilibriumMassCurveCalculation)
    (stability : framework.EstablishedStabilityClassification)
    (tolman : framework.EstablishedTolmanComparison)
    (scopeSetup : framework.StellarMatterScopeLocalSetup)
    (scopeAssessment : framework.StellarMatterScopeAssessment) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.EquilibriumMassLimitRouteApplicableAt
        framework.selectedSelfGravitatingMassLimitModel := by
  have equilibrium :=
    framework.einstein_equations_establish_relativistic_hydrostatic_system
      equilibriumSetup equilibriumCalculation
  have family :=
    framework.cold_neutron_equation_of_state_and_numerics_establish_equilibrium_family
      ⟨equilibrium, neutronSetup⟩ neutronCalculation
  have massCurve :=
    framework.numerical_family_establishes_mass_curve_and_static_limit
      family massCurveCalculation
  have scope :=
    framework.model_limit_and_caveats_yield_qualified_contraction_outlook
      ⟨massCurve, stability, tolman, scopeSetup⟩ scopeAssessment
  exact
    framework
      |>.neutron_core_limit_makes_shared_mass_limit_route_applicable scope

/--
The source-ordered relativistic-equilibrium, cold-neutron integration,
mass-curve, and qualified-scope stages realize the structural explanation
without accepting the packaged stellar-matter conclusion as a theorem premise.
The independently certified stability and Tolman-comparison branches enter
only where the paper's final scope assessment requires them.
-/
theorem neutron_core_source_inputs_realize_structural_mass_limit_explanation
    (framework : Framework T)
    (equilibriumSetup : framework.RelativisticEquilibriumSetup)
    (equilibriumCalculation : framework.RelativisticEquilibriumCalculation)
    (neutronSetup : framework.ColdNeutronIntegrationLocalSetup)
    (neutronCalculation : framework.ColdNeutronIntegrationCalculation)
    (massCurveCalculation : framework.EquilibriumMassCurveCalculation)
    (stability : framework.EstablishedStabilityClassification)
    (tolman : framework.EstablishedTolmanComparison)
    (scopeSetup : framework.StellarMatterScopeLocalSetup)
    (scopeAssessment : framework.StellarMatterScopeAssessment) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.RouteStructuralMassLimitExplanationAt
        framework.selectedSelfGravitatingMassLimitModel := by
  exact
    framework.selectedSelfGravitatingMassLimitContext
      |>.applicable_route_realizes_structural_mass_limit_explanation
        (framework
          |>.neutron_core_source_inputs_make_shared_mass_limit_route_applicable
            equilibriumSetup equilibriumCalculation neutronSetup
              neutronCalculation massCurveCalculation stability tolman
                scopeSetup scopeAssessment)

/--
The Oppenheimer--Volkoff relativistic hydrostatic and numerical turning-point
route realizes a source-sensitive explanation without identifying it with
Chandrasekhar's analytic index-three-polytrope derivation.

Primary-source anchors: journal pp. 375-376 for relativistic hydrostatics,
pp. 377-379 for the cold-neutron equation of state, numerical family, and
turning point, and pp. 379-381 for stability, Tolman comparison, and scope.
-/
theorem
    neutron_core_source_inputs_realize_source_structural_mass_limit_explanation
    (framework : Framework T)
    (equilibriumSetup : framework.RelativisticEquilibriumSetup)
    (equilibriumCalculation : framework.RelativisticEquilibriumCalculation)
    (neutronSetup : framework.ColdNeutronIntegrationLocalSetup)
    (neutronCalculation : framework.ColdNeutronIntegrationCalculation)
    (massCurveCalculation : framework.EquilibriumMassCurveCalculation)
    (stability : framework.EstablishedStabilityClassification)
    (tolman : framework.EstablishedTolmanComparison)
    (scopeSetup : framework.StellarMatterScopeLocalSetup)
    (scopeAssessment : framework.StellarMatterScopeAssessment) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.SourceStructuralMassLimitExplanationAt
        framework.selectedSelfGravitatingMassLimitModel
          .relativisticHydrostaticsColdNeutronNumericsTurningPointAndQualifiedLimit
            framework.OppenheimerVolkoffMassLimitDerivationObtains := by
  have route :=
    framework
      |>.neutron_core_source_inputs_make_shared_mass_limit_route_applicable
        equilibriumSetup equilibriumCalculation neutronSetup
          neutronCalculation massCurveCalculation stability tolman scopeSetup
            scopeAssessment
  exact
    framework.selectedSelfGravitatingMassLimitContext
      |>.source_derivation_and_applicable_route_realize_structural_mass_limit_explanation
        .relativisticHydrostaticsColdNeutronNumericsTurningPointAndQualifiedLimit
          framework.OppenheimerVolkoffMassLimitDerivationObtains
            ⟨equilibriumSetup, equilibriumCalculation, neutronSetup,
              neutronCalculation, massCurveCalculation, stability, tolman,
              scopeSetup, scopeAssessment⟩ route

/--
Journal pp. 377-381 realize the direct shared stopping point through the cold
neutron equation of state, numerical equilibrium family and turning-point mass
curve, finite static limit, retained high-density scope, and explicit absence
of static equilibria above the selected limit.
-/
theorem neutron_core_limit_exhibits_nonvacuous_shared_mass_limit
    (framework : Framework T)
    (scope : framework.EstablishedQualifiedStellarMatterConclusion) :
    framework.selectedSelfGravitatingMassLimitModel
      |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt :=
  framework.selectedSelfGravitatingMassLimitContext
    |>.established_mass_limit_exhibits_nonvacuous_self_gravitating_equilibrium_mass_limit
      (framework.neutron_core_route_establishes_shared_mass_limit scope)

theorem mass_limit_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (setup : framework.SelectedColdNeutronEquilibriumSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.TheoryModelGroundingAt
        framework.selectedSelfGravitatingMassLimitInterpretation
          .relativisticColdNeutronCoreModel .selectedMassiveNeutronCore
            framework.selectedSelfGravitatingMassLimitModel := by
  apply
    framework.selectedSelfGravitatingMassLimitContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedSelfGravitatingMassLimitInterpretation
  · exact framework.self_gravitating_mass_limit_model_retains_paper_semantics
  · exact
      framework.paper_inputs_make_shared_selected_equilibrium_limit_setup setup
  · exact ⟨rfl, grounding.1⟩
  · exact ⟨rfl, grounding.2⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem neutron_core_limit_establishes_grounded_shared_mass_limit
    (framework : Framework T)
    (scope : framework.EstablishedQualifiedStellarMatterConclusion)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.TheoryModelGroundedSelfGravitatingMassLimitAt
        framework.selectedSelfGravitatingMassLimitInterpretation
          .relativisticColdNeutronCoreModel .selectedMassiveNeutronCore
            framework.selectedSelfGravitatingMassLimitModel := by
  apply
    framework.selectedSelfGravitatingMassLimitContext
      |>.established_mass_limit_and_grounding_establish_grounded_result
        framework.selectedSelfGravitatingMassLimitInterpretation
  · exact framework.neutron_core_route_establishes_shared_mass_limit scope
  · exact framework.mass_limit_model_inputs_establish_theory_model_grounding
      (framework
        |>.established_equilibrium_family_exposes_selected_cold_neutron_setup
          scope.1.1.1)
      grounding

theorem grounded_neutron_core_limit_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedSelfGravitatingMassLimitContext
        |>.TheoryModelGroundedSelfGravitatingMassLimitAt
          framework.selectedSelfGravitatingMassLimitInterpretation
            .relativisticColdNeutronCoreModel .selectedMassiveNeutronCore
              framework.selectedSelfGravitatingMassLimitModel) :
    forall claim : SelfGravitatingMassLimitClaim,
      ((framework.selectedSelfGravitatingMassLimitContext
        |>.toTheoryModelContext
          framework.selectedSelfGravitatingMassLimitInterpretation)
        |>.theoryEntails
          (SelfGravitatingMassLimitContext.massLimitTheoryAt
            Theory.relativisticColdNeutronCoreModel
              framework.selectedSelfGravitatingMassLimitModel) claim ()) ∧
        ((framework.selectedSelfGravitatingMassLimitContext
          |>.toTheoryModelContext
            framework.selectedSelfGravitatingMassLimitInterpretation)
          |>.trueIn
            (SelfGravitatingMassLimitContext.massLimitWorldAt
              World.selectedMassiveNeutronCore
                framework.selectedSelfGravitatingMassLimitModel) claim ()) :=
  framework.selectedSelfGravitatingMassLimitContext
    |>.grounded_mass_limit_transfers_all_claims_to_theory_and_world
      framework.selectedSelfGravitatingMassLimitInterpretation grounded

namespace Countermodels

structure FirstOrderValueReport where
  radius : Real
  pressure : Real
  density : Real
  enclosedMass : Real
  enclosedMassDerivative : Real
  pressureDerivative : Real

def isRegularInteriorReport (report : FirstOrderValueReport) : Prop :=
  0 < report.radius ∧
    0 < report.pressure ∧
      2 * report.enclosedMass < report.radius

def satisfiesMassEquationNine (report : FirstOrderValueReport) : Prop :=
  report.enclosedMassDerivative =
    4 * Real.pi * report.density * report.radius ^ 2

def satisfiesPressureEquationTen (report : FirstOrderValueReport) : Prop :=
  report.pressureDerivative =
    -((report.pressure + report.density) /
        (report.radius * (report.radius - 2 * report.enclosedMass))) *
      (4 * Real.pi * report.pressure * report.radius ^ 3 +
        report.enclosedMass)

def satisfiesPressureEquationFive
    (report : FirstOrderValueReport) (metricPotentialDerivative : Real) :
    Prop :=
  report.pressureDerivative =
    -((report.pressure + report.density) / 2) *
      metricPotentialDerivative

def retainsEquationsFiveNineAndTen
    (report : FirstOrderValueReport) (metricPotentialDerivative : Real) :
    Prop :=
  satisfiesPressureEquationFive report metricPotentialDerivative ∧
    satisfiesMassEquationNine report ∧
      satisfiesPressureEquationTen report

def hasNamedRelativisticHydrostaticSystem
    (report : FirstOrderValueReport) : Prop :=
  isRegularInteriorReport report

def massEquationOnlyReport : FirstOrderValueReport where
  radius := 1
  pressure := 1
  density := 0
  enclosedMass := 0
  enclosedMassDerivative := 0
  pressureDerivative := 0

/--
A named relativistic hydrostatic system can still fail the printed
equations (5), (9), and (10). The reduced regular-interior report keeps the
value-level formulas visible instead of replacing them by a truth-status
field.
-/
theorem
    named_relativistic_hydrostatic_system_does_not_supply_equations_five_nine_and_ten :
    hasNamedRelativisticHydrostaticSystem massEquationOnlyReport ∧
      isRegularInteriorReport massEquationOnlyReport ∧
        ¬retainsEquationsFiveNineAndTen massEquationOnlyReport 1 := by
  constructor
  · norm_num [hasNamedRelativisticHydrostaticSystem,
      isRegularInteriorReport, massEquationOnlyReport]
  constructor
  · norm_num [isRegularInteriorReport, massEquationOnlyReport]
  · intro equations
    have equationFive := equations.1
    norm_num [satisfiesPressureEquationFive, massEquationOnlyReport] at equationFive

/--
The mass equation can hold at a regular positive-pressure point while the
pressure equation fails, so equations (9) and (10) remain a coupled system.
-/
theorem mass_equation_nine_does_not_supply_pressure_equation_ten :
    isRegularInteriorReport massEquationOnlyReport ∧
      satisfiesMassEquationNine massEquationOnlyReport ∧
        ¬satisfiesPressureEquationTen massEquationOnlyReport := by
  constructor
  · norm_num [isRegularInteriorReport, massEquationOnlyReport]
  constructor
  · norm_num [satisfiesMassEquationNine, massEquationOnlyReport]
  · intro pressure
    norm_num [satisfiesPressureEquationTen, massEquationOnlyReport] at pressure

structure StaticSphericalHydrostaticReadout where
  metricTimeVariation : Real
  angularPressureVariation : Real
  metricPotentialDerivative : Real
  firstOrderValues : FirstOrderValueReport

def staticAndSpherical
    (readout : StaticSphericalHydrostaticReadout) : Prop :=
  readout.metricTimeVariation = 0 ∧
    readout.angularPressureVariation = 0 ∧
      isRegularInteriorReport readout.firstOrderValues

def relativisticHydrostaticEquationCalculated
    (readout : StaticSphericalHydrostaticReadout) : Prop :=
  retainsEquationsFiveNineAndTen readout.firstOrderValues
    readout.metricPotentialDerivative

def staticSphericalWithoutHydrostatics :
    StaticSphericalHydrostaticReadout where
  metricTimeVariation := 0
  angularPressureVariation := 0
  metricPotentialDerivative := 1
  firstOrderValues := massEquationOnlyReport

theorem static_spherical_labels_do_not_supply_relativistic_equilibrium_equations :
    staticAndSpherical staticSphericalWithoutHydrostatics ∧
      ¬relativisticHydrostaticEquationCalculated
        staticSphericalWithoutHydrostatics := by
  constructor
  · norm_num [staticAndSpherical, staticSphericalWithoutHydrostatics,
      isRegularInteriorReport, massEquationOnlyReport]
  · exact
      named_relativistic_hydrostatic_system_does_not_supply_equations_five_nine_and_ten.2.2

structure ColdNeutronMassCurveReadout where
  fermiParameter : Real
  equationOfStateScale : Real
  density : Real
  pressure : Real
  lowCentralParameterMass : Real
  turningPointMass : Real
  highCentralParameterMass : Real

def coldFermiEquationOfState
    (readout : ColdNeutronMassCurveReadout) : Prop :=
  0 ≤ readout.fermiParameter ∧
    0 < readout.equationOfStateScale ∧
      readout.density =
        readout.equationOfStateScale *
          (Real.sinh readout.fermiParameter - readout.fermiParameter) ∧
        readout.pressure =
          readout.equationOfStateScale / 3 *
            (Real.sinh readout.fermiParameter -
              8 * Real.sinh (readout.fermiParameter / 2) +
                3 * readout.fermiParameter)

def maximumMassCurveCalculated
    (readout : ColdNeutronMassCurveReadout) : Prop :=
  0 < readout.lowCentralParameterMass ∧
    readout.lowCentralParameterMass < readout.turningPointMass ∧
      readout.highCentralParameterMass < readout.turningPointMass ∧
        readout.turningPointMass = (7 / 10 : Real)

noncomputable def coldFermiEquationWithoutMassCurve :
    ColdNeutronMassCurveReadout where
  fermiParameter := 0
  equationOfStateScale := 1
  density := 0
  pressure := 0
  lowCentralParameterMass := 1 / 2
  turningPointMass := 7 / 10
  highCentralParameterMass := 7 / 10

theorem cold_neutron_equation_of_state_does_not_supply_mass_curve :
    coldFermiEquationOfState coldFermiEquationWithoutMassCurve ∧
      ¬maximumMassCurveCalculated coldFermiEquationWithoutMassCurve := by
  constructor
  · norm_num [coldFermiEquationOfState, coldFermiEquationWithoutMassCurve]
  · norm_num [maximumMassCurveCalculated,
      coldFermiEquationWithoutMassCurve]

/-- Reporting a supported Table I mass does not itself bound a model family. -/
structure SupportedColdNeutronMassFamilyReadout where
  reportedMaximumMassSolar : Real
  supportedMassSolarAt : Fin 2 -> Real
  supportedAt : Fin 2 -> Prop

def reportedSelectedNeutronCoreMassIsSupported
    (readout : SupportedColdNeutronMassFamilyReadout) : Prop :=
  readout.reportedMaximumMassSolar =
      reportedNumericalMaximumNeutronCoreMassSolar ∧
    readout.supportedAt 0 ∧
      readout.supportedMassSolarAt 0 = readout.reportedMaximumMassSolar

def boundsEverySupportedColdNeutronMass
    (readout : SupportedColdNeutronMassFamilyReadout) : Prop :=
  ∀ candidate,
    readout.supportedAt candidate →
      readout.supportedMassSolarAt candidate ≤
        readout.reportedMaximumMassSolar

noncomputable def supportedReportedNeutronMassWithHeavierEquilibrium :
    SupportedColdNeutronMassFamilyReadout where
  reportedMaximumMassSolar := reportedNumericalMaximumNeutronCoreMassSolar
  supportedMassSolarAt := fun candidate =>
    if candidate = 0 then
      reportedNumericalMaximumNeutronCoreMassSolar
    else
      (4 : Real) / 5
  supportedAt := fun _ => True

theorem reported_supported_neutron_mass_does_not_bound_every_equilibrium :
    reportedSelectedNeutronCoreMassIsSupported
        supportedReportedNeutronMassWithHeavierEquilibrium ∧
      ¬boundsEverySupportedColdNeutronMass
        supportedReportedNeutronMassWithHeavierEquilibrium := by
  constructor
  · simp [reportedSelectedNeutronCoreMassIsSupported,
      supportedReportedNeutronMassWithHeavierEquilibrium]
  · intro bound
    have heavier := bound (1 : Fin 2) (by trivial)
    norm_num [supportedReportedNeutronMassWithHeavierEquilibrium,
      reportedNumericalMaximumNeutronCoreMassSolar] at heavier

structure TurningPointStabilityReadout where
  lowCentralParameterMass : Real
  turningPointMass : Real
  highCentralParameterMass : Real
  condensedFreeEnergySlope : Real
  condensedFreeEnergyCurvature : Real

def liesBeyondMassTurningPoint
    (readout : TurningPointStabilityReadout) : Prop :=
  0 < readout.lowCentralParameterMass ∧
    readout.lowCentralParameterMass < readout.turningPointMass ∧
      readout.highCentralParameterMass < readout.turningPointMass

def establishedUnstable
    (readout : TurningPointStabilityReadout) : Prop :=
  readout.condensedFreeEnergySlope = 0 ∧
    readout.condensedFreeEnergyCurvature ≤ 0

noncomputable def turningPointWithoutStabilityClassification :
    TurningPointStabilityReadout where
  lowCentralParameterMass := 1 / 2
  turningPointMass := 7 / 10
  highCentralParameterMass := 3 / 5
  condensedFreeEnergySlope := 0
  condensedFreeEnergyCurvature := 1

theorem mass_turning_point_does_not_supply_free_energy_stability_classification :
    liesBeyondMassTurningPoint turningPointWithoutStabilityClassification ∧
      ¬establishedUnstable turningPointWithoutStabilityClassification := by
  constructor
  · norm_num [liesBeyondMassTurningPoint,
      turningPointWithoutStabilityClassification]
  · norm_num [establishedUnstable,
      turningPointWithoutStabilityClassification]

structure FreeEnergyContinuityReadout where
  quasiNewtonianCurvature : Real
  condensedCurvature : Real
  leftLimitingFreeEnergy : Real
  freeEnergyAtCentralParameter : Real
  rightLimitingFreeEnergy : Real

def quasiNewtonianStableLabel
    (readout : FreeEnergyContinuityReadout) : Prop :=
  0 < readout.quasiNewtonianCurvature

def condensedUnstableLabel
    (readout : FreeEnergyContinuityReadout) : Prop :=
  readout.condensedCurvature ≤ 0

def fixedParticleNumberCurveContinuousAtJoin
    (readout : FreeEnergyContinuityReadout) : Prop :=
  readout.leftLimitingFreeEnergy =
      readout.freeEnergyAtCentralParameter ∧
    readout.freeEnergyAtCentralParameter =
      readout.rightLimitingFreeEnergy

def stableAndUnstableBranchesWithFreeEnergyJump :
    FreeEnergyContinuityReadout where
  quasiNewtonianCurvature := 1
  condensedCurvature := -1
  leftLimitingFreeEnergy := 0
  freeEnergyAtCentralParameter := 1
  rightLimitingFreeEnergy := 1

theorem
    stable_and_unstable_branch_labels_do_not_supply_continuous_free_energy_curve :
    quasiNewtonianStableLabel
        stableAndUnstableBranchesWithFreeEnergyJump ∧
      condensedUnstableLabel
          stableAndUnstableBranchesWithFreeEnergyJump ∧
        ¬fixedParticleNumberCurveContinuousAtJoin
          stableAndUnstableBranchesWithFreeEnergyJump := by
  norm_num [quasiNewtonianStableLabel, condensedUnstableLabel,
    fixedParticleNumberCurveContinuousAtJoin,
    stableAndUnstableBranchesWithFreeEnergyJump]

structure HighDensityEquationScopeReadout where
  density : Real
  idealFermiPressure : Real
  correctedMatterPressure : Real
  idealMassLimitInSolarUnits : Real
  correctedMassLimitInSolarUnits : Real

def modelMassLimit (readout : HighDensityEquationScopeReadout) : Prop :=
  0 < readout.density ∧
    0 < readout.idealFermiPressure ∧
      readout.idealMassLimitInSolarUnits = (7 / 10 : Real)

def universalActualMatterLimit
    (readout : HighDensityEquationScopeReadout) : Prop :=
  readout.correctedMatterPressure = readout.idealFermiPressure ∧
    readout.correctedMassLimitInSolarUnits =
      readout.idealMassLimitInSolarUnits

noncomputable def idealFermiLimitWithRepulsiveCorrection :
    HighDensityEquationScopeReadout where
  density := 1
  idealFermiPressure := 1
  correctedMatterPressure := 2
  idealMassLimitInSolarUnits := 7 / 10
  correctedMassLimitInSolarUnits := 5

theorem ideal_fermi_mass_limit_is_not_a_universal_actual_matter_limit :
    modelMassLimit idealFermiLimitWithRepulsiveCorrection ∧
      ¬universalActualMatterLimit
        idealFermiLimitWithRepulsiveCorrection := by
  constructor
  · norm_num [modelMassLimit, idealFermiLimitWithRepulsiveCorrection]
  · norm_num [universalActualMatterLimit,
      idealFermiLimitWithRepulsiveCorrection]

structure NonstaticEvolutionReadout where
  totalMassInSolarUnits : Real
  staticMassLimitInSolarUnits : Real
  radiusInGeometrizedUnits : Real
  enclosedMassInGeometrizedUnits : Real
  observationTime : Real
  contractionTimeBound : Real

def lacksStaticEquilibrium (readout : NonstaticEvolutionReadout) : Prop :=
  readout.staticMassLimitInSolarUnits < readout.totalMassInSolarUnits ∧
    0 < readout.radiusInGeometrizedUnits ∧
      0 < readout.enclosedMassInGeometrizedUnits

def establishesHorizonOrFiniteTimeCollapse
    (readout : NonstaticEvolutionReadout) : Prop :=
  readout.radiusInGeometrizedUnits ≤
      2 * readout.enclosedMassInGeometrizedUnits ∨
    (0 ≤ readout.contractionTimeBound ∧
      readout.contractionTimeBound ≤ readout.observationTime)

noncomputable def noStaticSolutionWithoutHorizonOrFiniteTimeCollapse :
    NonstaticEvolutionReadout where
  totalMassInSolarUnits := 1
  staticMassLimitInSolarUnits := 7 / 10
  radiusInGeometrizedUnits := 3
  enclosedMassInGeometrizedUnits := 1
  observationTime := 1
  contractionTimeBound := 2

theorem no_static_equilibrium_does_not_prove_horizon_or_finite_time_collapse :
    lacksStaticEquilibrium
        noStaticSolutionWithoutHorizonOrFiniteTimeCollapse ∧
      ¬establishesHorizonOrFiniteTimeCollapse
        noStaticSolutionWithoutHorizonOrFiniteTimeCollapse := by
  norm_num [lacksStaticEquilibrium,
    establishesHorizonOrFiniteTimeCollapse,
    noStaticSolutionWithoutHorizonOrFiniteTimeCollapse]

structure NeutronCoreGroundingReadout where
  modelMassLimitInSolarUnits : Real
  worldMassLimitInSolarUnits : Real
  modelCentralDensity : Real
  worldCentralDensity : Real
  nuclearDensity : Real

def technicalRoutesComplete (readout : NeutronCoreGroundingReadout) : Prop :=
  readout.modelMassLimitInSolarUnits = (7 / 10 : Real) ∧
    readout.nuclearDensity < readout.modelCentralDensity

def theoryWorldGrounded (readout : NeutronCoreGroundingReadout) : Prop :=
  readout.worldMassLimitInSolarUnits =
      readout.modelMassLimitInSolarUnits ∧
    readout.worldCentralDensity = readout.modelCentralDensity

noncomputable def technicalNeutronCoreWithoutWorldGrounding :
    NeutronCoreGroundingReadout where
  modelMassLimitInSolarUnits := 7 / 10
  worldMassLimitInSolarUnits := 5
  modelCentralDensity := 3
  worldCentralDensity := 1
  nuclearDensity := 2

theorem completed_technical_routes_do_not_supply_theory_model_grounding :
    technicalRoutesComplete technicalNeutronCoreWithoutWorldGrounding ∧
      ¬theoryWorldGrounded technicalNeutronCoreWithoutWorldGrounding := by
  norm_num [technicalRoutesComplete, theoryWorldGrounded,
    technicalNeutronCoreWithoutWorldGrounding]

end Countermodels

end Framework

end PhysicsLogic.Papers.OppenheimerVolkoff1939
