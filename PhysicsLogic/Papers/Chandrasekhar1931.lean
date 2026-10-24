import PhysicsLogic.Framework.SelfGravitatingEquilibriumMassLimit
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Chandrasekhar 1931

This module parses S. Chandrasekhar's two-page paper, *The Maximum Mass of
Ideal White Dwarfs*. The Fermi-pressure, composition, polytropic, and
numerical calculations remain explicit proposition-valued hypotheses. Lean
checks the route from those outputs to the paper's model-scoped upper-limit
interpretation without identifying that interpretation with the calculation.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Chandrasekhar1931

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uStar uMatter uGravity uEquationOfState uPolytrope uDensityFormula
  uPressureFormula uMassFormula uMass uComparisonModel

inductive Regime where
  | nonrelativisticDegeneracy
  | extremeRelativisticDegeneracy
deriving DecidableEq, Repr

inductive Theory where
  | idealWhiteDwarfModel
deriving DecidableEq, Repr

inductive World where
  | selectedIdealWhiteDwarf
deriving DecidableEq, Repr

/-- Chandrasekhar's analytic ideal-white-dwarf mass-limit derivation. -/
inductive ChandrasekharMassLimitDerivation where
  | relativisticElectronDegeneracyIndexThreePolytropeAndIdealLimit
deriving DecidableEq, Repr

structure ChandrasekharTypes where
  Star : Type uStar
  Matter : Type uMatter
  GravityDescription : Type uGravity
  EquationOfState : Type uEquationOfState
  PolytropicModel : Type uPolytrope
  DensityFormula : Type uDensityFormula
  PressureFormula : Type uPressureFormula
  MassFormula : Type uMassFormula
  Mass : Type uMass
  ComparisonModel : Type uComparisonModel

namespace Framework

/-- Journal p. 82, equation (4): a numerical report, not an exact physical coefficient.
Declare source data before diagnostics so generated numeral helpers are source-owned. -/
def reportedEquationOfStateCoefficient : Real :=
  (3619 : Real) / 1000 * (10 : Real) ^ 14

end Framework

/-! Eddington 1926, pp. 79-83, is the mathematical input cited immediately
before Chandrasekhar's equation (5). Potential is zero at the surface and
positive inside. The normalized profile and its derivatives are functions,
not independently assigned mass or slope values. -/
namespace PolytropicMass

structure Profile where
  potential : Real -> Real
  surface : Real

namespace Profile

def enclosedMass (profile : Profile) (coordinate : Real) : Real :=
  -coordinate ^ 2 * deriv profile.potential coordinate

def massCoefficient (profile : Profile) : Real :=
  profile.enclosedMass profile.surface

def NormalizedSurfaceAt (profile : Profile) : Prop :=
  0 < profile.surface ∧ profile.potential 0 = 1 ∧
    HasDerivAt profile.potential 0 0 ∧ profile.potential profile.surface = 0 ∧
    DifferentiableAt Real profile.potential profile.surface ∧
    deriv profile.potential profile.surface < 0 ∧
    ∀ coordinate, 0 < coordinate -> coordinate < profile.surface ->
      0 < profile.potential coordinate

def IndexThreeEquationAt (profile : Profile) : Prop :=
  ∀ coordinate, 0 < coordinate -> coordinate < profile.surface ->
    DifferentiableAt Real profile.potential coordinate ∧
      DifferentiableAt Real (deriv profile.potential) coordinate ∧
      deriv (deriv profile.potential) coordinate +
        (2 / coordinate) * deriv profile.potential coordinate +
          profile.potential coordinate ^ 3 = 0

theorem normalized_surface_has_positive_mass_coefficient (profile : Profile)
    (surface : profile.NormalizedSurfaceAt) : 0 < profile.massCoefficient := by
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_pos surface.1)) surface.2.2.2.2.2.1

theorem central_enclosed_mass_is_zero (profile : Profile) : profile.enclosedMass 0 = 0 := by
  simp [enclosedMass]

/-- The actual Lane-Emden equation supplies the local mass-density balance. -/
theorem index_three_equation_derives_enclosed_mass_balance (profile : Profile)
    (equation : profile.IndexThreeEquationAt) (coordinate : Real)
    (positive : 0 < coordinate) (interior : coordinate < profile.surface) :
    HasDerivAt profile.enclosedMass
      (coordinate ^ 2 * profile.potential coordinate ^ 3) coordinate := by
  obtain ⟨_first, second, ode⟩ := equation coordinate positive interior
  have derivative := (((hasDerivAt_id coordinate).pow 2).neg.mul second.hasDerivAt)
  change HasDerivAt (fun x : Real => -x ^ 2 * deriv profile.potential x) _ _ at derivative
  convert derivative using 1
  dsimp
  have relation := congrArg (fun value : Real => coordinate ^ 2 * value) ode
  have cancel : coordinate ^ 2 * (2 / coordinate) = 2 * coordinate := by
    field_simp
  simp only [mul_add, ← mul_assoc, cancel, mul_zero] at relation
  nlinarith only [relation]

end Profile

/-- This model is specifically the n=3 branch, not a generic stellar EOS. -/
structure IndexThreeModel where
  profile : Profile
  gravitationalConstant : Real
  pressureCoefficient : Real

namespace IndexThreeModel

def ParameterDomainAt (model : IndexThreeModel) : Prop :=
  0 < model.gravitationalConstant ∧ 0 < model.pressureCoefficient

def PhysicalPolytropeAt (model : IndexThreeModel) : Prop :=
  model.ParameterDomainAt ∧ model.profile.NormalizedSurfaceAt ∧
    model.profile.IndexThreeEquationAt

/-- Eddington (55.6) at n=3, with the positive length-scale branch. -/
def alpha (model : IndexThreeModel) : Real :=
  Real.sqrt (4 * Real.pi * model.gravitationalConstant / (4 * model.pressureCoefficient) ^ 3)

def lengthScale (model : IndexThreeModel) (centralPotential : Real) : Real :=
  1 / (model.alpha * centralPotential)

def radius (model : IndexThreeModel) (centralPotential : Real) : Real :=
  model.lengthScale centralPotential * model.profile.surface

def potential (model : IndexThreeModel) (centralPotential coordinate : Real) : Real :=
  centralPotential * model.profile.potential (coordinate / model.lengthScale centralPotential)

/-- Eddington (55.41), in the same Newtonian mass-density units as the EOS. -/
def massDensity (model : IndexThreeModel) (centralPotential coordinate : Real) : Real :=
  (model.potential centralPotential coordinate / (4 * model.pressureCoefficient)) ^ 3

/-- Eddington (55.42); the potential is measured from the stellar surface. -/
def pressure (model : IndexThreeModel) (centralPotential coordinate : Real) : Real :=
  model.massDensity centralPotential coordinate * model.potential centralPotential coordinate / 4

def massAtRadius (model : IndexThreeModel) (centralPotential coordinate : Real) : Real :=
  -(coordinate ^ 2 / model.gravitationalConstant) *
    deriv (model.potential centralPotential) coordinate

/-- Here the gravitational source is Newtonian mass density, not relativistic energy density. -/
def radialMassProfile (model : IndexThreeModel) (centralPotential : Real) : SphericalMassProfile where
  enclosedMass := model.massAtRadius centralPotential
  gravitationalSourceDensity := model.massDensity centralPotential

def surfaceMass (model : IndexThreeModel) (centralPotential : Real) : Real :=
  model.massAtRadius centralPotential (model.radius centralPotential)

def uniqueMass (model : IndexThreeModel) : Real :=
  model.profile.massCoefficient / (model.gravitationalConstant * model.alpha)

/-- Actual interior fields, not independent density or derivative reports. -/
def RadialEquilibriumAt (model : IndexThreeModel) (centralPotential : Real) : Prop :=
  ∀ coordinate : Real, 0 < coordinate -> coordinate < model.radius centralPotential ->
    0 < model.massDensity centralPotential coordinate ∧
      0 < model.pressure centralPotential coordinate ∧
      model.pressure centralPotential coordinate = model.pressureCoefficient *
        (model.massDensity centralPotential coordinate) ^ (4 / 3 : Real) ∧
      (model.radialMassProfile centralPotential).NonvacuousMassGrowthAt coordinate ∧
      HasDerivAt (model.pressure centralPotential)
        (-(model.gravitationalConstant * model.massAtRadius centralPotential coordinate *
          model.massDensity centralPotential coordinate) / coordinate ^ 2) coordinate

/-- The printed relation before equation (5), with its positive physical root. -/
def PrintedMassRelationAt (model : IndexThreeModel) (mass : Real) : Prop :=
  0 < mass ∧
    (model.gravitationalConstant * mass / model.profile.massCoefficient) ^ 2 =
      (4 * model.pressureCoefficient) ^ 3 / (4 * Real.pi * model.gravitationalConstant)

theorem alpha_is_positive (model : IndexThreeModel) (domain : model.ParameterDomainAt) :
    0 < model.alpha := by
  apply Real.sqrt_pos.mpr
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) domain.1)
    (pow_pos (mul_pos (by norm_num) domain.2) _)

theorem alpha_squared (model : IndexThreeModel) (domain : model.ParameterDomainAt) :
    model.alpha ^ 2 =
      4 * Real.pi * model.gravitationalConstant / (4 * model.pressureCoefficient) ^ 3 := by
  apply Real.sq_sqrt
  exact le_of_lt (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) domain.1)
    (pow_pos (mul_pos (by norm_num) domain.2) _))

theorem length_scale_is_positive (model : IndexThreeModel) (domain : model.ParameterDomainAt)
    (centralPotential : Real) (positive : 0 < centralPotential) :
    0 < model.lengthScale centralPotential :=
  one_div_pos.mpr (mul_pos (model.alpha_is_positive domain) positive)

theorem radius_is_positive (model : IndexThreeModel) (domain : model.ParameterDomainAt)
    (surface : model.profile.NormalizedSurfaceAt) (centralPotential : Real)
    (positive : 0 < centralPotential) : 0 < model.radius centralPotential :=
  mul_pos (model.length_scale_is_positive domain centralPotential positive) surface.1

theorem physical_radius_selects_profile_interior (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (centralPotential : Real) (positive : 0 < centralPotential)
    (coordinate : Real) (radialPositive : 0 < coordinate)
    (interior : coordinate < model.radius centralPotential) :
    0 < coordinate / model.lengthScale centralPotential ∧
      coordinate / model.lengthScale centralPotential < model.profile.surface := by
  have scale := model.length_scale_is_positive domain centralPotential positive
  exact ⟨div_pos radialPositive scale,
    (div_lt_iff₀ scale).mpr (by simpa only [radius, mul_comm] using interior)⟩

theorem interior_potential_and_density_are_positive (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (surface : model.profile.NormalizedSurfaceAt)
    (centralPotential : Real) (positive : 0 < centralPotential)
    (coordinate : Real) (radialPositive : 0 < coordinate)
    (interior : coordinate < model.radius centralPotential) :
    0 < model.potential centralPotential coordinate ∧
      0 < model.massDensity centralPotential coordinate ∧
      0 < model.pressure centralPotential coordinate := by
  obtain ⟨scaledPositive, scaledInterior⟩ :=
    model.physical_radius_selects_profile_interior domain centralPotential positive
      coordinate radialPositive interior
  have potentialPositive : 0 < model.potential centralPotential coordinate :=
    mul_pos positive (surface.2.2.2.2.2.2 _ scaledPositive scaledInterior)
  have densityPositive : 0 < model.massDensity centralPotential coordinate :=
    pow_pos (div_pos potentialPositive (mul_pos (by norm_num) domain.2)) _
  exact ⟨potentialPositive, densityPositive,
    div_pos (mul_pos densityPositive potentialPositive) (by norm_num)⟩

/-- The density and pressure reconstructed from the potential obey the same four-thirds EOS. -/
theorem reconstructed_fields_satisfy_four_thirds_eos (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (centralPotential coordinate : Real)
    (positive : 0 < model.potential centralPotential coordinate) :
    model.pressure centralPotential coordinate = model.pressureCoefficient *
      (model.massDensity centralPotential coordinate) ^ (4 / 3 : Real) := by
  have baseNonnegative : 0 ≤ model.potential centralPotential coordinate /
      (4 * model.pressureCoefficient) :=
    le_of_lt (div_pos positive (mul_pos (by norm_num) domain.2))
  have power : ((model.potential centralPotential coordinate /
      (4 * model.pressureCoefficient)) ^ 3) ^ (4 / 3 : Real) =
      (model.potential centralPotential coordinate / (4 * model.pressureCoefficient)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul baseNonnegative]
    norm_num
    exact Real.rpow_natCast _ 4
  dsimp [pressure, massDensity]
  rw [power]
  field_simp [ne_of_gt domain.2]

theorem scaled_potential_has_actual_derivative (model : IndexThreeModel)
    (centralPotential coordinate : Real)
    (differentiable : DifferentiableAt Real model.profile.potential
      (coordinate / model.lengthScale centralPotential)) :
    HasDerivAt (model.potential centralPotential)
      (centralPotential * deriv model.profile.potential
        (coordinate / model.lengthScale centralPotential) /
          model.lengthScale centralPotential) coordinate := by
  have derivative := (differentiable.hasDerivAt.comp coordinate
    ((hasDerivAt_id coordinate).div_const (model.lengthScale centralPotential))).const_mul
      centralPotential
  simpa [potential, mul_div_assoc] using derivative

/-- Rescaling also identifies the total derivative functions, before using the ODE. -/
theorem scaled_potential_derivative (model : IndexThreeModel)
    (centralPotential coordinate : Real) :
    deriv (model.potential centralPotential) coordinate =
      centralPotential * deriv model.profile.potential
        (coordinate / model.lengthScale centralPotential) / model.lengthScale centralPotential := by
  have scaled := deriv_comp_mul_left (model.lengthScale centralPotential)⁻¹
    model.profile.potential coordinate
  calc
    deriv (model.potential centralPotential) coordinate = centralPotential *
        deriv (fun radius => model.profile.potential
          (radius / model.lengthScale centralPotential)) coordinate :=
      deriv_const_mul_field (v := fun radius : Real => model.profile.potential
        (radius / model.lengthScale centralPotential)) (x := coordinate) centralPotential
    _ = _ := by
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        congrArg (fun value : Real => centralPotential * value) scaled

/-- Eddington's dimensionless enclosed mass is the actual physical mass after rescaling. -/
theorem actual_radial_mass_is_rescaled_profile_mass (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (centralPotential : Real) (positive : 0 < centralPotential)
    (coordinate : Real) :
    model.massAtRadius centralPotential coordinate =
      model.profile.enclosedMass (coordinate / model.lengthScale centralPotential) /
        (model.gravitationalConstant * model.alpha) := by
  rw [massAtRadius, model.scaled_potential_derivative]
  unfold Profile.enclosedMass lengthScale
  field_simp [ne_of_gt domain.1, ne_of_gt (model.alpha_is_positive domain), ne_of_gt positive]

/-- The Lane-Emden equation supplies physical dM/dr, not just a dimensionless report. -/
theorem index_three_equation_derives_physical_mass_balance (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (equation : model.profile.IndexThreeEquationAt)
    (centralPotential : Real) (positive : 0 < centralPotential)
    (coordinate : Real) (radialPositive : 0 < coordinate)
    (interior : coordinate < model.radius centralPotential) :
    HasDerivAt (model.massAtRadius centralPotential)
      (4 * Real.pi * coordinate ^ 2 * model.massDensity centralPotential coordinate) coordinate := by
  obtain ⟨scaledPositive, scaledInterior⟩ :=
    model.physical_radius_selects_profile_interior domain centralPotential positive
      coordinate radialPositive interior
  have derivative := ((model.profile.index_three_equation_derives_enclosed_mass_balance
    equation _ scaledPositive scaledInterior).comp coordinate
      ((hasDerivAt_id coordinate).div_const (model.lengthScale centralPotential))).div_const
        (model.gravitationalConstant * model.alpha)
  have massFunction : model.massAtRadius centralPotential = fun radius =>
      model.profile.enclosedMass (radius / model.lengthScale centralPotential) /
        (model.gravitationalConstant * model.alpha) :=
    funext (model.actual_radial_mass_is_rescaled_profile_mass domain centralPotential positive)
  rw [massFunction]
  convert derivative using 1
  dsimp [massDensity, potential]
  have scale : model.alpha ^ 2 =
      4 * Real.pi * model.gravitationalConstant / (4 * model.pressureCoefficient) ^ 3 :=
    model.alpha_squared domain
  simp only [lengthScale, div_eq_mul_inv]
  field_simp [ne_of_gt domain.1, ne_of_gt domain.2,
    ne_of_gt (model.alpha_is_positive domain), ne_of_gt positive] at scale ⊢
  rw [scale]

/-- Eddington (54.4), derived from the same potential and EOS fields. -/
theorem reconstructed_pressure_has_potential_gradient (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (centralPotential coordinate : Real)
    (differentiable : DifferentiableAt Real (model.potential centralPotential) coordinate) :
    HasDerivAt (model.pressure centralPotential)
      (model.massDensity centralPotential coordinate *
        deriv (model.potential centralPotential) coordinate) coordinate := by
  have derivative := ((((differentiable.hasDerivAt.div_const
    (4 * model.pressureCoefficient)).pow 3).mul differentiable.hasDerivAt).div_const 4)
  convert derivative using 1
  dsimp [massDensity]
  field_simp [ne_of_gt domain.2]
  ring

/-- The Newtonian pressure law uses the mass already defined by the gravitational field. -/
theorem reconstructed_pressure_satisfies_hydrostatic_balance (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (centralPotential coordinate : Real)
    (radialPositive : 0 < coordinate)
    (differentiable : DifferentiableAt Real (model.potential centralPotential) coordinate) :
    HasDerivAt (model.pressure centralPotential)
      (-(model.gravitationalConstant * model.massAtRadius centralPotential coordinate *
        model.massDensity centralPotential coordinate) / coordinate ^ 2) coordinate := by
  convert model.reconstructed_pressure_has_potential_gradient
    domain centralPotential coordinate differentiable using 1
  unfold massAtRadius
  field_simp [ne_of_gt domain.1, ne_of_gt radialPositive]

theorem physical_polytrope_establishes_radial_equilibrium (model : IndexThreeModel)
    (physical : model.PhysicalPolytropeAt) (centralPotential : Real)
    (positive : 0 < centralPotential) : model.RadialEquilibriumAt centralPotential := by
  intro coordinate radialPositive interior
  obtain ⟨potentialPositive, densityPositive, pressurePositive⟩ :=
    model.interior_potential_and_density_are_positive physical.1 physical.2.1
      centralPotential positive coordinate radialPositive interior
  obtain ⟨scaledPositive, scaledInterior⟩ :=
    model.physical_radius_selects_profile_interior physical.1 centralPotential positive
      coordinate radialPositive interior
  have differentiable := (model.scaled_potential_has_actual_derivative centralPotential coordinate
    (physical.2.2 _ scaledPositive scaledInterior).1).differentiableAt
  exact ⟨densityPositive, pressurePositive,
    model.reconstructed_fields_satisfy_four_thirds_eos physical.1 _ _ potentialPositive,
    (model.radialMassProfile centralPotential).positive_source_and_mass_balance_give_mass_growth
      coordinate radialPositive densityPositive
      (model.index_three_equation_derives_physical_mass_balance physical.1 physical.2.2
        centralPotential positive coordinate radialPositive interior),
    model.reconstructed_pressure_satisfies_hydrostatic_balance physical.1
      centralPotential coordinate radialPositive differentiable⟩

/-- The selected first zero of the potential is a zero-density, zero-pressure surface. -/
theorem normalized_surface_has_zero_density_and_pressure (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (surface : model.profile.NormalizedSurfaceAt)
    (centralPotential : Real) (positive : 0 < centralPotential) :
    model.massDensity centralPotential (model.radius centralPotential) = 0 ∧
      model.pressure centralPotential (model.radius centralPotential) = 0 := by
  have scale := ne_of_gt (model.length_scale_is_positive domain centralPotential positive)
  simp [massDensity, pressure, potential, radius, scale, surface.2.2.2.1]

/-- At fixed K and profile, the n=3 homology changes radius as inverse central potential. -/
theorem doubled_central_potential_halves_radius (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (centralPotential : Real)
    (positive : 0 < centralPotential) :
    2 * model.radius (2 * centralPotential) = model.radius centralPotential := by
  unfold radius lengthScale
  field_simp [ne_of_gt (model.alpha_is_positive domain), ne_of_gt positive]

theorem doubled_central_potential_changes_radius (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (surface : model.profile.NormalizedSurfaceAt)
    (centralPotential : Real) (positive : 0 < centralPotential) :
    model.radius (2 * centralPotential) ≠ model.radius centralPotential := by
  have radiusPositive := model.radius_is_positive domain surface centralPotential positive
  have halved := model.doubled_central_potential_halves_radius domain centralPotential positive
  intro equal
  rw [equal] at halved
  linarith

theorem scaled_potential_has_actual_surface_derivative (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (surface : model.profile.NormalizedSurfaceAt)
    (centralPotential : Real) (positive : 0 < centralPotential) :
    HasDerivAt (model.potential centralPotential)
      (centralPotential * deriv model.profile.potential model.profile.surface /
        model.lengthScale centralPotential) (model.radius centralPotential) := by
  have scale := ne_of_gt (model.length_scale_is_positive domain centralPotential positive)
  have atSurface : model.radius centralPotential / model.lengthScale centralPotential =
      model.profile.surface := by
    simp [radius, scale]
  have outer : HasDerivAt model.profile.potential
      (deriv model.profile.potential model.profile.surface)
      (model.radius centralPotential / model.lengthScale centralPotential) := by
    rw [atSurface]
    exact surface.2.2.2.2.1.hasDerivAt
  have derivative := (outer.comp
    (model.radius centralPotential)
      ((hasDerivAt_id (model.radius centralPotential)).div_const (model.lengthScale centralPotential))).const_mul
        centralPotential
  simpa [potential, mul_div_assoc] using derivative

theorem actual_surface_mass_is_independent_of_central_potential (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (surface : model.profile.NormalizedSurfaceAt)
    (centralPotential : Real) (positive : 0 < centralPotential) :
    model.surfaceMass centralPotential = model.uniqueMass := by
  have derivative := model.scaled_potential_has_actual_surface_derivative
    domain surface centralPotential positive
  rw [surfaceMass, massAtRadius, derivative.deriv]
  unfold radius uniqueMass Profile.massCoefficient Profile.enclosedMass lengthScale
  field_simp [ne_of_gt domain.1, ne_of_gt (model.alpha_is_positive domain), ne_of_gt positive]

theorem unique_mass_is_positive (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (surface : model.profile.NormalizedSurfaceAt) :
    0 < model.uniqueMass :=
  div_pos (model.profile.normalized_surface_has_positive_mass_coefficient surface)
    (mul_pos domain.1 (model.alpha_is_positive domain))

theorem unique_mass_satisfies_printed_relation (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (surface : model.profile.NormalizedSurfaceAt) :
    model.PrintedMassRelationAt model.uniqueMass := by
  refine ⟨model.unique_mass_is_positive domain surface, ?_⟩
  have coefficient := ne_of_gt (model.profile.normalized_surface_has_positive_mass_coefficient surface)
  have gravity := ne_of_gt domain.1
  have scale := ne_of_gt (model.alpha_is_positive domain)
  dsimp [uniqueMass]
  calc
    (model.gravitationalConstant *
        (model.profile.massCoefficient / (model.gravitationalConstant * model.alpha)) /
          model.profile.massCoefficient) ^ 2 = 1 / model.alpha ^ 2 := by
      field_simp [coefficient, gravity, scale]
    _ = (4 * model.pressureCoefficient) ^ 3 /
        (4 * Real.pi * model.gravitationalConstant) := by
      rw [model.alpha_squared domain]
      field_simp [ne_of_gt domain.2, gravity, Real.pi_ne_zero]

theorem printed_relation_has_only_one_positive_mass (model : IndexThreeModel)
    (domain : model.ParameterDomainAt) (surface : model.profile.NormalizedSurfaceAt)
    (mass : Real) (relation : model.PrintedMassRelationAt mass) :
    mass = model.uniqueMass := by
  have selected := model.unique_mass_satisfies_printed_relation domain surface
  have coefficient := model.profile.normalized_surface_has_positive_mass_coefficient surface
  have firstPositive := div_pos (mul_pos domain.1 relation.1) coefficient
  have secondPositive := div_pos (mul_pos domain.1 selected.1) coefficient
  have equal : model.gravitationalConstant * mass / model.profile.massCoefficient =
      model.gravitationalConstant * model.uniqueMass / model.profile.massCoefficient := by
    nlinarith [relation.2, selected.2]
  have products := (div_left_inj' (ne_of_gt coefficient)).mp equal
  exact mul_left_cancel₀ (ne_of_gt domain.1) products

end IndexThreeModel

namespace Countermodels

/-- A genuine smooth first-root profile; it is deliberately not a Lane-Emden solution. -/
def quadraticProfile : Profile where
  potential := fun coordinate => 1 - coordinate ^ 2
  surface := 1

theorem quadratic_profile_has_derivative (coordinate : Real) :
    HasDerivAt quadraticProfile.potential (-2 * coordinate) coordinate := by
  convert (hasDerivAt_const coordinate (1 : Real)).sub
    ((hasDerivAt_id coordinate).pow 2) using 1
  dsimp
  ring

theorem quadratic_profile_actual_derivative :
    deriv quadraticProfile.potential = fun coordinate => -2 * coordinate := by
  funext coordinate
  exact (quadratic_profile_has_derivative coordinate).deriv

theorem quadratic_profile_has_normalized_first_surface : quadraticProfile.NormalizedSurfaceAt := by
  refine ⟨by norm_num [quadraticProfile], by norm_num [quadraticProfile]; rfl,
    ?_, by norm_num [quadraticProfile]; rfl,
    (quadratic_profile_has_derivative 1).differentiableAt, ?_, ?_⟩
  · simpa using quadratic_profile_has_derivative 0
  · rw [quadratic_profile_actual_derivative]
    norm_num [quadraticProfile]
  · intro coordinate positive interior
    change coordinate < 1 at interior
    change 0 < 1 - coordinate ^ 2
    nlinarith

theorem normalized_first_surface_does_not_supply_lane_emden_equation :
    quadraticProfile.NormalizedSurfaceAt ∧ ¬quadraticProfile.IndexThreeEquationAt := by
  refine ⟨quadratic_profile_has_normalized_first_surface, ?_⟩
  intro equation
  have residual := (equation (1 / 2) (by norm_num) (by norm_num [quadraticProfile])).2.2
  rw [quadratic_profile_actual_derivative] at residual
  have second : deriv (fun coordinate : Real => -2 * coordinate) (1 / 2) = -2 := by
    simpa using ((hasDerivAt_id (1 / 2 : Real)).const_mul (-2)).deriv
  rw [second] at residual
  norm_num [quadraticProfile] at residual

/-- Positive parameter data and actual surface derivatives, not a claimed stellar solution. -/
def unitProfileModel : IndexThreeModel where
  profile := quadraticProfile
  gravitationalConstant := 1
  pressureCoefficient := 1

theorem unit_profile_model_has_physical_parameters : unitProfileModel.ParameterDomainAt := by
  norm_num [IndexThreeModel.ParameterDomainAt, unitProfileModel]

/-- EOS and force balance are logically separate from the gravitational density equation. -/
def hasHydrostaticPolytropicFields (model : IndexThreeModel) (centralPotential : Real) : Prop :=
  model.ParameterDomainAt ∧ model.profile.NormalizedSurfaceAt ∧ 0 < centralPotential ∧
    ∀ coordinate : Real, 0 < coordinate -> coordinate < model.radius centralPotential ->
      0 < model.massDensity centralPotential coordinate ∧
      0 < model.pressure centralPotential coordinate ∧
      model.pressure centralPotential coordinate = model.pressureCoefficient *
        (model.massDensity centralPotential coordinate) ^ (4 / 3 : Real) ∧
      HasDerivAt (model.pressure centralPotential)
        (-(model.gravitationalConstant * model.massAtRadius centralPotential coordinate *
          model.massDensity centralPotential coordinate) / coordinate ^ 2) coordinate

def hasGravitationalDensityBalance (model : IndexThreeModel) (centralPotential : Real) : Prop :=
  ∀ coordinate : Real, 0 < coordinate -> coordinate < model.radius centralPotential ->
    HasDerivAt (model.massAtRadius centralPotential)
      (4 * Real.pi * coordinate ^ 2 * model.massDensity centralPotential coordinate) coordinate

theorem quadratic_model_has_actual_hydrostatic_polytropic_fields :
    hasHydrostaticPolytropicFields unitProfileModel 1 := by
  have domain := unit_profile_model_has_physical_parameters
  have surface := quadratic_profile_has_normalized_first_surface
  refine ⟨domain, surface, by norm_num, ?_⟩
  intro coordinate positive interior
  obtain ⟨potentialPositive, densityPositive, pressurePositive⟩ :=
    unitProfileModel.interior_potential_and_density_are_positive domain surface 1 (by norm_num)
      coordinate positive interior
  have differentiable := (unitProfileModel.scaled_potential_has_actual_derivative 1 coordinate
    (quadratic_profile_has_derivative _).differentiableAt).differentiableAt
  exact ⟨densityPositive, pressurePositive,
    unitProfileModel.reconstructed_fields_satisfy_four_thirds_eos domain _ _ potentialPositive,
    unitProfileModel.reconstructed_pressure_satisfies_hydrostatic_balance
      domain _ _ positive differentiable⟩

theorem quadratic_profile_enclosed_mass_has_derivative (coordinate : Real) :
    HasDerivAt quadraticProfile.enclosedMass (6 * coordinate ^ 2) coordinate := by
  have mass : quadraticProfile.enclosedMass = fun radius => 2 * radius ^ 3 := by
    funext radius
    unfold Profile.enclosedMass
    rw [quadratic_profile_actual_derivative]
    ring
  rw [mass]
  convert ((hasDerivAt_id coordinate).pow 3).const_mul 2 using 1
  dsimp
  ring

def halfRadius : Real := unitProfileModel.radius 1 / 2

theorem half_radius_is_an_actual_interior_point :
    0 < halfRadius ∧ halfRadius < unitProfileModel.radius 1 := by
  have positive := unitProfileModel.radius_is_positive unit_profile_model_has_physical_parameters
    quadratic_profile_has_normalized_first_surface 1 (by norm_num)
  constructor <;> dsimp [halfRadius] <;> linarith

theorem half_radius_has_scaled_coordinate_one_half :
    halfRadius / unitProfileModel.lengthScale 1 = 1 / 2 := by
  change (unitProfileModel.lengthScale 1 * 1 / 2) / unitProfileModel.lengthScale 1 = 1 / 2
  field_simp [ne_of_gt (unitProfileModel.length_scale_is_positive
    unit_profile_model_has_physical_parameters 1 (by norm_num))]

theorem quadratic_model_has_actual_mass_slope_at_half_radius :
    HasDerivAt (unitProfileModel.massAtRadius 1) (3 / 2) halfRadius := by
  have derivative := ((quadratic_profile_enclosed_mass_has_derivative
    (halfRadius / unitProfileModel.lengthScale 1)).comp halfRadius
      ((hasDerivAt_id halfRadius).div_const (unitProfileModel.lengthScale 1))).div_const
        (unitProfileModel.gravitationalConstant * unitProfileModel.alpha)
  have massFunction : unitProfileModel.massAtRadius 1 = fun radius =>
      quadraticProfile.enclosedMass (radius / unitProfileModel.lengthScale 1) /
        (unitProfileModel.gravitationalConstant * unitProfileModel.alpha) :=
    funext (unitProfileModel.actual_radial_mass_is_rescaled_profile_mass
      unit_profile_model_has_physical_parameters 1 (by norm_num))
  rw [massFunction]
  convert derivative using 1
  dsimp
  rw [half_radius_has_scaled_coordinate_one_half]
  change (3 / 2 : Real) =
    6 * (1 / 2) ^ 2 * (1 / (1 / (unitProfileModel.alpha * 1))) / (1 * unitProfileModel.alpha)
  field_simp [ne_of_gt (unitProfileModel.alpha_is_positive unit_profile_model_has_physical_parameters)]
  norm_num

/-- A smooth positive EOS/force-balance profile fails Poisson mass balance at an actual interior point. -/
theorem hydrostatic_polytropic_fields_do_not_supply_gravitational_density_balance :
    hasHydrostaticPolytropicFields unitProfileModel 1 ∧
      ¬hasGravitationalDensityBalance unitProfileModel 1 := by
  refine ⟨quadratic_model_has_actual_hydrostatic_polytropic_fields, ?_⟩
  intro balance
  have slope := quadratic_model_has_actual_mass_slope_at_half_radius.unique
    (balance halfRadius half_radius_is_an_actual_interior_point.1
      half_radius_is_an_actual_interior_point.2)
  have density : unitProfileModel.massDensity 1 halfRadius = 27 / 4096 := by
    change ((1 * (1 - (halfRadius / unitProfileModel.lengthScale 1) ^ 2)) / (4 * 1)) ^ 3 = _
    rw [half_radius_has_scaled_coordinate_one_half]
    norm_num
  rw [density] at slope
  have scale : unitProfileModel.alpha ^ 2 = Real.pi / 16 := by
    calc
      unitProfileModel.alpha ^ 2 = 4 * Real.pi * 1 / (4 * 1) ^ 3 :=
        unitProfileModel.alpha_squared unit_profile_model_has_physical_parameters
      _ = Real.pi / 16 := by ring
  have radius : halfRadius ^ 2 * unitProfileModel.alpha ^ 2 = 1 / 4 := by
    change ((1 / (unitProfileModel.alpha * 1) * 1) / 2) ^ 2 * unitProfileModel.alpha ^ 2 = _
    field_simp [ne_of_gt (unitProfileModel.alpha_is_positive unit_profile_model_has_physical_parameters)]
    norm_num
  have weightedSlope := congrArg (fun value : Real => value * unitProfileModel.alpha ^ 2) slope
  have weightedRadius := congrArg (fun value : Real => Real.pi * value) radius
  nlinarith only [weightedSlope, weightedRadius, scale, Real.pi_pos]

def negativeMassRoot : Real := -unitProfileModel.uniqueMass

def hasSquaredMassEquation (model : IndexThreeModel) (mass : Real) : Prop :=
  model.ParameterDomainAt ∧ model.profile.NormalizedSurfaceAt ∧
    (model.gravitationalConstant * mass / model.profile.massCoefficient) ^ 2 =
      (4 * model.pressureCoefficient) ^ 3 / (4 * Real.pi * model.gravitationalConstant)

theorem squared_mass_relation_does_not_select_positive_mass :
    hasSquaredMassEquation unitProfileModel negativeMassRoot ∧
      ¬unitProfileModel.PrintedMassRelationAt negativeMassRoot := by
  have selected := unitProfileModel.unique_mass_satisfies_printed_relation
    unit_profile_model_has_physical_parameters quadratic_profile_has_normalized_first_surface
  refine ⟨⟨unit_profile_model_has_physical_parameters,
    quadratic_profile_has_normalized_first_surface, ?_⟩, ?_⟩
  · simpa only [negativeMassRoot, mul_neg, neg_div, neg_sq] using selected.2
  · intro physical
    exact (not_lt_of_ge (le_of_lt selected.1)) (neg_pos.mp physical.1)

def hasEqualHomologousSurfaceMass (model : IndexThreeModel) : Prop :=
  model.ParameterDomainAt ∧ model.profile.NormalizedSurfaceAt ∧
    model.surfaceMass 1 = model.surfaceMass 2

theorem equal_homologous_mass_does_not_fix_radius :
    hasEqualHomologousSurfaceMass unitProfileModel ∧
      unitProfileModel.radius 1 ≠ unitProfileModel.radius 2 := by
  have first := unitProfileModel.actual_surface_mass_is_independent_of_central_potential
    unit_profile_model_has_physical_parameters quadratic_profile_has_normalized_first_surface
    1 (by norm_num)
  have second := unitProfileModel.actual_surface_mass_is_independent_of_central_potential
    unit_profile_model_has_physical_parameters quadratic_profile_has_normalized_first_surface
    2 (by norm_num)
  refine ⟨⟨unit_profile_model_has_physical_parameters,
    quadratic_profile_has_normalized_first_surface, first.trans second.symm⟩, ?_⟩
  have changed := unitProfileModel.doubled_central_potential_changes_radius
    unit_profile_model_has_physical_parameters quadratic_profile_has_normalized_first_surface
    1 (by norm_num)
  simpa using Ne.symm changed

/-- Eddington's original n=3 table reports, not modern numerical replacements. -/
structure SurfaceTableReport where
  radius : Real
  negativeSlope : Real
  massCoefficient : Real

def eddingtonIndexThreeReport : SurfaceTableReport :=
  ⟨69011 / 10000, 4231 / 100000, 2015 / 1000⟩

def hasPublishedIndexThreeEntries (report : SurfaceTableReport) : Prop :=
  report.radius = 69011 / 10000 ∧ report.negativeSlope = 4231 / 100000 ∧
    report.massCoefficient = 2015 / 1000

def hasExactSurfaceMassIdentity (report : SurfaceTableReport) : Prop :=
  report.massCoefficient = report.radius ^ 2 * report.negativeSlope

theorem original_table_reports_are_not_exact_surface_identity :
    hasPublishedIndexThreeEntries eddingtonIndexThreeReport ∧
      ¬hasExactSurfaceMassIdentity eddingtonIndexThreeReport := by
  norm_num [hasPublishedIndexThreeEntries, hasExactSurfaceMassIdentity, eddingtonIndexThreeReport]

end Countermodels

end PolytropicMass

/-- Equations (2)-(4): the pressure scale is `(1/8)(3/pi)^(1/3)hc`,
and the particle mass is `mu H`. The retained and dropped ion fractions
describe distinct pressure readouts, even in the same relativistic regime. -/
structure CompositionPressureModel where
  pressureScale : Real
  particleMass : Real
  massDensity : Real
  ionElectronRatio : Real

namespace CompositionPressureModel

def PhysicalDomain (model : CompositionPressureModel) : Prop :=
  0 < model.pressureScale ∧ 0 < model.particleMass ∧
    0 < model.massDensity ∧ 0 ≤ model.ionElectronRatio

def retainedPressure (model : CompositionPressureModel) : Real :=
  model.pressureScale * Real.rpow
    (model.massDensity / (model.particleMass * (1 + model.ionElectronRatio))) (4 / 3 : Real)

def neglectedIonPressure (model : CompositionPressureModel) : Real :=
  model.pressureScale * Real.rpow (model.massDensity / model.particleMass) (4 / 3 : Real)

def neglectedIonCoefficient (model : CompositionPressureModel) : Real :=
  model.pressureScale / Real.rpow model.particleMass (4 / 3 : Real)

theorem the_reduced_pressure_has_the_derived_four_thirds_coefficient
    (model : CompositionPressureModel) (domain : model.PhysicalDomain) :
    model.neglectedIonPressure = model.neglectedIonCoefficient * Real.rpow model.massDensity (4 / 3 : Real) := by
  dsimp [neglectedIonPressure, neglectedIonCoefficient]
  rw [Real.div_rpow domain.2.2.1.le domain.2.1.le]
  ring

theorem the_retained_pressure_keeps_the_composition_factor
    (model : CompositionPressureModel) (domain : model.PhysicalDomain) :
    model.retainedPressure = model.neglectedIonPressure /
      Real.rpow (1 + model.ionElectronRatio) (4 / 3 : Real) := by
  have factor : 0 ≤ 1 + model.ionElectronRatio := by linarith [domain.2.2.2]
  dsimp [retainedPressure, neglectedIonPressure]
  rw [← div_div, Real.div_rpow (div_nonneg domain.2.2.1.le domain.2.1.le) factor]
  ring

theorem both_pressure_readouts_are_strictly_positive
    (model : CompositionPressureModel) (domain : model.PhysicalDomain) :
    0 < model.retainedPressure ∧ 0 < model.neglectedIonPressure := by
  have factor : 0 < 1 + model.ionElectronRatio := by linarith [domain.2.2.2]
  exact ⟨mul_pos domain.1 (Real.rpow_pos_of_pos
    (div_pos domain.2.2.1 (mul_pos domain.2.1 factor)) _),
    mul_pos domain.1 (Real.rpow_pos_of_pos (div_pos domain.2.2.1 domain.2.1) _)⟩

set_option backward.isDefEq.respectTransparency false in
theorem a_positive_ion_fraction_strictly_lowers_the_retained_pressure
    (model : CompositionPressureModel) (domain : model.PhysicalDomain)
    (positive : 0 < model.ionElectronRatio) :
    model.retainedPressure < model.neglectedIonPressure := by
  have denominator : model.particleMass < model.particleMass * (1 + model.ionElectronRatio) := by
    nlinarith [mul_pos domain.2.1 positive]
  have densities := div_lt_div_of_pos_left domain.2.2.1 domain.2.1 denominator
  have factor : 0 < 1 + model.ionElectronRatio := by linarith
  have powers : Real.rpow (model.massDensity / (model.particleMass * (1 + model.ionElectronRatio)))
      (4 / 3 : Real) < Real.rpow (model.massDensity / model.particleMass) (4 / 3 : Real) :=
    Real.rpow_lt_rpow (div_nonneg domain.2.2.1.le (mul_pos domain.2.1 factor).le) densities (by norm_num)
  exact mul_lt_mul_of_pos_left (α := Real) powers domain.1

theorem exact_pressure_agreement_iff_zero_ion_fraction
    (model : CompositionPressureModel) (domain : model.PhysicalDomain) :
    model.retainedPressure = model.neglectedIonPressure ↔ model.ionElectronRatio = 0 := by
  constructor
  · intro equal
    by_contra nonzero
    exact (ne_of_lt (model.a_positive_ion_fraction_strictly_lowers_the_retained_pressure
      domain (lt_of_le_of_ne domain.2.2.2 (Ne.symm nonzero)))) equal
  · intro zero
    simp [retainedPressure, neglectedIonPressure, zero]

theorem the_relative_pressure_error_is_an_actual_composition_quantity
    (model : CompositionPressureModel) (domain : model.PhysicalDomain) :
    (model.neglectedIonPressure - model.retainedPressure) / model.neglectedIonPressure =
      1 - 1 / Real.rpow (1 + model.ionElectronRatio) (4 / 3 : Real) := by
  rw [model.the_retained_pressure_keeps_the_composition_factor domain]
  have pressureNonzero := ne_of_gt (model.both_pressure_readouts_are_strictly_positive domain).2
  field_simp

end CompositionPressureModel

/-- Paper-local data selecting the polytropic equilibrium calculation. -/
structure EquilibriumMassConstruction (T : ChandrasekharTypes) where
  polytropicModel : T.PolytropicModel
  massFormula : T.MassFormula

/-!
Paper-local physical data and relation families. No field stores a proof of a
route or a desired conclusion.
-/
structure Framework (T : ChandrasekharTypes) where
  selectedStar : T.Star
  fullyIonizedMatter : T.Matter
  relativisticEquationOfState : T.EquationOfState
  indexThreePolytrope : T.PolytropicModel
  priorDensityFormula : T.DensityFormula
  relativisticPressureFormula : T.PressureFormula
  polytropicMassFormula : T.MassFormula
  selectedMass : T.Mass
  stonerMass : T.Mass
  stonerUniformDensityModel : T.ComparisonModel
  newtonianPolytropicGravity : T.GravityDescription

  validity : ValidityContext T.Star Regime

  electronNumberDensityValueAt : T.Matter -> T.Star -> Regime -> Real
  massDensityValueAt : T.Matter -> T.Star -> Regime -> Real
  pressureValueAt :
    T.PressureFormula -> T.Matter -> T.Star -> Regime -> Real
  molecularWeightValueAt : T.Matter -> Real
  ionElectronRatioValueAt : T.Matter -> Real
  hydrogenAtomMassValue : Real
  planckConstantValue : Real
  speedOfLightValue : Real
  equationOfStateCoefficientValueAt : T.EquationOfState -> Real
  reportedEquationOfStateCoefficientAt : T.EquationOfState -> Real
  equationOfStateExponentValueAt : T.EquationOfState -> Real
  polytropicIndexValueAt : T.PolytropicModel -> Nat
  polytropicProfileValueAt : T.PolytropicModel -> PolytropicMass.Profile
  massFormulaPolytropeAt : T.MassFormula -> T.PolytropicModel
  massFormulaPressureCoefficientAt : T.MassFormula -> Real
  gravitationalConstantValue : Real
  centralPotentialValueAt : T.Star -> Regime -> Real
  massInGramsValueAt : T.Mass -> Real
  reportedMassInGramsAt : T.Mass -> Real
  /-- The source's solar-unit numerical report, not an exact unit conversion. -/
  massInSolarUnitsValueAt : T.Mass -> Real
  solarMassReportApproximateAt : T.Mass -> Prop

  physicalStar : T.Star -> Prop
  idealWhiteDwarfAt : T.Star -> Regime -> Prop
  fullyIonizedMaterialAt : T.Matter -> T.Star -> Regime -> Prop
  coldDegenerateElectronGasAt : T.Matter -> T.Star -> Regime -> Prop

  nonrelativisticFermiStatisticsSelectedAt :
    T.Matter -> T.Star -> Regime -> Prop
  polytropicGasSphereSelectedAt :
    T.PolytropicModel -> T.Star -> Regime -> Prop
  newtonianPolytropicGravitySelectedAt :
    T.GravityDescription -> T.Star -> Regime -> Prop
  priorDensityCalculatedAt :
    T.DensityFormula -> T.Star -> Regime -> Prop
  uniformDensityModelSelectedAt :
    T.ComparisonModel -> T.Star -> Regime -> Prop
  priorPolytropicAgreementBetterThanUniformAt :
    T.DensityFormula -> T.ComparisonModel -> T.Star -> Regime -> Prop

  relativisticFermiStatisticsSelectedAt :
    T.Matter -> T.Star -> Regime -> Prop
  relativisticDegenerateApproximationAppliesAt :
    T.Matter -> T.Star -> Regime -> Prop
  ionElectronRatioNegligibleForReductionAt :
    T.Matter -> T.EquationOfState -> T.Star -> Regime -> Prop

  idealExtremeDegeneracyConditionsAt :
    T.Star -> T.Matter -> Regime -> Prop
  idealEquilibriumMassSupportedAt :
    T.Mass -> T.Star -> Regime -> Prop
  modelMassComparedWithStonerAt :
    T.Mass -> T.Mass -> T.Star -> Regime -> Prop
  agreementWithUniformEstimateCalledSurprisingAt :
    T.Mass -> T.Mass -> T.Star -> Regime -> Prop
  nonrelativisticUniformDensityDeviationsSeriousAt :
    T.ComparisonModel -> T.Star -> Regime -> Prop

  theoryUsesStar : Theory -> T.Star -> Prop
  starRepresentsWorld : T.Star -> World -> Prop

namespace Framework

variable {T : ChandrasekharTypes}

def compositionPressureModelAt (framework : Framework T)
    (matter : T.Matter) (star : T.Star) (regime : Regime) : CompositionPressureModel where
  pressureScale := (1 / 8 : Real) * Real.rpow (3 / Real.pi) (1 / 3 : Real) *
    framework.planckConstantValue * framework.speedOfLightValue
  particleMass := framework.molecularWeightValueAt matter * framework.hydrogenAtomMassValue
  massDensity := framework.massDensityValueAt matter star regime
  ionElectronRatio := framework.ionElectronRatioValueAt matter

/-- Actual profile and constants associated with the selected mass formula. -/
def polytropicMassModelAt (framework : Framework T) (formula : T.MassFormula) :
    PolytropicMass.IndexThreeModel where
  profile := framework.polytropicProfileValueAt (framework.massFormulaPolytropeAt formula)
  gravitationalConstant := framework.gravitationalConstantValue
  pressureCoefficient := framework.massFormulaPressureCoefficientAt formula

/-- The imported Lane-Emden model supplies a normalized surface and the actual ODE. -/
def indexThreePolytropicMassRelationImportedAt (framework : Framework T)
    (polytrope : T.PolytropicModel) (formula : T.MassFormula)
    (_star : T.Star) (_regime : Regime) : Prop :=
  framework.massFormulaPolytropeAt formula = polytrope ∧
    (framework.polytropicMassModelAt formula).PhysicalPolytropeAt

/-- The EOS coefficient enters the printed relation for the actual surface mass. -/
def polytropicMassRelationAppliedAt (framework : Framework T)
    (formula : T.MassFormula) (equation : T.EquationOfState)
    (star : T.Star) (regime : Regime) : Prop :=
  let model := framework.polytropicMassModelAt formula
  model.pressureCoefficient = framework.equationOfStateCoefficientValueAt equation ∧
    model.PrintedMassRelationAt (model.surfaceMass (framework.centralPotentialValueAt star regime))

/-- Uniqueness is an actual quantified statement, with local gravitational mass balance. -/
def uniqueModelMassCalculatedAt (framework : Framework T)
    (formula : T.MassFormula) (mass : T.Mass) (_star : T.Star) (_regime : Regime) : Prop :=
  let model := framework.polytropicMassModelAt formula
  framework.massInGramsValueAt mass = model.uniqueMass ∧
    model.PrintedMassRelationAt (framework.massInGramsValueAt mass) ∧
      (∀ candidate : Real, model.PrintedMassRelationAt candidate ->
        candidate = framework.massInGramsValueAt mass) ∧
      (∀ centralPotential : Real, 0 < centralPotential ->
        model.surfaceMass centralPotential = framework.massInGramsValueAt mass) ∧
      (∀ coordinate : Real, 0 < coordinate -> coordinate < model.profile.surface ->
        HasDerivAt model.profile.enclosedMass
          (coordinate ^ 2 * model.profile.potential coordinate ^ 3) coordinate) ∧
      ∀ centralPotential : Real, 0 < centralPotential -> model.RadialEquilibriumAt centralPotential

/-- A model-scoped maximum is attained and bounds every supported ideal mass. -/
def massInterpretedAsUpperLimitAt
    (framework : Framework T)
    (mass : T.Mass) (star : T.Star) (regime : Regime) : Prop :=
  0 < framework.massInGramsValueAt mass ∧
    framework.idealWhiteDwarfAt star regime ∧
      framework.idealEquilibriumMassSupportedAt mass star regime ∧
        ∀ candidate,
          framework.idealEquilibriumMassSupportedAt candidate star regime →
            0 < framework.massInGramsValueAt candidate ∧
              framework.massInGramsValueAt candidate ≤
                framework.massInGramsValueAt mass

def validityContext (framework : Framework T) :
    ValidityContext T.Star Regime :=
  framework.validity

/-! ## Source-level numerical and equation relations -/

/-- Journal p. 81: the relativistic approximation is stated above
6 x 10^29 electrons per cubic centimetre. -/
def relativisticElectronNumberDensityThreshold : Real :=
  6 * (10 : Real) ^ 29

/-- Journal p. 82, equation (5): the reported mass in grams. -/
def reportedIdealWhiteDwarfMassGrams : Real :=
  (1822 : Real) / 1000 * (10 : Real) ^ 33

/-- Journal p. 82, equation (5): the nearly equal solar-mass report. -/
def reportedIdealWhiteDwarfMassSolarUnits : Real :=
  (91 : Real) / 100

/-- Journal p. 82, equation (6): Stoner's earlier uniform-density estimate. -/
def reportedStonerMassGrams : Real :=
  (22 : Real) / 10 * (10 : Real) ^ 33

/--
The p. 81 threshold is a numerical inequality, not a regime label. Values are
in the source's electrons-per-cubic-centimetre convention.
-/
def electronNumberDensityAboveRelativisticThresholdAt
    (framework : Framework T) (matter : T.Matter) (star : T.Star)
    (regime : Regime) : Prop :=
  framework.electronNumberDensityValueAt matter star regime >
    relativisticElectronNumberDensityThreshold

/--
Journal p. 81, equation (2). The formula remains an imported calculation, but
its output is the source's pressure relation rather than an opaque predicate.
-/
def relativisticFermiPressureCalculatedAt
    (framework : Framework T) (formula : T.PressureFormula)
    (matter : T.Matter) (star : T.Star) (regime : Regime) : Prop :=
  framework.pressureValueAt formula matter star regime =
    (1 / 8 : Real) *
      Real.rpow (3 / Real.pi) (1 / 3 : Real) *
        framework.planckConstantValue * framework.speedOfLightValue *
          Real.rpow
            (framework.electronNumberDensityValueAt matter star regime)
              (4 / 3 : Real)

/-- The source quantities in equation (3) have their actual physical domains. -/
def PhysicalCompositionDomainAt
    (framework : Framework T) (matter : T.Matter) (star : T.Star)
    (regime : Regime) : Prop :=
  0 < framework.electronNumberDensityValueAt matter star regime ∧
    0 < framework.massDensityValueAt matter star regime ∧
      0 < framework.molecularWeightValueAt matter ∧
        0 < framework.hydrogenAtomMassValue ∧
          0 ≤ framework.ionElectronRatioValueAt matter

/-- Planck's constant and the speed of light in equation (2) are positive. -/
def PhysicalPressureConstants (framework : Framework T) : Prop :=
  0 < framework.planckConstantValue ∧
    0 < framework.speedOfLightValue

theorem the_composition_pressure_model_has_physical_domain
    (framework : Framework T) (matter : T.Matter) (star : T.Star) (regime : Regime)
    (domain : framework.PhysicalCompositionDomainAt matter star regime)
    (constants : framework.PhysicalPressureConstants) :
    (framework.compositionPressureModelAt matter star regime).PhysicalDomain := by
  rcases domain with ⟨_density, massDensity, molecularWeight, hydrogenMass, ratio⟩
  refine ⟨?_, mul_pos molecularWeight hydrogenMass, massDensity, ratio⟩
  exact mul_pos (mul_pos (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (div_pos (by norm_num) Real.pi_pos) _)) constants.1) constants.2

/-- Journal p. 81, equation (3). -/
def compositionRelatesNumberAndMassDensityAt
    (framework : Framework T) (matter : T.Matter) (star : T.Star)
    (regime : Regime) : Prop :=
  framework.electronNumberDensityValueAt matter star regime =
    framework.massDensityValueAt matter star regime /
      (framework.molecularWeightValueAt matter *
        framework.hydrogenAtomMassValue *
          (1 + framework.ionElectronRatioValueAt matter))

/-- The distinct equation obtained only by exactly dropping the source's `f`. -/
def ionElectronRatioNeglectedCompositionAt
    (framework : Framework T) (matter : T.Matter) (star : T.Star)
    (regime : Regime) : Prop :=
  framework.electronNumberDensityValueAt matter star regime =
    framework.massDensityValueAt matter star regime /
      (framework.molecularWeightValueAt matter *
        framework.hydrogenAtomMassValue)

theorem the_pressure_calculation_realizes_the_retained_composition_pressure
    (framework : Framework T) (formula : T.PressureFormula) (matter : T.Matter)
    (star : T.Star) (regime : Regime)
    (pressure : framework.relativisticFermiPressureCalculatedAt formula matter star regime)
    (composition : framework.compositionRelatesNumberAndMassDensityAt matter star regime) :
    framework.pressureValueAt formula matter star regime =
      (framework.compositionPressureModelAt matter star regime).retainedPressure := by
  change framework.electronNumberDensityValueAt matter star regime = _ at composition
  change framework.pressureValueAt formula matter star regime = _ at pressure
  rw [composition] at pressure
  exact pressure

/-- A physical ion/electron ratio makes the exact composition denominator safe. -/
theorem physical_composition_denominator_is_strictly_positive
    (framework : Framework T) (matter : T.Matter) (star : T.Star)
    (regime : Regime)
    (domain : framework.PhysicalCompositionDomainAt matter star regime) :
    0 < framework.molecularWeightValueAt matter *
      framework.hydrogenAtomMassValue *
        (1 + framework.ionElectronRatioValueAt matter) := by
  rcases domain with
    ⟨_electronDensity, _massDensity, molecularWeight, hydrogenMass, ratio⟩
  have ratioFactor : 0 < 1 + framework.ionElectronRatioValueAt matter := by
    linarith
  exact mul_pos (mul_pos molecularWeight hydrogenMass) ratioFactor

/-- On its physical domain, equation (3) genuinely recovers the mass density. -/
theorem exact_composition_equation_recovers_mass_density
    (framework : Framework T) (matter : T.Matter) (star : T.Star)
    (regime : Regime)
    (domain : framework.PhysicalCompositionDomainAt matter star regime)
    (composition :
      framework.compositionRelatesNumberAndMassDensityAt matter star regime) :
    framework.electronNumberDensityValueAt matter star regime *
        (framework.molecularWeightValueAt matter *
          framework.hydrogenAtomMassValue *
            (1 + framework.ionElectronRatioValueAt matter)) =
      framework.massDensityValueAt matter star regime := by
  have denominator :=
    framework.physical_composition_denominator_is_strictly_positive
      matter star regime domain
  exact
    (eq_div_iff (ne_of_gt denominator)).mp
      (by simpa [compositionRelatesNumberAndMassDensityAt] using composition)

/-- Any strictly positive source ratio lowers `n` relative to the `f = 0` value. -/
theorem positive_ion_ratio_strictly_reduces_electron_number_density
    (framework : Framework T) (matter : T.Matter) (star : T.Star)
    (regime : Regime)
    (domain : framework.PhysicalCompositionDomainAt matter star regime)
    (composition :
      framework.compositionRelatesNumberAndMassDensityAt matter star regime)
    (ratio : 0 < framework.ionElectronRatioValueAt matter) :
    framework.electronNumberDensityValueAt matter star regime <
      framework.massDensityValueAt matter star regime /
        (framework.molecularWeightValueAt matter *
          framework.hydrogenAtomMassValue) := by
  rcases domain with
    ⟨electronDensity, massDensity, molecularWeight, hydrogenMass,
      nonnegativeRatio⟩
  have domain : framework.PhysicalCompositionDomainAt matter star regime :=
    ⟨electronDensity, massDensity, molecularWeight, hydrogenMass,
      nonnegativeRatio⟩
  have basePositive :
      0 < framework.molecularWeightValueAt matter *
        framework.hydrogenAtomMassValue :=
    mul_pos molecularWeight hydrogenMass
  have recovered :=
    framework.exact_composition_equation_recovers_mass_density
      matter star regime domain composition
  apply (lt_div_iff₀ basePositive).2
  have correctionPositive :
      0 < framework.electronNumberDensityValueAt matter star regime *
          (framework.molecularWeightValueAt matter *
            framework.hydrogenAtomMassValue) *
          framework.ionElectronRatioValueAt matter :=
    mul_pos (mul_pos electronDensity basePositive) ratio
  nlinarith

/-- An exact zero ratio, unlike a merely negligible ratio, permits dropping `f`. -/
theorem zero_ion_ratio_recovers_neglected_composition_equation
    (framework : Framework T) (matter : T.Matter) (star : T.Star)
    (regime : Regime)
    (composition :
      framework.compositionRelatesNumberAndMassDensityAt matter star regime)
    (ratio : framework.ionElectronRatioValueAt matter = 0) :
    framework.ionElectronRatioNeglectedCompositionAt matter star regime := by
  simpa [compositionRelatesNumberAndMassDensityAt,
    ionElectronRatioNeglectedCompositionAt, ratio] using composition

/-- On the physical domain, exact agreement with the dropped-`f` formula forces `f=0`. -/
theorem exact_and_neglected_composition_equations_force_zero_ion_ratio
    (framework : Framework T) (matter : T.Matter) (star : T.Star)
    (regime : Regime)
    (domain : framework.PhysicalCompositionDomainAt matter star regime)
    (composition :
      framework.compositionRelatesNumberAndMassDensityAt matter star regime)
    (neglected :
      framework.ionElectronRatioNeglectedCompositionAt matter star regime) :
    framework.ionElectronRatioValueAt matter = 0 := by
  rcases domain with
    ⟨electronDensity, massDensity, molecularWeight, hydrogenMass,
      nonnegativeRatio⟩
  have domain : framework.PhysicalCompositionDomainAt matter star regime :=
    ⟨electronDensity, massDensity, molecularWeight, hydrogenMass,
      nonnegativeRatio⟩
  have basePositive :
      0 < framework.molecularWeightValueAt matter *
        framework.hydrogenAtomMassValue :=
    mul_pos molecularWeight hydrogenMass
  have exactMass :=
    framework.exact_composition_equation_recovers_mass_density
      matter star regime domain composition
  have neglectedMass :
      framework.electronNumberDensityValueAt matter star regime *
          (framework.molecularWeightValueAt matter *
            framework.hydrogenAtomMassValue) =
        framework.massDensityValueAt matter star regime :=
    (eq_div_iff (ne_of_gt basePositive)).mp
      (by simpa [ionElectronRatioNeglectedCompositionAt] using neglected)
  have nonzero :
      framework.electronNumberDensityValueAt matter star regime *
          (framework.molecularWeightValueAt matter *
            framework.hydrogenAtomMassValue) ≠ 0 :=
    ne_of_gt (mul_pos electronDensity basePositive)
  have factors :
      (framework.electronNumberDensityValueAt matter star regime *
          (framework.molecularWeightValueAt matter *
            framework.hydrogenAtomMassValue)) *
          (1 + framework.ionElectronRatioValueAt matter) =
        (framework.electronNumberDensityValueAt matter star regime *
          (framework.molecularWeightValueAt matter *
            framework.hydrogenAtomMassValue)) * 1 := by
    simpa [mul_assoc] using exactMass.trans neglectedMass.symm
  have ratioFactor := mul_left_cancel₀ nonzero factors
  linarith

/--
The p. 82 numerical insertion uses the fully ionized molecular weight
mu = 2.5 and retains the paper's statement that the ion/electron factor f is
usually negligible for this reduction. No exact f = 0 claim is added.
-/
def compositionNumericalDataInsertedAt
    (framework : Framework T) (matter : T.Matter)
    (equation : T.EquationOfState) (star : T.Star) (regime : Regime) : Prop :=
  framework.molecularWeightValueAt matter = (5 / 2 : Real) ∧
    framework.ionElectronRatioNegligibleForReductionAt
      matter equation star regime

/-- Equation (4) is the reduced model obtained by dropping the ion fraction.
The equation-(2) pressure, reduced pressure, derived coefficient, and printed
decimal remain distinct. No accuracy certificate for the decimal is supplied. -/
def pressureFormulaReducedToEquationOfStateAt
    (framework : Framework T) (formula : T.PressureFormula)
    (equation : T.EquationOfState) (matter : T.Matter) (star : T.Star)
    (regime : Regime) : Prop :=
  let model := framework.compositionPressureModelAt matter star regime
  framework.pressureValueAt formula matter star regime = model.retainedPressure ∧
    model.neglectedIonPressure =
      framework.equationOfStateCoefficientValueAt equation *
        Real.rpow
          (framework.massDensityValueAt matter star regime)
            (4 / 3 : Real) ∧
    framework.equationOfStateCoefficientValueAt equation = model.neglectedIonCoefficient ∧
    framework.reportedEquationOfStateCoefficientAt equation =
      reportedEquationOfStateCoefficient

/-- Journal p. 82: equation (4) has exponent gamma = 4/3. -/
def equationOfStateHasFourThirdsExponentAt
    (framework : Framework T) (equation : T.EquationOfState)
    (_star : T.Star) (_regime : Regime) : Prop :=
  framework.equationOfStateExponentValueAt equation = (4 / 3 : Real)

/--
Journal p. 82: gamma = 4/3 = 1 + 1/n selects the index-three polytrope.
-/
def equationOfStateSelectsIndexThreePolytropeAt
    (framework : Framework T) (equation : T.EquationOfState)
    (polytrope : T.PolytropicModel) (_star : T.Star)
    (_regime : Regime) : Prop :=
  framework.equationOfStateExponentValueAt equation =
      1 + 1 / (framework.polytropicIndexValueAt polytrope : Real) ∧
    framework.polytropicIndexValueAt polytrope = 3

/--
Journal p. 82, equation (5). Both numbers are reports attached to the selected
computed mass. Neither an exact physical equality nor an unstated numerical
error certificate is inferred from the printed decimal values.
-/
def massNumericallyEqualsPointNineOneSolarAt
    (framework : Framework T) (mass : T.Mass) (_star : T.Star)
    (_regime : Regime) : Prop :=
  framework.reportedMassInGramsAt mass = reportedIdealWhiteDwarfMassGrams ∧
    framework.massInSolarUnitsValueAt mass =
      reportedIdealWhiteDwarfMassSolarUnits ∧
      framework.solarMassReportApproximateAt mass

/-- Journal p. 82, equation (6). -/
def stonerUniformDensityEstimateAt
    (framework : Framework T) (_model : T.ComparisonModel) (mass : T.Mass)
    (_star : T.Star) (_regime : Regime) : Prop :=
  framework.reportedMassInGramsAt mass = reportedStonerMassGrams

/-! ## Prior nonrelativistic comparison -/

def PriorNonrelativisticSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
      framework.selectedStar .nonrelativisticDegeneracy ∧
    framework.physicalStar framework.selectedStar ∧
      framework.idealWhiteDwarfAt
        framework.selectedStar .nonrelativisticDegeneracy ∧
        framework.fullyIonizedMaterialAt
          framework.fullyIonizedMatter framework.selectedStar
            .nonrelativisticDegeneracy ∧
          framework.coldDegenerateElectronGasAt
            framework.fullyIonizedMatter framework.selectedStar
              .nonrelativisticDegeneracy ∧
            framework.nonrelativisticFermiStatisticsSelectedAt
              framework.fullyIonizedMatter framework.selectedStar
                .nonrelativisticDegeneracy ∧
              framework.polytropicGasSphereSelectedAt
                framework.indexThreePolytrope framework.selectedStar
                  .nonrelativisticDegeneracy

def PriorNonrelativisticCalculation (framework : Framework T) : Prop :=
  framework.PriorNonrelativisticSetup ->
    framework.priorDensityCalculatedAt
        framework.priorDensityFormula framework.selectedStar
          .nonrelativisticDegeneracy ∧
      framework.uniformDensityModelSelectedAt
          framework.stonerUniformDensityModel framework.selectedStar
            .nonrelativisticDegeneracy ∧
        framework.priorPolytropicAgreementBetterThanUniformAt
          framework.priorDensityFormula framework.stonerUniformDensityModel
            framework.selectedStar .nonrelativisticDegeneracy

def EstablishedPriorNonrelativisticAssessment
    (framework : Framework T) : Prop :=
  framework.PriorNonrelativisticSetup ∧
    framework.PriorNonrelativisticCalculation ∧
      framework.priorDensityCalculatedAt
          framework.priorDensityFormula framework.selectedStar
            .nonrelativisticDegeneracy ∧
        framework.priorPolytropicAgreementBetterThanUniformAt
          framework.priorDensityFormula framework.stonerUniformDensityModel
            framework.selectedStar .nonrelativisticDegeneracy

theorem prior_polytropic_calculation_improves_uniform_density_comparison
    (framework : Framework T)
    (setup : framework.PriorNonrelativisticSetup)
    (calculation : framework.PriorNonrelativisticCalculation) :
    framework.EstablishedPriorNonrelativisticAssessment := by
  rcases calculation setup with ⟨density, _uniform, comparison⟩
  exact ⟨setup, calculation, density, comparison⟩

/-! ## Relativistically degenerate equation of state -/

def RelativisticEquationOfStateSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
      framework.selectedStar .extremeRelativisticDegeneracy ∧
    framework.physicalStar framework.selectedStar ∧
      framework.idealWhiteDwarfAt
        framework.selectedStar .extremeRelativisticDegeneracy ∧
        framework.fullyIonizedMaterialAt
          framework.fullyIonizedMatter framework.selectedStar
            .extremeRelativisticDegeneracy ∧
          framework.coldDegenerateElectronGasAt
            framework.fullyIonizedMatter framework.selectedStar
              .extremeRelativisticDegeneracy ∧
            framework.electronNumberDensityAboveRelativisticThresholdAt
              framework.fullyIonizedMatter framework.selectedStar
                .extremeRelativisticDegeneracy ∧
              framework.relativisticFermiStatisticsSelectedAt
                framework.fullyIonizedMatter framework.selectedStar
                  .extremeRelativisticDegeneracy ∧
                framework.PhysicalCompositionDomainAt
                  framework.fullyIonizedMatter framework.selectedStar
                    .extremeRelativisticDegeneracy ∧
                  framework.PhysicalPressureConstants

/--
The p. 81 calculation stops at the relativistic pressure formula and the
number-density/mass-density composition relation. It does not yet contain the
numerical insertion that produces equation (4).
-/
def RelativisticPressureAndCompositionCalculation
    (framework : Framework T) : Prop :=
  framework.RelativisticEquationOfStateSetup ->
    framework.relativisticDegenerateApproximationAppliesAt
        framework.fullyIonizedMatter framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      framework.relativisticFermiPressureCalculatedAt
          framework.relativisticPressureFormula framework.fullyIonizedMatter
            framework.selectedStar .extremeRelativisticDegeneracy ∧
        framework.compositionRelatesNumberAndMassDensityAt
            framework.fullyIonizedMatter framework.selectedStar
              .extremeRelativisticDegeneracy

/--
The p. 81 pressure formula and composition relation, retained together with
the regime in which they were calculated. This is the source-ordered input to
the separate p. 82 numerical reduction.
-/
def EstablishedRelativisticPressureAndComposition
    (framework : Framework T) : Prop :=
  framework.RelativisticEquationOfStateSetup ∧
    framework.RelativisticPressureAndCompositionCalculation ∧
      framework.relativisticDegenerateApproximationAppliesAt
          framework.fullyIonizedMatter framework.selectedStar
            .extremeRelativisticDegeneracy ∧
        framework.relativisticFermiPressureCalculatedAt
            framework.relativisticPressureFormula framework.fullyIonizedMatter
              framework.selectedStar .extremeRelativisticDegeneracy ∧
          framework.compositionRelatesNumberAndMassDensityAt
              framework.fullyIonizedMatter framework.selectedStar
                .extremeRelativisticDegeneracy

theorem
    relativistic_pressure_and_composition_calculation_establishes_intermediate
    (framework : Framework T)
    (setup : framework.RelativisticEquationOfStateSetup)
    (calculation : framework.RelativisticPressureAndCompositionCalculation) :
    framework.EstablishedRelativisticPressureAndComposition := by
  rcases calculation setup with ⟨approximation, pressure, composition⟩
  exact ⟨setup, calculation, approximation, pressure, composition⟩

/--
The selected relativistic regime retains Chandrasekhar's actual numerical
threshold rather than only the phrase "above threshold."
-/
theorem relativistic_setup_retains_six_times_ten_to_twenty_nine_threshold
    (framework : Framework T)
    (setup : framework.RelativisticEquationOfStateSetup) :
    framework.electronNumberDensityValueAt
        framework.fullyIonizedMatter framework.selectedStar
          .extremeRelativisticDegeneracy >
      relativisticElectronNumberDensityThreshold := by
  rcases setup with
    ⟨_valid, _physical, _ideal, _ionized, _cold, threshold, _statistics,
      _compositionDomain, _pressureConstants⟩
  simpa [electronNumberDensityAboveRelativisticThresholdAt] using threshold

/-- The relativistic source setup retains the physical domains of both formulas. -/
theorem relativistic_setup_retains_physical_pressure_and_composition_domains
    (framework : Framework T)
    (setup : framework.RelativisticEquationOfStateSetup) :
    framework.PhysicalCompositionDomainAt
        framework.fullyIonizedMatter framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      framework.PhysicalPressureConstants := by
  rcases setup with
    ⟨_valid, _physical, _ideal, _ionized, _cold, _threshold, _statistics,
      compositionDomain, pressureConstants⟩
  exact ⟨compositionDomain, pressureConstants⟩

/--
The p. 81 intermediate exposes equations (2) and (3) as value relations. The
calculation is still imported; this theorem only prevents its physical output
from collapsing to a label.
-/
theorem equations_two_and_three_retain_pressure_and_composition_values
    (framework : Framework T)
    (intermediate : framework.EstablishedRelativisticPressureAndComposition) :
    framework.pressureValueAt
        framework.relativisticPressureFormula framework.fullyIonizedMatter
          framework.selectedStar .extremeRelativisticDegeneracy =
        (1 / 8 : Real) *
          Real.rpow (3 / Real.pi) (1 / 3 : Real) *
            framework.planckConstantValue * framework.speedOfLightValue *
              Real.rpow
                (framework.electronNumberDensityValueAt
                  framework.fullyIonizedMatter framework.selectedStar
                    .extremeRelativisticDegeneracy)
                  (4 / 3 : Real) ∧
      framework.electronNumberDensityValueAt
          framework.fullyIonizedMatter framework.selectedStar
            .extremeRelativisticDegeneracy =
        framework.massDensityValueAt
            framework.fullyIonizedMatter framework.selectedStar
              .extremeRelativisticDegeneracy /
          (framework.molecularWeightValueAt framework.fullyIonizedMatter *
            framework.hydrogenAtomMassValue *
              (1 +
                framework.ionElectronRatioValueAt
                  framework.fullyIonizedMatter)) := by
  rcases intermediate with
    ⟨_setup, _calculation, _approximation, pressure, composition⟩
  constructor
  · simpa [relativisticFermiPressureCalculatedAt] using pressure
  · simpa [compositionRelatesNumberAndMassDensityAt] using composition

/-- The source pressure formula is positive only with its actual physical domain. -/
theorem established_relativistic_pressure_is_strictly_positive
    (framework : Framework T)
    (intermediate : framework.EstablishedRelativisticPressureAndComposition) :
    0 < framework.pressureValueAt
      framework.relativisticPressureFormula framework.fullyIonizedMatter
        framework.selectedStar .extremeRelativisticDegeneracy := by
  rcases intermediate with
    ⟨setup, _calculation, _approximation, pressure, _composition⟩
  obtain ⟨domain, constants⟩ :=
    framework.relativistic_setup_retains_physical_pressure_and_composition_domains
      setup
  have piFactor : 0 < Real.rpow (3 / Real.pi) (1 / 3 : Real) :=
    Real.rpow_pos_of_pos (div_pos (by norm_num) Real.pi_pos) _
  have densityFactor :
      0 < Real.rpow
        (framework.electronNumberDensityValueAt
          framework.fullyIonizedMatter framework.selectedStar
            .extremeRelativisticDegeneracy) (4 / 3 : Real) :=
    Real.rpow_pos_of_pos domain.1 _
  rw [show framework.pressureValueAt
      framework.relativisticPressureFormula framework.fullyIonizedMatter
        framework.selectedStar .extremeRelativisticDegeneracy = _ from pressure]
  exact
    mul_pos
      (mul_pos (mul_pos (mul_pos (by norm_num) piFactor) constants.1)
        constants.2)
      densityFactor

/-- The certified p. 81 output retains a physically nonzero equation-(3) denominator. -/
theorem established_composition_denominator_is_strictly_positive
    (framework : Framework T)
    (intermediate : framework.EstablishedRelativisticPressureAndComposition) :
    0 < framework.molecularWeightValueAt framework.fullyIonizedMatter *
      framework.hydrogenAtomMassValue *
        (1 + framework.ionElectronRatioValueAt framework.fullyIonizedMatter) :=
  framework.physical_composition_denominator_is_strictly_positive
    framework.fullyIonizedMatter framework.selectedStar
      .extremeRelativisticDegeneracy
        (framework
          |>.relativistic_setup_retains_physical_pressure_and_composition_domains
            intermediate.1).1

/-- A retained positive ratio makes the dropped-`f` composition equation false. -/
theorem established_positive_ion_ratio_excludes_neglected_composition
    (framework : Framework T)
    (intermediate : framework.EstablishedRelativisticPressureAndComposition)
    (ratio :
      0 < framework.ionElectronRatioValueAt framework.fullyIonizedMatter) :
    ¬framework.ionElectronRatioNeglectedCompositionAt
      framework.fullyIonizedMatter framework.selectedStar
        .extremeRelativisticDegeneracy := by
  intro neglected
  have zero :=
    framework.exact_and_neglected_composition_equations_force_zero_ion_ratio
      framework.fullyIonizedMatter framework.selectedStar
        .extremeRelativisticDegeneracy
          (framework
            |>.relativistic_setup_retains_physical_pressure_and_composition_domains
              intermediate.1).1
          intermediate.2.2.2.2 neglected
  linarith

/--
The p. 82 reduction consumes the already established p. 81 pressure and
composition output. Keeping that output packaged prevents the numerical
equation-of-state reduction from silently reusing the setup as if it were the
calculation.
-/
def RelativisticEquationOfStateReductionCalculation
    (framework : Framework T) : Prop :=
  framework.EstablishedRelativisticPressureAndComposition ->
    framework.compositionNumericalDataInsertedAt
        framework.fullyIonizedMatter framework.relativisticEquationOfState
          framework.selectedStar .extremeRelativisticDegeneracy ∧
      framework.pressureFormulaReducedToEquationOfStateAt
          framework.relativisticPressureFormula
            framework.relativisticEquationOfState
              framework.fullyIonizedMatter framework.selectedStar
                .extremeRelativisticDegeneracy ∧
        framework.equationOfStateHasFourThirdsExponentAt
          framework.relativisticEquationOfState framework.selectedStar
            .extremeRelativisticDegeneracy

/-- Both source-ordered calculations needed for equation (4). -/
def RelativisticEquationOfStateCalculation
    (framework : Framework T) : Prop :=
  framework.RelativisticPressureAndCompositionCalculation ∧
    framework.RelativisticEquationOfStateReductionCalculation

def EstablishedRelativisticEquationOfState
    (framework : Framework T) : Prop :=
  framework.RelativisticEquationOfStateSetup ∧
    framework.RelativisticEquationOfStateCalculation ∧
      framework.relativisticDegenerateApproximationAppliesAt
          framework.fullyIonizedMatter framework.selectedStar
            .extremeRelativisticDegeneracy ∧
        framework.relativisticFermiPressureCalculatedAt
            framework.relativisticPressureFormula
              framework.fullyIonizedMatter framework.selectedStar
                .extremeRelativisticDegeneracy ∧
          framework.compositionRelatesNumberAndMassDensityAt
              framework.fullyIonizedMatter framework.selectedStar
                .extremeRelativisticDegeneracy ∧
            framework.compositionNumericalDataInsertedAt
                framework.fullyIonizedMatter
                  framework.relativisticEquationOfState framework.selectedStar
                    .extremeRelativisticDegeneracy ∧
              framework.pressureFormulaReducedToEquationOfStateAt
                  framework.relativisticPressureFormula
                    framework.relativisticEquationOfState
                      framework.fullyIonizedMatter framework.selectedStar
                        .extremeRelativisticDegeneracy ∧
                framework.equationOfStateHasFourThirdsExponentAt
                  framework.relativisticEquationOfState framework.selectedStar
                    .extremeRelativisticDegeneracy

theorem
    relativistic_pressure_and_composition_feed_four_thirds_equation_of_state
    (framework : Framework T)
    (setup : framework.RelativisticEquationOfStateSetup)
    (pressureAndComposition :
      framework.RelativisticPressureAndCompositionCalculation)
    (reduction : framework.RelativisticEquationOfStateReductionCalculation) :
    framework.EstablishedRelativisticEquationOfState := by
  have intermediate :=
    framework
      |>.relativistic_pressure_and_composition_calculation_establishes_intermediate
        setup pressureAndComposition
  have reduced := reduction intermediate
  rcases intermediate with
    ⟨_setup, _calculation, approximation, pressure, composition⟩
  rcases reduced with
    ⟨numericalData, equationOfState, exponent⟩
  exact
    ⟨setup, ⟨pressureAndComposition, reduction⟩, approximation, pressure,
      composition, numericalData, equationOfState, exponent⟩

theorem relativistic_fermi_calculation_establishes_four_thirds_equation_of_state
    (framework : Framework T)
    (setup : framework.RelativisticEquationOfStateSetup)
    (calculation : framework.RelativisticEquationOfStateCalculation) :
    framework.EstablishedRelativisticEquationOfState := by
  exact
    framework
      |>.relativistic_pressure_and_composition_feed_four_thirds_equation_of_state
        setup calculation.1 calculation.2

/--
Equation (4) retains the reduced pressure-density relation, the printed
coefficient report, and the exponent without identifying exact and reduced pressures.
-/
theorem equation_four_retains_coefficient_and_four_thirds_exponent
    (framework : Framework T)
    (equationOfState : framework.EstablishedRelativisticEquationOfState) :
    (framework.compositionPressureModelAt framework.fullyIonizedMatter
        framework.selectedStar .extremeRelativisticDegeneracy).neglectedIonPressure =
        framework.equationOfStateCoefficientValueAt
            framework.relativisticEquationOfState *
          Real.rpow
            (framework.massDensityValueAt
              framework.fullyIonizedMatter framework.selectedStar
                .extremeRelativisticDegeneracy)
              (4 / 3 : Real) ∧
      framework.reportedEquationOfStateCoefficientAt
          framework.relativisticEquationOfState =
        reportedEquationOfStateCoefficient ∧
        framework.equationOfStateExponentValueAt
            framework.relativisticEquationOfState = (4 / 3 : Real) := by
  rcases equationOfState with
    ⟨_setup, _calculation, _approximation, _pressure, _composition,
      _numericalData, reduction, exponent⟩
  rcases reduction with ⟨_retainedPressure, pressureDensity, _derivedCoefficient, coefficient⟩
  simpa [pressureFormulaReducedToEquationOfStateAt,
    equationOfStateHasFourThirdsExponentAt] using
      ⟨pressureDensity, coefficient, exponent⟩

/--
The p. 82 reduction keeps the inserted molecular weight and the paper's
qualitative negligible-ratio premise visible alongside equation (4).
-/
theorem equation_four_reduction_retains_composition_input
    (framework : Framework T)
    (equationOfState : framework.EstablishedRelativisticEquationOfState) :
    framework.molecularWeightValueAt framework.fullyIonizedMatter =
        (5 / 2 : Real) ∧
      framework.ionElectronRatioNegligibleForReductionAt
        framework.fullyIonizedMatter framework.relativisticEquationOfState
          framework.selectedStar .extremeRelativisticDegeneracy := by
  rcases equationOfState with
    ⟨_setup, _calculation, _approximation, _pressure, _composition,
      numericalData, _reduction, _exponent⟩
  simpa [compositionNumericalDataInsertedAt] using numericalData

theorem equation_four_retains_the_derived_coefficient_model
    (framework : Framework T) (equationOfState : framework.EstablishedRelativisticEquationOfState) :
    (framework.compositionPressureModelAt framework.fullyIonizedMatter
      framework.selectedStar .extremeRelativisticDegeneracy).PhysicalDomain ∧
      framework.equationOfStateCoefficientValueAt framework.relativisticEquationOfState =
        (framework.compositionPressureModelAt framework.fullyIonizedMatter
          framework.selectedStar .extremeRelativisticDegeneracy).neglectedIonCoefficient := by
  rcases equationOfState with ⟨setup, _calculation, _approximation, _pressure, _composition,
    _numerical, reduction, _exponent⟩
  obtain ⟨domain, constants⟩ := framework.relativistic_setup_retains_physical_pressure_and_composition_domains setup
  exact ⟨framework.the_composition_pressure_model_has_physical_domain _ _ _ domain constants, reduction.2.2.1⟩

theorem equation_four_retains_the_composition_correction_to_physical_pressure
    (framework : Framework T) (equationOfState : framework.EstablishedRelativisticEquationOfState) :
    framework.pressureValueAt framework.relativisticPressureFormula framework.fullyIonizedMatter
      framework.selectedStar .extremeRelativisticDegeneracy =
        (framework.equationOfStateCoefficientValueAt framework.relativisticEquationOfState *
          Real.rpow (framework.massDensityValueAt framework.fullyIonizedMatter
            framework.selectedStar .extremeRelativisticDegeneracy) (4 / 3 : Real)) /
          Real.rpow (1 + framework.ionElectronRatioValueAt framework.fullyIonizedMatter) (4 / 3 : Real) := by
  have domain := (framework.equation_four_retains_the_derived_coefficient_model equationOfState).1
  rcases equationOfState with ⟨_setup, _calculation, _approximation, _pressure, _composition,
    _numerical, reduction, _exponent⟩
  rw [reduction.1,
    CompositionPressureModel.the_retained_pressure_keeps_the_composition_factor _ domain, reduction.2.1]
  rfl

theorem equation_four_positive_ion_fraction_keeps_nonzero_pressure_error
    (framework : Framework T) (equationOfState : framework.EstablishedRelativisticEquationOfState)
    (positive : 0 < framework.ionElectronRatioValueAt framework.fullyIonizedMatter) :
    framework.pressureValueAt framework.relativisticPressureFormula framework.fullyIonizedMatter
      framework.selectedStar .extremeRelativisticDegeneracy <
        framework.equationOfStateCoefficientValueAt framework.relativisticEquationOfState *
          Real.rpow (framework.massDensityValueAt framework.fullyIonizedMatter
            framework.selectedStar .extremeRelativisticDegeneracy) (4 / 3 : Real) := by
  have domain := (framework.equation_four_retains_the_derived_coefficient_model equationOfState).1
  have lower := (framework.compositionPressureModelAt framework.fullyIonizedMatter
    framework.selectedStar .extremeRelativisticDegeneracy).a_positive_ion_fraction_strictly_lowers_the_retained_pressure
      domain positive
  rcases equationOfState with ⟨_setup, _calculation, _approximation, _pressure, _composition,
    _numerical, reduction, _exponent⟩
  rw [← reduction.1, reduction.2.1] at lower
  exact lower

/-- Equation (4) inherits exact equation (3), its physical domain, and the approximation premise. -/
theorem equation_four_retains_exact_composition_and_controlled_approximation
    (framework : Framework T)
    (equationOfState : framework.EstablishedRelativisticEquationOfState) :
    framework.PhysicalCompositionDomainAt
        framework.fullyIonizedMatter framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      framework.compositionRelatesNumberAndMassDensityAt
          framework.fullyIonizedMatter framework.selectedStar
            .extremeRelativisticDegeneracy ∧
        framework.molecularWeightValueAt framework.fullyIonizedMatter =
            (5 / 2 : Real) ∧
          framework.ionElectronRatioNegligibleForReductionAt
            framework.fullyIonizedMatter framework.relativisticEquationOfState
              framework.selectedStar .extremeRelativisticDegeneracy := by
  rcases equationOfState with
    ⟨setup, _calculation, _approximation, _pressure, composition,
      numericalData, _reduction, _exponent⟩
  exact
    ⟨(framework
        |>.relativistic_setup_retains_physical_pressure_and_composition_domains
          setup).1,
      composition,
      by simpa [compositionNumericalDataInsertedAt] using numericalData⟩

/-- Calling a positive `f` negligible never makes its omitted formula exact. -/
theorem equation_four_positive_ion_ratio_excludes_neglected_composition
    (framework : Framework T)
    (equationOfState : framework.EstablishedRelativisticEquationOfState)
    (ratio :
      0 < framework.ionElectronRatioValueAt framework.fullyIonizedMatter) :
    ¬framework.ionElectronRatioNeglectedCompositionAt
      framework.fullyIonizedMatter framework.selectedStar
        .extremeRelativisticDegeneracy := by
  intro neglected
  obtain ⟨domain, composition, _molecularWeight, _approximation⟩ :=
    framework.equation_four_retains_exact_composition_and_controlled_approximation
      equationOfState
  have zero :=
    framework.exact_and_neglected_composition_equations_force_zero_ion_ratio
      framework.fullyIonizedMatter framework.selectedStar
        .extremeRelativisticDegeneracy domain composition neglected
  linarith

/-! ## Index-three polytrope and unique mass -/

def PolytropicMassLocalSetup (framework : Framework T) : Prop :=
  framework.newtonianPolytropicGravitySelectedAt
      framework.newtonianPolytropicGravity framework.selectedStar
        .extremeRelativisticDegeneracy ∧
    framework.polytropicGasSphereSelectedAt
        framework.indexThreePolytrope framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      framework.indexThreePolytropicMassRelationImportedAt
        framework.indexThreePolytrope framework.polytropicMassFormula
          framework.selectedStar .extremeRelativisticDegeneracy

def PolytropicMassCalculation (framework : Framework T) : Prop :=
  framework.EstablishedRelativisticEquationOfState ->
    framework.PolytropicMassLocalSetup ->
    framework.equationOfStateExponentValueAt framework.relativisticEquationOfState =
        1 + 1 / (framework.polytropicIndexValueAt framework.indexThreePolytrope : Real) ∧
      (framework.polytropicMassModelAt framework.polytropicMassFormula).pressureCoefficient =
        framework.equationOfStateCoefficientValueAt framework.relativisticEquationOfState ∧
      0 < framework.centralPotentialValueAt framework.selectedStar .extremeRelativisticDegeneracy ∧
      framework.massInGramsValueAt framework.selectedMass =
        (framework.polytropicMassModelAt framework.polytropicMassFormula).surfaceMass
          (framework.centralPotentialValueAt framework.selectedStar .extremeRelativisticDegeneracy) ∧
          framework.massNumericallyEqualsPointNineOneSolarAt
            framework.selectedMass framework.selectedStar
              .extremeRelativisticDegeneracy

/-- Eddington's gamma = 1 + 1/n and the calculated gamma determine n, not its name. -/
theorem four_thirds_polytropic_exponent_forces_index_three (index : Nat)
    (exponent : (4 / 3 : Real) = 1 + 1 / (index : Real)) : index = 3 := by
  have reciprocal : (1 : Real) / (index : Real) = 1 / 3 := by linarith
  have nonzero : (index : Real) ≠ 0 := by
    intro zero
    have contradiction : (0 : Real) = 1 / 3 := by
      simpa only [zero, div_zero] using reciprocal
    norm_num at contradiction
  field_simp [nonzero] at reciprocal
  exact_mod_cast reciprocal.symm

def EstablishedUniquePolytropicMass (framework : Framework T) : Prop :=
  framework.EstablishedRelativisticEquationOfState ∧
    framework.PolytropicMassLocalSetup ∧
      framework.PolytropicMassCalculation ∧
        framework.equationOfStateSelectsIndexThreePolytropeAt
            framework.relativisticEquationOfState framework.indexThreePolytrope
              framework.selectedStar .extremeRelativisticDegeneracy ∧
          framework.polytropicMassRelationAppliedAt
              framework.polytropicMassFormula
                framework.relativisticEquationOfState framework.selectedStar
                  .extremeRelativisticDegeneracy ∧
            framework.uniqueModelMassCalculatedAt
                framework.polytropicMassFormula framework.selectedMass
                  framework.selectedStar .extremeRelativisticDegeneracy ∧
              framework.massNumericallyEqualsPointNineOneSolarAt
                framework.selectedMass framework.selectedStar
                  .extremeRelativisticDegeneracy

theorem index_three_polytrope_establishes_unique_model_mass
    (framework : Framework T)
    (equationOfState : framework.EstablishedRelativisticEquationOfState)
    (setup : framework.PolytropicMassLocalSetup)
    (calculation : framework.PolytropicMassCalculation) :
    framework.EstablishedUniquePolytropicMass := by
  rcases calculation equationOfState setup with
    ⟨exponent, coefficient, centralPositive, realization, numerical⟩
  let model := framework.polytropicMassModelAt framework.polytropicMassFormula
  obtain ⟨_selectedPolytrope, domain, surface, ode⟩ := setup.2.2
  have gamma := (framework.equation_four_retains_coefficient_and_four_thirds_exponent
    equationOfState).2.2
  have index := four_thirds_polytropic_exponent_forces_index_three
    (framework.polytropicIndexValueAt framework.indexThreePolytrope) (gamma.symm.trans exponent)
  have selection : framework.equationOfStateSelectsIndexThreePolytropeAt
      framework.relativisticEquationOfState framework.indexThreePolytrope
      framework.selectedStar .extremeRelativisticDegeneracy := ⟨exponent, index⟩
  have actualMass : framework.massInGramsValueAt framework.selectedMass = model.uniqueMass :=
    realization.trans (model.actual_surface_mass_is_independent_of_central_potential
      domain surface _ centralPositive)
  have relation : framework.polytropicMassRelationAppliedAt framework.polytropicMassFormula
      framework.relativisticEquationOfState framework.selectedStar .extremeRelativisticDegeneracy := by
    refine ⟨coefficient, ?_⟩
    rw [model.actual_surface_mass_is_independent_of_central_potential domain surface _ centralPositive]
    exact model.unique_mass_satisfies_printed_relation domain surface
  have mass : framework.uniqueModelMassCalculatedAt framework.polytropicMassFormula
      framework.selectedMass framework.selectedStar .extremeRelativisticDegeneracy := by
    refine ⟨actualMass, ?_, ?_, ?_, ?_, ?_⟩
    · rw [actualMass]
      exact model.unique_mass_satisfies_printed_relation domain surface
    · intro candidate equation
      rw [actualMass]
      exact model.printed_relation_has_only_one_positive_mass domain surface candidate equation
    · intro centralPotential positive
      rw [actualMass]
      exact model.actual_surface_mass_is_independent_of_central_potential
        domain surface centralPotential positive
    · exact model.profile.index_three_equation_derives_enclosed_mass_balance ode
    · exact model.physical_polytrope_establishes_radial_equilibrium ⟨domain, surface, ode⟩
  exact
    ⟨equationOfState, setup, calculation, selection, relation, mass,
      numerical⟩

/-- The mass route retains the source's gamma = 1 + 1/n, n = 3 selection. -/
theorem index_three_selection_retains_gamma_relation_and_index
    (framework : Framework T)
    (mass : framework.EstablishedUniquePolytropicMass) :
    framework.equationOfStateExponentValueAt
        framework.relativisticEquationOfState =
        1 + 1 / (framework.polytropicIndexValueAt
          framework.indexThreePolytrope : Real) ∧
      framework.polytropicIndexValueAt framework.indexThreePolytrope = 3 := by
  rcases mass with
    ⟨_equationOfState, _setup, _calculation, selection, _relation,
      _uniqueMass, _numerical⟩
  simpa [equationOfStateSelectsIndexThreePolytropeAt] using selection

/-- Every positive central potential in the fixed profile family gives the same actual mass. -/
theorem unique_polytropic_mass_retains_actual_surface_mass
    (framework : Framework T) (mass : framework.EstablishedUniquePolytropicMass)
    (centralPotential : Real) (positive : 0 < centralPotential) :
    (framework.polytropicMassModelAt framework.polytropicMassFormula).surfaceMass centralPotential =
      framework.massInGramsValueAt framework.selectedMass :=
  mass.2.2.2.2.2.1.2.2.2.1 centralPotential positive

/-- The computed positive mass satisfies the source's actual G, K, and surface-coefficient equation. -/
theorem unique_polytropic_mass_retains_printed_relation
    (framework : Framework T) (mass : framework.EstablishedUniquePolytropicMass) :
    (framework.polytropicMassModelAt framework.polytropicMassFormula).PrintedMassRelationAt
      (framework.massInGramsValueAt framework.selectedMass) :=
  mass.2.2.2.2.2.1.2.1

/-- Any other positive solution of the same mass equation has the same computed mass. -/
theorem unique_polytropic_mass_excludes_distinct_positive_solution
    (framework : Framework T) (mass : framework.EstablishedUniquePolytropicMass)
    (candidate : Real)
    (equation : (framework.polytropicMassModelAt framework.polytropicMassFormula).PrintedMassRelationAt
      candidate) : candidate = framework.massInGramsValueAt framework.selectedMass :=
  mass.2.2.2.2.2.1.2.2.1 candidate equation

/-- The imported ODE is consumed in the completed route, not merely attached as metadata. -/
theorem unique_polytropic_mass_retains_local_density_balance
    (framework : Framework T) (mass : framework.EstablishedUniquePolytropicMass)
    (coordinate : Real) (positive : 0 < coordinate)
    (interior : coordinate <
      (framework.polytropicMassModelAt framework.polytropicMassFormula).profile.surface) :
    HasDerivAt
      (framework.polytropicMassModelAt framework.polytropicMassFormula).profile.enclosedMass
      (coordinate ^ 2 *
        (framework.polytropicMassModelAt framework.polytropicMassFormula).profile.potential coordinate ^ 3)
      coordinate :=
  mass.2.2.2.2.2.1.2.2.2.2.1 coordinate positive interior

/-- The completed mass route includes actual Newtonian radial equilibrium for its homologous family. -/
theorem unique_polytropic_mass_retains_actual_radial_equilibrium
    (framework : Framework T) (mass : framework.EstablishedUniquePolytropicMass)
    (centralPotential : Real) (positive : 0 < centralPotential) :
    (framework.polytropicMassModelAt framework.polytropicMassFormula).RadialEquilibriumAt
      centralPotential :=
  mass.2.2.2.2.2.1.2.2.2.2.2 centralPotential positive

/-- A concrete point in every positive-central-potential member consumes the shared physical result. -/
theorem unique_polytropic_mass_exhibits_nonvacuous_radial_mass_growth
    (framework : Framework T) (mass : framework.EstablishedUniquePolytropicMass)
    (centralPotential : Real) (positive : 0 < centralPotential) :
    ((framework.polytropicMassModelAt framework.polytropicMassFormula).radialMassProfile
      centralPotential).NonvacuousMassGrowthAt
        ((framework.polytropicMassModelAt framework.polytropicMassFormula).radius centralPotential / 2) := by
  let model := framework.polytropicMassModelAt framework.polytropicMassFormula
  have physical : model.PhysicalPolytropeAt := mass.2.1.2.2.2
  have radiusPositive := model.radius_is_positive physical.1 physical.2.1 centralPotential positive
  have radial := framework.unique_polytropic_mass_retains_actual_radial_equilibrium
    mass centralPotential positive (model.radius centralPotential / 2) (by positivity) (by linarith)
  exact radial.2.2.2.1

/--
Equation (5) retains both of Chandrasekhar's numerical reports. The solar
value is explicitly marked as the paper's nearly-equal report rather than
silently reconstructed from an unstated solar-mass conversion.
-/
theorem equation_five_retains_gram_and_solar_mass_reports
    (framework : Framework T)
    (mass : framework.EstablishedUniquePolytropicMass) :
    framework.reportedMassInGramsAt framework.selectedMass =
        reportedIdealWhiteDwarfMassGrams ∧
      framework.massInSolarUnitsValueAt framework.selectedMass =
        reportedIdealWhiteDwarfMassSolarUnits ∧
        framework.solarMassReportApproximateAt framework.selectedMass := by
  rcases mass with
    ⟨_equationOfState, _setup, _calculation, _selection, _relation,
      _uniqueMass, numerical⟩
  simpa [massNumericallyEqualsPointNineOneSolarAt] using numerical

/-! ## Model-scoped maximum-mass interpretation -/

def MaximumMassInterpretationLocalSetup (framework : Framework T) : Prop :=
  framework.idealExtremeDegeneracyConditionsAt
    framework.selectedStar framework.fullyIonizedMatter
      .extremeRelativisticDegeneracy

def MaximumMassInterpretation (framework : Framework T) : Prop :=
  framework.EstablishedUniquePolytropicMass ->
    framework.MaximumMassInterpretationLocalSetup ->
    framework.massInterpretedAsUpperLimitAt
        framework.selectedMass framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      framework.stonerUniformDensityEstimateAt
          framework.stonerUniformDensityModel framework.stonerMass
            framework.selectedStar .extremeRelativisticDegeneracy ∧
        framework.modelMassComparedWithStonerAt
            framework.selectedMass framework.stonerMass
              framework.selectedStar .extremeRelativisticDegeneracy ∧
          framework.agreementWithUniformEstimateCalledSurprisingAt
              framework.selectedMass framework.stonerMass
                framework.selectedStar .extremeRelativisticDegeneracy ∧
            framework.nonrelativisticUniformDensityDeviationsSeriousAt
              framework.stonerUniformDensityModel framework.selectedStar
                .nonrelativisticDegeneracy

def EstablishedIdealWhiteDwarfMassLimit
    (framework : Framework T) : Prop :=
  framework.EstablishedUniquePolytropicMass ∧
    framework.MaximumMassInterpretationLocalSetup ∧
      framework.MaximumMassInterpretation ∧
      framework.massInterpretedAsUpperLimitAt
          framework.selectedMass framework.selectedStar
            .extremeRelativisticDegeneracy ∧
        framework.modelMassComparedWithStonerAt
            framework.selectedMass framework.stonerMass
              framework.selectedStar .extremeRelativisticDegeneracy ∧
          framework.agreementWithUniformEstimateCalledSurprisingAt
            framework.selectedMass framework.stonerMass
              framework.selectedStar .extremeRelativisticDegeneracy

theorem ideal_extreme_degeneracy_mass_is_interpreted_as_upper_limit
    (framework : Framework T)
    (mass : framework.EstablishedUniquePolytropicMass)
    (setup : framework.MaximumMassInterpretationLocalSetup)
    (interpretation : framework.MaximumMassInterpretation) :
    framework.EstablishedIdealWhiteDwarfMassLimit := by
  rcases interpretation mass setup with
    ⟨upperLimit, _stoner, comparison, surprising, _nonrelDeviation⟩
  exact ⟨mass, setup, interpretation, upperLimit, comparison, surprising⟩

/-- Equation (6) remains a separate numerical comparison datum. -/
theorem equation_six_retains_stoner_uniform_density_mass_report
    (framework : Framework T)
    (limit : framework.EstablishedIdealWhiteDwarfMassLimit) :
    framework.reportedMassInGramsAt framework.stonerMass =
      reportedStonerMassGrams := by
  rcases limit with
    ⟨mass, setup, interpretation, _upperLimit, _comparison, _surprising⟩
  rcases interpretation mass setup with
    ⟨_upper, stoner, _compared, _calledSurprising, _deviations⟩
  simpa [stonerUniformDensityEstimateAt] using stoner

/-- The computed ideal mass, not its printed decimal, bounds every supported model. -/
theorem ideal_white_dwarf_limit_retains_inhabited_universal_gram_bound
    (framework : Framework T)
    (limit : framework.EstablishedIdealWhiteDwarfMassLimit) :
    framework.idealEquilibriumMassSupportedAt
        framework.selectedMass framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      ∀ candidate,
        framework.idealEquilibriumMassSupportedAt
            candidate framework.selectedStar
              .extremeRelativisticDegeneracy →
          framework.massInGramsValueAt candidate ≤
            (framework.polytropicMassModelAt framework.polytropicMassFormula).uniqueMass := by
  rcases limit with
    ⟨mass, _setup, _interpretation, upperLimit, _comparison, _surprising⟩
  have computed := mass.2.2.2.2.2.1.1
  refine ⟨upperLimit.2.2.1, ?_⟩
  intro candidate supported
  have bound := (upperLimit.2.2.2 candidate supported).2
  rwa [computed] at bound

def CompleteScopedResult (framework : Framework T) : Prop :=
  framework.EstablishedPriorNonrelativisticAssessment ∧
    framework.EstablishedRelativisticEquationOfState ∧
      framework.EstablishedUniquePolytropicMass ∧
        framework.EstablishedIdealWhiteDwarfMassLimit

/-- The assembled source result retains the actual nonvacuous mass maximum. -/
theorem complete_result_retains_inhabited_universal_gram_bound
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.idealEquilibriumMassSupportedAt
        framework.selectedMass framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      ∀ candidate,
        framework.idealEquilibriumMassSupportedAt
            candidate framework.selectedStar
              .extremeRelativisticDegeneracy →
          framework.massInGramsValueAt candidate ≤
            (framework.polytropicMassModelAt framework.polytropicMassFormula).uniqueMass :=
  framework.ideal_white_dwarf_limit_retains_inhabited_universal_gram_bound
    complete.2.2.2

/-- The final stellar result still distinguishes exact composition from the reduction premise. -/
theorem complete_result_retains_exact_composition_and_controlled_approximation
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.PhysicalCompositionDomainAt
        framework.fullyIonizedMatter framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      framework.compositionRelatesNumberAndMassDensityAt
          framework.fullyIonizedMatter framework.selectedStar
            .extremeRelativisticDegeneracy ∧
        framework.molecularWeightValueAt framework.fullyIonizedMatter =
            (5 / 2 : Real) ∧
          framework.ionElectronRatioNegligibleForReductionAt
            framework.fullyIonizedMatter framework.relativisticEquationOfState
              framework.selectedStar .extremeRelativisticDegeneracy :=
  framework.equation_four_retains_exact_composition_and_controlled_approximation
    complete.2.1

theorem independent_routes_establish_complete_scoped_result
    (framework : Framework T)
    (prior : framework.EstablishedPriorNonrelativisticAssessment)
    (equationOfState : framework.EstablishedRelativisticEquationOfState)
    (mass : framework.EstablishedUniquePolytropicMass)
    (limit : framework.EstablishedIdealWhiteDwarfMassLimit) :
    framework.CompleteScopedResult :=
  ⟨prior, equationOfState, mass, limit⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesStar .idealWhiteDwarfModel framework.selectedStar ∧
    framework.starRepresentsWorld
      framework.selectedStar .selectedIdealWhiteDwarf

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
The source-native input boundary for grounding the selected white-dwarf
mass-limit model. It retains the physical ideal white dwarf, extreme
relativistic electron-degeneracy regime, selected Newtonian polytropic
construction, and imported index-three mass relation. The four-thirds
equation, its selection of `n = 3`, the unique mass, numerical value, retained
ideal-limit scope, and upper-limit interpretation remain outputs. The ideal
extreme-degeneracy conditions are setup assumptions; the retained-scope
output explicitly carries those conditions into the result.
-/
def SelectedIdealWhiteDwarfMassLimitSetup
    (framework : Framework T) : Prop :=
  framework.validity.validAt
      framework.selectedStar .extremeRelativisticDegeneracy ∧
    framework.physicalStar framework.selectedStar ∧
      framework.idealWhiteDwarfAt
          framework.selectedStar .extremeRelativisticDegeneracy ∧
        framework.fullyIonizedMaterialAt
            framework.fullyIonizedMatter framework.selectedStar
              .extremeRelativisticDegeneracy ∧
          framework.coldDegenerateElectronGasAt
              framework.fullyIonizedMatter framework.selectedStar
                .extremeRelativisticDegeneracy ∧
            framework.electronNumberDensityAboveRelativisticThresholdAt
                framework.fullyIonizedMatter framework.selectedStar
                  .extremeRelativisticDegeneracy ∧
              framework.relativisticFermiStatisticsSelectedAt
                  framework.fullyIonizedMatter framework.selectedStar
                    .extremeRelativisticDegeneracy ∧
                framework.PhysicalCompositionDomainAt
                    framework.fullyIonizedMatter framework.selectedStar
                      .extremeRelativisticDegeneracy ∧
                  framework.PhysicalPressureConstants ∧
                    framework.newtonianPolytropicGravitySelectedAt
                        framework.newtonianPolytropicGravity framework.selectedStar
                          .extremeRelativisticDegeneracy ∧
                      framework.polytropicGasSphereSelectedAt
                          framework.indexThreePolytrope framework.selectedStar
                            .extremeRelativisticDegeneracy ∧
                        framework.indexThreePolytropicMassRelationImportedAt
                            framework.indexThreePolytrope
                              framework.polytropicMassFormula framework.selectedStar
                                .extremeRelativisticDegeneracy ∧
                          framework.idealExtremeDegeneracyConditionsAt
                            framework.selectedStar framework.fullyIonizedMatter
                              .extremeRelativisticDegeneracy

theorem established_limit_exposes_selected_ideal_white_dwarf_setup
    (framework : Framework T)
    (limit : framework.EstablishedIdealWhiteDwarfMassLimit) :
    framework.SelectedIdealWhiteDwarfMassLimitSetup := by
  rcases limit.1 with
    ⟨equationOfState, massSetup, _massCalculation, _selection, _relation,
      _mass, _numerical⟩
  rcases equationOfState.1 with
    ⟨valid, physical, ideal, fullyIonized, cold, threshold,
      relativisticStatistics, compositionDomain, pressureConstants⟩
  rcases massSetup with ⟨gravity, polytrope, importedRelation⟩
  exact
    ⟨valid, physical, ideal, fullyIonized, cold, threshold,
      relativisticStatistics, compositionDomain, pressureConstants, gravity,
      polytrope, importedRelation, limit.2.1⟩

/-! ## Shared self-gravitating equilibrium mass-limit component -/

def selectedEquilibriumMassConstruction
    (framework : Framework T) : EquilibriumMassConstruction T where
  polytropicModel := framework.indexThreePolytrope
  massFormula := framework.polytropicMassFormula

def selectedSelfGravitatingMassLimitContext
    (framework : Framework T) :
    SelfGravitatingMassLimitContext
      T.Star T.Matter T.GravityDescription T.EquationOfState
        (EquilibriumMassConstruction T) T.Mass Regime where
  selectedBody := framework.selectedStar
  selectedMatter := framework.fullyIonizedMatter
  selectedGravity := framework.newtonianPolytropicGravity
  selectedEquationOfState := framework.relativisticEquationOfState
  selectedConstruction := framework.selectedEquilibriumMassConstruction
  selectedMassLimit := framework.selectedMass
  selectedRegime := .extremeRelativisticDegeneracy
  validity := framework.validity
  physicalBody := framework.physicalStar
  coldDegeneracyPressureSupportAt := fun matter star regime =>
    matter = framework.fullyIonizedMatter ∧
      star = framework.selectedStar ∧
        regime = .extremeRelativisticDegeneracy ∧
          framework.fullyIonizedMaterialAt matter star regime ∧
            framework.coldDegenerateElectronGasAt matter star regime ∧
              framework.electronNumberDensityAboveRelativisticThresholdAt
                matter star regime
  gravityDescriptionSelectedAt := fun gravity star regime =>
    gravity = framework.newtonianPolytropicGravity ∧
      star = framework.selectedStar ∧
        regime = .extremeRelativisticDegeneracy ∧
          framework.newtonianPolytropicGravitySelectedAt gravity star regime
  equationOfStateSelectedAt := fun equation matter star regime =>
    equation = framework.relativisticEquationOfState ∧
      matter = framework.fullyIonizedMatter ∧
        star = framework.selectedStar ∧
          regime = .extremeRelativisticDegeneracy ∧
            framework.relativisticFermiStatisticsSelectedAt
              matter star regime
  equilibriumConstructionSelectedAt :=
    fun construction gravity equation star regime =>
      construction = framework.selectedEquilibriumMassConstruction ∧
        gravity = framework.newtonianPolytropicGravity ∧
          equation = framework.relativisticEquationOfState ∧
            star = framework.selectedStar ∧
              regime = .extremeRelativisticDegeneracy ∧
                framework.polytropicGasSphereSelectedAt
                    construction.polytropicModel star regime ∧
                  framework.indexThreePolytropicMassRelationImportedAt
                    construction.polytropicModel construction.massFormula
                      star regime
  equationOfStateCalculatedAt := fun equation matter star regime =>
    equation = framework.relativisticEquationOfState ∧
      matter = framework.fullyIonizedMatter ∧
        star = framework.selectedStar ∧
          regime = .extremeRelativisticDegeneracy ∧
            framework.relativisticFermiPressureCalculatedAt
                framework.relativisticPressureFormula matter star regime ∧
              framework.pressureFormulaReducedToEquationOfStateAt
                  framework.relativisticPressureFormula equation matter
                    star regime ∧
                framework.equationOfStateHasFourThirdsExponentAt
                  equation star regime
  equilibriumMassCalculatedAt := fun construction mass star regime =>
    construction = framework.selectedEquilibriumMassConstruction ∧
      mass = framework.selectedMass ∧
        star = framework.selectedStar ∧
          regime = .extremeRelativisticDegeneracy ∧
            framework.equationOfStateSelectsIndexThreePolytropeAt
                framework.relativisticEquationOfState
                  construction.polytropicModel star regime ∧
              framework.polytropicMassRelationAppliedAt
                  construction.massFormula
                    framework.relativisticEquationOfState star regime ∧
                framework.uniqueModelMassCalculatedAt
                  construction.massFormula mass star regime
  finiteEquilibriumMassLimitCalculatedAt := fun mass star regime =>
    mass = framework.selectedMass ∧
      star = framework.selectedStar ∧
        regime = .extremeRelativisticDegeneracy ∧
          framework.massNumericallyEqualsPointNineOneSolarAt mass star regime
  maximumEquilibriumMassInterpretedAt := fun mass star regime =>
    mass = framework.selectedMass ∧
      star = framework.selectedStar ∧
        regime = .extremeRelativisticDegeneracy ∧
          framework.massInterpretedAsUpperLimitAt mass star regime
  modelScopeRetainedAt := fun mass star regime =>
    mass = framework.selectedMass ∧
      star = framework.selectedStar ∧
        regime = .extremeRelativisticDegeneracy ∧
          framework.idealExtremeDegeneracyConditionsAt
            star framework.fullyIonizedMatter regime

def selectedSelfGravitatingMassLimitModel
    (framework : Framework T) :
    SelfGravitatingMassLimitModel
      T.Star T.Matter T.GravityDescription T.EquationOfState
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
    (setup : framework.SelectedIdealWhiteDwarfMassLimitSetup) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.SelectedEquilibriumLimitSetupAt
        framework.selectedSelfGravitatingMassLimitModel := by
  rcases setup with
    ⟨valid, _physicalIdeal, _idealWhiteDwarf, fullyIonized, cold, threshold,
      relativisticStatistics, _compositionDomain, _pressureConstants, gravity,
      polytrope, importedRelation, _idealConditions⟩
  exact
    ⟨framework.self_gravitating_mass_limit_model_retains_paper_semantics,
      ⟨_physicalIdeal, valid,
        ⟨rfl, rfl, rfl, fullyIonized, cold, threshold⟩,
        ⟨rfl, rfl, rfl, gravity⟩,
        ⟨rfl, rfl, rfl, rfl, relativisticStatistics⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, polytrope,
          importedRelation⟩⟩⟩

def selectedSelfGravitatingMassLimitInterpretation
    (framework : Framework T) :
    SelfGravitatingMassLimitInterpretation
      Theory World T.Star T.Matter T.GravityDescription T.EquationOfState
        (EquilibriumMassConstruction T) T.Mass Regime where
  theoryUsesMassLimitModel := fun theory model =>
    theory = .idealWhiteDwarfModel ∧
      framework.theoryUsesStar theory model.body
  massLimitModelRepresentsWorld := fun model world =>
    world = .selectedIdealWhiteDwarf ∧
      framework.starRepresentsWorld model.body world
  theoryClaim := fun theory model claim =>
    theory = .idealWhiteDwarfModel ∧
      (framework.selectedSelfGravitatingMassLimitContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedIdealWhiteDwarf ∧
      (framework.selectedSelfGravitatingMassLimitContext
        |>.SharedClaimHoldsAt model claim)

theorem ideal_white_dwarf_limit_makes_shared_mass_limit_route_applicable
    (framework : Framework T)
    (limit : framework.EstablishedIdealWhiteDwarfMassLimit) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.EquilibriumMassLimitRouteApplicableAt
        framework.selectedSelfGravitatingMassLimitModel := by
  have mass : framework.EstablishedUniquePolytropicMass := limit.1
  have equationOfState : framework.EstablishedRelativisticEquationOfState :=
    mass.1
  have selectedSetup :=
    framework.paper_inputs_make_shared_selected_equilibrium_limit_setup
      (framework.established_limit_exposes_selected_ideal_white_dwarf_setup
        limit)
  have calculation :
      framework.selectedSelfGravitatingMassLimitContext
        |>.EquilibriumLimitCalculationAt
          framework.selectedSelfGravitatingMassLimitModel := by
    intro _selectedSetup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, equationOfState.2.2.2.1,
          equationOfState.2.2.2.2.2.2.1,
          equationOfState.2.2.2.2.2.2.2⟩,
        ⟨rfl, rfl, rfl, rfl, mass.2.2.2.1,
          mass.2.2.2.2.1, mass.2.2.2.2.2.1⟩,
        ⟨rfl, rfl, rfl, mass.2.2.2.2.2.2⟩,
        ⟨rfl, rfl, rfl, limit.2.1⟩⟩
  have interpretationBridge :
      framework.selectedSelfGravitatingMassLimitContext
        |>.MaximumEquilibriumInterpretationBridgeAt
          framework.selectedSelfGravitatingMassLimitModel := by
    intro _setup _massCalculation _finiteLimit _scope
    exact ⟨rfl, rfl, rfl, limit.2.2.2.1⟩
  exact
    framework.selectedSelfGravitatingMassLimitContext
      |>.setup_calculation_and_interpretation_make_mass_limit_route_applicable
        selectedSetup.1 selectedSetup.2 calculation interpretationBridge

theorem ideal_white_dwarf_route_establishes_shared_mass_limit
    (framework : Framework T)
    (limit : framework.EstablishedIdealWhiteDwarfMassLimit) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.EstablishedSelfGravitatingEquilibriumMassLimitAt
        framework.selectedSelfGravitatingMassLimitModel :=
  framework.selectedSelfGravitatingMassLimitContext
    |>.applicable_route_establishes_self_gravitating_equilibrium_mass_limit
      (framework.ideal_white_dwarf_limit_makes_shared_mass_limit_route_applicable
        limit)

/--
Chandrasekhar's extreme-relativistic equation of state, imported index-three
polytropic construction, unique finite model mass, retained ideal scope, and
upper-limit interpretation directly realize the shared structural
explanation. The result is not a model-independent stellar mass bound.
-/
theorem ideal_white_dwarf_limit_realizes_structural_mass_limit_explanation
    (framework : Framework T)
    (limit : framework.EstablishedIdealWhiteDwarfMassLimit) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.RouteStructuralMassLimitExplanationAt
        framework.selectedSelfGravitatingMassLimitModel :=
  framework.selectedSelfGravitatingMassLimitContext
    |>.applicable_route_realizes_structural_mass_limit_explanation
      (framework.ideal_white_dwarf_limit_makes_shared_mass_limit_route_applicable
        limit)

/--
Raw paper-local contracts realizing Chandrasekhar's source token. The
relativistic electron equation of state precedes the imported index-three
polytrope calculation, and the ideal upper-limit interpretation remains a
separate final stage.
-/
def ChandrasekharMassLimitDerivationObtains
    (framework : Framework T) : ChandrasekharMassLimitDerivation -> Prop
  | .relativisticElectronDegeneracyIndexThreePolytropeAndIdealLimit =>
      framework.RelativisticEquationOfStateSetup ∧
        framework.RelativisticPressureAndCompositionCalculation ∧
          framework.RelativisticEquationOfStateReductionCalculation ∧
            framework.PolytropicMassLocalSetup ∧
              framework.PolytropicMassCalculation ∧
                framework.MaximumMassInterpretationLocalSetup ∧
                  framework.MaximumMassInterpretation

/--
Chandrasekhar's source-ordered inputs make the shared mass-limit route
applicable without accepting a shared established or nonvacuous endpoint.
-/
theorem
    ideal_white_dwarf_source_inputs_make_shared_mass_limit_route_applicable
    (framework : Framework T)
    (equationSetup : framework.RelativisticEquationOfStateSetup)
    (pressureAndComposition :
      framework.RelativisticPressureAndCompositionCalculation)
    (equationReduction :
      framework.RelativisticEquationOfStateReductionCalculation)
    (massSetup : framework.PolytropicMassLocalSetup)
    (massCalculation : framework.PolytropicMassCalculation)
    (interpretationSetup : framework.MaximumMassInterpretationLocalSetup)
    (interpretation : framework.MaximumMassInterpretation) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.EquilibriumMassLimitRouteApplicableAt
        framework.selectedSelfGravitatingMassLimitModel := by
  have equationOfState :=
    framework
      |>.relativistic_pressure_and_composition_feed_four_thirds_equation_of_state
        equationSetup pressureAndComposition equationReduction
  have mass :=
    framework.index_three_polytrope_establishes_unique_model_mass
      equationOfState massSetup massCalculation
  have limit :=
    framework.ideal_extreme_degeneracy_mass_is_interpreted_as_upper_limit
      mass interpretationSetup interpretation
  exact
    framework
      |>.ideal_white_dwarf_limit_makes_shared_mass_limit_route_applicable limit

/--
The source-ordered equation-of-state, polytropic-mass, and interpretation
inputs realize the same structural explanation without accepting a packaged
white-dwarf limit as a theorem premise.

Primary-source anchor: journal p. 82 derives a unique mass from the
relativistically degenerate equation of state and index-three polytrope, then
interprets it as the upper limit only under ideal extreme-degeneracy
conditions.
-/
theorem
    ideal_white_dwarf_source_inputs_realize_structural_mass_limit_explanation
    (framework : Framework T)
    (equationSetup : framework.RelativisticEquationOfStateSetup)
    (pressureAndComposition :
      framework.RelativisticPressureAndCompositionCalculation)
    (equationReduction :
      framework.RelativisticEquationOfStateReductionCalculation)
    (massSetup : framework.PolytropicMassLocalSetup)
    (massCalculation : framework.PolytropicMassCalculation)
    (interpretationSetup : framework.MaximumMassInterpretationLocalSetup)
    (interpretation : framework.MaximumMassInterpretation) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.RouteStructuralMassLimitExplanationAt
        framework.selectedSelfGravitatingMassLimitModel := by
  exact
    framework.selectedSelfGravitatingMassLimitContext
      |>.applicable_route_realizes_structural_mass_limit_explanation
        (framework
          |>.ideal_white_dwarf_source_inputs_make_shared_mass_limit_route_applicable
            equationSetup pressureAndComposition equationReduction
              massSetup massCalculation
              interpretationSetup interpretation)

/--
Chandrasekhar's analytic equation-of-state and index-three-polytrope route
realizes a source-sensitive explanation without identifying it with the
relativistic cold-neutron numerical derivation.

Primary-source anchor: journal pp. 81-82, especially Eqs. (2)-(5) and the
separate ideal-conditions upper-limit interpretation following Eq. (5).
-/
theorem
    ideal_white_dwarf_source_inputs_realize_source_structural_mass_limit_explanation
    (framework : Framework T)
    (equationSetup : framework.RelativisticEquationOfStateSetup)
    (pressureAndComposition :
      framework.RelativisticPressureAndCompositionCalculation)
    (equationReduction :
      framework.RelativisticEquationOfStateReductionCalculation)
    (massSetup : framework.PolytropicMassLocalSetup)
    (massCalculation : framework.PolytropicMassCalculation)
    (interpretationSetup : framework.MaximumMassInterpretationLocalSetup)
    (interpretation : framework.MaximumMassInterpretation) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.SourceStructuralMassLimitExplanationAt
        framework.selectedSelfGravitatingMassLimitModel
          .relativisticElectronDegeneracyIndexThreePolytropeAndIdealLimit
            framework.ChandrasekharMassLimitDerivationObtains := by
  have route :=
    framework
      |>.ideal_white_dwarf_source_inputs_make_shared_mass_limit_route_applicable
        equationSetup pressureAndComposition equationReduction
          massSetup massCalculation
          interpretationSetup interpretation
  exact
    framework.selectedSelfGravitatingMassLimitContext
      |>.source_derivation_and_applicable_route_realize_structural_mass_limit_explanation
        .relativisticElectronDegeneracyIndexThreePolytropeAndIdealLimit
          framework.ChandrasekharMassLimitDerivationObtains
            ⟨equationSetup, pressureAndComposition, equationReduction,
              massSetup, massCalculation, interpretationSetup,
                interpretation⟩ route

/--
Journal p. 82 realizes the direct shared stopping point through the
four-thirds equation of state, imported index-three polytropic mass relation,
finite ideal-model mass, retained extreme-degeneracy scope, and explicit
upper-limit interpretation.
-/
theorem ideal_white_dwarf_limit_exhibits_nonvacuous_shared_mass_limit
    (framework : Framework T)
    (limit : framework.EstablishedIdealWhiteDwarfMassLimit) :
    framework.selectedSelfGravitatingMassLimitModel
      |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt :=
  framework.selectedSelfGravitatingMassLimitContext
    |>.established_mass_limit_exhibits_nonvacuous_self_gravitating_equilibrium_mass_limit
      (framework.ideal_white_dwarf_route_establishes_shared_mass_limit limit)

theorem mass_limit_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (setup : framework.SelectedIdealWhiteDwarfMassLimitSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.TheoryModelGroundingAt
        framework.selectedSelfGravitatingMassLimitInterpretation
          .idealWhiteDwarfModel .selectedIdealWhiteDwarf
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

theorem ideal_white_dwarf_limit_establishes_grounded_shared_mass_limit
    (framework : Framework T)
    (limit : framework.EstablishedIdealWhiteDwarfMassLimit)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSelfGravitatingMassLimitContext
      |>.TheoryModelGroundedSelfGravitatingMassLimitAt
        framework.selectedSelfGravitatingMassLimitInterpretation
          .idealWhiteDwarfModel .selectedIdealWhiteDwarf
            framework.selectedSelfGravitatingMassLimitModel := by
  apply
    framework.selectedSelfGravitatingMassLimitContext
      |>.established_mass_limit_and_grounding_establish_grounded_result
        framework.selectedSelfGravitatingMassLimitInterpretation
  · exact framework.ideal_white_dwarf_route_establishes_shared_mass_limit limit
  · exact framework.mass_limit_model_inputs_establish_theory_model_grounding
      (framework.established_limit_exposes_selected_ideal_white_dwarf_setup
        limit)
      grounding

theorem grounded_ideal_white_dwarf_limit_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedSelfGravitatingMassLimitContext
        |>.TheoryModelGroundedSelfGravitatingMassLimitAt
          framework.selectedSelfGravitatingMassLimitInterpretation
            .idealWhiteDwarfModel .selectedIdealWhiteDwarf
              framework.selectedSelfGravitatingMassLimitModel) :
    forall claim : SelfGravitatingMassLimitClaim,
      ((framework.selectedSelfGravitatingMassLimitContext
        |>.toTheoryModelContext
          framework.selectedSelfGravitatingMassLimitInterpretation)
        |>.theoryEntails
          (SelfGravitatingMassLimitContext.massLimitTheoryAt
            Theory.idealWhiteDwarfModel
              framework.selectedSelfGravitatingMassLimitModel) claim ()) ∧
        ((framework.selectedSelfGravitatingMassLimitContext
          |>.toTheoryModelContext
            framework.selectedSelfGravitatingMassLimitInterpretation)
          |>.trueIn
            (SelfGravitatingMassLimitContext.massLimitWorldAt
              World.selectedIdealWhiteDwarf
                framework.selectedSelfGravitatingMassLimitModel) claim ()) :=
  framework.selectedSelfGravitatingMassLimitContext
    |>.grounded_mass_limit_transfers_all_claims_to_theory_and_world
      framework.selectedSelfGravitatingMassLimitInterpretation grounded

namespace Countermodels

structure RelativisticDegeneracyReadout where
  electronNumberDensity : Real
  massDensity : Real
  pressure : Real
  equationOfStateCoefficient : Real
  equationOfStateExponent : Real

def relativisticDegeneracySelected
    (readout : RelativisticDegeneracyReadout) : Prop :=
  relativisticElectronNumberDensityThreshold <
      readout.electronNumberDensity ∧
    0 < readout.massDensity

def fourThirdsEquationCalculated
    (readout : RelativisticDegeneracyReadout) : Prop :=
  readout.pressure =
      readout.equationOfStateCoefficient *
        Real.rpow readout.massDensity (4 / 3 : Real) ∧
    readout.equationOfStateCoefficient =
      reportedEquationOfStateCoefficient ∧
      readout.equationOfStateExponent = (4 / 3 : Real)

def densityAboveThresholdWithoutEquationOfState :
    RelativisticDegeneracyReadout where
  electronNumberDensity := 7 * (10 : Real) ^ 29
  massDensity := 1
  pressure := 0
  equationOfStateCoefficient := 0
  equationOfStateExponent := 1

theorem relativistic_degeneracy_label_does_not_supply_equation_of_state :
    relativisticDegeneracySelected
        densityAboveThresholdWithoutEquationOfState ∧
      ¬fourThirdsEquationCalculated
        densityAboveThresholdWithoutEquationOfState := by
  constructor
  · norm_num [relativisticDegeneracySelected,
      densityAboveThresholdWithoutEquationOfState,
      relativisticElectronNumberDensityThreshold]
  · intro equation
    norm_num [fourThirdsEquationCalculated,
      densityAboveThresholdWithoutEquationOfState,
      reportedEquationOfStateCoefficient] at equation

structure EquationOfStateReductionReadout where
  electronNumberDensity : Real
  massDensity : Real
  pressure : Real
  molecularWeight : Real
  hydrogenAtomMass : Real
  ionElectronRatio : Real
  planckConstant : Real
  speedOfLight : Real
  equationOfStateCoefficient : Real
  equationOfStateExponent : Real
  equationOfStateCoefficientReport : Real := reportedEquationOfStateCoefficient

def reductionPressureModel (readout : EquationOfStateReductionReadout) : CompositionPressureModel where
  pressureScale := (1 / 8 : Real) * Real.rpow (3 / Real.pi) (1 / 3 : Real) *
    readout.planckConstant * readout.speedOfLight
  particleMass := readout.molecularWeight * readout.hydrogenAtomMass
  massDensity := readout.massDensity
  ionElectronRatio := readout.ionElectronRatio

/-- Physical signs needed to interpret the source's composition variables. -/
def hasPhysicalCompositionDomain
    (readout : EquationOfStateReductionReadout) : Prop :=
  0 < readout.electronNumberDensity ∧
    0 < readout.massDensity ∧
      0 < readout.molecularWeight ∧
        0 < readout.hydrogenAtomMass ∧
          0 ≤ readout.ionElectronRatio

def hasExactCompositionEquation
    (readout : EquationOfStateReductionReadout) : Prop :=
  readout.electronNumberDensity =
    readout.massDensity /
      (readout.molecularWeight * readout.hydrogenAtomMass *
        (1 + readout.ionElectronRatio))

def hasNeglectedIonCompositionEquation
    (readout : EquationOfStateReductionReadout) : Prop :=
  readout.electronNumberDensity =
    readout.massDensity /
      (readout.molecularWeight * readout.hydrogenAtomMass)

def hasNonnegativeIonElectronRatio
    (readout : EquationOfStateReductionReadout) : Prop :=
  0 ≤ readout.ionElectronRatio

def hasZeroIonElectronRatio
    (readout : EquationOfStateReductionReadout) : Prop :=
  readout.ionElectronRatio = 0

def hasPositiveMolecularWeight
    (readout : EquationOfStateReductionReadout) : Prop :=
  0 < readout.molecularWeight

def hasPositiveHydrogenAtomMass
    (readout : EquationOfStateReductionReadout) : Prop :=
  0 < readout.hydrogenAtomMass

def hasNonzeroCompositionDenominator
    (readout : EquationOfStateReductionReadout) : Prop :=
  readout.molecularWeight * readout.hydrogenAtomMass *
    (1 + readout.ionElectronRatio) ≠ 0

def hasRelativisticPressureFormula
    (readout : EquationOfStateReductionReadout) : Prop :=
  readout.pressure =
    (1 / 8 : Real) * Real.rpow (3 / Real.pi) (1 / 3 : Real) *
      readout.planckConstant * readout.speedOfLight *
        Real.rpow readout.electronNumberDensity (4 / 3 : Real)

def hasPositivePlanckConstant
    (readout : EquationOfStateReductionReadout) : Prop :=
  0 < readout.planckConstant

def hasPositivePressure
    (readout : EquationOfStateReductionReadout) : Prop :=
  0 < readout.pressure

def hasPressureAndComposition
    (readout : EquationOfStateReductionReadout) : Prop :=
  0 < readout.electronNumberDensity ∧
    0 < readout.massDensity ∧
      0 < readout.molecularWeight ∧
        0 < readout.hydrogenAtomMass ∧
          0 ≤ readout.ionElectronRatio ∧
            0 < readout.planckConstant ∧
              0 < readout.speedOfLight ∧
                readout.pressure =
                    (1 / 8 : Real) *
                      Real.rpow (3 / Real.pi) (1 / 3 : Real) *
                        readout.planckConstant * readout.speedOfLight *
                          Real.rpow readout.electronNumberDensity
                            (4 / 3 : Real) ∧
                  readout.electronNumberDensity =
                    readout.massDensity /
                      (readout.molecularWeight *
                        readout.hydrogenAtomMass *
                          (1 + readout.ionElectronRatio))

def hasNumericalCompositionInsertion
    (readout : EquationOfStateReductionReadout) : Prop :=
  readout.molecularWeight = (5 / 2 : Real)

def hasFourThirdsReduction
    (readout : EquationOfStateReductionReadout) : Prop :=
  let model := reductionPressureModel readout
  readout.pressure = model.retainedPressure ∧
    model.neglectedIonPressure =
      readout.equationOfStateCoefficient *
        Real.rpow readout.massDensity (4 / 3 : Real) ∧
    readout.equationOfStateCoefficient = model.neglectedIonCoefficient ∧
    readout.equationOfStateCoefficientReport =
      reportedEquationOfStateCoefficient ∧
      readout.equationOfStateExponent = (4 / 3 : Real)

/-- A source-normalized diagnostic, not the historical numerical constants. -/
def nonzeroIonPressureModel : CompositionPressureModel where
  pressureScale := reportedEquationOfStateCoefficient + 1
  particleMass := 1
  massDensity := 1
  ionElectronRatio := 1 / 100

set_option backward.isDefEq.respectTransparency false in
theorem nonzero_ion_pressure_model_is_physical : nonzeroIonPressureModel.PhysicalDomain := by
  norm_num [CompositionPressureModel.PhysicalDomain, nonzeroIonPressureModel, reportedEquationOfStateCoefficient]

theorem a_small_positive_ion_fraction_does_not_make_the_reduced_pressure_exact :
    nonzeroIonPressureModel.PhysicalDomain ∧
      nonzeroIonPressureModel.retainedPressure = nonzeroIonPressureModel.neglectedIonPressure /
        Real.rpow (1 + nonzeroIonPressureModel.ionElectronRatio) (4 / 3 : Real) ∧
      ¬nonzeroIonPressureModel.retainedPressure = nonzeroIonPressureModel.neglectedIonPressure := by
  refine ⟨nonzero_ion_pressure_model_is_physical,
    nonzeroIonPressureModel.the_retained_pressure_keeps_the_composition_factor
      nonzero_ion_pressure_model_is_physical, ?_⟩
  exact ne_of_lt (nonzeroIonPressureModel.a_positive_ion_fraction_strictly_lowers_the_retained_pressure
    nonzero_ion_pressure_model_is_physical (by norm_num [nonzeroIonPressureModel]))

structure CoefficientReportReadout where
  model : CompositionPressureModel
  report : Real

def hasPhysicalCoefficientModelAndPrintedReport (readout : CoefficientReportReadout) : Prop :=
  readout.model.PhysicalDomain ∧
    readout.model.neglectedIonPressure = readout.model.neglectedIonCoefficient *
      Real.rpow readout.model.massDensity (4 / 3 : Real) ∧
    readout.report = reportedEquationOfStateCoefficient

def hasExactCoefficientReport (readout : CoefficientReportReadout) : Prop :=
  readout.model.neglectedIonCoefficient = readout.report

def printedReportWithoutExactCoefficient : CoefficientReportReadout where
  model := nonzeroIonPressureModel
  report := reportedEquationOfStateCoefficient

theorem the_printed_coefficient_does_not_determine_the_exact_model_coefficient :
    hasPhysicalCoefficientModelAndPrintedReport printedReportWithoutExactCoefficient ∧
      ¬hasExactCoefficientReport printedReportWithoutExactCoefficient := by
  refine ⟨⟨nonzero_ion_pressure_model_is_physical,
    nonzeroIonPressureModel.the_reduced_pressure_has_the_derived_four_thirds_coefficient
      nonzero_ion_pressure_model_is_physical, rfl⟩, ?_⟩
  norm_num [hasExactCoefficientReport, printedReportWithoutExactCoefficient,
    CompositionPressureModel.neglectedIonCoefficient, nonzeroIonPressureModel, reportedEquationOfStateCoefficient]

/-- Normalized logical witness only; `1/10` is not a source-reported bound. -/
def physicalExactCompositionWithPositiveIonRatio :
    EquationOfStateReductionReadout where
  electronNumberDensity := 1
  massDensity := 11 / 4
  pressure :=
    (1 / 8 : Real) * Real.rpow (3 / Real.pi) (1 / 3 : Real)
  molecularWeight := 5 / 2
  hydrogenAtomMass := 1
  ionElectronRatio := 1 / 10
  planckConstant := 1
  speedOfLight := 1
  equationOfStateCoefficient := 0
  equationOfStateExponent := 1

theorem physical_nonzero_ion_composition_is_nonvacuously_realized :
    hasPressureAndComposition physicalExactCompositionWithPositiveIonRatio ∧
      hasNumericalCompositionInsertion
          physicalExactCompositionWithPositiveIonRatio ∧
        hasExactCompositionEquation
            physicalExactCompositionWithPositiveIonRatio ∧
          ¬hasZeroIonElectronRatio
              physicalExactCompositionWithPositiveIonRatio ∧
            ¬hasNeglectedIonCompositionEquation
              physicalExactCompositionWithPositiveIonRatio := by
  norm_num [hasPressureAndComposition, hasNumericalCompositionInsertion,
    hasExactCompositionEquation, hasZeroIonElectronRatio,
    hasNeglectedIonCompositionEquation,
    physicalExactCompositionWithPositiveIonRatio]

/-- Totalized Lean division makes a source-shaped equation true at zero denominator. -/
def formalCompositionWithVanishingDenominator :
    EquationOfStateReductionReadout where
  electronNumberDensity := 0
  massDensity := 1
  pressure := 0
  molecularWeight := 1
  hydrogenAtomMass := 1
  ionElectronRatio := -1
  planckConstant := 1
  speedOfLight := 1
  equationOfStateCoefficient := 0
  equationOfStateExponent := 1

theorem exact_composition_equation_does_not_supply_physical_domain :
    hasExactCompositionEquation formalCompositionWithVanishingDenominator ∧
      ¬hasPhysicalCompositionDomain
        formalCompositionWithVanishingDenominator := by
  norm_num [hasExactCompositionEquation, hasPhysicalCompositionDomain,
    formalCompositionWithVanishingDenominator]

theorem exact_composition_equation_does_not_supply_nonnegative_ion_ratio :
    hasExactCompositionEquation formalCompositionWithVanishingDenominator ∧
      ¬hasNonnegativeIonElectronRatio
        formalCompositionWithVanishingDenominator := by
  norm_num [hasExactCompositionEquation, hasNonnegativeIonElectronRatio,
    formalCompositionWithVanishingDenominator]

theorem exact_composition_equation_does_not_supply_nonzero_denominator :
    hasExactCompositionEquation formalCompositionWithVanishingDenominator ∧
      ¬hasNonzeroCompositionDenominator
        formalCompositionWithVanishingDenominator := by
  norm_num [hasExactCompositionEquation, hasNonzeroCompositionDenominator,
    formalCompositionWithVanishingDenominator]

def formalCompositionWithNegativeMassParameters :
    EquationOfStateReductionReadout where
  electronNumberDensity := 1
  massDensity := 1
  pressure := 0
  molecularWeight := -1
  hydrogenAtomMass := -1
  ionElectronRatio := 0
  planckConstant := 1
  speedOfLight := 1
  equationOfStateCoefficient := 0
  equationOfStateExponent := 1

theorem exact_composition_equation_does_not_supply_positive_hydrogen_mass :
    hasExactCompositionEquation formalCompositionWithNegativeMassParameters ∧
      ¬hasPositiveHydrogenAtomMass
        formalCompositionWithNegativeMassParameters := by
  constructor
  · change (1 : Real) = 1 / ((-1 : Real) * (-1) * (1 + 0))
    norm_num
  · norm_num [hasPositiveHydrogenAtomMass,
      formalCompositionWithNegativeMassParameters]

theorem exact_composition_equation_does_not_supply_positive_molecular_weight :
    hasExactCompositionEquation formalCompositionWithNegativeMassParameters ∧
      ¬hasPositiveMolecularWeight
        formalCompositionWithNegativeMassParameters := by
  constructor
  · change (1 : Real) = 1 / ((-1 : Real) * (-1) * (1 + 0))
    norm_num
  · norm_num [hasPositiveMolecularWeight,
      formalCompositionWithNegativeMassParameters]

theorem exact_positive_ion_ratio_composition_is_not_neglected_composition :
    hasExactCompositionEquation physicalExactCompositionWithPositiveIonRatio ∧
      ¬hasNeglectedIonCompositionEquation
        physicalExactCompositionWithPositiveIonRatio := by
  norm_num [hasExactCompositionEquation, hasNeglectedIonCompositionEquation,
    physicalExactCompositionWithPositiveIonRatio]

theorem reported_molecular_weight_does_not_force_zero_ion_ratio :
    hasNumericalCompositionInsertion
        physicalExactCompositionWithPositiveIonRatio ∧
      ¬hasZeroIonElectronRatio
        physicalExactCompositionWithPositiveIonRatio := by
  norm_num [hasNumericalCompositionInsertion, hasZeroIonElectronRatio,
    physicalExactCompositionWithPositiveIonRatio]

/-- The competing dropped-`f` equation is physically inhabited but not exact. -/
def physicalNeglectedCompositionWithPositiveIonRatio :
    EquationOfStateReductionReadout where
  electronNumberDensity := 1
  massDensity := 5 / 2
  pressure :=
    (1 / 8 : Real) * Real.rpow (3 / Real.pi) (1 / 3 : Real)
  molecularWeight := 5 / 2
  hydrogenAtomMass := 1
  ionElectronRatio := 1 / 10
  planckConstant := 1
  speedOfLight := 1
  equationOfStateCoefficient := 0
  equationOfStateExponent := 1

theorem neglected_positive_ion_ratio_composition_is_not_exact_composition :
    hasNeglectedIonCompositionEquation
        physicalNeglectedCompositionWithPositiveIonRatio ∧
      ¬hasExactCompositionEquation
        physicalNeglectedCompositionWithPositiveIonRatio := by
  norm_num [hasNeglectedIonCompositionEquation, hasExactCompositionEquation,
    physicalNeglectedCompositionWithPositiveIonRatio]

def formalPressureWithNegativePlanckConstant :
    EquationOfStateReductionReadout where
  electronNumberDensity := 1
  massDensity := 11 / 4
  pressure :=
    -((1 / 8 : Real) * Real.rpow (3 / Real.pi) (1 / 3 : Real))
  molecularWeight := 5 / 2
  hydrogenAtomMass := 1
  ionElectronRatio := 1 / 10
  planckConstant := -1
  speedOfLight := 1
  equationOfStateCoefficient := 0
  equationOfStateExponent := 1

theorem formal_pressure_formula_does_not_supply_positive_planck_constant :
    hasRelativisticPressureFormula formalPressureWithNegativePlanckConstant ∧
      ¬hasPositivePlanckConstant formalPressureWithNegativePlanckConstant := by
  norm_num [hasRelativisticPressureFormula, hasPositivePlanckConstant,
    formalPressureWithNegativePlanckConstant]

theorem formal_pressure_formula_does_not_supply_positive_pressure :
    hasRelativisticPressureFormula formalPressureWithNegativePlanckConstant ∧
      ¬hasPositivePressure formalPressureWithNegativePlanckConstant := by
  constructor
  · norm_num [hasRelativisticPressureFormula,
      formalPressureWithNegativePlanckConstant]
  · have factor : 0 < Real.rpow (3 / Real.pi) (1 / 3 : Real) :=
      Real.rpow_pos_of_pos (div_pos (by norm_num) Real.pi_pos) _
    have product :
        0 < (1 / 8 : Real) * Real.rpow (3 / Real.pi) (1 / 3 : Real) :=
      mul_pos (by norm_num) factor
    change ¬(0 < -((1 / 8 : Real) * Real.rpow (3 / Real.pi) (1 / 3 : Real)))
    exact not_lt_of_ge (neg_nonpos.mpr (le_of_lt product))

def pressureAndCompositionWithoutNumericalReduction :
    EquationOfStateReductionReadout where
  electronNumberDensity := 1
  massDensity := 1
  pressure :=
    (1 / 8 : Real) * Real.rpow (3 / Real.pi) (1 / 3 : Real)
  molecularWeight := 1
  hydrogenAtomMass := 1
  ionElectronRatio := 0
  planckConstant := 1
  speedOfLight := 1
  equationOfStateCoefficient := 0
  equationOfStateExponent := 1

theorem
    pressure_and_composition_do_not_supply_numerical_equation_of_state_reduction :
    hasPressureAndComposition
        pressureAndCompositionWithoutNumericalReduction ∧
      ¬hasNumericalCompositionInsertion
          pressureAndCompositionWithoutNumericalReduction ∧
        ¬hasFourThirdsReduction
          pressureAndCompositionWithoutNumericalReduction := by
  constructor
  · norm_num [hasPressureAndComposition,
      pressureAndCompositionWithoutNumericalReduction]
  constructor
  · norm_num [hasNumericalCompositionInsertion,
      pressureAndCompositionWithoutNumericalReduction]
  · intro reduction
    norm_num [hasFourThirdsReduction,
      pressureAndCompositionWithoutNumericalReduction,
      reportedEquationOfStateCoefficient] at reduction

structure MassReportReadout where
  massInGrams : Real
  massInSolarUnits : Real

def hasGramMassReport (readout : MassReportReadout) : Prop :=
  readout.massInGrams = reportedIdealWhiteDwarfMassGrams

def hasSolarUnitMassReport (readout : MassReportReadout) : Prop :=
  readout.massInSolarUnits = reportedIdealWhiteDwarfMassSolarUnits

def gramMassWithoutSolarReport : MassReportReadout where
  massInGrams := reportedIdealWhiteDwarfMassGrams
  massInSolarUnits := 0

theorem gram_mass_report_does_not_supply_solar_unit_report :
    hasGramMassReport gramMassWithoutSolarReport ∧
      ¬hasSolarUnitMassReport gramMassWithoutSolarReport := by
  constructor
  · rfl
  · norm_num [hasSolarUnitMassReport, gramMassWithoutSolarReport,
      reportedIdealWhiteDwarfMassSolarUnits]

structure PolytropicMassReadout where
  massDensity : Real
  pressure : Real
  equationOfStateCoefficient : Real
  equationOfStateExponent : Real
  polytropicIndex : Nat
  calculatedMassInGrams : Real

/-- A numerical-report diagnostic, not an error bound claimed by the original paper. -/
structure RoundedMassFamilyReadout where
  massInGramsAt : Fin 2 -> Real
  reportedMaximumInGrams : Real
  reportStepInGrams : Real

def hasRoundedComputedMaximum (readout : RoundedMassFamilyReadout) : Prop :=
  0 < readout.reportStepInGrams ∧
    |readout.massInGramsAt 0 - readout.reportedMaximumInGrams| < readout.reportStepInGrams / 2 ∧
      ∀ candidate, 0 < readout.massInGramsAt candidate ∧
        readout.massInGramsAt candidate ≤ readout.massInGramsAt 0

def hasExactReportedMaximum (readout : RoundedMassFamilyReadout) : Prop :=
  readout.massInGramsAt 0 = readout.reportedMaximumInGrams

def hasReportedUniversalBound (readout : RoundedMassFamilyReadout) : Prop :=
  ∀ candidate, readout.massInGramsAt candidate ≤ readout.reportedMaximumInGrams

def roundedMassFamily : RoundedMassFamilyReadout where
  massInGramsAt := fun candidate =>
    if candidate = 0 then reportedIdealWhiteDwarfMassGrams + 1
    else reportedIdealWhiteDwarfMassGrams - 1
  reportedMaximumInGrams := reportedIdealWhiteDwarfMassGrams
  reportStepInGrams := (10 : Real) ^ 30

theorem rounded_mass_family_has_an_actual_positive_maximum :
    hasRoundedComputedMaximum roundedMassFamily := by
  have large : (1 : Real) < reportedIdealWhiteDwarfMassGrams := by
    change (1 : Real) < (1822 : Real) / 1000 * (10 : Real) ^ 33
    norm_num
  refine ⟨by norm_num [roundedMassFamily], ?_, ?_⟩
  · change |(reportedIdealWhiteDwarfMassGrams + 1) - reportedIdealWhiteDwarfMassGrams| <
      (10 : Real) ^ 30 / 2
    rw [add_sub_cancel_left]
    norm_num
  · intro candidate
    by_cases selected : candidate = 0
    · simp only [roundedMassFamily, selected, if_true]
      constructor <;> linarith only [large]
    · simp only [roundedMassFamily, selected, if_false, if_true]
      constructor <;> linarith only [large]

theorem rounded_mass_report_is_not_exact_computed_mass :
    hasRoundedComputedMaximum roundedMassFamily ∧
      ¬hasExactReportedMaximum roundedMassFamily := by
  refine ⟨rounded_mass_family_has_an_actual_positive_maximum, ?_⟩
  norm_num [hasExactReportedMaximum, roundedMassFamily]

theorem rounded_computed_maximum_does_not_supply_reported_decimal_bound :
    hasRoundedComputedMaximum roundedMassFamily ∧
      ¬hasReportedUniversalBound roundedMassFamily := by
  refine ⟨rounded_mass_family_has_an_actual_positive_maximum, ?_⟩
  intro bound
  have selected := bound 0
  norm_num [roundedMassFamily] at selected

def hasFourThirdsEquation (readout : PolytropicMassReadout) : Prop :=
  0 < readout.massDensity ∧
    readout.pressure =
      readout.equationOfStateCoefficient *
        Real.rpow readout.massDensity (4 / 3 : Real) ∧
      readout.equationOfStateCoefficient =
        reportedEquationOfStateCoefficient ∧
        readout.equationOfStateExponent = (4 / 3 : Real)

def hasUniquePolytropicMass (readout : PolytropicMassReadout) : Prop :=
  readout.equationOfStateExponent =
      1 + 1 / (readout.polytropicIndex : Real) ∧
    readout.polytropicIndex = 3 ∧
      readout.calculatedMassInGrams = reportedIdealWhiteDwarfMassGrams

def fourThirdsEquationWithoutPolytropicMass : PolytropicMassReadout where
  massDensity := 1
  pressure := reportedEquationOfStateCoefficient
  equationOfStateCoefficient := reportedEquationOfStateCoefficient
  equationOfStateExponent := 4 / 3
  polytropicIndex := 2
  calculatedMassInGrams := 0

theorem four_thirds_equation_does_not_supply_polytropic_mass_calculation :
    hasFourThirdsEquation fourThirdsEquationWithoutPolytropicMass ∧
      ¬hasUniquePolytropicMass fourThirdsEquationWithoutPolytropicMass := by
  constructor
  · norm_num [hasFourThirdsEquation,
      fourThirdsEquationWithoutPolytropicMass]
  · norm_num [hasUniquePolytropicMass,
      fourThirdsEquationWithoutPolytropicMass]

structure IdealMassLimitReadout where
  calculatedMassInGrams : Real
  maximumSupportedMassInGrams : Real

def uniqueMassCalculated (readout : IdealMassLimitReadout) : Prop :=
  readout.calculatedMassInGrams = reportedIdealWhiteDwarfMassGrams

def upperLimitInterpreted (readout : IdealMassLimitReadout) : Prop :=
  readout.maximumSupportedMassInGrams = readout.calculatedMassInGrams

def uniqueMassWithoutUpperLimit : IdealMassLimitReadout where
  calculatedMassInGrams := reportedIdealWhiteDwarfMassGrams
  maximumSupportedMassInGrams := reportedIdealWhiteDwarfMassGrams + 1

theorem unique_extreme_mass_does_not_definitionally_supply_upper_limit :
    uniqueMassCalculated uniqueMassWithoutUpperLimit ∧
      ¬upperLimitInterpreted uniqueMassWithoutUpperLimit := by
  constructor
  · rfl
  · norm_num [upperLimitInterpreted, uniqueMassWithoutUpperLimit]

/-- A reported supported limiting mass does not bound an arbitrary family. -/
structure SupportedIdealMassFamilyReadout where
  reportedMaximumMassInGrams : Real
  supportedMassInGramsAt : Fin 2 -> Real
  supportedAt : Fin 2 -> Prop

def reportedSelectedIdealMassIsSupported
    (readout : SupportedIdealMassFamilyReadout) : Prop :=
  readout.reportedMaximumMassInGrams = reportedIdealWhiteDwarfMassGrams ∧
    readout.supportedAt 0 ∧
      readout.supportedMassInGramsAt 0 =
        readout.reportedMaximumMassInGrams

def boundsEverySupportedIdealMass
    (readout : SupportedIdealMassFamilyReadout) : Prop :=
  ∀ candidate,
    readout.supportedAt candidate →
      readout.supportedMassInGramsAt candidate ≤
        readout.reportedMaximumMassInGrams

noncomputable def supportedReportedMassWithHeavierIdealEquilibrium :
    SupportedIdealMassFamilyReadout where
  reportedMaximumMassInGrams := reportedIdealWhiteDwarfMassGrams
  supportedMassInGramsAt := fun candidate =>
    if candidate = 0 then
      reportedIdealWhiteDwarfMassGrams
    else
      reportedIdealWhiteDwarfMassGrams + 1
  supportedAt := fun _ => True

theorem reported_supported_mass_does_not_bound_every_ideal_equilibrium :
    reportedSelectedIdealMassIsSupported
        supportedReportedMassWithHeavierIdealEquilibrium ∧
      ¬boundsEverySupportedIdealMass
        supportedReportedMassWithHeavierIdealEquilibrium := by
  constructor
  · simp [reportedSelectedIdealMassIsSupported,
      supportedReportedMassWithHeavierIdealEquilibrium]
  · intro bound
    have heavier := bound (1 : Fin 2) (by trivial)
    norm_num [supportedReportedMassWithHeavierIdealEquilibrium] at heavier

structure UniformDensityComparisonReadout where
  polytropicMassInGrams : Real
  uniformEstimateInGrams : Real
  centralDensity : Real
  meanDensity : Real

def estimatesCompared (readout : UniformDensityComparisonReadout) : Prop :=
  readout.polytropicMassInGrams = reportedIdealWhiteDwarfMassGrams ∧
    readout.uniformEstimateInGrams = reportedStonerMassGrams

def uniformDensityModelValidated
    (readout : UniformDensityComparisonReadout) : Prop :=
  0 < readout.meanDensity ∧
    readout.centralDensity = readout.meanDensity

def approximateMassAgreementWithNonuniformDensity :
    UniformDensityComparisonReadout where
  polytropicMassInGrams := reportedIdealWhiteDwarfMassGrams
  uniformEstimateInGrams := reportedStonerMassGrams
  centralDensity := 2
  meanDensity := 1

theorem approximate_agreement_does_not_validate_uniform_density_model :
    estimatesCompared approximateMassAgreementWithNonuniformDensity ∧
      ¬uniformDensityModelValidated
        approximateMassAgreementWithNonuniformDensity := by
  constructor
  · exact ⟨rfl, rfl⟩
  · norm_num [uniformDensityModelValidated,
      approximateMassAgreementWithNonuniformDensity]

structure MassLimitGroundingReadout where
  calculatedMassInGrams : Real
  representedWorldMassInGrams : Real
  modelElectronNumberDensity : Real
  worldElectronNumberDensity : Real

def technicalRoutesComplete (readout : MassLimitGroundingReadout) : Prop :=
  readout.calculatedMassInGrams = reportedIdealWhiteDwarfMassGrams ∧
    relativisticElectronNumberDensityThreshold <
      readout.modelElectronNumberDensity

def theoryWorldGrounded (readout : MassLimitGroundingReadout) : Prop :=
  readout.representedWorldMassInGrams = readout.calculatedMassInGrams ∧
    readout.worldElectronNumberDensity =
      readout.modelElectronNumberDensity

def technicalWhiteDwarfWithoutWorldGrounding : MassLimitGroundingReadout where
  calculatedMassInGrams := reportedIdealWhiteDwarfMassGrams
  representedWorldMassInGrams := 2 * (10 : Real) ^ 33
  modelElectronNumberDensity := 7 * (10 : Real) ^ 29
  worldElectronNumberDensity := 5 * (10 : Real) ^ 29

theorem completed_technical_routes_do_not_supply_theory_model_grounding :
    technicalRoutesComplete technicalWhiteDwarfWithoutWorldGrounding ∧
      ¬theoryWorldGrounded technicalWhiteDwarfWithoutWorldGrounding := by
  constructor
  · norm_num [technicalRoutesComplete,
      technicalWhiteDwarfWithoutWorldGrounding,
      relativisticElectronNumberDensityThreshold]
  · norm_num [theoryWorldGrounded,
      technicalWhiteDwarfWithoutWorldGrounding,
      reportedIdealWhiteDwarfMassGrams]

end Countermodels

end Framework

end PhysicsLogic.Papers.Chandrasekhar1931
