import PhysicsLogic.Framework.LargeComponentSphericalCorrespondence
import PhysicsLogic.Paradigm.LargeParameterLimit
import PhysicsLogic.Paradigm.OrderedLimits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Stanley 1968

This module parses H. E. Stanley's original paper *Spherical Model as the
Limit of Infinite Spin Dimensionality*.  It separates the definition of the
spin-model family, the normalized-partition and saddle-point derivation, two
supporting checks, an explicitly heuristic `m`-spherical argument, proposed
uses of the limit, and the appendix's critical-index limitation.

The integral transformations, stationary-point evaluation, asymptotic
normalization, Bessel-function limit, and high-temperature series
calculations remain explicit proposition-valued theorem parameters.  The
checked Lean deductions track their exact logical outputs without attempting
to reprove those calculations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Stanley1968

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.LargeParameterLimit
open PhysicsLogic.Paradigm.OrderedLimits
open Filter Topology

universe u

structure StanleyTypes where
  Lattice : Type u
  SiteCount : Type u
  SpinModel : Type u
  Temperature : Type u
  FreeEnergy : Type u
  PartitionExpression : Type u
  StationaryPoint : Type u
  CriticalIndex : Type u
  ApproximationMethod : Type u

inductive StanleySphericalCorrespondenceDerivation where
  | localConstraintSaddleRemainderAndNoncriticalFreeEnergy
deriving DecidableEq, Repr

/-- The two distinct operations compared, but not interchanged, in (A3). -/
inductive CriticalLimitOperation where
  | infiniteSpinDimension
  | criticalTemperature
deriving DecidableEq, Repr

abbrev FluctuationContribution (T : StanleyTypes) :=
  Nat -> T.SiteCount -> Real

/-- The real positive fluctuation factor remaining after the source contour
calculation. Its evaluation is external; its normalized logarithm is not. -/
structure FluctuationRemainderFamily (Site : Type u) where
  siteSize : Site -> Nat
  admissible : Site -> Prop
  factor : Nat -> Site -> Real

namespace FluctuationRemainderFamily

noncomputable section
variable {Site : Type u}

abbrev AdmissibleSite (family : FluctuationRemainderFamily Site) :=
  {site : Site // family.admissible site}

def siteApproach (family : FluctuationRemainderFamily Site) : Filter family.AdmissibleSite :=
  Filter.comap (fun site => family.siteSize site.val) atTop

def jointApproach (family : FluctuationRemainderFamily Site) :
    Filter (Nat × family.AdmissibleSite) :=
  (atTop : Filter Nat) ×ˢ family.siteApproach

def CofinalSiteSizes (family : FluctuationRemainderFamily Site) : Prop :=
  ∀ bound : Nat, ∃ site : family.AdmissibleSite, bound ≤ family.siteSize site.val

def normalizedLogAt (family : FluctuationRemainderFamily Site) (dimension : Nat) (site : Site) : Real :=
  Real.log (family.factor dimension site) / ((dimension : Real) * (family.siteSize site : Real))

def JointLimitAt (family : FluctuationRemainderFamily Site) (value : Real) : Prop :=
  family.CofinalSiteSizes ∧
    (∀ᶠ pair in family.jointApproach, 0 < family.factor pair.1 pair.2.val) ∧
      Tendsto (fun pair => family.normalizedLogAt pair.1 pair.2.val)
        family.jointApproach (nhds value)

theorem cofinal_site_sizes_give_a_nontrivial_approach
    (family : FluctuationRemainderFamily Site) (cofinal : family.CofinalSiteSizes) :
    family.siteApproach.NeBot := by
  apply Filter.comap_neBot
  intro set member
  obtain ⟨bound, above⟩ := Filter.mem_atTop_sets.mp member
  obtain ⟨site, large⟩ := cofinal bound
  exact ⟨site, above _ large⟩

theorem actual_joint_limits_have_a_unique_value
    (family : FluctuationRemainderFamily Site) (first second : Real)
    (one : family.JointLimitAt first) (two : family.JointLimitAt second) :
    first = second := by
  letI := family.cofinal_site_sizes_give_a_nontrivial_approach one.1
  haveI : family.jointApproach.NeBot := by
    dsimp [jointApproach]
    infer_instance
  exact tendsto_nhds_unique one.2.2 two.2.2

theorem dimensions_and_admissible_site_sizes_are_eventually_positive
    (family : FluctuationRemainderFamily Site) :
    ∀ᶠ pair in family.jointApproach, 0 < pair.1 ∧ 0 < family.siteSize pair.2.val := by
  have sites : ∀ᶠ site in family.siteApproach, 0 < family.siteSize site.val :=
    Filter.tendsto_comap.eventually (Filter.eventually_gt_atTop (0 : Nat))
  exact (Filter.eventually_gt_atTop (0 : Nat)).prod_mk sites

theorem a_joint_limit_retains_every_cofinal_path
    (family : FluctuationRemainderFamily Site) (value : Real)
    (limit : family.JointLimitAt value)
    (dimension : Nat -> Nat) (site : Nat -> family.AdmissibleSite)
    (dimensionLarge : Tendsto dimension atTop atTop)
    (siteLarge : Tendsto (fun index => family.siteSize (site index).val) atTop atTop) :
    Tendsto (fun index => family.normalizedLogAt (dimension index) (site index).val) atTop (nhds value) := by
  have sites : Tendsto site atTop family.siteApproach := Filter.tendsto_comap_iff.mpr siteLarge
  exact limit.2.2.comp (dimensionLarge.prodMk sites)

theorem a_joint_limit_has_rectangular_error_control
    (family : FluctuationRemainderFamily Site) (value : Real)
    (limit : family.JointLimitAt value) (tolerance : Real) (positive : 0 < tolerance) :
    ∃ dimensionBound siteBound : Nat, ∀ dimension : Nat, ∀ site : family.AdmissibleSite,
      dimensionBound ≤ dimension -> siteBound ≤ family.siteSize site.val ->
        |family.normalizedLogAt dimension site.val - value| < tolerance := by
  have eventual := (Metric.tendsto_nhds.mp limit.2.2) tolerance positive
  obtain ⟨dimensions, dimensionMember, sites, siteMember, rectangle⟩ := Filter.mem_prod_iff.mp eventual
  obtain ⟨dimensionBound, dimensionsAbove⟩ := Filter.mem_atTop_sets.mp dimensionMember
  obtain ⟨sizes, sizesMember, sitesAbove⟩ := Filter.mem_comap.mp siteMember
  obtain ⟨siteBound, sizesAbove⟩ := Filter.mem_atTop_sets.mp sizesMember
  refine ⟨dimensionBound, siteBound, ?_⟩
  intro dimension site dimensionLarge siteLarge
  have memberSites : site ∈ sites := sitesAbove (a := site) (sizesAbove _ siteLarge)
  have bound := rectangle (a := (dimension, site)) ⟨dimensionsAbove _ dimensionLarge, memberSites⟩
  simpa only [Real.dist_eq] using bound

theorem exponential_factor_has_the_prescribed_normalized_log
    (dimension siteCount : Nat) (value : Real)
    (positiveDimension : 0 < dimension) (positiveSites : 0 < siteCount) :
    Real.log (Real.exp ((dimension : Real) * (siteCount : Real) * value)) /
      ((dimension : Real) * (siteCount : Real)) = value := by
  rw [Real.log_exp]
  field_simp

namespace Countermodels

def subextensiveLogFamily : FluctuationRemainderFamily Nat where
  siteSize := id
  admissible := fun sites => 0 < sites
  factor := fun dimension sites => Real.exp ((dimension : Real) + sites)

theorem subextensive_site_sizes_are_cofinal : subextensiveLogFamily.CofinalSiteSizes := by
  intro bound
  exact ⟨⟨bound + 1, Nat.succ_pos bound⟩, Nat.le_succ bound⟩

theorem a_growing_factor_can_have_a_vanishing_normalized_log :
    subextensiveLogFamily.JointLimitAt 0 := by
  refine ⟨subextensive_site_sizes_are_cofinal, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun pair => Real.exp_pos _)
  · have dimensions : Tendsto (fun pair : Nat × subextensiveLogFamily.AdmissibleSite => (pair.1 : Real))
        subextensiveLogFamily.jointApproach atTop :=
      tendsto_natCast_atTop_atTop.comp Filter.tendsto_fst
    have sites : Tendsto (fun pair : Nat × subextensiveLogFamily.AdmissibleSite => (pair.2.val : Real))
        subextensiveLogFamily.jointApproach atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_comap.comp Filter.tendsto_snd)
    have inverse := (tendsto_inv_atTop_zero.comp dimensions).add (tendsto_inv_atTop_zero.comp sites)
    simp only [add_zero] at inverse
    apply inverse.congr'
    filter_upwards [subextensiveLogFamily.dimensions_and_admissible_site_sizes_are_eventually_positive]
      with pair positive
    simp only [normalizedLogAt, subextensiveLogFamily, Real.log_exp, id_eq]
    have dimensionNonzero : (pair.1 : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive.1
    have siteNonzero : (pair.2.val : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive.2
    simp only [Function.comp_apply]
    field_simp
    ring

theorem a_vanishing_joint_remainder_is_not_a_zero_finite_remainder :
    subextensiveLogFamily.JointLimitAt 0 ∧
      subextensiveLogFamily.normalizedLogAt 2 3 = 5 / 6 ∧
      subextensiveLogFamily.factor 2 3 ≠ 1 := by
  refine ⟨a_growing_factor_can_have_a_vanishing_normalized_log, ?_, ?_⟩
  · norm_num [normalizedLogAt, subextensiveLogFamily, Real.log_exp]
  · norm_num [subextensiveLogFamily, Real.exp_eq_one_iff]

def ridgeValue (multiple dimension sites : Nat) : Real :=
  if sites = multiple * dimension then 1 else 0

def ridgeFamily (multiple : Nat) : FluctuationRemainderFamily Nat where
  siteSize := id
  admissible := fun sites => 0 < sites
  factor := fun dimension sites =>
    Real.exp ((dimension : Real) * (sites : Real) * ridgeValue multiple dimension sites)

theorem ridge_normalization (multiple dimension sites : Nat)
    (positiveDimension : 0 < dimension) (positiveSites : 0 < sites) :
    (ridgeFamily multiple).normalizedLogAt dimension sites = ridgeValue multiple dimension sites :=
  exponential_factor_has_the_prescribed_normalized_log dimension sites
    (ridgeValue multiple dimension sites) positiveDimension positiveSites

theorem the_ridge_vanishes_in_dimension_at_each_fixed_positive_site_count
    (multiple sites : Nat) (positiveMultiple : 0 < multiple) (positiveSites : 0 < sites) :
    Tendsto (fun dimension => (ridgeFamily multiple).normalizedLogAt dimension sites) atTop (nhds 0) := by
  apply (tendsto_const_nhds : Tendsto (fun _ : Nat => (0 : Real)) atTop (nhds 0)).congr'
  filter_upwards [Filter.eventually_gt_atTop sites] with dimension large
  have positiveDimension : 0 < dimension := lt_trans positiveSites large
  rw [ridge_normalization multiple dimension sites positiveDimension positiveSites]
  have off : sites ≠ multiple * dimension := by nlinarith
  simp [ridgeValue, off]

theorem the_ridge_vanishes_in_site_count_at_each_fixed_positive_dimension
    (multiple dimension : Nat) (positiveDimension : 0 < dimension) :
    Tendsto (fun sites => (ridgeFamily multiple).normalizedLogAt dimension sites) atTop (nhds 0) := by
  apply (tendsto_const_nhds : Tendsto (fun _ : Nat => (0 : Real)) atTop (nhds 0)).congr'
  filter_upwards [Filter.eventually_gt_atTop (multiple * dimension)] with sites large
  have positiveSites : 0 < sites := lt_of_le_of_lt (Nat.zero_le _) large
  rw [ridge_normalization multiple dimension sites positiveDimension positiveSites]
  simp [ridgeValue, ne_of_gt large]

def ridgeOrderedFamily (multiple : Nat) : ObservableLimitFamily Nat Nat Real where
  valueAt := (ridgeFamily multiple).normalizedLogAt
  firstApproach := atTop
  secondApproach := atTop

theorem both_iterated_ridge_limits_exist_and_agree
    (multiple : Nat) (positive : 0 < multiple) :
    (ridgeOrderedFamily multiple).HasFirstThenSecondLimitAt 0 ∧
      (ridgeOrderedFamily multiple).swap.HasFirstThenSecondLimitAt 0 := by
  constructor
  · refine ⟨fun _ => 0, ⟨inferInstanceAs (atTop : Filter Nat).NeBot,
      inferInstanceAs (atTop : Filter Nat).NeBot⟩, ?_, tendsto_const_nhds⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with sites positiveSites
    exact the_ridge_vanishes_in_dimension_at_each_fixed_positive_site_count multiple sites positive positiveSites
  · refine ⟨fun _ => 0, ⟨inferInstanceAs (atTop : Filter Nat).NeBot,
      inferInstanceAs (atTop : Filter Nat).NeBot⟩, ?_, tendsto_const_nhds⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with dimension positiveDimension
    exact the_ridge_vanishes_in_site_count_at_each_fixed_positive_dimension multiple dimension positiveDimension

theorem the_ridge_has_value_one_on_a_cofinal_ray
    (multiple : Nat) (positive : 0 < multiple) :
    Tendsto (fun index : Nat => (ridgeFamily multiple).normalizedLogAt
      (index + 1) (multiple * (index + 1))) atTop (nhds 1) := by
  apply (tendsto_const_nhds : Tendsto (fun _ : Nat => (1 : Real)) atTop (nhds 1)).congr'
  exact Filter.Eventually.of_forall (fun index => by
    dsimp only
    rw [ridge_normalization multiple (index + 1) (multiple * (index + 1))
      (Nat.succ_pos index) (Nat.mul_pos positive (Nat.succ_pos index))]
    simp [ridgeValue])

theorem agreeing_iterated_limits_do_not_supply_the_joint_limit
    (multiple : Nat) (positive : 0 < multiple) :
    (ridgeOrderedFamily multiple).HasFirstThenSecondLimitAt 0 ∧
      (ridgeOrderedFamily multiple).swap.HasFirstThenSecondLimitAt 0 ∧
        ¬ (ridgeFamily multiple).JointLimitAt 0 := by
  obtain ⟨one, two⟩ := both_iterated_ridge_limits_exist_and_agree multiple positive
  refine ⟨one, two, ?_⟩
  intro joint
  have dimensionLarge : Tendsto (fun index : Nat => index + 1) atTop atTop :=
    tendsto_add_atTop_nat 1
  have siteLarge : Tendsto (fun index : Nat => multiple * (index + 1)) atTop atTop := by
    exact tendsto_atTop_mono (fun index => Nat.le_mul_of_pos_left (index + 1) positive) dimensionLarge
  have ray := (ridgeFamily multiple).a_joint_limit_retains_every_cofinal_path 0 joint
    (fun index => index + 1)
    (fun index => ⟨multiple * (index + 1), Nat.mul_pos positive (Nat.succ_pos index)⟩)
    dimensionLarge siteLarge
  have impossible := tendsto_nhds_unique ray (the_ridge_has_value_one_on_a_cofinal_ray multiple positive)
  norm_num at impossible

theorem diagonal_vanishing_does_not_supply_the_joint_limit :
    Tendsto (fun index : Nat => (ridgeFamily 2).normalizedLogAt (index + 1) (index + 1))
      atTop (nhds 0) ∧ ¬ (ridgeFamily 2).JointLimitAt 0 := by
  refine ⟨?_, (agreeing_iterated_limits_do_not_supply_the_joint_limit 2 (by norm_num)).2.2⟩
  apply (tendsto_const_nhds : Tendsto (fun _ : Nat => (0 : Real)) atTop (nhds 0)).congr'
  exact Filter.Eventually.of_forall (fun index => by
    dsimp only
    rw [ridge_normalization 2 (index + 1) (index + 1) (Nat.succ_pos index) (Nat.succ_pos index)]
    have off : index + 1 ≠ 2 * (index + 1) := by omega
    simp [ridgeValue, off])

def boundedSiteFamily : FluctuationRemainderFamily (Fin 2) where
  siteSize := fun site => site.val + 1
  admissible := fun site => 0 < site.val + 1
  factor := fun dimension _ => Real.exp (dimension : Real)

theorem finite_positive_sites_do_not_supply_a_thermodynamic_limit :
    boundedSiteFamily.normalizedLogAt 1 0 = 1 ∧
      ¬ boundedSiteFamily.JointLimitAt 0 := by
  refine ⟨by norm_num [normalizedLogAt, boundedSiteFamily], ?_⟩
  intro limit
  obtain ⟨site, large⟩ := limit.1 3
  have bounded := site.val.isLt
  change 3 ≤ site.val.val + 1 at large
  omega

def negativeFactorFamily : FluctuationRemainderFamily Nat where
  siteSize := id
  admissible := fun sites => 0 < sites
  factor := fun dimension sites => -Real.exp ((dimension : Real) + sites)

theorem a_totalized_logarithm_does_not_supply_a_positive_fluctuation_factor :
    (∀ dimension sites, negativeFactorFamily.normalizedLogAt dimension sites =
      subextensiveLogFamily.normalizedLogAt dimension sites) ∧
        ¬ negativeFactorFamily.JointLimitAt 0 := by
  refine ⟨?_, ?_⟩
  · intro dimension sites
    simp [normalizedLogAt, negativeFactorFamily, subextensiveLogFamily, Real.log_neg_eq_log]
  · intro limit
    letI := negativeFactorFamily.cofinal_site_sizes_give_a_nontrivial_approach limit.1
    haveI : negativeFactorFamily.jointApproach.NeBot := by
      dsimp [jointApproach]
      infer_instance
    obtain ⟨pair, positive⟩ := limit.2.1.exists
    have negative := neg_neg_of_pos (Real.exp_pos ((pair.1 : Real) + pair.2.val))
    exact (not_lt_of_gt negative) positive

end Countermodels

end
end FluctuationRemainderFamily

/-- Original p. 718, equations (1b) and (2b): the spherical model has one
global constraint, while every vector-spin site has its own local norm
constraint. -/
structure SpinConstraintFormulaReadout where
  siteCountValue : Nat
  spinDimensionValue : Nat
  sphericalSpinValueAt : Fin siteCountValue -> Real
  vectorSpinComponentValueAt :
    Fin siteCountValue -> Fin spinDimensionValue -> Real

namespace SpinConstraintFormulaReadout

def FormulaDomainAt (readout : SpinConstraintFormulaReadout) : Prop :=
  0 < readout.siteCountValue /\ 0 < readout.spinDimensionValue

/-- Equation (1b): `sum_i sigma_i^2 = N`. -/
def GlobalSphericalConstraintAt
    (readout : SpinConstraintFormulaReadout) : Prop :=
  (Finset.univ.sum fun site : Fin readout.siteCountValue =>
    readout.sphericalSpinValueAt site ^ 2) =
      (readout.siteCountValue : Real)

/-- Equation (2b): `sum_alpha S_(i alpha)^2 = nu` at each lattice site. -/
def LocalVectorConstraintsAt
    (readout : SpinConstraintFormulaReadout) : Prop :=
  forall site : Fin readout.siteCountValue,
    (Finset.univ.sum fun component : Fin readout.spinDimensionValue =>
      readout.vectorSpinComponentValueAt site component ^ 2) =
        (readout.spinDimensionValue : Real)

def SourceFormulaAt (readout : SpinConstraintFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.GlobalSphericalConstraintAt /\
      readout.LocalVectorConstraintsAt

namespace Countermodels

def globallySphericalWithoutLocalVectorConstraints :
    SpinConstraintFormulaReadout where
  siteCountValue := 2
  spinDimensionValue := 2
  sphericalSpinValueAt := fun _site => 1
  vectorSpinComponentValueAt := fun site _component =>
    if site = 0 then 1 else 0

theorem
    global_spherical_constraint_does_not_supply_independent_local_vector_constraints :
    globallySphericalWithoutLocalVectorConstraints.FormulaDomainAt /\
      (globallySphericalWithoutLocalVectorConstraints
        |>.GlobalSphericalConstraintAt) /\
          Not (globallySphericalWithoutLocalVectorConstraints
            |>.LocalVectorConstraintsAt) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt,
      globallySphericalWithoutLocalVectorConstraints]
  · change (Finset.univ.sum fun _site : Fin 2 => (1 : Real) ^ 2) = 2
    norm_num [Fin.sum_univ_two]
  · intro localConstraint
    have missing :=
      localConstraint
        ⟨1, by norm_num [globallySphericalWithoutLocalVectorConstraints]⟩
    change (Finset.univ.sum fun _component : Fin 2 => (0 : Real) ^ 2) = 2
      at missing
    norm_num [Fin.sum_univ_two] at missing

end Countermodels

end SpinConstraintFormulaReadout

/-- Value-level readout of Stanley's one-dimensional linear-chain formulas. -/
structure LinearChainFormulaReadout where
  spinDimensionValue : Nat
  reducedCouplingValue : Real
  inverseTemperatureValue : Real
  finiteSpinFreeEnergyValue : Real
  gammaHalfDimensionValue : Real
  modifiedBesselFirstKindValue : Real
  limitingFreeEnergyValue : Real

namespace LinearChainFormulaReadout

/-- Original journal p. 720, equation (28), with the Gamma and modified
Bessel values retained as imported mathematical data. -/
def EquationTwentyEightAt (readout : LinearChainFormulaReadout) : Prop :=
  0 < readout.spinDimensionValue /\
    0 < readout.reducedCouplingValue /\
      0 < readout.inverseTemperatureValue /\
        0 < readout.gammaHalfDimensionValue /\
          0 < readout.modifiedBesselFirstKindValue /\
            -(readout.inverseTemperatureValue *
                readout.finiteSpinFreeEnergyValue) =
              (readout.spinDimensionValue : Real)⁻¹ *
                Real.log
                  ((((readout.spinDimensionValue : Real) *
                      readout.reducedCouplingValue) ^
                      (1 - (readout.spinDimensionValue : Real) / 2)) *
                    readout.gammaHalfDimensionValue *
                    readout.modifiedBesselFirstKindValue)

/-- Original journal p. 720, equation (29), the spherical-model value
obtained after the large-spin-dimension Bessel asymptotic. -/
def EquationTwentyNineAt (readout : LinearChainFormulaReadout) : Prop :=
  0 < readout.reducedCouplingValue /\
    0 < readout.inverseTemperatureValue /\
      -(readout.inverseTemperatureValue *
          readout.limitingFreeEnergyValue) =
        -(1 / 2 : Real) +
            (1 / 2 : Real) *
              Real.sqrt (1 + 16 * readout.reducedCouplingValue ^ 2) -
          (1 / 2 : Real) * Real.log
            ((1 / 2 : Real) *
              (1 + Real.sqrt (1 + 16 * readout.reducedCouplingValue ^ 2)))

end LinearChainFormulaReadout

inductive CriticalApproachSide where
  | above
  | below
  | twoSided
deriving DecidableEq, Repr

/-- The same free-energy functions feed the critical functional in appendix (A3).
Finite-component critical temperatures are not identified with the limiting one. -/
structure CriticalFreeEnergyFamily where
  finiteFreeEnergyAt : Nat -> Real -> Real
  sphericalFreeEnergyAt : Real -> Real
  finiteCriticalTemperatureAt : Nat -> Real
  sphericalCriticalTemperature : Real
  approachSide : CriticalApproachSide
  criticalFunctional : (Real -> Real) -> Real -> Real -> Real

namespace CriticalFreeEnergyFamily

def criticalApproach (family : CriticalFreeEnergyFamily) : Filter Real :=
  match family.approachSide with
  | .above => nhdsWithin 0 (Set.Ioi 0)
  | .below => nhdsWithin 0 (Set.Iio 0)
  | .twoSided => nhdsWithin 0 ({0} : Set Real)ᶜ

theorem the_selected_critical_approach_is_nontrivial (family : CriticalFreeEnergyFamily) :
    family.criticalApproach.NeBot := by
  cases side : family.approachSide <;> simp only [criticalApproach, side] <;> infer_instance

theorem the_selected_critical_approach_really_approaches_zero (family : CriticalFreeEnergyFamily) :
    Tendsto (fun distance : Real => distance) family.criticalApproach (nhds 0) := by
  apply tendsto_id.mono_left
  cases side : family.approachSide <;> simp only [criticalApproach, side] <;> exact nhdsWithin_le_nhds

def finiteDiagnosticAt (family : CriticalFreeEnergyFamily) (component : Nat) (distance : Real) : Real :=
  family.criticalFunctional (family.finiteFreeEnergyAt component)
    (family.finiteCriticalTemperatureAt component)
      (family.finiteCriticalTemperatureAt component + distance)

def sphericalDiagnosticAt (family : CriticalFreeEnergyFamily) (distance : Real) : Real :=
  family.criticalFunctional family.sphericalFreeEnergyAt family.sphericalCriticalTemperature
    (family.sphericalCriticalTemperature + distance)

def diagnosticFamily (family : CriticalFreeEnergyFamily) : ObservableLimitFamily Nat Real Real where
  valueAt := family.finiteDiagnosticAt
  firstApproach := atTop
  secondApproach := family.criticalApproach

def FixedTemperatureConvergenceAt (family : CriticalFreeEnergyFamily) (temperature : Real) : Prop :=
  Tendsto (fun component => family.finiteFreeEnergyAt component temperature) atTop
    (nhds (family.sphericalFreeEnergyAt temperature))

def FiniteCriticalIndicesAt (family : CriticalFreeEnergyFamily) (indices : Nat -> Real) : Prop :=
  ∀ᶠ component in atTop,
    Tendsto (family.finiteDiagnosticAt component) family.criticalApproach (nhds (indices component))

def SphericalCriticalIndexAt (family : CriticalFreeEnergyFamily) (value : Real) : Prop :=
  Tendsto family.sphericalDiagnosticAt family.criticalApproach (nhds value)

def CriticalThenComponentIndexAt (family : CriticalFreeEnergyFamily) (value : Real) : Prop :=
  family.diagnosticFamily.swap.HasFirstThenSecondLimitAt value

/-- Applying a possibly differential functional after the free-energy limit is a separate bridge. -/
def DiagnosticTransportAt (family : CriticalFreeEnergyFamily) : Prop :=
  ∀ᶠ distance in family.criticalApproach,
    Tendsto (fun component => family.finiteDiagnosticAt component distance) atTop
      (nhds (family.sphericalDiagnosticAt distance))

/-- The two sides printed in (A3), before any interchange of the diagnostic's limits. -/
def AppendixComparisonAt (family : CriticalFreeEnergyFamily)
    (criticalThenComponent spherical : Real) : Prop :=
  family.CriticalThenComponentIndexAt criticalThenComponent /\
    family.SphericalCriticalIndexAt spherical

def AppendixAgreementAt (family : CriticalFreeEnergyFamily)
    (criticalThenComponent spherical : Real) : Prop :=
  family.AppendixComparisonAt criticalThenComponent spherical /\ criticalThenComponent = spherical

def AppendixNonagreementAt (family : CriticalFreeEnergyFamily)
    (criticalThenComponent spherical : Real) : Prop :=
  family.AppendixComparisonAt criticalThenComponent spherical /\ criticalThenComponent ≠ spherical

theorem finite_critical_indices_and_their_component_limit_realize_the_left_side_of_a3
    (family : CriticalFreeEnergyFamily) (indices : Nat -> Real) (value : Real)
    (finite : family.FiniteCriticalIndicesAt indices)
    (componentLimit : Tendsto indices atTop (nhds value)) :
    family.CriticalThenComponentIndexAt value := by
  refine ⟨indices, ⟨?_, ?_⟩, finite, componentLimit⟩
  · exact family.the_selected_critical_approach_is_nontrivial
  · change (atTop : Filter Nat).NeBot
    infer_instance

theorem diagnostic_transport_and_the_spherical_index_realize_the_other_iterated_order
    (family : CriticalFreeEnergyFamily) (value : Real)
    (transport : family.DiagnosticTransportAt)
    (spherical : family.SphericalCriticalIndexAt value) :
    family.diagnosticFamily.HasFirstThenSecondLimitAt value := by
  refine ⟨family.sphericalDiagnosticAt, ⟨?_, ?_⟩, transport, spherical⟩
  · change (atTop : Filter Nat).NeBot
    infer_instance
  · exact family.the_selected_critical_approach_is_nontrivial

theorem appendix_agreement_with_diagnostic_transport_gives_actual_commutation
    (family : CriticalFreeEnergyFamily) (criticalThenComponent spherical : Real)
    (transport : family.DiagnosticTransportAt)
    (agreement : family.AppendixAgreementAt criticalThenComponent spherical) :
    family.diagnosticFamily.CommutingLimitsAt := by
  obtain ⟨⟨left, right⟩, equal⟩ := agreement
  subst criticalThenComponent
  exact ⟨spherical,
    family.diagnostic_transport_and_the_spherical_index_realize_the_other_iterated_order spherical transport right,
    left⟩

theorem appendix_nonagreement_with_diagnostic_transport_gives_actual_noncommutation
    (family : CriticalFreeEnergyFamily) (criticalThenComponent spherical : Real)
    (transport : family.DiagnosticTransportAt)
    (different : family.AppendixNonagreementAt criticalThenComponent spherical) :
    family.diagnosticFamily.NoncommutingLimitsAt := by
  exact ⟨spherical, criticalThenComponent,
    family.diagnostic_transport_and_the_spherical_index_realize_the_other_iterated_order spherical transport different.1.2,
    different.1.1, Ne.symm different.2⟩

theorem actual_commutation_and_transport_identify_the_two_source_indices
    (family : CriticalFreeEnergyFamily) (criticalThenComponent spherical : Real)
    (transport : family.DiagnosticTransportAt)
    (comparison : family.AppendixComparisonAt criticalThenComponent spherical)
    (commuting : family.diagnosticFamily.CommutingLimitsAt) :
    family.AppendixAgreementAt criticalThenComponent spherical := by
  refine ⟨comparison, ?_⟩
  obtain ⟨value, forward, reverse⟩ := commuting
  have sphericalLimit := family.diagnostic_transport_and_the_spherical_index_realize_the_other_iterated_order
    spherical transport comparison.2
  exact (family.diagnosticFamily.swap.two_realizations_of_one_order_have_the_same_value
    criticalThenComponent value comparison.1 reverse).trans
      (family.diagnosticFamily.two_realizations_of_one_order_have_the_same_value value spherical forward sphericalLimit)

end CriticalFreeEnergyFamily

/-- Paper-local objects and physical or mathematical relations. -/
structure SphericalLimitFramework (T : StanleyTypes) where
  selectedLattice : T.Lattice
  linearChainLattice : T.Lattice
  selectedFiniteSiteCount : T.SiteCount
  spinConstraintFormulaReadout : SpinConstraintFormulaReadout
  sphericalModel : T.SpinModel
  vectorSpinModel : Nat -> T.SpinModel
  selectedNoncriticalTemperature : T.Temperature
  criticalTemperature : T.Temperature
  sphericalFreeEnergyAt : T.Temperature -> T.FreeEnergy
  normalizedPartitionExpression : Nat -> T.SiteCount -> T.PartitionExpression
  vectorStationaryPoint : Nat -> T.SiteCount -> T.StationaryPoint
  sphericalStationaryPoint : T.SiteCount -> T.StationaryPoint
  fluctuationFactorAt : Nat -> T.SiteCount -> T.Lattice -> Real
  freeEnergyValueAt : T.FreeEnergy -> Real
  reducedCoupling : Real
  inverseTemperatureValueAt : T.Temperature -> Real
  limitingFreeEnergyValueAt : T.Temperature -> Real
  siteCountCardinality : T.SiteCount -> Nat
  stationaryExponentValueAt : T.Temperature -> T.SiteCount -> Real
  normalizedLogRemainderLimitValueAt : T.Temperature -> Real
  linearChainFormulaReadoutAt :
    Nat -> T.Temperature -> LinearChainFormulaReadout
  criticalFreeEnergyFamily : CriticalFreeEnergyFamily
  temperatureAtReal : Real -> T.Temperature
  criticalIndexValueAt : T.CriticalIndex -> Real
  spinLimitThenCriticalIndex : T.Lattice -> T.CriticalIndex
  criticalLimitThenSpinIndex : T.Lattice -> T.CriticalIndex

  admissibleSiteCount : T.SiteCount -> Prop
  spinConstraintFormulaRepresentsAt :
    SpinConstraintFormulaReadout -> T.SpinModel -> T.SpinModel ->
      T.SiteCount -> T.Lattice -> Prop
  berlinKacSphericalModel : T.SpinModel -> T.Lattice -> Prop
  globalSphericalConstraint : T.SpinModel -> Prop
  isotropicallyInteractingVectorSpins : Nat -> T.SpinModel -> T.Lattice -> Prop
  everySpinHasMagnitudeSqrtDimension : Nat -> T.SpinModel -> Prop
  localConstraintAtEverySite : Nat -> T.SpinModel -> Prop

  temperatureInThermodynamicDomain : T.Temperature -> Prop
  noncriticalTemperature : T.Temperature -> Prop
  isCriticalTemperature : T.Temperature -> Prop
  thermodynamicFreeEnergyAt :
    T.SpinModel -> T.Temperature -> T.FreeEnergy -> Prop

  representsNormalizedPartition :
    T.PartitionExpression -> Nat -> T.SiteCount -> T.SpinModel ->
      T.Lattice -> Prop
  constraintsHaveAuxiliaryIntegralRepresentation :
    T.PartitionExpression -> T.SiteCount -> Prop
  cartesianComponentIntegralsFactorize :
    T.PartitionExpression -> Nat -> T.SiteCount -> Prop
  stationaryPointEquationObtained :
    Nat -> T.SiteCount -> T.StationaryPoint -> Prop
  stationaryPointMatchesSphericalEquation :
    Nat -> T.SiteCount -> T.StationaryPoint -> T.StationaryPoint -> Prop
  zeroCouplingNormalizationCalculated : Nat -> T.SiteCount -> Prop
  normalizedLogPartitionRepresentsFreeEnergy : Nat -> T.SiteCount -> Prop

  freeEnergyHighTemperatureTermsAgreeThrough : Nat -> T.Lattice -> Prop
  susceptibilityHighTemperatureTermsAgreeThrough : Nat -> T.Lattice -> Prop
  linearChain : T.Lattice -> Prop
  exactLinearChainFreeEnergyAtEveryDimension : T.Lattice -> Prop
  besselAsymptoticCalculated : T.Lattice -> Prop
  exactLinearChainLimitMatchesSpherical : T.Lattice -> Prop

  mSphericalThermodynamicEquivalenceTheoremApplies : T.Lattice -> Prop
  removedAuxiliaryCouplingsChangeEnergyByInverseSiteOrder :
    T.Lattice -> Prop
  mSphericalContinuationExpected : T.Lattice -> Prop

  largeDimensionLimitIsAnchorFor : T.ApproximationMethod -> Prop
  methodTestedAgainstExactSphericalValues : T.ApproximationMethod -> Prop
  largeDimensionExpansionMayApproximateHeisenberg : T.Lattice -> Prop
  finiteDimensionQuantitativeControlEstablished : T.Lattice -> Prop

  criticalLimitOrderCommutationEstablished : T.Lattice -> Prop
  criticalIndexAgreementEstablished : T.Lattice -> Prop
  discontinuousCriticalIndexBehaviorRuledOut : T.Lattice -> Prop

namespace SphericalLimitFramework

variable {T : StanleyTypes}

def fluctuationRemainderFamily (framework : SphericalLimitFramework T) :
    FluctuationRemainderFamily T.SiteCount where
  siteSize := framework.siteCountCardinality
  admissible := framework.admissibleSiteCount
  factor := fun dimension site => framework.fluctuationFactorAt dimension site framework.selectedLattice

noncomputable def normalizedLogFluctuationRemainder
    (framework : SphericalLimitFramework T) (dimension : Nat) (site : T.SiteCount) (lattice : T.Lattice) : Real :=
  Real.log (framework.fluctuationFactorAt dimension site lattice) /
    ((dimension : Real) * (framework.siteCountCardinality site : Real))

/-- Equation (24)'s product-filter limit, with actual logarithmic normalization,
eventually positive factors, and an unbounded inhabited admissible site domain. -/
def JointRemainderVanishes (framework : SphericalLimitFramework T) : Prop :=
  framework.fluctuationRemainderFamily.JointLimitAt 0

def positiveSpinDimension
    (_framework : SphericalLimitFramework T) (dimension : Nat) : Prop :=
  0 < dimension

/-- Convergence is a limit of represented real free energies, not a supplied flag. -/
def freeEnergySequenceConvergesTo
    (framework : SphericalLimitFramework T)
    (sequence : Nat -> T.FreeEnergy) (limit : T.FreeEnergy) : Prop :=
  Tendsto (fun dimension => framework.freeEnergyValueAt (sequence dimension))
    atTop (nhds (framework.freeEnergyValueAt limit))

def ThermodynamicFreeEnergyValueAt
    (framework : SphericalLimitFramework T)
    (model : T.SpinModel) (temperature : T.Temperature) (value : Real) : Prop :=
  (exists energy, framework.thermodynamicFreeEnergyAt model temperature energy) /\
    forall energy, framework.thermodynamicFreeEnergyAt model temperature energy ->
      framework.freeEnergyValueAt energy = value

/-- The appendix uses the same thermodynamic free energies as the body.
Representation includes existence and value uniqueness; finite critical
temperatures remain component dependent. -/
def CriticalFreeEnergyRepresentationAt
    (framework : SphericalLimitFramework T) : Prop :=
  Function.Injective framework.temperatureAtReal /\
    framework.temperatureAtReal
        framework.criticalFreeEnergyFamily.sphericalCriticalTemperature =
      framework.criticalTemperature /\
    (forall dimension, 0 < dimension -> forall temperature : Real, 0 < temperature ->
      framework.ThermodynamicFreeEnergyValueAt
        (framework.vectorSpinModel dimension) (framework.temperatureAtReal temperature)
          (framework.criticalFreeEnergyFamily.finiteFreeEnergyAt dimension temperature)) /\
    (forall temperature : Real, 0 < temperature ->
      framework.ThermodynamicFreeEnergyValueAt
        framework.sphericalModel (framework.temperatureAtReal temperature)
          (framework.criticalFreeEnergyFamily.sphericalFreeEnergyAt temperature))

def NoncriticalFreeEnergySector
    (framework : SphericalLimitFramework T)
    (temperature : T.Temperature) : Prop :=
  framework.noncriticalTemperature temperature

def toLargeParameterContext
    (framework : SphericalLimitFramework T) :
    LargeParameterContext
      Nat T.SpinModel Unit T.Temperature where
  family := framework.vectorSpinModel
  observableIn := fun temperature _ =>
    framework.temperatureInThermodynamicDomain temperature

noncomputable def selectedFluctuationContribution
    (framework : SphericalLimitFramework T) : FluctuationContribution T :=
  fun dimension siteCount =>
    framework.normalizedLogFluctuationRemainder
      dimension siteCount framework.selectedLattice

def toAsymptoticContributionContext
    (framework : SphericalLimitFramework T) :
    AsymptoticContributionContext
      Nat T.SpinModel Unit T.Temperature (FluctuationContribution T) where
  largeParameter := framework.toLargeParameterContext
  relevantAt := fun contribution _regime temperature =>
    contribution = framework.selectedFluctuationContribution /\
      framework.noncriticalTemperature temperature
  leadingAt := fun _contribution _regime _temperature => False
  suppressedAtLargeParameter := fun contribution _regime temperature =>
    contribution = framework.selectedFluctuationContribution /\
      framework.noncriticalTemperature temperature /\
        framework.JointRemainderVanishes

def CriticalLimitOrdersCommute
    (framework : SphericalLimitFramework T) : Prop :=
  framework.criticalFreeEnergyFamily.AppendixAgreementAt
    (framework.criticalIndexValueAt
      (framework.criticalLimitThenSpinIndex framework.selectedLattice))
    (framework.criticalIndexValueAt
      (framework.spinLimitThenCriticalIndex framework.selectedLattice))

/--
Appendix (A3) compares critical-first with a functional of the limiting free
energy. Certification requires the actual corresponding limits. Identifying
the latter procedure with an iterated diagnostic limit additionally requires
`DiagnosticTransportAt`; the paper establishes no critical-index agreement.
-/
def toCriticalOrderedLimitContext
    (framework : SphericalLimitFramework T) :
    OrderedLimitContext
      T.Lattice CriticalLimitOperation T.Temperature
        Real T.Temperature where
  systemAdmissibleAt := fun lattice regime =>
    lattice = framework.selectedLattice /\
      regime = framework.criticalTemperature /\
        framework.isCriticalTemperature regime
  operationAvailableAt := fun operation lattice regime =>
    lattice = framework.selectedLattice /\
      regime = framework.criticalTemperature /\
        (operation = .infiniteSpinDimension \/
          operation = .criticalTemperature)
  orderedOperationsAdmissibleAt := fun first second lattice regime =>
    lattice = framework.selectedLattice /\
      regime = framework.criticalTemperature /\
        ((first = .infiniteSpinDimension /\
            second = .criticalTemperature) \/
          (first = .criticalTemperature /\
            second = .infiniteSpinDimension))
  observableAvailableAt := fun observable lattice regime =>
    lattice = framework.selectedLattice /\
      observable = framework.criticalTemperature /\
        regime = framework.criticalTemperature /\
          framework.isCriticalTemperature observable
  candidateValueAt := fun first second observable value lattice regime =>
    lattice = framework.selectedLattice /\
      observable = framework.criticalTemperature /\
        regime = framework.criticalTemperature /\
          ((first = .infiniteSpinDimension /\
              second = .criticalTemperature /\
                value = framework.criticalIndexValueAt
                  (framework.spinLimitThenCriticalIndex lattice)) \/
            (first = .criticalTemperature /\
              second = .infiniteSpinDimension /\
                value = framework.criticalIndexValueAt
                  (framework.criticalLimitThenSpinIndex lattice)))
  outcomeEstablishedAt := fun first second observable value lattice regime =>
    lattice = framework.selectedLattice /\
      observable = framework.criticalTemperature /\
        regime = framework.criticalTemperature /\
          framework.criticalIndexAgreementEstablished lattice /\
            ((first = .infiniteSpinDimension /\
                second = .criticalTemperature /\
                  value = framework.criticalIndexValueAt
                    (framework.spinLimitThenCriticalIndex lattice) /\
                    framework.criticalFreeEnergyFamily.SphericalCriticalIndexAt value) \/
              (first = .criticalTemperature /\
                second = .infiniteSpinDimension /\
                  value = framework.criticalIndexValueAt
                    (framework.criticalLimitThenSpinIndex lattice) /\
                    framework.criticalFreeEnergyFamily.CriticalThenComponentIndexAt value))

/-- The literal finite-site sums are tied to the selected spherical model,
vector-spin family member, lattice, and site count rather than supplied by
the names of two constraint predicates. -/
def OriginalLocalAndGlobalConstraintFormulaAt
    (framework : SphericalLimitFramework T) : Prop :=
  framework.spinConstraintFormulaRepresentsAt
      framework.spinConstraintFormulaReadout framework.sphericalModel
        (framework.vectorSpinModel
          framework.spinConstraintFormulaReadout.spinDimensionValue)
        framework.selectedFiniteSiteCount framework.selectedLattice /\
    framework.spinConstraintFormulaReadout.SourceFormulaAt

def SphericalModelDefinition
    (framework : SphericalLimitFramework T) : Prop :=
  framework.berlinKacSphericalModel
      framework.sphericalModel framework.selectedLattice /\
    framework.globalSphericalConstraint framework.sphericalModel

def VectorSpinFamilyDefinition
    (framework : SphericalLimitFramework T) : Prop :=
  forall dimension,
    framework.positiveSpinDimension dimension ->
      framework.isotropicallyInteractingVectorSpins
          dimension (framework.vectorSpinModel dimension)
            framework.selectedLattice /\
        framework.everySpinHasMagnitudeSqrtDimension
            dimension (framework.vectorSpinModel dimension) /\
          framework.localConstraintAtEverySite
            dimension (framework.vectorSpinModel dimension)

def FiniteSiteSetup
    (framework : SphericalLimitFramework T) : Prop :=
  framework.admissibleSiteCount framework.selectedFiniteSiteCount

def ModelDefinitions
    (framework : SphericalLimitFramework T) : Prop :=
  framework.SphericalModelDefinition /\
    framework.VectorSpinFamilyDefinition /\
      framework.FiniteSiteSetup /\
        framework.OriginalLocalAndGlobalConstraintFormulaAt

theorem model_definitions_retain_printed_local_and_global_spin_constraints
    (framework : SphericalLimitFramework T)
    (definitions : framework.ModelDefinitions) :
    framework.OriginalLocalAndGlobalConstraintFormulaAt :=
  definitions.2.2.2

def SpinDimensionFamilyVaries
    (framework : SphericalLimitFramework T) : Prop :=
  framework.toLargeParameterContext.FamilyVaries

def SelectedNoncriticalTemperatureSetup
    (framework : SphericalLimitFramework T) : Prop :=
  framework.noncriticalTemperature framework.selectedNoncriticalTemperature /\
    framework.temperatureInThermodynamicDomain
      framework.selectedNoncriticalTemperature

/-!
## Paper-local free-energy convergence

Stanley's claim is convergence of free-energy values as spin dimensionality
tends to infinity, not eventual exact equivalence of a finite spin model with
the spherical model. The calculation establishing convergence remains an
explicit input; convergence itself is an actual real-valued filter limit.
This definition retains the value sequence, spherical value, and temperature scope.
-/

def PointwiseFreeEnergyConvergenceAt
    (framework : SphericalLimitFramework T)
    (temperature : T.Temperature) : Prop :=
  exists finiteFreeEnergy limitingFreeEnergy,
    (forall dimension,
      framework.positiveSpinDimension dimension ->
        framework.thermodynamicFreeEnergyAt
          (framework.vectorSpinModel dimension) temperature
            (finiteFreeEnergy dimension)) /\
      framework.thermodynamicFreeEnergyAt
        framework.sphericalModel temperature limitingFreeEnergy /\
        framework.freeEnergySequenceConvergesTo
          finiteFreeEnergy limitingFreeEnergy /\
          limitingFreeEnergy = framework.sphericalFreeEnergyAt temperature /\
            framework.freeEnergyValueAt limitingFreeEnergy =
              framework.limitingFreeEnergyValueAt temperature

def NoncriticalFreeEnergyConvergence
    (framework : SphericalLimitFramework T) : Prop :=
  forall temperature,
    framework.NoncriticalFreeEnergySector temperature ->
      framework.temperatureInThermodynamicDomain temperature ->
        framework.PointwiseFreeEnergyConvergenceAt temperature

theorem represented_noncritical_convergence_is_an_actual_limit_of_the_appendix_free_energies
    (framework : SphericalLimitFramework T)
    (representation : framework.CriticalFreeEnergyRepresentationAt)
    (convergence : framework.NoncriticalFreeEnergyConvergence)
    (temperature : Real) (positive : 0 < temperature)
    (noncritical : framework.NoncriticalFreeEnergySector (framework.temperatureAtReal temperature))
    (domain : framework.temperatureInThermodynamicDomain (framework.temperatureAtReal temperature)) :
    framework.criticalFreeEnergyFamily.FixedTemperatureConvergenceAt temperature := by
  obtain ⟨sequence, limit, finiteValues, sphericalValue, actualLimit, _identified, _accounted⟩ :=
    convergence (framework.temperatureAtReal temperature) noncritical domain
  have spherical := (representation.2.2.2 temperature positive).2 limit sphericalValue
  change Tendsto (fun dimension => framework.freeEnergyValueAt (sequence dimension))
    atTop (nhds (framework.freeEnergyValueAt limit)) at actualLimit
  rw [spherical] at actualLimit
  apply actualLimit.congr'
  filter_upwards [eventually_gt_atTop 0] with dimension admissible
  exact (representation.2.2.1 dimension admissible temperature positive).2
    (sequence dimension) (finiteValues dimension admissible)

theorem model_family_realizes_shared_large_parameter_setup
    (framework : SphericalLimitFramework T)
    (varies : framework.SpinDimensionFamilyVaries)
    (temperature : framework.SelectedNoncriticalTemperatureSetup) :
    framework.toLargeParameterContext.LargeParameterSetupAt
      () framework.NoncriticalFreeEnergySector := by
  refine ⟨varies, ?_⟩
  exact
    ⟨framework.selectedNoncriticalTemperature,
      temperature.1, temperature.2⟩

def NormalizedPartitionSetup
    (framework : SphericalLimitFramework T) : Prop :=
  forall dimension siteCount,
    framework.positiveSpinDimension dimension ->
      framework.admissibleSiteCount siteCount ->
      framework.representsNormalizedPartition
        (framework.normalizedPartitionExpression dimension siteCount)
          dimension siteCount (framework.vectorSpinModel dimension)
            framework.selectedLattice

def ConstraintIntegralResult
    (framework : SphericalLimitFramework T) : Prop :=
  forall dimension siteCount,
    framework.positiveSpinDimension dimension ->
      framework.admissibleSiteCount siteCount ->
      framework.constraintsHaveAuxiliaryIntegralRepresentation
          (framework.normalizedPartitionExpression dimension siteCount)
            siteCount /\
        framework.cartesianComponentIntegralsFactorize
          (framework.normalizedPartitionExpression dimension siteCount)
            dimension siteCount

def ConstraintIntegralCalculation
    (framework : SphericalLimitFramework T) : Prop :=
  framework.ModelDefinitions ->
    framework.NormalizedPartitionSetup ->
      framework.ConstraintIntegralResult

def StationaryPointResult
    (framework : SphericalLimitFramework T) : Prop :=
  forall dimension siteCount,
    framework.positiveSpinDimension dimension ->
      framework.admissibleSiteCount siteCount ->
      framework.stationaryPointEquationObtained
          dimension siteCount
            (framework.vectorStationaryPoint dimension siteCount) /\
        framework.stationaryPointMatchesSphericalEquation
          dimension siteCount
            (framework.vectorStationaryPoint dimension siteCount)
              (framework.sphericalStationaryPoint siteCount)

def StationaryPointCalculation
    (framework : SphericalLimitFramework T) : Prop :=
  framework.ConstraintIntegralResult -> framework.StationaryPointResult

def FreeEnergyNormalizationResult
    (framework : SphericalLimitFramework T) : Prop :=
  forall dimension siteCount,
    framework.positiveSpinDimension dimension ->
      framework.admissibleSiteCount siteCount ->
      framework.zeroCouplingNormalizationCalculated dimension siteCount /\
        framework.normalizedLogPartitionRepresentsFreeEnergy
          dimension siteCount

def FreeEnergyNormalizationCalculation
    (framework : SphericalLimitFramework T) : Prop :=
  framework.NormalizedPartitionSetup ->
    framework.FreeEnergyNormalizationResult

/--
Original journal p. 720, equation (24): after substituting the finite
normalized partition and zero-coupling normalization into the free-energy
definition, the limiting free energy keeps the stationary contribution and
the joint normalized-log remainder term separate.
-/
def EquationTwentyFourFreeEnergyFormulaAt
    (framework : SphericalLimitFramework T)
    (temperature : T.Temperature) (siteCount : T.SiteCount) : Prop :=
  0 < framework.reducedCoupling ∧
    0 < framework.siteCountCardinality siteCount ∧
      -(framework.inverseTemperatureValueAt temperature *
          framework.limitingFreeEnergyValueAt temperature) =
        -(1 / 2 : Real) -
            (1 / 2 : Real) * Real.log (2 * framework.reducedCoupling) +
          ((framework.siteCountCardinality siteCount : Real)⁻¹ *
            framework.stationaryExponentValueAt temperature siteCount) +
            framework.normalizedLogRemainderLimitValueAt temperature

/-- Original journal p. 720: the last term on the right-hand side of
equation (24) is shown to vanish in the joint spin/site limit. -/
def EquationTwentyFourRemainderTermVanishesAt
    (framework : SphericalLimitFramework T)
    (temperature : T.Temperature) : Prop :=
  framework.normalizedLogRemainderLimitValueAt temperature = 0

def EquationTwentyFourLimitAccountingAt
    (framework : SphericalLimitFramework T)
    (temperature : T.Temperature) (siteCount : T.SiteCount) : Prop :=
  framework.EquationTwentyFourFreeEnergyFormulaAt temperature siteCount ∧
    framework.EquationTwentyFourRemainderTermVanishesAt temperature

/-- The value printed as a limit in equation (24) must actually be the limit
of the same normalized logarithmic remainder, not an assigned scalar. -/
def EquationTwentyFourRemainderValueRepresentsLimitAt
    (framework : SphericalLimitFramework T) (temperature : T.Temperature) : Prop :=
  Tendsto (fun pair => framework.fluctuationRemainderFamily.normalizedLogAt pair.1 pair.2.val)
    framework.fluctuationRemainderFamily.jointApproach
    (nhds (framework.normalizedLogRemainderLimitValueAt temperature))

def EquationTwentyFourLimitIdentificationAt
    (framework : SphericalLimitFramework T)
    (temperature : T.Temperature) (siteCount : T.SiteCount) : Prop :=
  framework.EquationTwentyFourFreeEnergyFormulaAt temperature siteCount ∧
    framework.EquationTwentyFourRemainderValueRepresentsLimitAt temperature

theorem the_identified_equation_twenty_four_remainder_value_is_zero
    (framework : SphericalLimitFramework T) (temperature : T.Temperature)
    (vanishing : framework.JointRemainderVanishes)
    (identified : framework.EquationTwentyFourRemainderValueRepresentsLimitAt temperature) :
    framework.EquationTwentyFourRemainderTermVanishesAt temperature :=
  framework.fluctuationRemainderFamily.actual_joint_limits_have_a_unique_value
    (framework.normalizedLogRemainderLimitValueAt temperature) 0
    ⟨vanishing.1, vanishing.2.1, identified⟩ vanishing

theorem actual_joint_vanishing_and_identification_establish_equation_twenty_four_accounting
    (framework : SphericalLimitFramework T) (temperature : T.Temperature) (siteCount : T.SiteCount)
    (vanishing : framework.JointRemainderVanishes)
    (identified : framework.EquationTwentyFourLimitIdentificationAt temperature siteCount) :
    framework.EquationTwentyFourLimitAccountingAt temperature siteCount :=
  ⟨identified.1, framework.the_identified_equation_twenty_four_remainder_value_is_zero
    temperature vanishing identified.2⟩

/-- The displayed equation-(24) accounting really reduces after the separate
remainder-vanishing result; the stationary contribution is not silently
identified with the full formula beforehand. -/
theorem equation_twenty_four_accounting_reduces_to_stationary_term
    (framework : SphericalLimitFramework T)
    (temperature : T.Temperature)
    (siteCount : T.SiteCount)
    (accounting :
      framework.EquationTwentyFourLimitAccountingAt temperature siteCount) :
    -(framework.inverseTemperatureValueAt temperature *
        framework.limitingFreeEnergyValueAt temperature) =
      -(1 / 2 : Real) -
          (1 / 2 : Real) * Real.log (2 * framework.reducedCoupling) +
        ((framework.siteCountCardinality siteCount : Real)⁻¹ *
          framework.stationaryExponentValueAt temperature siteCount) := by
  rcases accounting with
    ⟨⟨_positiveCoupling, _positiveSites, formula⟩, remainder⟩
  rw [remainder] at formula
  simpa using formula

def RemainderCalculation
    (framework : SphericalLimitFramework T) : Prop :=
  framework.StationaryPointResult ->
    framework.JointRemainderVanishes

theorem normalized_remainder_realizes_shared_asymptotic_organization
    (framework : SphericalLimitFramework T)
    (varies : framework.SpinDimensionFamilyVaries)
    (temperature : framework.SelectedNoncriticalTemperatureSetup)
    (remainder : framework.JointRemainderVanishes) :
    framework.toAsymptoticContributionContext
      |>.AsymptoticallyOrganizedAt
        () framework.NoncriticalFreeEnergySector := by
  have setup :=
    framework.model_family_realizes_shared_large_parameter_setup
      varies temperature
  have witness :
      framework.toAsymptoticContributionContext
        |>.HasRelevantNonleadingContributionAt
          () framework.NoncriticalFreeEnergySector := by
    exact
      ⟨framework.selectedFluctuationContribution,
        framework.selectedNoncriticalTemperature,
        temperature.1, temperature.2, ⟨rfl, temperature.1⟩,
        by simp [toAsymptoticContributionContext]⟩
  have suppression :
      framework.toAsymptoticContributionContext
        |>.NonleadingContributionsSuppressedAt
          () framework.NoncriticalFreeEnergySector := by
    intro contribution observable selected observableIn relevant notLeading
    rcases relevant with ⟨rfl, noncritical⟩
    exact ⟨rfl, noncritical, remainder⟩
  exact
    setup_witness_and_suppression_establish_asymptotic_organization
      framework.toAsymptoticContributionContext ()
        framework.NoncriticalFreeEnergySector setup witness suppression

/--
The exact output of Stanley's equations (3)-(27): convergence of free-energy
predictions away from the critical temperature.
-/
def FreeEnergyLimitIdentification
    (framework : SphericalLimitFramework T) : Prop :=
  framework.ConstraintIntegralResult ->
    framework.StationaryPointResult ->
      framework.FreeEnergyNormalizationResult ->
        framework.JointRemainderVanishes ->
          framework.EquationTwentyFourLimitIdentificationAt
              framework.selectedNoncriticalTemperature
                framework.selectedFiniteSiteCount ∧
            framework.NoncriticalFreeEnergyConvergence

def FreeEnergyAssemblyBridge
    (framework : SphericalLimitFramework T) : Prop :=
  framework.toAsymptoticContributionContext.AsymptoticallyOrganizedAt
      () framework.NoncriticalFreeEnergySector →
    framework.EquationTwentyFourLimitAccountingAt
        framework.selectedNoncriticalTemperature
          framework.selectedFiniteSiteCount ∧
      framework.NoncriticalFreeEnergyConvergence

def EstablishedSphericalFreeEnergyLimit
    (framework : SphericalLimitFramework T) : Prop :=
  framework.toLargeParameterContext.LargeParameterSetupAt
      () framework.NoncriticalFreeEnergySector ∧
    framework.toAsymptoticContributionContext.AsymptoticallyOrganizedAt
        () framework.NoncriticalFreeEnergySector ∧
      framework.EquationTwentyFourLimitAccountingAt
          framework.selectedNoncriticalTemperature
            framework.selectedFiniteSiteCount ∧
        framework.NoncriticalFreeEnergyConvergence

theorem selected_free_energy_outputs_establish_spherical_free_energy_limit
    (framework : SphericalLimitFramework T)
    (setup :
      framework.toLargeParameterContext.LargeParameterSetupAt
        () framework.NoncriticalFreeEnergySector)
    (organization :
      framework.toAsymptoticContributionContext.AsymptoticallyOrganizedAt
        () framework.NoncriticalFreeEnergySector)
    (constraint : framework.ConstraintIntegralResult)
    (stationary : framework.StationaryPointResult)
    (normalization : framework.FreeEnergyNormalizationResult)
    (remainder : framework.JointRemainderVanishes)
    (identification : framework.FreeEnergyLimitIdentification) :
    framework.EstablishedSphericalFreeEnergyLimit :=
  let identified :=
    identification constraint stationary normalization remainder
  ⟨setup, organization,
    framework.actual_joint_vanishing_and_identification_establish_equation_twenty_four_accounting
      framework.selectedNoncriticalTemperature framework.selectedFiniteSiteCount remainder identified.1,
    identified.2⟩

theorem established_spherical_limit_retains_equation_twenty_four_accounting
    (framework : SphericalLimitFramework T)
    (established : framework.EstablishedSphericalFreeEnergyLimit) :
    framework.EquationTwentyFourLimitAccountingAt
      framework.selectedNoncriticalTemperature
        framework.selectedFiniteSiteCount :=
  established.2.2.1

theorem established_spherical_limit_exposes_value_sequence_convergence
    (framework : SphericalLimitFramework T)
    (established : framework.EstablishedSphericalFreeEnergyLimit)
    (temperature : T.Temperature)
    (noncritical : framework.NoncriticalFreeEnergySector temperature)
    (inDomain :
      framework.temperatureInThermodynamicDomain temperature) :
    framework.PointwiseFreeEnergyConvergenceAt temperature :=
  established.2.2.2 temperature noncritical inDomain

/-- Stanley realizes only the off-critical free-energy branch. Neither his
critical-index appendix nor any infinite-component RG fixed point supplies
this normalized-partition and remainder derivation. -/
noncomputable def toLargeComponentSphericalCorrespondenceContext
    (framework : SphericalLimitFramework T) :
    LargeComponentSphericalCorrespondenceContext
      (Nat -> T.SpinModel) T.SpinModel T.FreeEnergy T.Temperature where
  selectedVector := framework.vectorSpinModel
  selectedSpherical := framework.sphericalModel
  selectedObservable :=
    framework.sphericalFreeEnergyAt framework.selectedNoncriticalTemperature
  selectedRegime := framework.selectedNoncriticalTemperature
  selectedBranch := .noncriticalThermodynamicFreeEnergy
  selectedObservableKind := .noncriticalFreeEnergy
  selectedInverseComponentCountValue := 0
  validity.validAt := fun descriptions temperature =>
    descriptions.1 = framework.vectorSpinModel /\
      descriptions.2 = framework.sphericalModel /\
        temperature = framework.selectedNoncriticalTemperature /\
          framework.noncriticalTemperature temperature /\
            framework.temperatureInThermodynamicDomain temperature
  vectorLimitingObservableValueAt := fun _family _observable temperature =>
    framework.limitingFreeEnergyValueAt temperature
  sphericalObservableValueAt := fun _spherical observable _temperature =>
    framework.freeEnergyValueAt observable
  finiteComponentAdmissibleAt := fun dimension family temperature =>
    family = framework.vectorSpinModel /\
      temperature = framework.selectedNoncriticalTemperature /\
        framework.positiveSpinDimension dimension
  vectorFamilySelectedAt := fun family temperature =>
    family = framework.vectorSpinModel /\
      temperature = framework.selectedNoncriticalTemperature /\
        framework.VectorSpinFamilyDefinition
  sphericalReferenceSelectedAt := fun spherical temperature =>
    spherical = framework.sphericalModel /\
      temperature = framework.selectedNoncriticalTemperature /\
        framework.SphericalModelDefinition
  observableInScopeAt := fun observable family spherical temperature =>
    observable = framework.sphericalFreeEnergyAt temperature /\
      family = framework.vectorSpinModel /\
        spherical = framework.sphericalModel /\
          temperature = framework.selectedNoncriticalTemperature /\
            framework.noncriticalTemperature temperature /\
              framework.temperatureInThermodynamicDomain temperature /\
                framework.thermodynamicFreeEnergyAt
                  spherical temperature observable
  branchSupportsObservableAt :=
    fun branch kind observable family spherical temperature =>
      branch = .noncriticalThermodynamicFreeEnergy /\
        kind = .noncriticalFreeEnergy /\
          observable = framework.sphericalFreeEnergyAt temperature /\
            family = framework.vectorSpinModel /\
              spherical = framework.sphericalModel /\
                temperature = framework.selectedNoncriticalTemperature /\
                  framework.OriginalLocalAndGlobalConstraintFormulaAt /\
                    framework.noncriticalTemperature temperature /\
                      framework.EquationTwentyFourLimitAccountingAt
                        temperature framework.selectedFiniteSiteCount
  sourceSphericalComparisonCalculatedAt :=
    fun branch kind observable family spherical temperature =>
      branch = .noncriticalThermodynamicFreeEnergy /\
        kind = .noncriticalFreeEnergy /\
          observable = framework.sphericalFreeEnergyAt temperature /\
            family = framework.vectorSpinModel /\
              spherical = framework.sphericalModel /\
                temperature = framework.selectedNoncriticalTemperature /\
                  framework.OriginalLocalAndGlobalConstraintFormulaAt /\
                    framework.PointwiseFreeEnergyConvergenceAt temperature /\
                      framework.EquationTwentyFourLimitAccountingAt
                        temperature framework.selectedFiniteSiteCount

theorem
    noncritical_free_energy_limit_realizes_nonvacuous_large_component_spherical_correspondence
    (framework : SphericalLimitFramework T)
    (definitions : framework.ModelDefinitions)
    (positiveDimension :
      framework.positiveSpinDimension
        framework.spinConstraintFormulaReadout.spinDimensionValue)
    (temperature : framework.SelectedNoncriticalTemperatureSetup)
    (established : framework.EstablishedSphericalFreeEnergyLimit) :
    framework.toLargeComponentSphericalCorrespondenceContext
      |>.NonvacuousLargeComponentSphericalCorrespondenceAt := by
  have constraints :=
    framework.model_definitions_retain_printed_local_and_global_spin_constraints
      definitions
  have convergence :=
    framework.established_spherical_limit_exposes_value_sequence_convergence
      established framework.selectedNoncriticalTemperature
        temperature.1 temperature.2
  obtain ⟨_sequence, limiting, _finite, spherical, _converges,
    limitingIsSelected, value⟩ := convergence
  subst limiting
  have accounting :=
    framework.established_spherical_limit_retains_equation_twenty_four_accounting
      established
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · exact ⟨rfl, rfl, rfl, temperature.1, temperature.2⟩
    · exact ⟨rfl, rfl, definitions.2.1⟩
    · exact ⟨rfl, rfl, definitions.1⟩
    · exact ⟨rfl, rfl, rfl, rfl, temperature.1, temperature.2, spherical⟩
    · exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, constraints, temperature.1,
          accounting⟩
    · refine
        ⟨framework.spinConstraintFormulaReadout.spinDimensionValue,
          constraints.2.1.2, rfl, rfl, positiveDimension⟩
  · exact value.symm
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, constraints,
        framework.established_spherical_limit_exposes_value_sequence_convergence
          established framework.selectedNoncriticalTemperature
            temperature.1 temperature.2,
        accounting⟩

def stanleySphericalCorrespondenceDerivationObtains
    (framework : SphericalLimitFramework T) :
    StanleySphericalCorrespondenceDerivation -> Prop
  | .localConstraintSaddleRemainderAndNoncriticalFreeEnergy =>
      framework.ModelDefinitions /\
        framework.positiveSpinDimension
            framework.spinConstraintFormulaReadout.spinDimensionValue /\
          framework.SelectedNoncriticalTemperatureSetup /\
            framework.EstablishedSphericalFreeEnergyLimit /\
              framework.OriginalLocalAndGlobalConstraintFormulaAt /\
                framework.EquationTwentyFourLimitAccountingAt
                  framework.selectedNoncriticalTemperature
                    framework.selectedFiniteSiteCount

theorem noncritical_stanley_source_realizes_spherical_correspondence_explanation
    (framework : SphericalLimitFramework T)
    (definitions : framework.ModelDefinitions)
    (positiveDimension :
      framework.positiveSpinDimension
        framework.spinConstraintFormulaReadout.spinDimensionValue)
    (temperature : framework.SelectedNoncriticalTemperatureSetup)
    (established : framework.EstablishedSphericalFreeEnergyLimit) :
    framework.toLargeComponentSphericalCorrespondenceContext
      |>.SourceStructuralLargeComponentSphericalExplanationAt
        .localConstraintSaddleRemainderAndNoncriticalFreeEnergy
          framework.stanleySphericalCorrespondenceDerivationObtains := by
  have constraints :=
    framework.model_definitions_retain_printed_local_and_global_spin_constraints
      definitions
  have accounting :=
    framework.established_spherical_limit_retains_equation_twenty_four_accounting
      established
  exact
    framework.toLargeComponentSphericalCorrespondenceContext
      |>.source_derivation_and_nonvacuous_large_component_spherical_correspondence_realize_source_explanation
        .localConstraintSaddleRemainderAndNoncriticalFreeEnergy
          framework.stanleySphericalCorrespondenceDerivationObtains
            ⟨definitions, positiveDimension, temperature, established,
              constraints, accounting⟩
            (framework
              |>.noncritical_free_energy_limit_realizes_nonvacuous_large_component_spherical_correspondence
                definitions positiveDimension temperature established)

theorem shared_source_stanley_spherical_route_retains_constraints_and_equation_twenty_four
    (framework : SphericalLimitFramework T)
    (explanation :
      framework.toLargeComponentSphericalCorrespondenceContext
        |>.SourceStructuralLargeComponentSphericalExplanationAt
          .localConstraintSaddleRemainderAndNoncriticalFreeEnergy
            framework.stanleySphericalCorrespondenceDerivationObtains) :
    framework.ModelDefinitions /\
      framework.positiveSpinDimension
          framework.spinConstraintFormulaReadout.spinDimensionValue /\
        framework.SelectedNoncriticalTemperatureSetup /\
          framework.EstablishedSphericalFreeEnergyLimit /\
            framework.OriginalLocalAndGlobalConstraintFormulaAt /\
              framework.EquationTwentyFourLimitAccountingAt
                framework.selectedNoncriticalTemperature
                  framework.selectedFiniteSiteCount :=
  framework.toLargeComponentSphericalCorrespondenceContext
    |>.source_structural_large_component_spherical_explanation_exposes_derivation
      (Derivation := StanleySphericalCorrespondenceDerivation)
      (sourceDerivation :=
        .localConstraintSaddleRemainderAndNoncriticalFreeEnergy)
      (derivationObtains :=
        framework.stanleySphericalCorrespondenceDerivationObtains)
      explanation

theorem normalized_partition_calculations_establish_free_energy_convergence
    (framework : SphericalLimitFramework T)
    (definitions : framework.ModelDefinitions)
    (partition : framework.NormalizedPartitionSetup)
    (constraintCalculation : framework.ConstraintIntegralCalculation)
    (stationaryCalculation : framework.StationaryPointCalculation)
    (normalizationCalculation : framework.FreeEnergyNormalizationCalculation)
    (remainderCalculation : framework.RemainderCalculation)
    (identification : framework.FreeEnergyLimitIdentification) :
    framework.NoncriticalFreeEnergyConvergence := by
  have constraintResult := constraintCalculation definitions partition
  have stationaryResult := stationaryCalculation constraintResult
  have normalizationResult := normalizationCalculation partition
  have remainder := remainderCalculation stationaryResult
  exact
    (identification constraintResult stationaryResult normalizationResult
      remainder).2

theorem normalized_partition_calculations_supply_free_energy_assembly_bridge
    (framework : SphericalLimitFramework T)
    (definitions : framework.ModelDefinitions)
    (partition : framework.NormalizedPartitionSetup)
    (constraintCalculation : framework.ConstraintIntegralCalculation)
    (stationaryCalculation : framework.StationaryPointCalculation)
    (normalizationCalculation : framework.FreeEnergyNormalizationCalculation)
    (identification : framework.FreeEnergyLimitIdentification) :
    framework.FreeEnergyAssemblyBridge := by
  intro organization
  have constraintResult := constraintCalculation definitions partition
  have stationaryResult := stationaryCalculation constraintResult
  have normalizationResult := normalizationCalculation partition
  rcases organization.1.2 with
    ⟨selectedTemperature, noncritical, observableIn⟩
  have suppressed :=
    organization.2.2 framework.selectedFluctuationContribution
      selectedTemperature noncritical observableIn
        ⟨rfl, noncritical⟩
        (by simp [toAsymptoticContributionContext])
  have remainder := suppressed.2.2
  have identified := identification constraintResult stationaryResult normalizationResult remainder
  exact ⟨framework.actual_joint_vanishing_and_identification_establish_equation_twenty_four_accounting
    framework.selectedNoncriticalTemperature framework.selectedFiniteSiteCount remainder identified.1,
    identified.2⟩

theorem normalized_partition_route_establishes_spherical_free_energy_limit
    (framework : SphericalLimitFramework T)
    (definitions : framework.ModelDefinitions)
    (varies : framework.SpinDimensionFamilyVaries)
    (temperature : framework.SelectedNoncriticalTemperatureSetup)
    (partition : framework.NormalizedPartitionSetup)
    (constraintCalculation : framework.ConstraintIntegralCalculation)
    (stationaryCalculation : framework.StationaryPointCalculation)
    (normalizationCalculation : framework.FreeEnergyNormalizationCalculation)
    (remainderCalculation : framework.RemainderCalculation)
    (identification : framework.FreeEnergyLimitIdentification) :
    framework.EstablishedSphericalFreeEnergyLimit := by
  have setup :=
    framework.model_family_realizes_shared_large_parameter_setup
      varies temperature
  have constraintResult := constraintCalculation definitions partition
  have stationaryResult := stationaryCalculation constraintResult
  have remainder := remainderCalculation stationaryResult
  have organization :=
    framework.normalized_remainder_realizes_shared_asymptotic_organization
      varies temperature remainder
  have bridge :=
    framework.normalized_partition_calculations_supply_free_energy_assembly_bridge
      definitions partition constraintCalculation stationaryCalculation
        normalizationCalculation identification
  have identified := bridge organization
  exact ⟨setup, organization, identified.1, identified.2⟩

def CompleteFreeEnergyDerivation
    (framework : SphericalLimitFramework T) : Prop :=
  framework.ConstraintIntegralResult /\
    framework.StationaryPointResult /\
      framework.FreeEnergyNormalizationResult /\
        framework.JointRemainderVanishes /\
          framework.EquationTwentyFourLimitAccountingAt
              framework.selectedNoncriticalTemperature
                framework.selectedFiniteSiteCount /\
            framework.EstablishedSphericalFreeEnergyLimit

theorem selected_free_energy_outputs_retain_complete_derivation
    (framework : SphericalLimitFramework T)
    (constraint : framework.ConstraintIntegralResult)
    (stationary : framework.StationaryPointResult)
    (normalization : framework.FreeEnergyNormalizationResult)
    (remainder : framework.JointRemainderVanishes)
    (accounting :
      framework.EquationTwentyFourLimitAccountingAt
        framework.selectedNoncriticalTemperature
          framework.selectedFiniteSiteCount)
    (established : framework.EstablishedSphericalFreeEnergyLimit) :
    framework.CompleteFreeEnergyDerivation :=
  ⟨constraint, stationary, normalization, remainder, accounting, established⟩

theorem normalized_partition_route_retains_every_derived_stage
    (framework : SphericalLimitFramework T)
    (definitions : framework.ModelDefinitions)
    (varies : framework.SpinDimensionFamilyVaries)
    (temperature : framework.SelectedNoncriticalTemperatureSetup)
    (partition : framework.NormalizedPartitionSetup)
    (constraintCalculation : framework.ConstraintIntegralCalculation)
    (stationaryCalculation : framework.StationaryPointCalculation)
    (normalizationCalculation : framework.FreeEnergyNormalizationCalculation)
    (remainderCalculation : framework.RemainderCalculation)
    (identification : framework.FreeEnergyLimitIdentification) :
    framework.CompleteFreeEnergyDerivation := by
  have constraintResult := constraintCalculation definitions partition
  have stationaryResult := stationaryCalculation constraintResult
  have normalizationResult := normalizationCalculation partition
  have remainder := remainderCalculation stationaryResult
  have established :=
    framework.normalized_partition_route_establishes_spherical_free_energy_limit
      definitions varies temperature partition constraintCalculation
        stationaryCalculation normalizationCalculation remainderCalculation
          identification
  exact
    ⟨constraintResult, stationaryResult, normalizationResult, remainder,
      established.2.2.1, established⟩

def HighTemperatureAgreementThrough
    (framework : SphericalLimitFramework T)
    (order : Nat) (lattice : T.Lattice) : Prop :=
  framework.freeEnergyHighTemperatureTermsAgreeThrough order lattice /\
    framework.susceptibilityHighTemperatureTermsAgreeThrough order lattice

def HighTemperatureSeriesCalculation
    (framework : SphericalLimitFramework T) : Prop :=
  framework.ModelDefinitions ->
    framework.HighTemperatureAgreementThrough 10 framework.selectedLattice

theorem high_temperature_series_supplies_finite_order_support
    (framework : SphericalLimitFramework T)
    (definitions : framework.ModelDefinitions)
    (calculation : framework.HighTemperatureSeriesCalculation) :
    framework.HighTemperatureAgreementThrough 10 framework.selectedLattice :=
  calculation definitions

def LinearChainSetup
    (framework : SphericalLimitFramework T) : Prop :=
  framework.linearChain framework.linearChainLattice /\
    framework.exactLinearChainFreeEnergyAtEveryDimension
      framework.linearChainLattice /\
      framework.positiveSpinDimension 1 /\
        forall dimension,
          framework.positiveSpinDimension dimension ->
            (framework.linearChainFormulaReadoutAt dimension
              framework.selectedNoncriticalTemperature).reducedCouplingValue =
                framework.reducedCoupling /\
              (framework.linearChainFormulaReadoutAt dimension
                framework.selectedNoncriticalTemperature).spinDimensionValue =
                  dimension /\
                (framework.linearChainFormulaReadoutAt dimension
                  framework.selectedNoncriticalTemperature).inverseTemperatureValue =
                    framework.inverseTemperatureValueAt
                      framework.selectedNoncriticalTemperature /\
                  LinearChainFormulaReadout.EquationTwentyEightAt
                    (framework.linearChainFormulaReadoutAt dimension
                      framework.selectedNoncriticalTemperature)

def LinearChainBesselCalculation
    (framework : SphericalLimitFramework T) : Prop :=
  framework.LinearChainSetup ->
    framework.besselAsymptoticCalculated framework.linearChainLattice ->
      (framework.linearChainFormulaReadoutAt 1
        framework.selectedNoncriticalTemperature).limitingFreeEnergyValue =
          framework.limitingFreeEnergyValueAt
            framework.selectedNoncriticalTemperature /\
        (framework.linearChainFormulaReadoutAt 1
          framework.selectedNoncriticalTemperature).EquationTwentyNineAt /\
          framework.exactLinearChainLimitMatchesSpherical
            framework.linearChainLattice

theorem exact_linear_chain_calculation_matches_spherical_limit
    (framework : SphericalLimitFramework T)
    (setup : framework.LinearChainSetup)
    (bessel :
      framework.besselAsymptoticCalculated framework.linearChainLattice)
    (calculation : framework.LinearChainBesselCalculation) :
    (framework.linearChainFormulaReadoutAt 1
      framework.selectedNoncriticalTemperature).limitingFreeEnergyValue =
        framework.limitingFreeEnergyValueAt
          framework.selectedNoncriticalTemperature /\
      (framework.linearChainFormulaReadoutAt 1
        framework.selectedNoncriticalTemperature).EquationTwentyNineAt /\
        framework.exactLinearChainLimitMatchesSpherical
          framework.linearChainLattice :=
  calculation setup bessel

def MSphericalHeuristicAssessment
    (framework : SphericalLimitFramework T) : Prop :=
  framework.mSphericalThermodynamicEquivalenceTheoremApplies
      framework.selectedLattice /\
    framework.removedAuxiliaryCouplingsChangeEnergyByInverseSiteOrder
        framework.selectedLattice /\
      framework.mSphericalContinuationExpected framework.selectedLattice

def InverseSiteEnergyCalculation
    (framework : SphericalLimitFramework T) : Prop :=
  framework.mSphericalThermodynamicEquivalenceTheoremApplies
      framework.selectedLattice ->
    framework.removedAuxiliaryCouplingsChangeEnergyByInverseSiteOrder
      framework.selectedLattice

def MSphericalContinuationAssessment
    (framework : SphericalLimitFramework T) : Prop :=
  framework.mSphericalThermodynamicEquivalenceTheoremApplies
      framework.selectedLattice ->
    framework.removedAuxiliaryCouplingsChangeEnergyByInverseSiteOrder
        framework.selectedLattice ->
      framework.mSphericalContinuationExpected framework.selectedLattice

theorem m_spherical_theorem_and_inverse_calculation_establish_energy_change
    (framework : SphericalLimitFramework T)
    (theoremInput :
      framework.mSphericalThermodynamicEquivalenceTheoremApplies
        framework.selectedLattice)
    (calculation : framework.InverseSiteEnergyCalculation) :
    framework.removedAuxiliaryCouplingsChangeEnergyByInverseSiteOrder
      framework.selectedLattice :=
  calculation theoremInput

theorem selected_m_spherical_inputs_retain_heuristic_status
    (framework : SphericalLimitFramework T)
    (theoremInput :
      framework.mSphericalThermodynamicEquivalenceTheoremApplies
        framework.selectedLattice)
    (energy :
      framework.removedAuxiliaryCouplingsChangeEnergyByInverseSiteOrder
        framework.selectedLattice)
    (assessment : framework.MSphericalContinuationAssessment) :
    framework.mSphericalContinuationExpected framework.selectedLattice :=
  assessment theoremInput energy

theorem m_spherical_route_retains_heuristic_status
    (framework : SphericalLimitFramework T)
    (assessment : framework.MSphericalHeuristicAssessment) :
    framework.removedAuxiliaryCouplingsChangeEnergyByInverseSiteOrder
        framework.selectedLattice /\
      framework.mSphericalContinuationExpected framework.selectedLattice :=
  ⟨assessment.2.1, assessment.2.2⟩

def UtilityAssessment
    (framework : SphericalLimitFramework T)
    (method : T.ApproximationMethod) : Prop :=
  framework.largeDimensionLimitIsAnchorFor method /\
    framework.methodTestedAgainstExactSphericalValues method /\
      framework.largeDimensionExpansionMayApproximateHeisenberg
          framework.selectedLattice /\
        ¬framework.finiteDimensionQuantitativeControlEstablished
          framework.selectedLattice

theorem utility_assessment_establishes_anchor
    (framework : SphericalLimitFramework T)
    (method : T.ApproximationMethod)
    (assessment : framework.UtilityAssessment method) :
    framework.largeDimensionLimitIsAnchorFor method :=
  assessment.1

theorem utility_assessment_establishes_approximation_test
    (framework : SphericalLimitFramework T)
    (method : T.ApproximationMethod)
    (assessment : framework.UtilityAssessment method) :
    framework.methodTestedAgainstExactSphericalValues method :=
  assessment.2.1

theorem utility_assessment_establishes_heisenberg_expectation
    (framework : SphericalLimitFramework T)
    (method : T.ApproximationMethod)
    (assessment : framework.UtilityAssessment method) :
    framework.largeDimensionExpansionMayApproximateHeisenberg
      framework.selectedLattice :=
  assessment.2.2.1

theorem utility_assessment_establishes_finite_control_scope
    (framework : SphericalLimitFramework T)
    (method : T.ApproximationMethod)
    (assessment : framework.UtilityAssessment method) :
    ¬framework.finiteDimensionQuantitativeControlEstablished
      framework.selectedLattice :=
  assessment.2.2.2

theorem proposed_uses_do_not_supply_finite_dimension_control
    (framework : SphericalLimitFramework T)
    (method : T.ApproximationMethod)
    (assessment : framework.UtilityAssessment method) :
    framework.largeDimensionLimitIsAnchorFor method /\
      framework.largeDimensionExpansionMayApproximateHeisenberg
          framework.selectedLattice /\
        ¬framework.finiteDimensionQuantitativeControlEstablished
          framework.selectedLattice :=
  ⟨assessment.1, assessment.2.2.1, assessment.2.2.2⟩

def CriticalTemperatureSetup
    (framework : SphericalLimitFramework T) : Prop :=
  framework.isCriticalTemperature framework.criticalTemperature /\
    framework.CriticalFreeEnergyRepresentationAt

def CriticalIndexScopeAssessment
    (framework : SphericalLimitFramework T) : Prop :=
  framework.CriticalTemperatureSetup /\
    (framework.criticalLimitOrderCommutationEstablished
        framework.selectedLattice ->
          framework.CriticalLimitOrdersCommute) /\
      ¬framework.criticalLimitOrderCommutationEstablished
          framework.selectedLattice
        /\
        ¬framework.criticalIndexAgreementEstablished
            framework.selectedLattice /\
          ¬framework.discontinuousCriticalIndexBehaviorRuledOut
            framework.selectedLattice

/--
The source names both candidate orders at the critical point but establishes
neither their interchange nor a certified order-sensitive critical result.
-/
theorem critical_scope_realizes_shared_unproved_order_comparison
    (framework : SphericalLimitFramework T)
    (scope : framework.CriticalIndexScopeAssessment) :
    framework.toCriticalOrderedLimitContext.CandidateOrderComparisonAt
        framework.selectedLattice
          .infiniteSpinDimension .criticalTemperature
            framework.criticalTemperature
              (framework.criticalIndexValueAt
                (framework.spinLimitThenCriticalIndex framework.selectedLattice))
              (framework.criticalIndexValueAt
                (framework.criticalLimitThenSpinIndex framework.selectedLattice))
              framework.criticalTemperature /\
      Not (framework.toCriticalOrderedLimitContext
        |>.NonvacuousOrderCommutationAt
          framework.selectedLattice
            .infiniteSpinDimension .criticalTemperature
              framework.criticalTemperature
                framework.criticalTemperature) /\
        Not (framework.toCriticalOrderedLimitContext
          |>.NoncommutingEstablishedOrdersAt
            framework.selectedLattice
              .infiniteSpinDimension .criticalTemperature
                framework.criticalTemperature
                  framework.criticalTemperature) := by
  have critical : framework.isCriticalTemperature framework.criticalTemperature :=
    scope.1.1
  have agreementOpen :
      Not (framework.criticalIndexAgreementEstablished
        framework.selectedLattice) :=
    scope.2.2.2.1
  constructor
  · simp [OrderedLimitContext.CandidateOrderComparisonAt,
      OrderedLimitContext.CandidateOrderedValueAt,
      OrderedLimitContext.OrderedRouteSetupAt,
      toCriticalOrderedLimitContext, critical]
  constructor
  · rintro ⟨_first, _second, established, _reverse, _equal, _rule⟩
    exact agreementOpen established.2.2.2.2.1
  · rintro ⟨_first, _second, established, _reverse, _different⟩
    exact agreementOpen established.2.2.2.2.1

theorem critical_scope_exposes_order_candidates_without_asserting_their_equality
    (framework : SphericalLimitFramework T)
    (scope : framework.CriticalIndexScopeAssessment) :
    framework.toCriticalOrderedLimitContext.CandidateOrderComparisonAt
        framework.selectedLattice
          .infiniteSpinDimension .criticalTemperature
            framework.criticalTemperature
              (framework.criticalIndexValueAt
                (framework.spinLimitThenCriticalIndex framework.selectedLattice))
              (framework.criticalIndexValueAt
                (framework.criticalLimitThenSpinIndex framework.selectedLattice))
              framework.criticalTemperature /\
      Not (framework.criticalLimitOrderCommutationEstablished
        framework.selectedLattice) :=
  ⟨(framework.critical_scope_realizes_shared_unproved_order_comparison scope).1,
    scope.2.2.1⟩

theorem critical_scope_assessment_retains_order_open
    (framework : SphericalLimitFramework T)
    (scope : framework.CriticalIndexScopeAssessment) :
    ¬framework.criticalLimitOrderCommutationEstablished
      framework.selectedLattice :=
  (framework
    |>.critical_scope_exposes_order_candidates_without_asserting_their_equality
      scope).2

theorem critical_scope_assessment_retains_index_agreement_open
    (framework : SphericalLimitFramework T)
    (scope : framework.CriticalIndexScopeAssessment) :
    ¬framework.criticalIndexAgreementEstablished
      framework.selectedLattice :=
  scope.2.2.2.1

theorem critical_scope_assessment_retains_discontinuity_open
    (framework : SphericalLimitFramework T)
    (scope : framework.CriticalIndexScopeAssessment) :
    ¬framework.discontinuousCriticalIndexBehaviorRuledOut
      framework.selectedLattice :=
  scope.2.2.2.2

theorem selected_critical_outputs_establish_scope_result
    (framework : SphericalLimitFramework T)
    (limit : framework.EstablishedSphericalFreeEnergyLimit)
    (scope : framework.CriticalIndexScopeAssessment)
    (orderOpen :
      ¬framework.criticalLimitOrderCommutationEstablished
        framework.selectedLattice)
    (agreementOpen :
      ¬framework.criticalIndexAgreementEstablished
        framework.selectedLattice)
    (discontinuityOpen :
      ¬framework.discontinuousCriticalIndexBehaviorRuledOut
        framework.selectedLattice) :
    framework.NoncriticalFreeEnergyConvergence /\
      framework.CriticalTemperatureSetup /\
        ¬framework.criticalLimitOrderCommutationEstablished
            framework.selectedLattice /\
          ¬framework.criticalIndexAgreementEstablished
              framework.selectedLattice /\
            ¬framework.discontinuousCriticalIndexBehaviorRuledOut
              framework.selectedLattice :=
  ⟨limit.2.2.2, scope.1, orderOpen, agreementOpen, discontinuityOpen⟩

theorem established_critical_order_commutation_has_explicit_iterated_limit_meaning
    (framework : SphericalLimitFramework T)
    (meaning :
      framework.criticalLimitOrderCommutationEstablished
          framework.selectedLattice ->
        framework.CriticalLimitOrdersCommute)
    (established :
      framework.criticalLimitOrderCommutationEstablished
        framework.selectedLattice)
    (transport : framework.criticalFreeEnergyFamily.DiagnosticTransportAt) :
    framework.criticalFreeEnergyFamily.diagnosticFamily.CommutingLimitsAt :=
  framework.criticalFreeEnergyFamily.appendix_agreement_with_diagnostic_transport_gives_actual_commutation
    _ _ transport (meaning established)

theorem the_critical_scope_retains_the_same_represented_free_energy_family
    (framework : SphericalLimitFramework T)
    (scope : framework.CriticalIndexScopeAssessment) :
    framework.CriticalFreeEnergyRepresentationAt :=
  scope.1.2

theorem noncritical_free_energy_limit_does_not_promote_critical_index_agreement
    (framework : SphericalLimitFramework T)
    (limit :
      framework.EstablishedSphericalFreeEnergyLimit)
    (scope : framework.CriticalIndexScopeAssessment) :
    framework.NoncriticalFreeEnergyConvergence /\
      framework.CriticalTemperatureSetup /\
        ¬framework.criticalLimitOrderCommutationEstablished
            framework.selectedLattice /\
          ¬framework.criticalIndexAgreementEstablished
              framework.selectedLattice /\
            ¬framework.discontinuousCriticalIndexBehaviorRuledOut
              framework.selectedLattice :=
  ⟨limit.2.2.2, scope.1, scope.2.2.1, scope.2.2.2.1, scope.2.2.2.2⟩

theorem
    stanley_spherical_correspondence_preserves_noncritical_and_open_critical_scope
    (framework : SphericalLimitFramework T)
    (definitions : framework.ModelDefinitions)
    (positiveDimension :
      framework.positiveSpinDimension
        framework.spinConstraintFormulaReadout.spinDimensionValue)
    (temperature : framework.SelectedNoncriticalTemperatureSetup)
    (limit : framework.EstablishedSphericalFreeEnergyLimit)
    (scope : framework.CriticalIndexScopeAssessment) :
    (framework.toLargeComponentSphericalCorrespondenceContext
        |>.NonvacuousLargeComponentSphericalCorrespondenceAt) /\
      framework.OriginalLocalAndGlobalConstraintFormulaAt /\
        framework.EquationTwentyFourLimitAccountingAt
            framework.selectedNoncriticalTemperature
              framework.selectedFiniteSiteCount /\
          Not (framework.criticalLimitOrderCommutationEstablished
              framework.selectedLattice) /\
            Not (framework.criticalIndexAgreementEstablished
              framework.selectedLattice) :=
  ⟨framework
      |>.noncritical_free_energy_limit_realizes_nonvacuous_large_component_spherical_correspondence
        definitions positiveDimension temperature limit,
    framework
      |>.model_definitions_retain_printed_local_and_global_spin_constraints
        definitions,
    framework
      |>.established_spherical_limit_retains_equation_twenty_four_accounting
        limit,
    scope.2.2.1, scope.2.2.2.1⟩

namespace Countermodels

/-- A one-dimensional chain readout retains the two printed free-energy
formulas and separate unresolved higher-lattice residuals. -/
structure LinearChainScopeReadout extends LinearChainFormulaReadout where
  latticeDimensionValue : Nat
  twoDimensionalLimitResidualValue : Real
  threeDimensionalLimitResidualValue : Real

def ExactLinearChainCheckAt (readout : LinearChainScopeReadout) : Prop :=
  readout.latticeDimensionValue = 1 /\
    readout.toLinearChainFormulaReadout.EquationTwentyEightAt /\
      readout.toLinearChainFormulaReadout.EquationTwentyNineAt

def TwoDimensionalLimitEstablishedAt
    (readout : LinearChainScopeReadout) : Prop :=
  readout.twoDimensionalLimitResidualValue = 0

def ThreeDimensionalLimitEstablishedAt
    (readout : LinearChainScopeReadout) : Prop :=
  readout.threeDimensionalLimitResidualValue = 0

noncomputable def exactLinearChainWithoutHigherDimensionalControl :
    LinearChainScopeReadout where
  spinDimensionValue := 2
  reducedCouplingValue := 1 / 2
  inverseTemperatureValue := 1
  finiteSpinFreeEnergyValue := 0
  gammaHalfDimensionValue := 1
  modifiedBesselFirstKindValue := 1
  limitingFreeEnergyValue :=
    -(-(1 / 2 : Real) +
        (1 / 2 : Real) * Real.sqrt (1 + 16 * (1 / 2 : Real) ^ 2) -
      (1 / 2 : Real) * Real.log
        ((1 / 2 : Real) *
          (1 + Real.sqrt (1 + 16 * (1 / 2 : Real) ^ 2))))
  latticeDimensionValue := 1
  twoDimensionalLimitResidualValue := 1
  threeDimensionalLimitResidualValue := 1

theorem exact_one_dimensional_check_does_not_establish_higher_dimensions :
    ExactLinearChainCheckAt
        exactLinearChainWithoutHigherDimensionalControl /\
      ¬TwoDimensionalLimitEstablishedAt
        exactLinearChainWithoutHigherDimensionalControl /\
        ¬ThreeDimensionalLimitEstablishedAt
          exactLinearChainWithoutHigherDimensionalControl := by
  norm_num [ExactLinearChainCheckAt,
    LinearChainFormulaReadout.EquationTwentyEightAt,
    LinearChainFormulaReadout.EquationTwentyNineAt,
    TwoDimensionalLimitEstablishedAt,
    ThreeDimensionalLimitEstablishedAt,
    exactLinearChainWithoutHigherDimensionalControl]

/-- Finite high-temperature agreement leaves the next coefficient in each
thermodynamic series unconstrained. -/
structure HighTemperatureSeriesReadout where
  vectorFreeEnergyCoefficientAt : Nat -> Real
  sphericalFreeEnergyCoefficientAt : Nat -> Real
  vectorSusceptibilityCoefficientAt : Nat -> Real
  sphericalSusceptibilityCoefficientAt : Nat -> Real

def TenTermHighTemperatureAgreementAt
    (readout : HighTemperatureSeriesReadout) : Prop :=
  forall order, order <= 10 ->
    readout.vectorFreeEnergyCoefficientAt order =
        readout.sphericalFreeEnergyCoefficientAt order /\
      readout.vectorSusceptibilityCoefficientAt order =
        readout.sphericalSusceptibilityCoefficientAt order

def tenTermAgreementWithEleventhOrderDeparture :
    HighTemperatureSeriesReadout where
  vectorFreeEnergyCoefficientAt := fun order =>
    if order = 11 then 1 else 0
  sphericalFreeEnergyCoefficientAt := fun _order => 0
  vectorSusceptibilityCoefficientAt := fun order =>
    if order = 11 then 2 else 0
  sphericalSusceptibilityCoefficientAt := fun _order => 0

theorem ten_term_high_temperature_agreement_does_not_establish_all_orders :
    TenTermHighTemperatureAgreementAt
        tenTermAgreementWithEleventhOrderDeparture /\
      HighTemperatureSeriesReadout.vectorFreeEnergyCoefficientAt
          tenTermAgreementWithEleventhOrderDeparture 11 ≠
        HighTemperatureSeriesReadout.sphericalFreeEnergyCoefficientAt
          tenTermAgreementWithEleventhOrderDeparture 11 /\
        HighTemperatureSeriesReadout.vectorSusceptibilityCoefficientAt
            tenTermAgreementWithEleventhOrderDeparture 11 ≠
          HighTemperatureSeriesReadout.sphericalSusceptibilityCoefficientAt
            tenTermAgreementWithEleventhOrderDeparture 11 := by
  constructor
  · intro order bound
    have notEleven : order ≠ 11 := by omega
    simp [tenTermAgreementWithEleventhOrderDeparture, notEleven]
  · norm_num [tenTermAgreementWithEleventhOrderDeparture]

/-- A noncritical convergence readout does not determine the stationary and
normalized-log terms entering the paper's equation-(24) accounting. -/
structure FreeEnergyAccountingReadout where
  spinDimensionValue : Nat
  siteCountValue : Nat
  noncriticalTemperatureValue : Real
  criticalTemperatureValue : Real
  reducedCouplingValue : Real
  inverseTemperatureValue : Real
  finiteSpinFreeEnergyValue : Real
  sphericalFreeEnergyValue : Real
  finiteSpinCorrectionValue : Real
  convergenceResidualValue : Real
  stationaryExponentValue : Real
  normalizedLogRemainderLimitValue : Real

def NamedNoncriticalFreeEnergyConvergenceAt
    (readout : FreeEnergyAccountingReadout) : Prop :=
  0 < readout.spinDimensionValue /\
    0 < readout.siteCountValue /\
      0 < readout.noncriticalTemperatureValue /\
        0 < readout.criticalTemperatureValue /\
          readout.noncriticalTemperatureValue ≠
              readout.criticalTemperatureValue /\
            0 < readout.reducedCouplingValue /\
              0 < readout.inverseTemperatureValue /\
                readout.finiteSpinFreeEnergyValue =
                    readout.sphericalFreeEnergyValue +
                      readout.finiteSpinCorrectionValue /\
                  readout.finiteSpinCorrectionValue ≠ 0 /\
                    readout.convergenceResidualValue = 0

def EquationTwentyFourAccountingAt
    (readout : FreeEnergyAccountingReadout) : Prop :=
  -(readout.inverseTemperatureValue *
      readout.sphericalFreeEnergyValue) =
    -(1 / 2 : Real) -
        (1 / 2 : Real) * Real.log (2 * readout.reducedCouplingValue) +
      ((readout.siteCountValue : Real)⁻¹ *
        readout.stationaryExponentValue) +
        readout.normalizedLogRemainderLimitValue /\
    readout.normalizedLogRemainderLimitValue = 0

noncomputable def convergedFreeEnergyWithoutEquationTwentyFour :
    FreeEnergyAccountingReadout where
  spinDimensionValue := 3
  siteCountValue := 2
  noncriticalTemperatureValue := 2
  criticalTemperatureValue := 1
  reducedCouplingValue := 1 / 2
  inverseTemperatureValue := 1
  finiteSpinFreeEnergyValue := 1 / 2
  sphericalFreeEnergyValue := 0
  finiteSpinCorrectionValue := 1 / 2
  convergenceResidualValue := 0
  stationaryExponentValue := 0
  normalizedLogRemainderLimitValue := 0

theorem named_free_energy_convergence_does_not_supply_equation_twenty_four_accounting :
    NamedNoncriticalFreeEnergyConvergenceAt
        convergedFreeEnergyWithoutEquationTwentyFour /\
      ¬EquationTwentyFourAccountingAt
        convergedFreeEnergyWithoutEquationTwentyFour := by
  constructor
  · norm_num [NamedNoncriticalFreeEnergyConvergenceAt,
      convergedFreeEnergyWithoutEquationTwentyFour]
  · intro accounting
    have formula := accounting.1
    norm_num [EquationTwentyFourAccountingAt,
      convergedFreeEnergyWithoutEquationTwentyFour] at formula
    change (0 : Real) =
      -(1 / 2 : Real) -
        (1 / 2 : Real) * Real.log (1 : Real) at formula
    norm_num at formula

end Countermodels

end SphericalLimitFramework

/-!
## Thermodynamic controls for appendix (A1)-(A3)

These constructed potentials test the missing inferences. They are not the
finite-component spin models or computed spherical-model exponents. The
logarithmic-slope diagnostic below is used for these divergent heat capacities;
it is not asserted to extract every exponent in the presence of regular backgrounds.
-/

namespace CriticalResponseControls

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

def specificHeat (freeEnergy : Real -> Real) (temperature : Real) : Real :=
  -temperature * deriv (deriv freeEnergy) temperature

def effectiveHeatIndex (freeEnergy : Real -> Real) (critical temperature : Real) : Real :=
  -(temperature - critical) * deriv (specificHeat freeEnergy) temperature /
    specificHeat freeEnergy temperature

def freeEnergy (amplitude temperature : Real) : Real :=
  -(4 / 3 : Real) * amplitude * (temperature - 1) ^ (3 / 2 : Real) -
    (16 / 21 : Real) * (temperature - 1) ^ (7 / 4 : Real)

def slope (amplitude temperature : Real) : Real :=
  -2 * amplitude * (temperature - 1) ^ (1 / 2 : Real) -
    (4 / 3 : Real) * (temperature - 1) ^ (3 / 4 : Real)

def curvature (amplitude temperature : Real) : Real :=
  -amplitude * (temperature - 1) ^ (-1 / 2 : Real) -
    (temperature - 1) ^ (-1 / 4 : Real)

def heat (amplitude temperature : Real) : Real :=
  temperature * (amplitude * (temperature - 1) ^ (-1 / 2 : Real) +
    (temperature - 1) ^ (-1 / 4 : Real))

def heatSlope (amplitude temperature : Real) : Real :=
  amplitude * (temperature - 1) ^ (-1 / 2 : Real) +
    (temperature - 1) ^ (-1 / 4 : Real) +
      temperature * (-(amplitude / 2) * (temperature - 1) ^ (-3 / 2 : Real) -
        (1 / 4 : Real) * (temperature - 1) ^ (-5 / 4 : Real))

theorem the_free_energy_has_its_actual_first_derivative
    (amplitude temperature : Real) (above : 1 < temperature) :
    HasDerivAt (freeEnergy amplitude) (slope amplitude temperature) temperature := by
  have first := ((hasDerivAt_id temperature).sub_const 1).rpow_const
    (p := (3 / 2 : Real)) (Or.inl (sub_pos.mpr above).ne')
  have second := ((hasDerivAt_id temperature).sub_const 1).rpow_const
    (p := (7 / 4 : Real)) (Or.inl (sub_pos.mpr above).ne')
  unfold freeEnergy slope
  convert (first.const_mul (-(4 / 3 : Real) * amplitude)).sub
    (second.const_mul (16 / 21 : Real)) using 1
  norm_num
  ring

theorem the_first_derivative_has_its_actual_temperature_derivative
    (amplitude temperature : Real) (above : 1 < temperature) :
    HasDerivAt (slope amplitude) (curvature amplitude temperature) temperature := by
  have first := ((hasDerivAt_id temperature).sub_const 1).rpow_const
    (p := (1 / 2 : Real)) (Or.inl (sub_pos.mpr above).ne')
  have second := ((hasDerivAt_id temperature).sub_const 1).rpow_const
    (p := (3 / 4 : Real)) (Or.inl (sub_pos.mpr above).ne')
  unfold slope curvature
  convert (first.const_mul (-2 * amplitude)).sub
    (second.const_mul (4 / 3 : Real)) using 1
  norm_num
  ring

theorem the_curvature_is_the_second_derivative_of_the_same_free_energy
    (amplitude temperature : Real) (above : 1 < temperature) :
    deriv (deriv (freeEnergy amplitude)) temperature = curvature amplitude temperature := by
  apply HasDerivAt.deriv
  apply (the_first_derivative_has_its_actual_temperature_derivative amplitude temperature above).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds above] with selected h
  exact (the_free_energy_has_its_actual_first_derivative amplitude selected h).deriv

theorem the_specific_heat_is_computed_from_the_free_energy
    (amplitude temperature : Real) (above : 1 < temperature) :
    specificHeat (freeEnergy amplitude) temperature = heat amplitude temperature := by
  rw [specificHeat, the_curvature_is_the_second_derivative_of_the_same_free_energy amplitude temperature above]
  unfold curvature heat
  ring

theorem the_specific_heat_has_its_actual_first_derivative
    (amplitude temperature : Real) (above : 1 < temperature) :
    HasDerivAt (heat amplitude) (heatSlope amplitude temperature) temperature := by
  have first := ((hasDerivAt_id temperature).sub_const 1).rpow_const
    (p := (-1 / 2 : Real)) (Or.inl (sub_pos.mpr above).ne')
  have second := ((hasDerivAt_id temperature).sub_const 1).rpow_const
    (p := (-1 / 4 : Real)) (Or.inl (sub_pos.mpr above).ne')
  unfold heat heatSlope
  convert (hasDerivAt_id temperature).mul ((first.const_mul amplitude).add second) using 1
  norm_num
  ring_nf
  simp

theorem the_heat_derivative_is_a_derivative_of_the_free_energy_response
    (amplitude temperature : Real) (above : 1 < temperature) :
    deriv (specificHeat (freeEnergy amplitude)) temperature = heatSlope amplitude temperature := by
  apply HasDerivAt.deriv
  apply (the_specific_heat_has_its_actual_first_derivative amplitude temperature above).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds above] with selected h
  exact the_specific_heat_is_computed_from_the_free_energy amplitude selected h

theorem the_actual_specific_heat_is_strictly_positive
    (amplitude temperature : Real) (nonnegative : 0 <= amplitude) (above : 1 < temperature) :
    0 < specificHeat (freeEnergy amplitude) temperature := by
  rw [the_specific_heat_is_computed_from_the_free_energy amplitude temperature above]
  apply mul_pos (by linarith : 0 < temperature)
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg nonnegative (Real.rpow_pos_of_pos (sub_pos.mpr above) _).le)
    (Real.rpow_pos_of_pos (sub_pos.mpr above) _)

theorem the_actual_entropy_is_positive_above_the_selected_critical_temperature
    (amplitude temperature : Real) (nonnegative : 0 <= amplitude) (above : 1 < temperature) :
    0 < -deriv (freeEnergy amplitude) temperature := by
  rw [(the_free_energy_has_its_actual_first_derivative amplitude temperature above).deriv]
  have first := Real.rpow_pos_of_pos (sub_pos.mpr above) (1 / 2 : Real)
  have second := Real.rpow_pos_of_pos (sub_pos.mpr above) (3 / 4 : Real)
  dsimp only [slope]
  nlinarith [mul_nonneg nonnegative first.le]

def indexFormula (amplitude distance : Real) : Real :=
  (2 * amplitude + distance ^ (1 / 4 : Real)) /
    (4 * (amplitude + distance ^ (1 / 4 : Real))) - distance / (1 + distance)

theorem the_effective_index_is_an_actual_specific_heat_logarithmic_slope
    (amplitude distance : Real) (nonnegative : 0 <= amplitude) (positive : 0 < distance) :
    effectiveHeatIndex (freeEnergy amplitude) 1 (1 + distance) = indexFormula amplitude distance := by
  have above : 1 < 1 + distance := by linarith
  rw [effectiveHeatIndex,
    the_heat_derivative_is_a_derivative_of_the_free_energy_response amplitude (1 + distance) above,
    the_specific_heat_is_computed_from_the_free_energy amplitude (1 + distance) above]
  have aPositive := Real.rpow_pos_of_pos positive (-1 / 2 : Real)
  have bPositive := Real.rpow_pos_of_pos positive (-1 / 4 : Real)
  have uPositive := Real.rpow_pos_of_pos positive (1 / 4 : Real)
  have factor : distance ^ (-1 / 4 : Real) =
      distance ^ (-1 / 2 : Real) * distance ^ (1 / 4 : Real) := by
    rw [<- Real.rpow_add positive]
    norm_num
  have firstPower : distance * distance ^ (-3 / 2 : Real) = distance ^ (-1 / 2 : Real) := by
    calc
      _ = distance ^ (1 : Real) * distance ^ (-3 / 2 : Real) := by rw [Real.rpow_one]
      _ = distance ^ ((1 : Real) + (-3 / 2 : Real)) := (Real.rpow_add positive _ _).symm
      _ = _ := by norm_num
  have secondPower : distance * distance ^ (-5 / 4 : Real) = distance ^ (-1 / 4 : Real) := by
    calc
      _ = distance ^ (1 : Real) * distance ^ (-5 / 4 : Real) := by rw [Real.rpow_one]
      _ = distance ^ ((1 : Real) + (-5 / 4 : Real)) := (Real.rpow_add positive _ _).symm
      _ = _ := by norm_num
  have sumPositive : 0 < amplitude * distance ^ (-1 / 2 : Real) + distance ^ (-1 / 4 : Real) :=
    add_pos_of_nonneg_of_pos (mul_nonneg nonnegative aPositive.le) bPositive
  have scaled : distance * heatSlope amplitude (1 + distance) =
      distance * (amplitude * distance ^ (-1 / 2 : Real) + distance ^ (-1 / 4 : Real)) -
        (1 + distance) * ((amplitude / 2) * distance ^ (-1 / 2 : Real) +
          (1 / 4 : Real) * distance ^ (-1 / 4 : Real)) := by
    dsimp only [heatSlope]
    simp only [add_sub_cancel_left]
    calc
      _ = distance * (amplitude * distance ^ (-1 / 2 : Real) + distance ^ (-1 / 4 : Real)) -
          (1 + distance) * ((amplitude / 2) * (distance * distance ^ (-3 / 2 : Real)) +
            (1 / 4 : Real) * (distance * distance ^ (-5 / 4 : Real))) := by ring
      _ = _ := by rw [firstPower, secondPower]
  have temperatureNonzero : (1 + distance) ≠ 0 := by linarith
  have amplitudeSumNonzero : amplitude + distance ^ (1 / 4 : Real) ≠ 0 := by linarith
  simp only [add_sub_cancel_left]
  rw [neg_mul, scaled]
  dsimp only [heat, indexFormula]
  simp only [add_sub_cancel_left]
  rw [factor]
  field_simp [temperatureNonzero, amplitudeSumNonzero, aPositive.ne']
  ring

def amplitudeAt (component : Nat) : Real := 1 / ((component : Real) + 1)

theorem every_finite_component_has_positive_amplitude (component : Nat) :
    0 < amplitudeAt component := by
  unfold amplitudeAt
  positivity

theorem the_actual_amplitudes_tend_to_zero : Tendsto amplitudeAt atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem the_free_energy_family_converges_at_every_fixed_temperature (temperature : Real) :
    Tendsto (fun component => freeEnergy (amplitudeAt component) temperature) atTop
      (nhds (freeEnergy 0 temperature)) := by
  simpa [freeEnergy] using
    (((the_actual_amplitudes_tend_to_zero.const_mul (-(4 / 3 : Real))).mul_const
      ((temperature - 1) ^ (3 / 2 : Real))).sub_const
        ((16 / 21 : Real) * (temperature - 1) ^ (7 / 4 : Real)))

theorem the_free_energy_difference_has_a_uniform_critical_window_bound
    (component : Nat) (temperature : Real) (window : temperature ∈ Set.Icc 1 2) :
    |freeEnergy (amplitudeAt component) temperature - freeEnergy 0 temperature| <=
      (4 / 3 : Real) * amplitudeAt component := by
  have correction : freeEnergy (amplitudeAt component) temperature - freeEnergy 0 temperature =
      -((4 / 3 : Real) * amplitudeAt component * (temperature - 1) ^ (3 / 2 : Real)) := by
    unfold freeEnergy
    ring
  have powerNonnegative := Real.rpow_nonneg (sub_nonneg.mpr window.1) (3 / 2 : Real)
  have amplitudePositive := every_finite_component_has_positive_amplitude component
  rw [correction, abs_neg, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (by linarith [window.1]) (by linarith [window.2]) (by norm_num))

theorem the_actual_free_energies_converge_uniformly_through_the_critical_value :
    TendstoUniformlyOn (fun component => freeEnergy (amplitudeAt component)) (freeEnergy 0)
      atTop (Set.Icc 1 2) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro tolerance positive
  have bound : Tendsto (fun component => (4 / 3 : Real) * amplitudeAt component) atTop (nhds 0) := by
    simpa using the_actual_amplitudes_tend_to_zero.const_mul (4 / 3 : Real)
  filter_upwards [bound.eventually (gt_mem_nhds positive)] with component small
  intro temperature window
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (the_free_energy_difference_has_a_uniform_critical_window_bound component temperature window) small

theorem the_free_energies_agree_at_the_critical_temperature (component : Nat) :
    freeEnergy (amplitudeAt component) 1 = 0 /\ freeEnergy 0 1 = 0 := by
  norm_num [freeEnergy]

def positiveZero : Filter Real := nhdsWithin 0 (Set.Ioi 0)

theorem the_quarter_power_has_its_actual_zero_limit :
    Tendsto (fun distance : Real => distance ^ (1 / 4 : Real)) positiveZero (nhds 0) := by
  simpa using (Real.continuous_rpow_const (by norm_num : (0 : Real) <= 1 / 4)).continuousAt.tendsto.mono_left
    (show positiveZero <= nhds (0 : Real) from nhdsWithin_le_nhds)

theorem the_regular_temperature_factor_has_zero_logarithmic_correction :
    Tendsto (fun distance : Real => distance / (1 + distance)) positiveZero (nhds 0) := by
  have coordinate : Tendsto (fun distance : Real => distance) positiveZero (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using coordinate.div (tendsto_const_nhds.add coordinate) (by norm_num : (1 : Real) + 0 ≠ 0)

theorem every_positive_amplitude_has_specific_heat_index_one_half
    (amplitude : Real) (positive : 0 < amplitude) :
    Tendsto (fun distance => effectiveHeatIndex (freeEnergy amplitude) 1 (1 + distance))
      positiveZero (nhds (1 / 2)) := by
  have quotient := ((tendsto_const_nhds (x := 2 * amplitude)).add the_quarter_power_has_its_actual_zero_limit).div
    (((tendsto_const_nhds (x := amplitude)).add the_quarter_power_has_its_actual_zero_limit).const_mul (4 : Real))
      (by positivity : (4 : Real) * (amplitude + 0) ≠ 0)
  have ratio : (2 * amplitude) / ((4 : Real) * amplitude) = 1 / 2 := by
    field_simp [positive.ne']
    ring
  have limit : Tendsto (indexFormula amplitude) positiveZero (nhds (1 / 2)) := by
    change Tendsto (fun distance =>
      (2 * amplitude + distance ^ (1 / 4 : Real)) /
        (4 * (amplitude + distance ^ (1 / 4 : Real))) - distance / (1 + distance))
          positiveZero (nhds (1 / 2))
    simpa only [add_zero, sub_zero, ratio] using
      quotient.sub the_regular_temperature_factor_has_zero_logarithmic_correction
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with distance h
  exact (the_effective_index_is_an_actual_specific_heat_logarithmic_slope amplitude distance positive.le h).symm

theorem the_zero_amplitude_index_has_the_actual_regular_temperature_correction
    (distance : Real) (positive : 0 < distance) :
    effectiveHeatIndex (freeEnergy 0) 1 (1 + distance) = (1 / 4 : Real) - distance / (1 + distance) := by
  rw [the_effective_index_is_an_actual_specific_heat_logarithmic_slope 0 distance (by norm_num) positive]
  unfold indexFormula
  have nonzero := (Real.rpow_pos_of_pos positive (1 / 4 : Real)).ne'
  congr 1
  field_simp [nonzero]
  ring

theorem the_limiting_free_energy_has_specific_heat_index_one_quarter :
    Tendsto (fun distance => effectiveHeatIndex (freeEnergy 0) 1 (1 + distance))
      positiveZero (nhds (1 / 4)) := by
  have limit : Tendsto (fun distance => (1 / 4 : Real) - distance / (1 + distance))
      positiveZero (nhds (1 / 4)) := by
    simpa using tendsto_const_nhds.sub the_regular_temperature_factor_has_zero_logarithmic_correction
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with distance h
  exact (the_zero_amplitude_index_has_the_actual_regular_temperature_correction distance h).symm

theorem at_every_fixed_distance_the_actual_diagnostics_converge_to_the_spherical_diagnostic
    (distance : Real) (positive : 0 < distance) :
    Tendsto (fun component => effectiveHeatIndex (freeEnergy (amplitudeAt component)) 1 (1 + distance))
      atTop (nhds (effectiveHeatIndex (freeEnergy 0) 1 (1 + distance))) := by
  have powerPositive := Real.rpow_pos_of_pos positive (1 / 4 : Real)
  have quotient := ((the_actual_amplitudes_tend_to_zero.const_mul (2 : Real)).add_const
      (distance ^ (1 / 4 : Real))).div
    ((the_actual_amplitudes_tend_to_zero.add_const (distance ^ (1 / 4 : Real))).const_mul (4 : Real))
      (by positivity : (4 : Real) * (0 + distance ^ (1 / 4 : Real)) ≠ 0)
  have limit : Tendsto (fun component => indexFormula (amplitudeAt component) distance) atTop
      (nhds (indexFormula 0 distance)) := by
    simpa [indexFormula] using quotient.sub_const (distance / (1 + distance))
  rw [the_effective_index_is_an_actual_specific_heat_logarithmic_slope 0 distance (by norm_num) positive]
  exact limit.congr (fun component =>
    (the_effective_index_is_an_actual_specific_heat_logarithmic_slope (amplitudeAt component) distance
      (every_finite_component_has_positive_amplitude component).le positive).symm)

def actualIndexFamily : ObservableLimitFamily Nat Real Real where
  valueAt := fun component distance => effectiveHeatIndex (freeEnergy (amplitudeAt component)) 1 (1 + distance)
  firstApproach := atTop
  secondApproach := positiveZero

theorem the_critical_and_component_limits_are_actual_distinct_limits_of_one_response_family :
    actualIndexFamily.HasFirstThenSecondLimitAt (1 / 4) /\
      actualIndexFamily.swap.HasFirstThenSecondLimitAt (1 / 2) /\ actualIndexFamily.NoncommutingLimitsAt := by
  have forward : actualIndexFamily.HasFirstThenSecondLimitAt (1 / 4) := by
    refine ⟨fun distance => effectiveHeatIndex (freeEnergy 0) 1 (1 + distance), ⟨?_, ?_⟩, ?_,
      the_limiting_free_energy_has_specific_heat_index_one_quarter⟩
    · change (atTop : Filter Nat).NeBot
      infer_instance
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · filter_upwards [self_mem_nhdsWithin] with distance h
      exact at_every_fixed_distance_the_actual_diagnostics_converge_to_the_spherical_diagnostic distance h
  have reverse : actualIndexFamily.swap.HasFirstThenSecondLimitAt (1 / 2) := by
    refine ⟨fun _ => 1 / 2, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (atTop : Filter Nat).NeBot
      infer_instance
    · exact Filter.Eventually.of_forall (fun component =>
        every_positive_amplitude_has_specific_heat_index_one_half (amplitudeAt component)
          (every_finite_component_has_positive_amplitude component))
  exact ⟨forward, reverse, 1 / 4, 1 / 2, forward, reverse, by norm_num⟩

theorem uniform_free_energy_convergence_does_not_allow_interchanging_the_critical_indices :
    TendstoUniformlyOn (fun component => freeEnergy (amplitudeAt component)) (freeEnergy 0)
        atTop (Set.Icc 1 2) /\
      (∀ component temperature, 1 < temperature -> 0 < specificHeat (freeEnergy (amplitudeAt component)) temperature) /\
        Not actualIndexFamily.CommutingLimitsAt := by
  refine ⟨the_actual_free_energies_converge_uniformly_through_the_critical_value, ?_, ?_⟩
  · intro component temperature above
    exact the_actual_specific_heat_is_strictly_positive (amplitudeAt component) temperature
      (every_finite_component_has_positive_amplitude component).le above
  · exact actualIndexFamily.actual_noncommutation_excludes_commutation
      the_critical_and_component_limits_are_actual_distinct_limits_of_one_response_family.2.2

def constructedCriticalFamily : CriticalFreeEnergyFamily where
  finiteFreeEnergyAt := fun component => freeEnergy (amplitudeAt component)
  sphericalFreeEnergyAt := freeEnergy 0
  finiteCriticalTemperatureAt := fun _component => 1
  sphericalCriticalTemperature := 1
  approachSide := .above
  criticalFunctional := effectiveHeatIndex

theorem the_constructed_family_realizes_the_two_unequal_sides_of_a3 :
    constructedCriticalFamily.AppendixNonagreementAt (1 / 2) (1 / 4) /\
      constructedCriticalFamily.DiagnosticTransportAt := by
  refine ⟨⟨⟨?_, ?_⟩, by norm_num⟩, ?_⟩
  · exact the_critical_and_component_limits_are_actual_distinct_limits_of_one_response_family.2.1
  · exact the_limiting_free_energy_has_specific_heat_index_one_quarter
  · filter_upwards [self_mem_nhdsWithin] with distance positive
    exact at_every_fixed_distance_the_actual_diagnostics_converge_to_the_spherical_diagnostic distance positive

def StableCriticalFreeEnergyConvergence : Prop :=
  TendstoUniformlyOn (fun component => freeEnergy (amplitudeAt component)) (freeEnergy 0)
      atTop (Set.Icc 1 2) /\
    (forall component temperature, 1 < temperature ->
      0 < specificHeat (freeEnergy (amplitudeAt component)) temperature)

theorem uniform_stable_free_energy_convergence_does_not_establish_critical_index_agreement :
    StableCriticalFreeEnergyConvergence /\
      Not (constructedCriticalFamily.AppendixAgreementAt (1 / 2) (1 / 4)) := by
  have stable := uniform_free_energy_convergence_does_not_allow_interchanging_the_critical_indices
  refine ⟨⟨stable.1, stable.2.1⟩, ?_⟩
  intro agreement
  exact the_constructed_family_realizes_the_two_unequal_sides_of_a3.1.2 agreement.2

theorem the_specific_heat_has_an_actual_critical_divergence
    (amplitude : Real) (nonnegative : 0 <= amplitude) :
    Tendsto (fun distance => specificHeat (freeEnergy amplitude) (1 + distance)) positiveZero atTop := by
  apply tendsto_atTop_mono' positiveZero (f₁ := fun distance : Real => distance ^ (-1 / 4 : Real)) ?_
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1 / 4 : Real) < 0))
  filter_upwards [self_mem_nhdsWithin] with distance positive
  change 0 < distance at positive
  rw [the_specific_heat_is_computed_from_the_free_energy amplitude (1 + distance) (by linarith)]
  dsimp only [heat]
  simp only [add_sub_cancel_left]
  have first := Real.rpow_pos_of_pos positive (-1 / 2 : Real)
  have second := Real.rpow_pos_of_pos positive (-1 / 4 : Real)
  nlinarith [mul_nonneg nonnegative first.le, mul_nonneg positive.le second.le,
    mul_nonneg positive.le (mul_nonneg nonnegative first.le)]

theorem the_crossover_distance_retains_an_intermediate_effective_index
    (amplitude : Real) (positive : 0 < amplitude) :
    effectiveHeatIndex (freeEnergy amplitude) 1 (1 + amplitude ^ 4) =
      (3 / 8 : Real) - amplitude ^ 4 / (1 + amplitude ^ 4) := by
  rw [the_effective_index_is_an_actual_specific_heat_logarithmic_slope amplitude (amplitude ^ 4)
    positive.le (pow_pos positive 4)]
  have root : (amplitude ^ 4) ^ (1 / 4 : Real) = amplitude := by
    rw [<- Real.rpow_natCast_mul positive.le]
    norm_num
  unfold indexFormula
  rw [root]
  congr 1
  field_simp [positive.ne']
  ring

theorem the_shrinking_crossover_path_has_a_third_actual_index_limit :
    Tendsto (fun component => effectiveHeatIndex (freeEnergy (amplitudeAt component)) 1
      (1 + amplitudeAt component ^ 4)) atTop (nhds (3 / 8)) := by
  have scale : Tendsto (fun component => amplitudeAt component ^ 4) atTop (nhds 0) := by
    simpa using the_actual_amplitudes_tend_to_zero.pow 4
  have correction := scale.div (tendsto_const_nhds.add scale) (by norm_num : (1 : Real) + 0 ≠ 0)
  have limit : Tendsto (fun component => (3 / 8 : Real) - amplitudeAt component ^ 4 /
      (1 + amplitudeAt component ^ 4)) atTop (nhds (3 / 8)) := by
    simpa using tendsto_const_nhds.sub correction
  exact limit.congr (fun component =>
    (the_crossover_distance_retains_an_intermediate_effective_index (amplitudeAt component)
      (every_finite_component_has_positive_amplitude component)).symm)

def oscillationRate (component : Nat) : Real := (component : Real) + 1

def oscillatoryFreeEnergy (component : Nat) (temperature : Real) : Real :=
  -temperature ^ 2 - Real.cos (oscillationRate component * (temperature - 2)) / oscillationRate component ^ 2

def oscillatorySlope (component : Nat) (temperature : Real) : Real :=
  -2 * temperature + Real.sin (oscillationRate component * (temperature - 2)) / oscillationRate component

def oscillatoryCurvature (component : Nat) (temperature : Real) : Real :=
  -2 + Real.cos (oscillationRate component * (temperature - 2))

def smoothBackground (temperature : Real) : Real := -temperature ^ 2

theorem the_oscillation_rate_is_positive (component : Nat) : 0 < oscillationRate component := by
  unfold oscillationRate
  positivity

theorem the_oscillatory_free_energy_has_its_actual_first_derivative
    (component : Nat) (temperature : Real) :
    HasDerivAt (oscillatoryFreeEnergy component) (oscillatorySlope component temperature) temperature := by
  have oscillation := (((hasDerivAt_id temperature).sub_const 2).const_mul (oscillationRate component)).cos
  unfold oscillatoryFreeEnergy oscillatorySlope
  convert ((hasDerivAt_id temperature).pow 2).neg.sub (oscillation.div_const (oscillationRate component ^ 2)) using 1
  dsimp only [id]
  field_simp [(the_oscillation_rate_is_positive component).ne']
  ring

theorem the_oscillatory_slope_has_its_actual_first_derivative
    (component : Nat) (temperature : Real) :
    HasDerivAt (oscillatorySlope component) (oscillatoryCurvature component temperature) temperature := by
  have oscillation := (((hasDerivAt_id temperature).sub_const 2).const_mul (oscillationRate component)).sin
  unfold oscillatorySlope oscillatoryCurvature
  convert ((hasDerivAt_id temperature).const_mul (-2)).add (oscillation.div_const (oscillationRate component)) using 1
  dsimp only [id]
  field_simp [(the_oscillation_rate_is_positive component).ne']

theorem the_oscillatory_specific_heat_comes_from_the_same_free_energy
    (component : Nat) (temperature : Real) :
    specificHeat (oscillatoryFreeEnergy component) temperature =
      temperature * (2 - Real.cos (oscillationRate component * (temperature - 2))) := by
  have slopeIdentity : deriv (oscillatoryFreeEnergy component) = oscillatorySlope component :=
    funext (fun selected => (the_oscillatory_free_energy_has_its_actual_first_derivative component selected).deriv)
  rw [specificHeat, slopeIdentity,
    (the_oscillatory_slope_has_its_actual_first_derivative component temperature).deriv]
  unfold oscillatoryCurvature
  ring

theorem the_background_specific_heat_is_the_actual_quadratic_response (temperature : Real) :
    specificHeat smoothBackground temperature = 2 * temperature := by
  have first : deriv smoothBackground = fun selected => -2 * selected := by
    funext selected
    change deriv (fun value : Real => -(value ^ 2)) selected = -2 * selected
    simp
  rw [specificHeat, first]
  have second : HasDerivAt (fun selected : Real => -2 * selected) (-2) temperature := by
    simpa using (hasDerivAt_id temperature).const_mul (-2 : Real)
  rw [second.deriv]
  ring

theorem every_oscillatory_free_energy_has_positive_specific_heat
    (component : Nat) (temperature : Real) (positive : 0 < temperature) :
    0 < specificHeat (oscillatoryFreeEnergy component) temperature := by
  rw [the_oscillatory_specific_heat_comes_from_the_same_free_energy]
  exact mul_pos positive (by linarith [Real.cos_le_one (oscillationRate component * (temperature - 2))])

theorem the_oscillatory_free_energy_error_has_a_uniform_inverse_square_bound
    (component : Nat) (temperature : Real) :
    |oscillatoryFreeEnergy component temperature - smoothBackground temperature| <= amplitudeAt component ^ 2 := by
  have positive := the_oscillation_rate_is_positive component
  have identity : oscillatoryFreeEnergy component temperature - smoothBackground temperature =
      -(Real.cos (oscillationRate component * (temperature - 2)) / oscillationRate component ^ 2) := by
    unfold oscillatoryFreeEnergy smoothBackground
    ring
  rw [identity, abs_neg, abs_div, abs_of_pos (pow_pos positive 2)]
  have bound := div_le_div_of_nonneg_right (Real.abs_cos_le_one (oscillationRate component * (temperature - 2)))
    (pow_nonneg positive.le 2)
  simpa [amplitudeAt, oscillationRate, div_pow] using bound

theorem the_oscillatory_entropy_error_has_a_uniform_inverse_rate_bound
    (component : Nat) (temperature : Real) :
    |deriv (oscillatoryFreeEnergy component) temperature - deriv smoothBackground temperature| <= amplitudeAt component := by
  rw [(the_oscillatory_free_energy_has_its_actual_first_derivative component temperature).deriv]
  have background : deriv smoothBackground temperature = -2 * temperature := by
    change deriv (fun value : Real => -(value ^ 2)) temperature = -2 * temperature
    simp
  rw [background]
  have identity : oscillatorySlope component temperature - -2 * temperature =
      Real.sin (oscillationRate component * (temperature - 2)) / oscillationRate component := by
    unfold oscillatorySlope
    ring
  rw [identity, abs_div, abs_of_pos (the_oscillation_rate_is_positive component)]
  exact div_le_div_of_nonneg_right
    (Real.abs_sin_le_one (oscillationRate component * (temperature - 2)))
      (the_oscillation_rate_is_positive component).le

theorem the_stable_oscillatory_free_energies_converge_uniformly :
    TendstoUniformly (fun component => oscillatoryFreeEnergy component) smoothBackground atTop := by
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro tolerance positive
  have bound : Tendsto (fun component => amplitudeAt component ^ 2) atTop (nhds 0) := by
    simpa using the_actual_amplitudes_tend_to_zero.pow 2
  filter_upwards [bound.eventually (gt_mem_nhds positive)] with component small
  intro temperature
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (the_oscillatory_free_energy_error_has_a_uniform_inverse_square_bound component temperature) small

theorem the_stable_oscillatory_entropies_also_converge_uniformly :
    TendstoUniformly (fun component => deriv (oscillatoryFreeEnergy component)) (deriv smoothBackground) atTop := by
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro tolerance positive
  filter_upwards [the_actual_amplitudes_tend_to_zero.eventually (gt_mem_nhds positive)] with component small
  intro temperature
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (the_oscillatory_entropy_error_has_a_uniform_inverse_rate_bound component temperature) small

theorem the_same_stable_family_has_a_different_selected_heat_capacity_limit :
    (∀ component, specificHeat (oscillatoryFreeEnergy component) 2 = 2) /\
      specificHeat smoothBackground 2 = 4 /\
        Not (Tendsto (fun component => specificHeat (oscillatoryFreeEnergy component) 2) atTop
          (nhds (specificHeat smoothBackground 2))) := by
  have selected (component : Nat) : specificHeat (oscillatoryFreeEnergy component) 2 = 2 := by
    rw [the_oscillatory_specific_heat_comes_from_the_same_free_energy]
    norm_num
  have background : specificHeat smoothBackground 2 = 4 := by
    rw [the_background_specific_heat_is_the_actual_quadratic_response]
    norm_num
  refine ⟨selected, background, ?_⟩
  intro alleged
  have actual : Tendsto (fun component => specificHeat (oscillatoryFreeEnergy component) 2) atTop (nhds (2 : Real)) :=
    tendsto_const_nhds.congr (fun component => (selected component).symm)
  have impossible := tendsto_nhds_unique actual alleged
  rw [background] at impossible
  norm_num at impossible

def StableUniformFreeEnergyAndEntropyConvergence : Prop :=
  TendstoUniformly (fun component => oscillatoryFreeEnergy component) smoothBackground atTop /\
    TendstoUniformly (fun component => deriv (oscillatoryFreeEnergy component)) (deriv smoothBackground) atTop /\
      (forall component temperature, 0 < temperature ->
        0 < specificHeat (oscillatoryFreeEnergy component) temperature)

def SpecificHeatTransportAtSelectedTemperature : Prop :=
  Tendsto (fun component => specificHeat (oscillatoryFreeEnergy component) 2) atTop
    (nhds (specificHeat smoothBackground 2))

theorem uniform_free_energy_and_entropy_convergence_do_not_transport_specific_heat :
    StableUniformFreeEnergyAndEntropyConvergence /\
      Not SpecificHeatTransportAtSelectedTemperature := by
  exact ⟨⟨the_stable_oscillatory_free_energies_converge_uniformly,
    the_stable_oscillatory_entropies_also_converge_uniformly, every_oscillatory_free_energy_has_positive_specific_heat⟩,
    the_same_stable_family_has_a_different_selected_heat_capacity_limit.2.2⟩


end
end CriticalResponseControls

end PhysicsLogic.Papers.Stanley1968
