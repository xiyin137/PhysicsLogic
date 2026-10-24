import PhysicsLogic.Papers.LeeYang1952.ActivityCoordinates
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Finite Spin and Lattice-Gas Correspondence

Part II, pp. 410-411, equations (1)-(12). A downward spin is an occupied
site and an upward spin is empty. Bond energies may vary and the lattice
need not be regular: the corresponding chemical energy is site dependent.
A uniform fugacity requires a separate constant-incident-energy condition.
The finite identities below do not assert a thermodynamic phase transition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.LeeYang1952.SpinGasDictionary

open scoped BigOperators

universe u
variable {Site : Type u}

abbrev Configuration (Site : Type u) := Site → Bool

def spinToGas (spin : Configuration Site) : Configuration Site := fun site => !(spin site)

def configurationEquivalence : Configuration Site ≃ Configuration Site where
  toFun := spinToGas
  invFun := spinToGas
  left_inv spin := by funext site; simp [spinToGas]
  right_inv gas := by funext site; simp [spinToGas]

def occupation (gas : Configuration Site) (site : Site) : ℝ := if gas site then 1 else 0
def spinValue (spin : Configuration Site) (site : Site) : ℝ := if spin site then 1 else -1

theorem spin_value_is_one_minus_twice_occupation (spin : Configuration Site) (site : Site) :
    spinValue spin site = 1 - 2 * occupation (spinToGas spin) site := by
  cases value : spin site <;> norm_num [spinValue, occupation, spinToGas, value]

theorem occupation_is_hard_core (gas : Configuration Site) (site : Site) :
    occupation gas site = 0 ∨ occupation gas site = 1 := by
  cases value : gas site <;> simp [occupation, value]

structure FiniteModel (Site : Type u) where
  bonds : Finset (Site × Site)
  bondEnergy : Site × Site → ℝ
  field : ℝ
  thermalEnergy : ℝ

namespace FiniteModel

variable [Fintype Site] [DecidableEq Site]
variable (model : FiniteModel Site)

def PhysicalDomain : Prop :=
  0 < Fintype.card Site ∧ 0 < model.thermalEnergy ∧
    ∀ bond ∈ model.bonds, bond.1 ≠ bond.2 ∧ (bond.2, bond.1) ∉ model.bonds

noncomputable def particleNumber (gas : Configuration Site) : ℝ := ∑ site, occupation gas site
noncomputable def spinSum (spin : Configuration Site) : ℝ := ∑ site, spinValue spin site

noncomputable def incidentEnergy (site : Site) : ℝ :=
  ∑ bond ∈ model.bonds,
    ((if bond.1 = site then model.bondEnergy bond else 0) +
    (if bond.2 = site then model.bondEnergy bond else 0))

noncomputable def occupiedBondEnergy (gas : Configuration Site) : ℝ :=
  ∑ bond ∈ model.bonds, model.bondEnergy bond * occupation gas bond.1 * occupation gas bond.2

noncomputable def spinEnergy (spin : Configuration Site) : ℝ :=
  -model.field * spinSum spin +
    ∑ bond ∈ model.bonds, model.bondEnergy bond * (if spin bond.1 = spin bond.2 then 0 else 1)

noncomputable def gasInteractionEnergy (gas : Configuration Site) : ℝ :=
  -2 * model.occupiedBondEnergy gas

noncomputable def chemicalEnergy (site : Site) : ℝ := -2 * model.field - model.incidentEnergy site

noncomputable def localFugacity (site : Site) : ℝ :=
  Real.exp (model.chemicalEnergy site / model.thermalEnergy)

noncomputable def grandEnergy (gas : Configuration Site) : ℝ :=
  model.gasInteractionEnergy gas - ∑ site, model.chemicalEnergy site * occupation gas site

omit [DecidableEq Site] in
theorem spin_sum_and_particle_number (spin : Configuration Site) :
    spinSum spin = (Fintype.card Site : ℝ) - 2 * particleNumber (spinToGas spin) := by
  simp only [spinSum, spin_value_is_one_minus_twice_occupation, particleNumber,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem incidence_counts_both_ends (gas : Configuration Site) :
    (∑ site, model.incidentEnergy site * occupation gas site) =
      ∑ bond ∈ model.bonds, model.bondEnergy bond *
        (occupation gas bond.1 + occupation gas bond.2) := by
  simp only [incidentEnergy, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro bond member
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp [mul_add]

theorem grand_energy_is_shifted_spin_energy (spin : Configuration Site) :
    model.grandEnergy (spinToGas spin) =
      model.spinEnergy spin + (Fintype.card Site : ℝ) * model.field := by
  have bondIdentity : ∀ bond : Site × Site,
      (if spin bond.1 = spin bond.2 then (0 : ℝ) else 1) =
        occupation (spinToGas spin) bond.1 + occupation (spinToGas spin) bond.2 -
          2 * occupation (spinToGas spin) bond.1 * occupation (spinToGas spin) bond.2 := by
    intro bond
    cases first : spin bond.1 <;> cases second : spin bond.2 <;>
      norm_num [occupation, spinToGas, first, second]
  simp only [grandEnergy, gasInteractionEnergy, chemicalEnergy, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [incidence_counts_both_ends]
  simp only [spinEnergy, spin_sum_and_particle_number, bondIdentity, occupiedBondEnergy,
    mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, particleNumber]
  rw [show (∑ bond ∈ model.bonds, model.bondEnergy bond *
      (2 * occupation (spinToGas spin) bond.1 * occupation (spinToGas spin) bond.2)) =
      2 * ∑ bond ∈ model.bonds, model.bondEnergy bond *
        occupation (spinToGas spin) bond.1 * occupation (spinToGas spin) bond.2 by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro bond member
    ring]
  ring

noncomputable def spinWeight (spin : Configuration Site) : ℝ :=
  Real.exp (-model.spinEnergy spin / model.thermalEnergy)
noncomputable def gasWeight (gas : Configuration Site) : ℝ :=
  Real.exp (-model.grandEnergy gas / model.thermalEnergy)
noncomputable def weightFactor : ℝ :=
  Real.exp (-(Fintype.card Site : ℝ) * model.field / model.thermalEnergy)
noncomputable def spinPartition : ℝ := ∑ spin : Configuration Site, model.spinWeight spin
noncomputable def gasPartition : ℝ := ∑ gas : Configuration Site, model.gasWeight gas

theorem configuration_weights_correspond (spin : Configuration Site) :
    model.gasWeight (spinToGas spin) = model.weightFactor * model.spinWeight spin := by
  simp only [gasWeight, spinWeight, weightFactor, grand_energy_is_shifted_spin_energy]
  rw [← Real.exp_add]
  congr 1
  ring

theorem partition_sums_correspond : model.gasPartition = model.weightFactor * model.spinPartition := by
  rw [gasPartition, ← Equiv.sum_comp (configurationEquivalence (Site := Site))]
  simp only [configurationEquivalence, Equiv.coe_fn_mk, configuration_weights_correspond,
    ← Finset.mul_sum, spinPartition]

theorem spin_partition_is_positive : 0 < model.spinPartition := by
  apply Finset.sum_pos
  · intro spin member
    exact Real.exp_pos _
  · exact Finset.univ_nonempty

theorem gas_partition_is_positive : 0 < model.gasPartition := by
  rw [partition_sums_correspond]
  exact mul_pos (Real.exp_pos _) (model.spin_partition_is_positive)

noncomputable def freeEnergyPerSite : ℝ :=
  -(model.thermalEnergy / Fintype.card Site) * Real.log model.spinPartition
noncomputable def pressure : ℝ :=
  (model.thermalEnergy / Fintype.card Site) * Real.log model.gasPartition

theorem pressure_is_minus_free_energy_minus_field (physical : model.PhysicalDomain) :
    model.pressure = -model.freeEnergyPerSite - model.field := by
  have sites : (Fintype.card Site : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt physical.1
  have thermal : model.thermalEnergy ≠ 0 := ne_of_gt physical.2.1
  rw [pressure, partition_sums_correspond, weightFactor, Real.log_mul (ne_of_gt (Real.exp_pos _))
    (ne_of_gt model.spin_partition_is_positive)]
  simp only [Real.log_exp, freeEnergyPerSite]
  field_simp [sites, thermal]
  ring

noncomputable def spinExpectation (observable : Configuration Site → ℝ) : ℝ :=
  (∑ spin, model.spinWeight spin * observable spin) / model.spinPartition
noncomputable def gasExpectation (observable : Configuration Site → ℝ) : ℝ :=
  (∑ gas, model.gasWeight gas * observable gas) / model.gasPartition

theorem every_observable_expectation_transports (observable : Configuration Site → ℝ) :
    model.gasExpectation observable = model.spinExpectation (observable ∘ spinToGas) := by
  rw [gasExpectation, ← Equiv.sum_comp (configurationEquivalence (Site := Site))]
  simp only [configurationEquivalence, Equiv.coe_fn_mk, configuration_weights_correspond,
    mul_assoc, ← Finset.mul_sum, partition_sums_correspond, spinExpectation, Function.comp_apply]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))

noncomputable def density : ℝ :=
  model.gasExpectation (fun gas => particleNumber gas / Fintype.card Site)
noncomputable def magnetization : ℝ :=
  model.spinExpectation (fun spin => spinSum spin / Fintype.card Site)

theorem density_is_one_minus_magnetization_over_two (physical : model.PhysicalDomain) :
    model.density = (1 - model.magnetization) / 2 := by
  have sites : (Fintype.card Site : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt physical.1
  have partition : model.spinPartition ≠ 0 := ne_of_gt model.spin_partition_is_positive
  rw [density, every_observable_expectation_transports]
  simp only [magnetization, spinExpectation, Function.comp_apply, spin_sum_and_particle_number,
    sub_div, div_self sites, mul_sub, mul_one, Finset.sum_sub_distrib]
  have terms : (∑ spin : Configuration Site,
      model.spinWeight spin * (2 * particleNumber (spinToGas spin) / Fintype.card Site)) =
      2 * ∑ spin : Configuration Site,
        model.spinWeight spin * (particleNumber (spinToGas spin) / Fintype.card Site) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro spin member
    ring
  rw [terms]
  rw [← spinPartition]
  field_simp [partition]
  ring

def ConstantIncidentEnergy (energy : ℝ) : Prop :=
  ∀ site, model.incidentEnergy site = energy

omit [Fintype Site] in
theorem constant_incident_energy_gives_uniform_fugacity
    (energy : ℝ) (constant : model.ConstantIncidentEnergy energy) (site : Site) :
    model.localFugacity site = Real.exp ((-2 * model.field - energy) / model.thermalEnergy) := by
  simp only [localFugacity, chemicalEnergy, constant site]

theorem uniform_fugacity_requires_constant_incident_energy
    (physical : model.PhysicalDomain) (energy : ℝ)
    (uniform : ∀ site, model.localFugacity site =
      Real.exp ((-2 * model.field - energy) / model.thermalEnergy)) :
    model.ConstantIncidentEnergy energy := by
  intro site
  have equal := Real.exp_injective (uniform site)
  dsimp [localFugacity, chemicalEnergy] at equal
  have numerator := (div_left_inj' (ne_of_gt physical.2.1)).mp equal
  linarith

omit [Fintype Site] in
theorem regular_bond_dictionary_recovers_activity_coordinates
    (parameters : ActivityCoordinates.Parameters)
    (thermal : model.thermalEnergy = parameters.thermalEnergy)
    (incident : model.ConstantIncidentEnergy
      ((parameters.coordination : ℝ) * parameters.interactionEnergy)) (site : Site) :
    model.localFugacity site = parameters.gasFugacity model.field := by
  rw [model.constant_incident_energy_gives_uniform_fugacity _ incident site]
  simp only [ActivityCoordinates.Parameters.gasFugacity, thermal]

def FiniteDictionary : Prop :=
  (∀ spin, model.grandEnergy (spinToGas spin) =
    model.spinEnergy spin + (Fintype.card Site : ℝ) * model.field) ∧
  model.gasPartition = model.weightFactor * model.spinPartition ∧
  model.pressure = -model.freeEnergyPerSite - model.field ∧
  model.density = (1 - model.magnetization) / 2 ∧
  ∀ observable, model.gasExpectation observable = model.spinExpectation (observable ∘ spinToGas)

theorem finite_physical_model_realizes_the_dictionary (physical : model.PhysicalDomain) :
    model.FiniteDictionary :=
  ⟨model.grand_energy_is_shifted_spin_energy, model.partition_sums_correspond,
    model.pressure_is_minus_free_energy_minus_field physical,
    model.density_is_one_minus_magnetization_over_two physical,
    model.every_observable_expectation_transports⟩

end FiniteModel

open Filter Topology

/-- The thermodynamic limit is additional data, not a finite-volume identity. -/
structure ThermodynamicFamily (Size : Type u) where
  siteCount : Size → ℕ
  baseModel : (size : Size) → FiniteModel (Fin (siteCount size))
  sizeFilter : Filter Size
  thermalEnergy : ℝ
  freeEnergyLimit : ℝ → ℝ

namespace ThermodynamicFamily

variable {Size : Type u} (family : ThermodynamicFamily Size)

def model (field : ℝ) (size : Size) : FiniteModel (Fin (family.siteCount size)) :=
  { family.baseModel size with field := field }

def PhysicalDomain : Prop :=
  family.sizeFilter.NeBot ∧
  Tendsto family.siteCount family.sizeFilter atTop ∧
  ∀ size, (family.baseModel size).PhysicalDomain ∧
    (family.baseModel size).thermalEnergy = family.thermalEnergy

def FreeEnergyLimitCalculation : Prop :=
  ∀ field, Tendsto (fun size => (family.model field size).freeEnergyPerSite)
    family.sizeFilter (𝓝 (family.freeEnergyLimit field))

noncomputable def pressureLimit (field : ℝ) : ℝ := -family.freeEnergyLimit field - field

theorem finite_family_realizes_the_dictionary (physical : family.PhysicalDomain)
    (field : ℝ) (size : Size) : (family.model field size).FiniteDictionary :=
  (family.model field size).finite_physical_model_realizes_the_dictionary
    (physical.2.2 size).1

theorem finite_dictionary_transports_the_pressure_limit
    (physical : family.PhysicalDomain) (calculation : family.FreeEnergyLimitCalculation)
    (field : ℝ) : Tendsto (fun size => (family.model field size).pressure)
      family.sizeFilter (𝓝 (family.pressureLimit field)) := by
  have identity : (fun size => (family.model field size).pressure) =
      (fun size => -(family.model field size).freeEnergyPerSite - field) := by
    funext size
    exact (family.finite_family_realizes_the_dictionary physical field size).2.2.1
  rw [identity]
  exact (calculation field).neg.sub tendsto_const_nhds

theorem pressure_and_free_energy_have_the_same_analytic_points (field : ℝ) :
    AnalyticAt ℝ family.pressureLimit field ↔ AnalyticAt ℝ family.freeEnergyLimit field := by
  constructor
  · intro analytic
    have identity : family.freeEnergyLimit = fun h => -family.pressureLimit h - h := by
      funext h
      simp only [pressureLimit]
      ring
    rw [identity]
    exact analytic.neg.sub (analyticAt_id (𝕜 := ℝ))
  · intro analytic
    exact analytic.neg.sub (analyticAt_id (𝕜 := ℝ))

theorem observable_limits_transport_without_assuming_predictive_equivalence
    (field : ℝ)
    (observable : (size : Size) → Configuration (Fin (family.siteCount size)) → ℝ)
    (value : ℝ) :
    Tendsto (fun size => (family.model field size).spinExpectation
      (observable size ∘ spinToGas)) family.sizeFilter (𝓝 value) ↔
    Tendsto (fun size => (family.model field size).gasExpectation
      (observable size)) family.sizeFilter (𝓝 value) := by
  have identity : (fun size => (family.model field size).spinExpectation
      (observable size ∘ spinToGas)) = (fun size => (family.model field size).gasExpectation
      (observable size)) := by
    funext size
    exact ((family.model field size).every_observable_expectation_transports (observable size)).symm
  rw [identity]

end ThermodynamicFamily

namespace Countermodels

noncomputable def pair : FiniteModel (Fin 2) where
  bonds := {(0, 1)}
  bondEnergy := fun _ => 1
  field := 1
  thermalEnergy := 1

theorem pair_is_physical : pair.PhysicalDomain := by
  norm_num [FiniteModel.PhysicalDomain, pair]

theorem a_valid_dictionary_does_not_identify_partition_functions :
    pair.PhysicalDomain ∧ pair.FiniteDictionary ∧ pair.gasPartition ≠ pair.spinPartition := by
  refine ⟨pair_is_physical, pair.finite_physical_model_realizes_the_dictionary pair_is_physical, ?_⟩
  have factor : pair.weightFactor < 1 := by
    apply Real.exp_lt_one_iff.mpr
    norm_num [pair]
  rw [pair.partition_sums_correspond]
  exact ne_of_lt (mul_lt_of_lt_one_left pair.spin_partition_is_positive factor)

theorem occupation_requires_complementing_the_spin :
    (∀ site : Fin 2, occupation (spinToGas (fun _ => true)) site = 0) ∧
    ¬(FiniteModel.spinSum (fun _ : Fin 2 => true) =
      (Fintype.card (Fin 2) : ℝ) - 2 * FiniteModel.particleNumber (fun _ : Fin 2 => true)) := by
  norm_num [spinToGas, occupation, FiniteModel.spinSum, FiniteModel.particleNumber, spinValue]

noncomputable def openChain : FiniteModel (Fin 3) where
  bonds := {(0, 1), (1, 2)}
  bondEnergy := fun _ => 1
  field := 0
  thermalEnergy := 1

theorem open_chain_is_physical : openChain.PhysicalDomain := by
  norm_num [FiniteModel.PhysicalDomain, openChain]
  decide +kernel

theorem an_irregular_lattice_dictionary_does_not_have_uniform_fugacity :
    openChain.PhysicalDomain ∧ openChain.FiniteDictionary ∧
    ¬(∀ site, openChain.localFugacity site = openChain.localFugacity 0) := by
  refine ⟨open_chain_is_physical,
    openChain.finite_physical_model_realizes_the_dictionary open_chain_is_physical, ?_⟩
  intro uniform
  have equality := Real.exp_injective (uniform 1)
  norm_num [FiniteModel.localFugacity, FiniteModel.chemicalEnergy,
    FiniteModel.incidentEnergy, openChain,
    show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide] at equality

end Countermodels
end PhysicsLogic.Papers.LeeYang1952.SpinGasDictionary
