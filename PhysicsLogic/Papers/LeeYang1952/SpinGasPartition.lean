import PhysicsLogic.Papers.LeeYang1952.SpinGasDictionary
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Microscopic Partition Polynomials

Part I, p. 405, equation (4), and Part II, p. 414, equations (23)-(26).
The normalized polynomial groups zero-field configurations by the number of
down spins. The raw-fugacity polynomial instead uses gas pair energies.
Their single-variable rescaling requires constant incident bond energy;
the normalized polynomial itself makes no regular-lattice assumption.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.LeeYang1952.SpinGasPartition

open SpinGasDictionary
open scoped BigOperators

universe u
variable {Site : Type u} [Fintype Site] [DecidableEq Site]

def particleCount (gas : Configuration Site) : ℕ :=
  (Finset.univ.filter (fun site => gas site = true)).card

omit [DecidableEq Site] in
theorem particle_count_is_the_occupation_sum (gas : Configuration Site) :
    (particleCount gas : ℝ) = FiniteModel.particleNumber gas := by
  simp only [particleCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, FiniteModel.particleNumber, occupation]

omit [DecidableEq Site] in
theorem particle_count_is_bounded_by_volume (gas : Configuration Site) :
    particleCount gas ≤ Fintype.card Site :=
  Finset.card_filter_le _ _

def zeroField (model : FiniteModel Site) : FiniteModel Site := { model with field := 0 }

noncomputable def pairWeight (model : FiniteModel Site) (gas : Configuration Site) : ℝ :=
  Real.exp (-model.gasInteractionEnergy gas / model.thermalEnergy)

noncomputable def zeroFieldWeight (model : FiniteModel Site) (gas : Configuration Site) : ℝ :=
  (zeroField model).gasWeight gas

noncomputable def normalizedPolynomial (model : FiniteModel Site) (z : ℂ) : ℂ :=
  ∑ gas : Configuration Site, (zeroFieldWeight model gas : ℂ) * z ^ particleCount gas

noncomputable def rawFugacityPolynomial (model : FiniteModel Site) (y : ℂ) : ℂ :=
  ∑ gas : Configuration Site, (pairWeight model gas : ℂ) * y ^ particleCount gas

noncomputable def sectorCoefficient (weight : Configuration Site → ℝ) (number : ℕ) : ℝ :=
  ∑ gas ∈ Finset.univ.filter (fun gas => particleCount gas = number), weight gas

noncomputable def labelledConfigurationalIntegral (model : FiniteModel Site) (number : ℕ) : ℝ :=
  (number.factorial : ℝ) * sectorCoefficient (pairWeight model) number

theorem every_allowed_particle_sector_is_inhabited (number : ℕ)
    (allowed : number ≤ Fintype.card Site) :
    ∃ gas : Configuration Site, particleCount gas = number := by
  obtain ⟨occupied, subset, cardinality⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset Site)) allowed
  refine ⟨fun site => decide (site ∈ occupied), ?_⟩
  have sites : Finset.univ.filter (fun site => decide (site ∈ occupied) = true) = occupied := by
    ext site
    simp
  simpa only [particleCount, sites] using cardinality

theorem positive_configuration_weights_give_positive_sector_coefficients
    (weight : Configuration Site → ℝ) (positive : ∀ gas, 0 < weight gas)
    (number : ℕ) (allowed : number ≤ Fintype.card Site) :
    0 < sectorCoefficient weight number := by
  apply Finset.sum_pos
  · intro gas member
    exact positive gas
  · obtain ⟨gas, count⟩ := every_allowed_particle_sector_is_inhabited number allowed
    exact ⟨gas, Finset.mem_filter.mpr ⟨Finset.mem_univ gas, count⟩⟩

theorem normalized_polynomial_is_independent_of_field
    (model : FiniteModel Site) (field : ℝ) (z : ℂ) :
    normalizedPolynomial { model with field := field } z = normalizedPolynomial model z := rfl

theorem grand_energy_separates_field_and_zero_field
    (model : FiniteModel Site) (gas : Configuration Site) :
    model.grandEnergy gas = (zeroField model).grandEnergy gas +
      2 * model.field * FiniteModel.particleNumber gas := by
  simp only [FiniteModel.grandEnergy, FiniteModel.chemicalEnergy, zeroField,
    mul_zero, zero_sub, sub_mul, neg_mul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, FiniteModel.particleNumber,
    FiniteModel.gasInteractionEnergy, FiniteModel.occupiedBondEnergy, FiniteModel.incidentEnergy]
  ring

theorem finite_field_weight_is_a_power_of_normalized_activity
    (model : FiniteModel Site) (gas : Configuration Site) :
    model.gasWeight gas = zeroFieldWeight model gas *
      Real.exp (-2 * model.field / model.thermalEnergy) ^ particleCount gas := by
  rw [← Real.exp_nat_mul]
  change Real.exp (-model.grandEnergy gas / model.thermalEnergy) =
    Real.exp (-(zeroField model).grandEnergy gas / model.thermalEnergy) *
      Real.exp ((particleCount gas : ℝ) * (-2 * model.field / model.thermalEnergy))
  rw [grand_energy_separates_field_and_zero_field model gas, ← Real.exp_add]
  congr 1
  rw [particle_count_is_the_occupation_sum]
  ring

theorem normalized_polynomial_evaluates_the_actual_gas_partition
    (model : FiniteModel Site) :
    normalizedPolynomial model (Real.exp (-2 * model.field / model.thermalEnergy) : ℂ) =
      (model.gasPartition : ℂ) := by
  simp only [normalizedPolynomial, FiniteModel.gasPartition, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro gas member
  rw [finite_field_weight_is_a_power_of_normalized_activity]
  simp

theorem normalized_polynomial_retains_the_spin_partition_factor
    (model : FiniteModel Site) :
    normalizedPolynomial model (Real.exp (-2 * model.field / model.thermalEnergy) : ℂ) =
      ((model.weightFactor * model.spinPartition : ℝ) : ℂ) := by
  rw [normalized_polynomial_evaluates_the_actual_gas_partition, model.partition_sums_correspond]

theorem zero_field_weight_is_the_source_spin_weight
    (model : FiniteModel Site) (spin : Configuration Site) :
    zeroFieldWeight model (spinToGas spin) = (zeroField model).spinWeight spin := by
  rw [zeroFieldWeight, (zeroField model).configuration_weights_correspond]
  simp [FiniteModel.weightFactor, zeroField]

theorem zero_field_weight_has_the_homogeneous_gas_factor
    (model : FiniteModel Site) (energy : ℝ)
    (constant : model.ConstantIncidentEnergy energy) (gas : Configuration Site) :
    zeroFieldWeight model gas = pairWeight model gas *
      Real.exp (-energy / model.thermalEnergy) ^ particleCount gas := by
  have incident : ∀ site, (zeroField model).chemicalEnergy site = -energy := by
    intro site
    change -2 * 0 - model.incidentEnergy site = -energy
    rw [constant site]
    ring
  have grand : (zeroField model).grandEnergy gas =
      model.gasInteractionEnergy gas + energy * FiniteModel.particleNumber gas := by
    rw [FiniteModel.grandEnergy]
    simp only [incident, ← Finset.mul_sum]
    change model.gasInteractionEnergy gas - -energy * FiniteModel.particleNumber gas = _
    ring
  rw [← Real.exp_nat_mul]
  change Real.exp (-(zeroField model).grandEnergy gas / model.thermalEnergy) =
    Real.exp (-model.gasInteractionEnergy gas / model.thermalEnergy) *
      Real.exp ((particleCount gas : ℝ) * (-energy / model.thermalEnergy))
  rw [grand, ← Real.exp_add]
  congr 1
  rw [particle_count_is_the_occupation_sum]
  ring

theorem homogeneous_dictionary_rescales_the_full_complex_polynomial
    (model : FiniteModel Site) (energy : ℝ)
    (constant : model.ConstantIncidentEnergy energy) (z : ℂ) :
    normalizedPolynomial model z =
      rawFugacityPolynomial model ((Real.exp (-energy / model.thermalEnergy) : ℂ) * z) := by
  simp only [normalizedPolynomial, rawFugacityPolynomial]
  apply Finset.sum_congr rfl
  intro gas member
  rw [zero_field_weight_has_the_homogeneous_gas_factor model energy constant]
  simp [mul_pow, mul_assoc]

theorem grouping_configurations_by_particle_number
    (weight : Configuration Site → ℝ) (y : ℂ) :
    (∑ gas : Configuration Site, (weight gas : ℂ) * y ^ particleCount gas) =
      ∑ number ∈ Finset.range (Fintype.card Site + 1),
        (sectorCoefficient weight number : ℂ) * y ^ number := by
  symm
  simp only [sectorCoefficient, Complex.ofReal_sum, Finset.sum_mul]
  have regroup := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Configuration Site)))
    (t := Finset.range (Fintype.card Site + 1))
    (g := particleCount) (f := fun gas => (weight gas : ℂ) * y ^ particleCount gas)
    (fun gas _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (particle_count_is_bounded_by_volume gas)))
  convert regroup using 1
  apply Finset.sum_congr rfl
  intro number member
  apply Finset.sum_congr rfl
  intro gas inSector
  rw [(Finset.mem_filter.mp inSector).2]

theorem labelled_integral_divided_by_factorial_is_the_sector_weight
    (model : FiniteModel Site) (number : ℕ) :
    labelledConfigurationalIntegral model number / (number.factorial : ℝ) =
      sectorCoefficient (pairWeight model) number := by
  have nonzero : (number.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero number
  simp [labelledConfigurationalIntegral, nonzero]

theorem microscopic_raw_polynomial_has_equation_four_coefficients
    (model : FiniteModel Site) (y : ℂ) :
    rawFugacityPolynomial model y =
      ∑ number ∈ Finset.range (Fintype.card Site + 1),
        ((labelledConfigurationalIntegral model number : ℂ) / (number.factorial : ℂ)) * y ^ number := by
  rw [rawFugacityPolynomial, grouping_configurations_by_particle_number]
  apply Finset.sum_congr rfl
  intro number member
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_div,
    labelled_integral_divided_by_factorial_is_the_sector_weight]

theorem microscopic_equation_four_coefficients_are_strictly_positive
    (model : FiniteModel Site) (number : ℕ) (allowed : number ≤ Fintype.card Site) :
    0 < labelledConfigurationalIntegral model number / (number.factorial : ℝ) := by
  rw [labelled_integral_divided_by_factorial_is_the_sector_weight]
  exact positive_configuration_weights_give_positive_sector_coefficients
    (pairWeight model) (fun _ => Real.exp_pos _) number allowed

theorem normalized_zero_field_coefficients_are_strictly_positive
    (model : FiniteModel Site) (number : ℕ) (allowed : number ≤ Fintype.card Site) :
    0 < sectorCoefficient (zeroFieldWeight model) number :=
  positive_configuration_weights_give_positive_sector_coefficients
    (zeroFieldWeight model) (fun _ => Real.exp_pos _) number allowed

namespace Countermodels

noncomputable def bondModel : FiniteModel (Fin 2) where
  bonds := {(0, 1)}
  bondEnergy := fun _ => Real.log 2
  field := 0
  thermalEnergy := 1

theorem bond_model_is_physical : bondModel.PhysicalDomain := by
  norm_num [FiniteModel.PhysicalDomain, bondModel]

private theorem configuration_universe : (Finset.univ : Finset (Configuration (Fin 2))) =
    {![false, false], ![false, true], ![true, false], ![true, true]} := by decide +kernel

theorem the_normalized_polynomial_is_not_the_raw_fugacity_polynomial :
    normalizedPolynomial bondModel 1 = 3 ∧ rawFugacityPolynomial bondModel 1 = 7 := by
  have expTwo : Real.exp (2 * Real.log 2) = 4 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add]
    norm_num [Real.exp_log]
  have expHalf : Real.exp (-Real.log 2) = 1 / 2 := by norm_num [Real.exp_neg, Real.exp_log]
  have cancel : -Real.log 2 + -Real.log 2 + 2 * Real.log 2 = 0 := by ring
  constructor <;>
    simp only [normalizedPolynomial, rawFugacityPolynomial, configuration_universe] <;>
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] <;>
    norm_num [zeroFieldWeight, pairWeight, zeroField, bondModel,
      FiniteModel.gasWeight, FiniteModel.grandEnergy, FiniteModel.gasInteractionEnergy,
      FiniteModel.occupiedBondEnergy, FiniteModel.chemicalEnergy, FiniteModel.incidentEnergy,
      occupation, Fin.sum_univ_two, cancel, expTwo, expHalf]

theorem labelled_configuration_count_is_not_the_unlabelled_sector_weight :
    labelledConfigurationalIntegral bondModel 2 = 8 ∧
      sectorCoefficient (pairWeight bondModel) 2 = 4 := by
  have expTwo : Real.exp (2 * Real.log 2) = 4 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add]
    norm_num [Real.exp_log]
  have sector : sectorCoefficient (pairWeight bondModel) 2 = 4 := by
    have sectorUniverse : (Finset.univ.filter (fun gas : Configuration (Fin 2) => particleCount gas = 2)) =
        {![true, true]} := by decide +kernel
    rw [sectorCoefficient, sectorUniverse, Finset.sum_singleton]
    norm_num [particleCount, pairWeight, bondModel, FiniteModel.gasInteractionEnergy,
      FiniteModel.occupiedBondEnergy, occupation, Finset.univ_fin2, expTwo]
  exact ⟨by norm_num [labelledConfigurationalIntegral, sector], sector⟩

end Countermodels

end PhysicsLogic.Papers.LeeYang1952.SpinGasPartition
