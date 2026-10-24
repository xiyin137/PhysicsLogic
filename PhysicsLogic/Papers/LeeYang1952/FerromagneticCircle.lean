import PhysicsLogic.Papers.LeeYang1952.SpinGasPartition

/-!
# Ferromagnetic Couplings and the Appendix II Polynomial

Part II, p. 414, equation (27), and Appendix II, pp. 417-419.
An unlike-spin bond costs epsilon, so its factor is exp(-epsilon/kT).
Nonnegative epsilon at positive temperature gives a factor in (0,1].
The gas pair energy is -2epsilon. The Appendix II mathematical statement
allows general real factors of absolute value at most one and remains an
explicit hypothesis. The connection to the physical polynomial is proved.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.LeeYang1952.FerromagneticCircle

open SpinGasDictionary SpinGasPartition
open scoped BigOperators

universe u
variable {Site : Type u} [Fintype Site] [DecidableEq Site]

def FerromagneticCouplings (model : FiniteModel Site) : Prop :=
  ∀ bond ∈ model.bonds, 0 ≤ model.bondEnergy bond

noncomputable def gasPairEnergy (model : FiniteModel Site) (bond : Site × Site) : ℝ :=
  -2 * model.bondEnergy bond

noncomputable def mixedSpinFactor (model : FiniteModel Site) (bond : Site × Site) : ℝ :=
  Real.exp (-model.bondEnergy bond / model.thermalEnergy)

def ContractiveBondFactors (model : FiniteModel Site) : Prop :=
  ∀ bond ∈ model.bonds, |mixedSpinFactor model bond| ≤ 1

omit [Fintype Site] [DecidableEq Site] in
theorem ferromagnetic_couplings_are_exactly_nonpositive_gas_pair_energies
    (model : FiniteModel Site) :
    FerromagneticCouplings model ↔ ∀ bond ∈ model.bonds, gasPairEnergy model bond ≤ 0 := by
  constructor
  · intro nonnegative bond member
    have sign := nonnegative bond member
    dsimp [gasPairEnergy]
    linarith
  · intro nonpositive bond member
    have sign := nonpositive bond member
    dsimp [gasPairEnergy] at sign
    linarith

omit [DecidableEq Site] in
theorem nonnegative_bond_energy_gives_a_positive_contraction
    (model : FiniteModel Site) (physical : model.PhysicalDomain)
    (bond : Site × Site) (nonnegative : 0 ≤ model.bondEnergy bond) :
    0 < mixedSpinFactor model bond ∧ mixedSpinFactor model bond ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nonnegative) (le_of_lt physical.2.1)

omit [DecidableEq Site] in
theorem a_contractive_bond_at_positive_temperature_has_nonnegative_energy
    (model : FiniteModel Site) (physical : model.PhysicalDomain)
    (bond : Site × Site) (contractive : mixedSpinFactor model bond ≤ 1) :
    0 ≤ model.bondEnergy bond := by
  have exponent := Real.exp_le_one_iff.mp contractive
  have sign := (div_le_iff₀ physical.2.1).mp exponent
  nlinarith

omit [DecidableEq Site] in
theorem ferromagnetism_is_equivalent_to_the_physical_appendix_weight_bound
    (model : FiniteModel Site) (physical : model.PhysicalDomain) :
    FerromagneticCouplings model ↔ ContractiveBondFactors model := by
  constructor
  · intro nonnegative bond member
    obtain ⟨positive, bounded⟩ := nonnegative_bond_energy_gives_a_positive_contraction
      model physical bond (nonnegative bond member)
    simpa only [abs_of_pos positive] using bounded
  · intro contractive bond member
    apply a_contractive_bond_at_positive_temperature_has_nonnegative_energy model physical bond
    have bounded := contractive bond member
    simpa only [abs_of_pos (show 0 < mixedSpinFactor model bond from Real.exp_pos _)] using bounded

noncomputable def cutWeight (bonds : Finset (Site × Site))
    (factor : Site × Site → ℝ) (gas : Configuration Site) : ℝ :=
  ∏ bond ∈ bonds, if gas bond.1 = gas bond.2 then 1 else factor bond

noncomputable def cutPolynomial (bonds : Finset (Site × Site))
    (factor : Site × Site → ℝ) (z : ℂ) : ℂ :=
  ∑ gas : Configuration Site, (cutWeight bonds factor gas : ℂ) * z ^ particleCount gas

theorem zero_field_weights_are_products_over_mixed_bonds
    (model : FiniteModel Site) (gas : Configuration Site) :
    zeroFieldWeight model gas = cutWeight model.bonds (mixedSpinFactor model) gas := by
  have identity := zero_field_weight_is_the_source_spin_weight model (spinToGas gas)
  have twice : spinToGas (spinToGas gas) = gas := by funext site; simp [spinToGas]
  rw [twice] at identity
  rw [identity]
  simp only [FiniteModel.spinWeight, FiniteModel.spinEnergy, zeroField,
    neg_zero, zero_mul, zero_add, cutWeight]
  rw [← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro bond member
  cases first : gas bond.1 <;> cases second : gas bond.2 <;>
    simp [spinToGas, first, second, mixedSpinFactor]

theorem the_microscopic_polynomial_is_the_appendix_cut_polynomial
    (model : FiniteModel Site) (z : ℂ) :
    normalizedPolynomial model z = cutPolynomial model.bonds (mixedSpinFactor model) z := by
  simp only [normalizedPolynomial, cutPolynomial, zero_field_weights_are_products_over_mixed_bonds]

/-- The finite-edge specialization of Appendix II, with absent edges assigned
factor one. Its real factors may be negative; physical Boltzmann factors are
strictly positive. The graph and nonempty-site conditions are explicit. -/
def AppendixTwoCircleCalculation (model : FiniteModel Site) : Prop :=
  model.PhysicalDomain → ∀ factor : Site × Site → ℝ,
    (∀ bond ∈ model.bonds, |factor bond| ≤ 1) →
      (∃ z : ℂ, cutPolynomial model.bonds factor z = 0) ∧
      ∀ z : ℂ, cutPolynomial model.bonds factor z = 0 → Complex.normSq z = 1

theorem physical_ferromagnet_realizes_the_microscopic_circle_theorem
    (model : FiniteModel Site) (physical : model.PhysicalDomain)
    (ferromagnetic : FerromagneticCouplings model)
    (calculation : AppendixTwoCircleCalculation model) :
    (∃ z : ℂ, normalizedPolynomial model z = 0) ∧
    ∀ z : ℂ, normalizedPolynomial model z = 0 → Complex.normSq z = 1 := by
  have factors := (ferromagnetism_is_equivalent_to_the_physical_appendix_weight_bound
    model physical).mp ferromagnetic
  have cut := calculation physical (mixedSpinFactor model) factors
  simpa only [the_microscopic_polynomial_is_the_appendix_cut_polynomial] using cut

namespace Countermodels

noncomputable def zeroBond : FiniteModel (Fin 2) where
  bonds := {(0, 1)}
  bondEnergy := fun _ => 0
  field := 0
  thermalEnergy := 1

theorem zero_coupling_is_allowed_but_not_a_strict_contraction :
    zeroBond.PhysicalDomain ∧ FerromagneticCouplings zeroBond ∧
      ContractiveBondFactors zeroBond ∧ ¬mixedSpinFactor zeroBond (0, 1) < 1 := by
  have physical : zeroBond.PhysicalDomain := by norm_num [FiniteModel.PhysicalDomain, zeroBond]
  have signs : FerromagneticCouplings zeroBond := by norm_num [FerromagneticCouplings, zeroBond]
  exact ⟨physical, signs,
    (ferromagnetism_is_equivalent_to_the_physical_appendix_weight_bound zeroBond physical).mp signs,
    by norm_num [mixedSpinFactor, zeroBond]⟩

noncomputable def negativeTemperature : FiniteModel (Fin 2) where
  bonds := {(0, 1)}
  bondEnergy := fun _ => 1
  field := 0
  thermalEnergy := -1

theorem coupling_signs_without_positive_temperature_do_not_bound_the_factors :
    FerromagneticCouplings negativeTemperature ∧ negativeTemperature.thermalEnergy < 0 ∧
      1 < mixedSpinFactor negativeTemperature (0, 1) ∧
        ¬ContractiveBondFactors negativeTemperature := by
  have large : 1 < mixedSpinFactor negativeTemperature (0, 1) := by
    apply Real.one_lt_exp_iff.mpr
    norm_num [negativeTemperature]
  refine ⟨by norm_num [FerromagneticCouplings, negativeTemperature], by norm_num [negativeTemperature],
    large, ?_⟩
  intro contractive
  have bounded := contractive (0, 1) (by simp [negativeTemperature])
  rw [abs_of_pos (lt_trans (by norm_num) large)] at bounded
  exact (not_le_of_gt large) bounded

noncomputable def mixedChain : FiniteModel (Fin 3) where
  bonds := {(0, 1), (1, 2)}
  bondEnergy := fun bond => if bond.1 = 0 then 2 else -1
  field := 0
  thermalEnergy := 1

theorem net_attraction_does_not_replace_the_pointwise_pair_sign_condition :
    mixedChain.PhysicalDomain ∧
    (∑ bond ∈ mixedChain.bonds, gasPairEnergy mixedChain bond) = -2 ∧
    mixedChain.gasInteractionEnergy ![false, true, true] = 2 ∧
    ¬FerromagneticCouplings mixedChain := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [FiniteModel.PhysicalDomain, mixedChain]
    decide +kernel
  · norm_num [gasPairEnergy, mixedChain]
  · norm_num [FiniteModel.gasInteractionEnergy, FiniteModel.occupiedBondEnergy,
      occupation, mixedChain]
    decide +kernel
  · intro signs
    have sign := signs (1, 2) (by simp [mixedChain])
    norm_num [mixedChain] at sign

end Countermodels

end PhysicsLogic.Papers.LeeYang1952.FerromagneticCircle
