import PhysicsLogicConsumer.CoarseGraining

set_option autoImplicit false
noncomputable section

open PhysicsLogicConsumer.CoarseGraining
open MarkovDecimation LimitingRegime Filter Topology
open scoped BigOperators

example : ∀ bond : Real, |bond| < 1 →
    let energy := fun source target : Bool =>
      if source = target then -Real.log (1 + bond) else -Real.log (1 - bond)
    (∀ source target, energy source target =
      -(Real.log (1 + bond) + Real.log (1 - bond)) / 2 -
        ((Real.log (1 + bond) - Real.log (1 - bond)) / 2) * spin source * spin target) ∧
      (∀ source target, transition bond source target = Real.exp (-energy source target) / 2) ∧
        (∀ source target, 0 < transition bond source target) ∧
          ∀ source, ∑ target, transition bond source target = 1 :=
  strict_bonds_are_normalized_Ising_transition_weights

example : ∀ bond : Real, |bond| < 1 →
    Tendsto (fun steps : Nat => correlation bond (2 ^ steps)) atTop (𝓝 0) :=
  fixed_strict_bond_correlations_decay_under_decimation

example : ∀ radius : Real, 0 ≤ radius → radius < 1 →
    ∀ epsilon > 0, ∃ cutoff : Nat, ∀ steps, cutoff ≤ steps →
      ∀ bond : Real, |bond| ≤ radius → |correlation bond (2 ^ steps)| < epsilon :=
  a_fixed_bond_margin_supplies_a_uniform_decimation_cutoff

example : (∀ index, 0 < alignmentApproach index ∧ alignmentApproach index < 1) ∧
    Tendsto alignmentApproach atTop (𝓝 1) :=
  alignment_approach_stays_strict_and_reaches_the_boundary

example : ∀ steps : Nat,
    Tendsto (fun index => limitFamily.valueAt steps index) atTop (𝓝 1) :=
  each_fixed_decimation_retains_the_aligned_boundary

example : ∀ steps : Nat, ∃ index,
    0 < alignmentApproach index ∧ alignmentApproach index < 1 ∧
      (1 / 2 : Real) < correlation (alignmentApproach index) (2 ^ steps) :=
  arbitrarily_late_decimations_can_retain_large_correlations

example : ¬∀ epsilon > 0, ∃ cutoff : Nat, ∀ steps, cutoff ≤ steps →
    ∀ bond : Real, |bond| < 1 → |correlation bond (2 ^ steps)| < epsilon :=
  no_uniform_cutoff_exists_over_all_strict_bonds

example : limitFamily.HasFirstThenSecondLimitAt 0 ∧
    limitFamily.swap.HasFirstThenSecondLimitAt 1 :=
  decimation_and_alignment_have_distinct_calculated_limits

example : limitFamily.NoncommutingLimitsAt ∧ ¬limitFamily.CommutingLimitsAt :=
  the_library_excludes_interchanging_decimation_and_alignment

#print axioms PhysicsLogicConsumer.CoarseGraining.MarkovDecimation.LimitingRegime.strict_bonds_are_normalized_Ising_transition_weights
#print axioms PhysicsLogicConsumer.CoarseGraining.MarkovDecimation.LimitingRegime.a_fixed_bond_margin_supplies_a_uniform_decimation_cutoff
#print axioms PhysicsLogicConsumer.CoarseGraining.MarkovDecimation.LimitingRegime.no_uniform_cutoff_exists_over_all_strict_bonds
#print axioms PhysicsLogicConsumer.CoarseGraining.MarkovDecimation.LimitingRegime.the_library_excludes_interchanging_decimation_and_alignment
