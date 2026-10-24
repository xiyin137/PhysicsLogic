import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

/-!
# Deprecated Witten operator-support labels

This exact historical specification is outside the active package tree.
Its Option-valued support table does not express equations of fermion
operators and loses the spin indices of V products. Its four label-only
fidelity boundaries have been replaced by actual two-mode CAR operators.
Do not use these declarations as evidence of the source operator algebra.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenIndex1982

/-- The five operator expressions distinguished in the actual section-8
Cartan/Weyl calculation. -/
inductive CartanZeroModeMonomial where
  | pairPower (power : Nat)
  | pairThenPseudoInvariant
  | pseudoInvariantThenPair
  | pseudoInvariantSquare
  | symmetricCubicInvariant
deriving DecidableEq, Repr

/-- `support` records the surviving `U`-power grade, not a chosen operator
normalization, so `V^2 ~ U^r` does not silently assert coefficient one. -/
structure CartanZeroModeOperatorReadout where
  rank : Nat
  spinorComponents : Nat
  support : CartanZeroModeMonomial → Option Nat
  pseudoInvariantComponentCount : Nat
  pseudoInvariantTwiceSpin : Nat

namespace CartanZeroModeOperatorReadout

/-- Legacy support labels for p. 296. These do not realize products of the
actual U/V operators; the complete periodic route uses CartanFock.SourceOperatorAlgebra. -/
def RealizesSourceOperatorAlgebra
    (readout : CartanZeroModeOperatorReadout) (rank : Nat) : Prop :=
  readout.rank = rank ∧
    readout.spinorComponents = 2 ∧
      (∀ power, power ≤ rank →
        readout.support (.pairPower power) = some power) ∧
        readout.support (.pairPower (rank + 1)) = none ∧
          readout.support .pairThenPseudoInvariant = none ∧
            readout.support .pseudoInvariantThenPair = none ∧
              readout.support .pseudoInvariantSquare =
                readout.support (.pairPower rank) ∧
                readout.support .symmetricCubicInvariant = none ∧
                  readout.pseudoInvariantComponentCount = rank + 1 ∧
                    readout.pseudoInvariantTwiceSpin = rank

/-- Any completely alternating three-spinor expression vanishes when the
spin index has only Witten's two allowed values. -/
theorem alternating_three_spinor_expression_vanishes
    (coefficient : Fin 2 → Fin 2 → Fin 2 → Int)
    (swapFirst : ∀ first second third,
      coefficient first second third = -coefficient second first third)
    (swapLast : ∀ first second third,
      coefficient first second third = -coefficient first third second) :
    ∀ first second third, coefficient first second third = 0 := by
  intro first second third
  have repeated : first = second ∨ second = third ∨ first = third := by
    omega
  rcases repeated with equalFirst | equalLast | equalOuter
  · subst second
    have cancellation := swapFirst first first third
    omega
  · subst third
    have cancellation := swapLast first second second
    omega
  · subst third
    have firstSwap := swapFirst first second first
    have repeatedTail := swapLast second first first
    omega

def rankOneWitness : CartanZeroModeOperatorReadout where
  rank := 1
  spinorComponents := 2
  support
    | .pairPower power => if power ≤ 1 then some power else none
    | .pairThenPseudoInvariant => none
    | .pseudoInvariantThenPair => none
    | .pseudoInvariantSquare => some 1
    | .symmetricCubicInvariant => none
  pseudoInvariantComponentCount := 2
  pseudoInvariantTwiceSpin := 1

theorem rank_one_witness_realizes_source_operator_algebra :
    rankOneWitness.RealizesSourceOperatorAlgebra 1 := by
  refine ⟨rfl, rfl, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  intro power bounded
  simp [rankOneWitness, bounded]

def untruncatedRankOneWitness : CartanZeroModeOperatorReadout :=
  { rankOneWitness with
    support := fun monomial =>
      match monomial with
      | .pairPower 2 => some 2
      | other => rankOneWitness.support other }

theorem a_rank_one_pair_tower_must_not_continue_to_power_two :
    untruncatedRankOneWitness.support (.pairPower 1) = some 1 ∧
      ¬untruncatedRankOneWitness.RealizesSourceOperatorAlgebra 1 := by
  constructor
  · decide
  · intro algebra
    have termination := algebra.2.2.2.1
    norm_num [untruncatedRankOneWitness] at termination
    cases termination

def nonzeroMixedProductWitness : CartanZeroModeOperatorReadout :=
  { rankOneWitness with
    support := fun monomial =>
      match monomial with
      | .pairThenPseudoInvariant => some 0
      | other => rankOneWitness.support other }

theorem a_nonzero_mixed_u_v_product_is_not_wittens_operator_algebra :
    nonzeroMixedProductWitness.support .pairThenPseudoInvariant = some 0 ∧
      ¬nonzeroMixedProductWitness.RealizesSourceOperatorAlgebra 1 := by
  constructor
  · rfl
  · intro algebra
    have forbiddenProduct := algebra.2.2.2.2.1
    cases forbiddenProduct

def nonzeroCubicInvariantWitness : CartanZeroModeOperatorReadout :=
  { rankOneWitness with
    support := fun monomial =>
      match monomial with
      | .symmetricCubicInvariant => some 0
      | other => rankOneWitness.support other }

theorem two_spinor_components_do_not_allow_a_symmetric_cubic_invariant :
    nonzeroCubicInvariantWitness.spinorComponents = 2 ∧
      ¬nonzeroCubicInvariantWitness.RealizesSourceOperatorAlgebra 1 := by
  constructor
  · rfl
  · intro algebra
    have forbiddenCubic := algebra.2.2.2.2.2.2.2.1
    cases forbiddenCubic

def missingPseudoInvariantSquareWitness : CartanZeroModeOperatorReadout :=
  { rankOneWitness with
    support := fun monomial =>
      match monomial with
      | .pseudoInvariantSquare => none
      | other => rankOneWitness.support other }

theorem the_pseudo_invariant_square_retains_the_top_pair_power :
    missingPseudoInvariantSquareWitness.support (.pairPower 1) = some 1 ∧
      ¬missingPseudoInvariantSquareWitness.RealizesSourceOperatorAlgebra 1 := by
  constructor
  · rfl
  · intro algebra
    have squareRelation := algebra.2.2.2.2.2.2.1
    cases squareRelation

end CartanZeroModeOperatorReadout

end PhysicsLogic.Papers.WittenIndex1982
