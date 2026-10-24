import PhysicsLogic.Papers.HohenbergKohn1964.GroundStateQuotient
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace HKQuotientChallenges
open PhysicsLogic.Papers.HohenbergKohn1964.GroundStateQuotient

abbrev Wave := Bool → Complex
def Normalized (wave : Wave) : Prop := Complex.normSq (wave false) + Complex.normSq (wave true) = 1
def first : Wave := fun site => if site then 4 / 5 else 3 / 5
def negative : Wave := fun site => -first site
def localSign : Wave := fun site => if site then -4 / 5 else 3 / 5
def probabilities (wave : Wave) : Bool → Real := fun site => Complex.normSq (wave site)

theorem first_normalized : Normalized first := by norm_num [Normalized, first, Complex.normSq_apply]
theorem negative_normalized : Normalized negative := by norm_num [Normalized, negative, first, Complex.normSq_apply]
theorem local_sign_normalized : Normalized localSign := by norm_num [Normalized, localSign, Complex.normSq_apply]

def firstClass : Quotient (phaseSetoid Normalized) := Quotient.mk _ ⟨first, first_normalized⟩
def negativeClass : Quotient (phaseSetoid Normalized) := Quotient.mk _ ⟨negative, negative_normalized⟩
def localSignClass : Quotient (phaseSetoid Normalized) := Quotient.mk _ ⟨localSign, local_sign_normalized⟩

theorem global_sign_changes_the_vector_but_not_the_physical_class :
    Normalized first ∧ Normalized negative ∧ first ≠ negative ∧
      probabilities first = probabilities negative ∧ firstClass = negativeClass := by
  refine ⟨first_normalized, negative_normalized, ?_, ?_, ?_⟩
  · intro same
    have atFalse := congrFun same false
    norm_num [first, negative] at atFalse
  · funext site
    simp [probabilities, negative]
  · apply Quotient.sound
    refine ⟨-1, by norm_num, ?_⟩
    intro site
    simp [negative]

theorem site_probabilities_do_not_determine_the_physical_class :
    Normalized first ∧ Normalized localSign ∧ probabilities first = probabilities localSign ∧
      firstClass ≠ localSignClass := by
  refine ⟨first_normalized, local_sign_normalized, ?_, ?_⟩
  · funext site
    cases site <;> norm_num [probabilities, first, localSign, Complex.normSq_apply]
  · intro same
    have phaseRelation : GlobalPhase first localSign := Quotient.exact same
    rcases phaseRelation with ⟨phase, _unit, phaseAt⟩
    have atFalse := phaseAt false
    have atTrue := phaseAt true
    simp only [first, localSign, Bool.false_eq_true, if_false, if_true] at atFalse atTrue
    have unitPhase : phase = 1 := by linear_combination (-5 / 3 : Complex) * atFalse
    rw [unitPhase] at atTrue
    norm_num at atTrue

end HKQuotientChallenges
