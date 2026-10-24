import Std

/-!
# Formula Syntax

Paper claims are represented as syntax over a paper-local atom type. A formula
contains no proof that it is true.
-/

set_option autoImplicit false

namespace PhysicsLogic.Logic

universe u

inductive Formula (Atom : Type u) where
  | atom (value : Atom)
  | truth
  | falsehood
  | neg (body : Formula Atom)
  | conj (left right : Formula Atom)
  | disj (left right : Formula Atom)
  | impl (premise conclusion : Formula Atom)
  | equiv (left right : Formula Atom)
deriving DecidableEq, Repr

namespace Formula

def eval {Atom : Type u}
    (interpret : Atom → Prop) : Formula Atom → Prop
  | .atom value => interpret value
  | .truth => True
  | .falsehood => False
  | .neg body => ¬eval interpret body
  | .conj left right => eval interpret left ∧ eval interpret right
  | .disj left right => eval interpret left ∨ eval interpret right
  | .impl premise conclusion =>
      eval interpret premise → eval interpret conclusion
  | .equiv left right => eval interpret left ↔ eval interpret right

def conjunct {Atom : Type u} : List (Formula Atom) -> Formula Atom
  | [] => .truth
  | formula :: rest => .conj formula (conjunct rest)

def disjunct {Atom : Type u} : List (Formula Atom) -> Formula Atom
  | [] => .falsehood
  | formula :: rest => .disj formula (disjunct rest)

theorem eval_conjunct_iff {Atom : Type u}
    (interpret : Atom → Prop) (formulas : List (Formula Atom)) :
    eval interpret (conjunct formulas) ↔
      ∀ formula ∈ formulas, eval interpret formula := by
  induction formulas with
  | nil => simp [conjunct, eval]
  | cons formula rest inductionHypothesis =>
      simp [conjunct, eval, inductionHypothesis]

theorem eval_disjunct_iff {Atom : Type u}
    (interpret : Atom → Prop) (formulas : List (Formula Atom)) :
    eval interpret (disjunct formulas) ↔
      ∃ formula ∈ formulas, eval interpret formula := by
  induction formulas with
  | nil => simp [disjunct, eval]
  | cons formula rest inductionHypothesis =>
      simp [disjunct, eval, inductionHypothesis]

end Formula

end PhysicsLogic.Logic
