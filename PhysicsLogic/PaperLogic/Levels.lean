import PhysicsLogic.PaperLogic.Basic

/-!
# Formalization Levels

The library distinguishes mathematical rigor, technical physics frameworks, and
philosophical paradigms. Paper claims may involve more than one level.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive FormalizationLevel where
  | mathematicalRigor
  | technicalFramework
  | philosophicalParadigm
deriving DecidableEq, Repr

structure LevelProfile where
  levels : List FormalizationLevel
  primaryLevel : FormalizationLevel
  explanation : String
deriving Repr

def LevelProfile.uses (profile : LevelProfile)
    (level : FormalizationLevel) : Prop :=
  level ∈ profile.levels

def level_math : FormalizationLevel := .mathematicalRigor
def level_framework : FormalizationLevel := .technicalFramework
def level_paradigm : FormalizationLevel := .philosophicalParadigm

end PhysicsLogic.PaperLogic
