import PhysicsLogic.PaperLogic

/-!
# Basic Mathematical Support Records

PhysicsLogic should be able to cite mathematics without pretending every
technical theorem is proved inside this repository. These records classify such
support while keeping the physics-facing statements explicit.
-/

set_option autoImplicit false

namespace PhysicsLogic.MathSupport

open PhysicsLogic.PaperLogic

structure MathSupportClaim (P : Prop) where
  id : SupportId
  status : SupportStatus
  source : Option SourceLocator := none
  statementSummary : String
  importedName : Option Lean.Name := none
  notes : String := ""

def MathSupportClaim.statement {P : Prop} (_claim : MathSupportClaim P) : Prop :=
  P

structure ImportedMathReference where
  id : SupportId
  importedName : Lean.Name
  source : Option SourceLocator := none
  summary : String
  notes : String := ""
deriving Repr

structure DeferredMathSupport where
  id : SupportId
  source : Option SourceLocator := none
  frameworks : List FrameworkId := []
  summary : String
  whyDeferred : String
  replacementTarget : Option Lean.Name := none
  status : SupportStatus := SupportStatus.deferred
  notes : String := ""
deriving Repr

def DeferredMathSupport.isDeferred (support : DeferredMathSupport) : Prop :=
  support.status = SupportStatus.deferred

theorem DeferredMathSupport.status_eq_deferred_of_isDeferred
    (support : DeferredMathSupport) (h : support.isDeferred) :
    support.status = SupportStatus.deferred :=
  h

theorem DeferredMathSupport.isDeferred_of_status_eq_deferred
    (support : DeferredMathSupport)
    (h : support.status = SupportStatus.deferred) :
    support.isDeferred :=
  h

end PhysicsLogic.MathSupport
