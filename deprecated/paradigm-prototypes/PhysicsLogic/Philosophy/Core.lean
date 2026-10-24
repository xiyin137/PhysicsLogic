/-!
# Deprecated Neutral Vocabulary Bundles

This file preserves the original type-only vocabulary scaffold. It was removed
from the active package because `PhysicalVocabulary`, `TheoreticalVocabulary`,
and `ObservationalVocabulary` had no semantic client, proposition-valued
relation, theorem, or countermodel. Active philosophy modules express these
role distinctions directly through their context type parameters and relations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy

universe u v w x y z

structure PhysicalVocabulary where
  System : Type u
  State : Type v
  Process : Type w
  Quantity : Type x
  Regime : Type y
  Outcome : Type z

structure TheoreticalVocabulary where
  Theory : Type u
  Model : Type v
  Description : Type w
  MathematicalState : Type x
  MathematicalQuantity : Type y
  Prediction : Type z

structure ObservationalVocabulary where
  Apparatus : Type u
  Agent : Type v
  Frame : Type w
  Procedure : Type x
  Record : Type y
  Outcome : Type z

end PhysicsLogic.Philosophy
