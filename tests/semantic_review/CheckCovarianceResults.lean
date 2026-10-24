import PhysicsLogic.Philosophy.Covariance

open PhysicsLogic.Philosophy.Covariance
universe u v w
variable {D : Type u} {T : Type v} {S : Type w}

example : ∀ (context : PhysicalRedescriptionContext D T S) (decode : D → S),
    (∀ description situation, context.represents description situation ↔
      decode description = situation) →
    ∀ first second, context.SamePhysicalSituation first second ↔
      decode first = decode second :=
  same_physical_situation_iff_equal_decoded_situations

#print axioms same_physical_situation_iff_equal_decoded_situations
