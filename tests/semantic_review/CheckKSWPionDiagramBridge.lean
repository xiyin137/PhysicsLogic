import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

example {C S P K T O R F : Type}
    (f : NuclearScatteringFramework C S P K T O R F) (c : C) (s : S) (p : P) :
    f.logarithmicPionLoopFormulaValueAt c s p =
      f.pionInclusiveRetainedFlow.twoLoopPionAmplitude f.pionMassValue
        (f.subtractionScaleValueAt s) (f.momentumValue p) := rfl

example {C S P K T O R F : Type}
    (f : NuclearScatteringFramework C S P K T O R F) (c : C) (p : P) :
    f.PionCountertermInsertionAt c p =
      (∀ s, f.pionInclusiveRetainedFlow.PionDiagramDomainAt f.pionMassValue
        (f.subtractionScaleValueAt s) (f.momentumValue p) ->
        f.subleadingPionMassInsertionValueAt c s p =
        f.pionInclusiveRetainedFlow.dressedMassInsertion f.pionMassValue
          (f.subtractionScaleValueAt s) (f.momentumValue p)
          (f.pionInclusiveRetainedFlow.d2 (f.subtractionScaleValueAt s))) := rfl

example {C S P K T O R F : Type}
    (f : NuclearScatteringFramework C S P K T O R F) (c : C) (p : P) :
    f.logarithmicScaleDependenceAtSubleadingOrder c p =
      ((∀ s, f.pionInclusiveRetainedFlow.PionDiagramDomainAt f.pionMassValue
        (f.subtractionScaleValueAt s) (f.momentumValue p) ->
        f.subleadingPionLoopValueAt c s p =
          f.pionInclusiveRetainedFlow.twoLoopPionAmplitude f.pionMassValue
            (f.subtractionScaleValueAt s) (f.momentumValue p)) ∧
        ∃ s, f.pionInclusiveRetainedFlow.PionDiagramDomainAt f.pionMassValue
          (f.subtractionScaleValueAt s) (f.momentumValue p) ∧
          f.pionInclusiveRetainedFlow.pionLogPrefactor f.pionMassValue
            (f.subtractionScaleValueAt s) (f.momentumValue p) ≠ 0) := rfl
