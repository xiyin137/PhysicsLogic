import PhysicsLogicConsumer.NebularCalibration

open PhysicsLogicConsumer.NebularCalibration
open PhysicsLogicConsumer.NebularCalibration.EvidenceComparison

example : Record = ((Fin 3 × Real) ⊕ Real) := rfl
example : evidence = PhysicsLogic.Philosophy.Evidence.ModelEvidenceContext.mk
    (fun record (_ : Bool) => match record with
      | .inl observation => |observation.2| ≤ 100
      | .inr distance => 0 < distance ∧ distance ≤ 10)
    (fun record anchorObtained => match record with
      | .inl observation => observation.2 = data.observedVelocity observation.1
      | .inr distance => anchorObtained = true ∧ distance = 1)
    (fun record scale (_ : Bool) => 0 < scale ∧ match record with
      | .inl observation =>
          |observation.2 - data.solarReflex observation.1 -
            (data.rescaleDistance scale).coefficient *
              (data.rescaleDistance scale).distance observation.1| ≤ 3
      | .inr distance => (data.rescaleDistance scale).distance 0 = distance) := rfl
