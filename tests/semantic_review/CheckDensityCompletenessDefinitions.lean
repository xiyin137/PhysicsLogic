import PhysicsLogic.Framework.DensityFunctional

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.DescriptiveCompleteness

variable {P S D : Type} (model : GroundDensityModel P S D)

example (state : S) (potential : P) (density : D) (number : Nat)
    (densityOf : S → D) (particleNumberOf : D → Nat)
    (groundStateAt : S → P → Nat → Prop) (admissible : D → Nat → Prop)
    (external : P → D → Real) (internal : D → Real) (physical : P → Real) :
    GroundDensityModel.mk state potential density number densityOf particleNumberOf
      groundStateAt admissible external internal physical =
    ({ state := state, potential := potential, density := density, particleNumber := number,
       densityOf := densityOf, particleNumberOf := particleNumberOf, groundStateAt := groundStateAt,
       admissibleDensityAt := admissible, externalPotentialEnergy := external,
       universalInternalEnergy := internal, physicalGroundEnergy := physical } : GroundDensityModel P S D) := rfl

example (potential : P) (density : D) : model.TotalEnergy potential density =
    model.externalPotentialEnergy potential density + model.universalInternalEnergy density := rfl

example : model.toAdmissibleDensityCompletenessContext =
    ({ physicallyAdmissible := model.admissibleDensityAt
       representedBy := fun candidate density number =>
         candidate.potential = model.potential ∧ candidate.particleNumber = number ∧
         candidate.admissibleDensityAt density number ∧
         candidate.externalPotentialEnergy candidate.potential density + candidate.universalInternalEnergy density =
           model.externalPotentialEnergy model.potential density + model.universalInternalEnergy density } :
      CompletenessContext (GroundDensityModel P S D) D Nat) := rfl
