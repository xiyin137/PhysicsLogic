import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels

variable (mass coupling position : Real)

example : (quantumMechanics mass coupling).planck = 1 := rfl
example : (quantumMechanics mass coupling).potential position = mass * position - coupling * position ^ 2 := rfl
example : (quantumMechanics mass coupling).primitive position =
    mass * position ^ 2 / 2 - coupling * position ^ 3 / 3 := rfl
example : classicalPotential mass coupling position =
    (quantumMechanics mass coupling).potential position ^ 2 := rfl
example : (largeFieldReadout mass).Configuration = Real := rfl
example : (largeFieldReadout mass).fieldSize = fun position : Real => |position| := rfl
example : (largeFieldReadout mass).energy = classicalPotential mass := rfl
example : (largeFieldReadout mass).path =
    fun source target parameter : Real => (1 - parameter) * source + parameter * target := rfl
