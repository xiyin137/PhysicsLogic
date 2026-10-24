import OrderedLimitChallenges

open PhysicsLogic.Papers.MerminWagner1966 MerminSpinObservableChallenges

example : physicalComponents = (fun component => match component with
    | .x => spinHalfX
    | .y => spinHalfY
    | .z => spinHalfZ
    | .raising => spinHalfX + Complex.I • spinHalfY
    | .lowering => spinHalfX - Complex.I • spinHalfY) := rfl

example : physicalComponents = (fun component => match component with
    | .x => !![0, 1 / 2; 1 / 2, 0]
    | .y => !![0, -Complex.I / 2; Complex.I / 2, 0]
    | .z => !![1 / 2, 0; 0, -1 / 2]
    | .raising => !![0, 1; 0, 0]
    | .lowering => !![0, 0; 1, 0]) := by
  funext component i j
  cases component <;> fin_cases i <;> fin_cases j <;>
    norm_num [physicalComponents, spinHalfX, spinHalfY, spinHalfZ, Complex.I_mul_I] <;>
      ring_nf <;> norm_num [Complex.I_sq]

example : skewComponents = (fun component => match component with
    | .x => !![0, 1; 1 / 4, 0]
    | .y => !![0, -Complex.I; Complex.I / 4, 0]
    | .z => !![1 / 2, 0; 0, -1 / 2]
    | .raising => !![0, 2; 0, 0]
    | .lowering => !![0, 0; 1 / 2, 0]) := rfl

example (components : SpinComponent → Matrix (Fin 2) (Fin 2) Complex) :
    operators components =
      ({ hilbertDimension := 2
         latticeSites := {[0, 0]}
         reciprocalWaveVectors := {[0, 0]}
         spinAt := fun _ => components
         spinFourierAt := fun _ _ => 0
         exchangeFourierAt := fun _ => 0
         orderingWaveVector := fun _ => [0, 0]
         hamiltonianAt := fun _ _ => 0
         energyBasisAt := fun _ _ => 1
         energyAt := fun _ _ _ => 0
         partitionFunctionAt := fun _ _ => 2
         gibbsWeightAt := fun _ _ _ => 1 / 2
         thermalAverageAt := fun _ _ observable => Matrix.trace observable / 2
         innerProductAt := fun _ _ _ _ => 0
         selectedCAt := fun _ _ => 0
         selectedAAt := fun _ _ => 0 } : SourceOperatorReadout) := rfl

example (components : SpinComponent → Matrix (Fin 2) (Fin 2) Complex) :
    model components = { assignedFiniteAndThermodynamicMagnetization with
      sourceOperatorsAt := fun _ => operators components } := rfl
