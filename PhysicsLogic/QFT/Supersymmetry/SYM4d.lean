import PhysicsLogic.QFT.Supersymmetry.Compactification
import PhysicsLogic.QFT.Supersymmetry.QuantumMechanics
import PhysicsLogic.QFT.GaugeTheory.YangMills

/-!
# Four-Dimensional N=1 SYM Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic
open PhysicsLogic.QFT.GaugeTheory

universe u v w x

/-- Typed framework data for four-dimensional `N = 1` SYM. Field
configurations, actions, global form, and supersymmetric-vacuum witnesses are
real typed fields. -/
structure FourDimensionalN1SYMData where
  id : String
  yangMills : YangMillsTheoryData.{u, v, w, x}
  Spacetime : Type u
  spacetimeDimension : Nat
  isFourDimensional : spacetimeDimension = 4
  globalForm : GaugeGlobalFormData.{u, v, w, x}
  algebraStateSpace : Z2GradedStateSpace.{u}
  supersymmetryAlgebra : SupersymmetryAlgebraData.{u, v} algebraStateSpace
  vacuumCriterion :
    SupersymmetricVacuumCriterion.{u, v} algebraStateSpace supersymmetryAlgebra
  supports : List SupportId
  supportsNonempty : supports ≠ []
  notes : String := ""

structure RegulatorBridgeData
    (theory : FourDimensionalN1SYMData.{u, v, w, x})
    (compactification : SupersymmetricCompactification)
    (effectiveQuantumMechanics : SUSYQuantumMechanics.{u, v}) where
  effectiveStateSpaceMatches :
    effectiveQuantumMechanics.stateSpace = theory.algebraStateSpace
  preservedSuperchargeWitnessNonempty :
    Nonempty compactification.boundaryCondition.preservedSuperchargeWitness
  finiteVolumeSupport : SupportId
  boundaryConditionSupport : SupportId
  bridgeSupport : SupportId
  notes : String := ""

structure CompactifiedSYMRegulator where
  id : String
  theory : FourDimensionalN1SYMData.{u, v, w, x}
  compactification : SupersymmetricCompactification
  effectiveQuantumMechanics : SUSYQuantumMechanics.{u, v}
  regulatorBridge : RegulatorBridgeData theory compactification effectiveQuantumMechanics
  bridgeSupport : SupportId
  caveats : List String := []
  notes : String := ""

def HasSupersymmetricVacuum
    (theory : FourDimensionalN1SYMData.{u, v, w, x}) : Prop :=
  ∃ state, theory.vacuumCriterion.isVacuum state

def SupersymmetrySpontaneouslyBroken
    (theory : FourDimensionalN1SYMData.{u, v, w, x}) : Prop :=
  ¬ HasSupersymmetricVacuum theory

end PhysicsLogic.QFT.Supersymmetry
