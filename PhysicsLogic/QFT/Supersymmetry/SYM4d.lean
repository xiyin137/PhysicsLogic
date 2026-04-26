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
configurations, actions, vacua, global form, and the supersymmetric-vacuum
predicate are real typed fields. -/
structure FourDimensionalN1SYMData where
  id : String
  yangMills : YangMillsTheoryData.{u, v, w, x}
  Spacetime : Type u
  spacetimeDimension : Nat
  isFourDimensional : spacetimeDimension = 4
  Vacuum : Type x
  isSupersymmetricVacuum : Vacuum -> Prop
  vacuumCriterionSubstantive : ∃ vacuum, isSupersymmetricVacuum vacuum
  globalForm : GaugeGlobalFormData.{u, v, w, x}
  algebraStateSpace : Z2GradedStateSpace.{u}
  supersymmetryAlgebra : SupersymmetryAlgebraData.{u, v} algebraStateSpace
  supports : List SupportId
  supportsNonempty : supports ≠ []
  notes : String := ""

structure RegulatorBridgeData
    (theory : FourDimensionalN1SYMData.{u, v, w, x})
    (compactification : SupersymmetricCompactification)
    (effectiveQuantumMechanics : SUSYQuantumMechanics.{u}) where
  effectiveStateSpaceMatches :
    effectiveQuantumMechanics.stateSpace = theory.algebraStateSpace
  preservedSuperchargesNonempty :
    compactification.boundaryCondition.preservedSupercharges ≠ []
  finiteVolumeSupport : SupportId
  boundaryConditionSupport : SupportId
  bridgeSupport : SupportId
  notes : String := ""

structure CompactifiedSYMRegulator where
  id : String
  theory : FourDimensionalN1SYMData.{u, v, w, x}
  compactification : SupersymmetricCompactification
  effectiveQuantumMechanics : SUSYQuantumMechanics.{u}
  regulatorBridge : RegulatorBridgeData theory compactification effectiveQuantumMechanics
  bridgeSupport : SupportId
  caveats : List String := []
  notes : String := ""

def CompactifiedSYMRegulator.HasBridge
    (regulator : CompactifiedSYMRegulator.{u, v, w, x}) : Prop :=
  regulator.effectiveQuantumMechanics.stateSpace = regulator.theory.algebraStateSpace ∧
    regulator.compactification.boundaryCondition.preservedSupercharges ≠ []

def HasSupersymmetricVacuum
    (theory : FourDimensionalN1SYMData.{u, v, w, x}) : Prop :=
  ∃ vacuum, theory.isSupersymmetricVacuum vacuum

def SupersymmetrySpontaneouslyBroken
    (theory : FourDimensionalN1SYMData.{u, v, w, x}) : Prop :=
  ¬ HasSupersymmetricVacuum theory

end PhysicsLogic.QFT.Supersymmetry
