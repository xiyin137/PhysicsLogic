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

universe u v w x y z a b c d e

/-- Typed framework data for four-dimensional `N = 1` SYM. Field
configurations, actions, vacua, global form, and the supersymmetric-vacuum
predicate are real typed fields. -/
structure FourDimensionalN1SYMData where
  id : String
  yangMills : YangMillsTheoryData.{u, v, w, x, y, z}
  Spacetime : Type e
  spacetimeDimension : Nat
  isFourDimensional : spacetimeDimension = 4
  Vacuum : Type a
  isSupersymmetricVacuum : Vacuum -> Prop
  vacuumCriterionSubstantive : ∃ vacuum, isSupersymmetricVacuum vacuum
  globalForm : GaugeGlobalFormData.{u, v, w, x, c, d}
  algebraStateSpace : Z2GradedStateSpace.{b}
  supersymmetryAlgebra : SupersymmetryAlgebraData algebraStateSpace
  supports : List SupportId
  supportsNonempty : supports ≠ []
  notes : String := ""

structure RegulatorBridgeData
    (theory : FourDimensionalN1SYMData.{u, v, w, x, y, z, a, b, c, d, e})
    (compactification : SupersymmetricCompactification)
    (effectiveQuantumMechanics : SUSYQuantumMechanics.{b}) where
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
  theory : FourDimensionalN1SYMData.{u, v, w, x, y, z, a, b, c, d, e}
  compactification : SupersymmetricCompactification
  effectiveQuantumMechanics : SUSYQuantumMechanics.{b}
  regulatorBridge : RegulatorBridgeData theory compactification effectiveQuantumMechanics
  bridgeSupport : SupportId
  caveats : List String := []
  notes : String := ""

def CompactifiedSYMRegulator.HasBridge
    (regulator : CompactifiedSYMRegulator.{u, v, w, x, y, z, a, b, c, d, e}) : Prop :=
  regulator.effectiveQuantumMechanics.stateSpace = regulator.theory.algebraStateSpace ∧
    regulator.compactification.boundaryCondition.preservedSupercharges ≠ []

def HasSupersymmetricVacuum
    (theory : FourDimensionalN1SYMData.{u, v, w, x, y, z, a, b, c, d, e}) : Prop :=
  ∃ vacuum, theory.isSupersymmetricVacuum vacuum

def SupersymmetrySpontaneouslyBroken
    (theory : FourDimensionalN1SYMData.{u, v, w, x, y, z, a, b, c, d, e}) : Prop :=
  ¬ HasSupersymmetricVacuum theory

end PhysicsLogic.QFT.Supersymmetry
