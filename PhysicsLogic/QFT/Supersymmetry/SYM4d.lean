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

namespace RegulatorBridgeData

def supportDependencies
    {theory : FourDimensionalN1SYMData.{u, v, w, x}}
    {compactification : SupersymmetricCompactification}
    {effectiveQuantumMechanics : SUSYQuantumMechanics.{u, v}}
    (bridge :
      RegulatorBridgeData theory compactification effectiveQuantumMechanics) :
    List SupportId :=
  [bridge.finiteVolumeSupport, bridge.boundaryConditionSupport,
    bridge.bridgeSupport]

theorem supportDependencies_eq
    {theory : FourDimensionalN1SYMData.{u, v, w, x}}
    {compactification : SupersymmetricCompactification}
    {effectiveQuantumMechanics : SUSYQuantumMechanics.{u, v}}
    (bridge :
      RegulatorBridgeData theory compactification effectiveQuantumMechanics) :
    bridge.supportDependencies =
      [bridge.finiteVolumeSupport, bridge.boundaryConditionSupport,
        bridge.bridgeSupport] :=
  rfl

theorem finiteVolumeSupport_mem_supportDependencies
    {theory : FourDimensionalN1SYMData.{u, v, w, x}}
    {compactification : SupersymmetricCompactification}
    {effectiveQuantumMechanics : SUSYQuantumMechanics.{u, v}}
    (bridge :
      RegulatorBridgeData theory compactification effectiveQuantumMechanics) :
    bridge.finiteVolumeSupport ∈ bridge.supportDependencies := by
  simp [supportDependencies]

theorem boundaryConditionSupport_mem_supportDependencies
    {theory : FourDimensionalN1SYMData.{u, v, w, x}}
    {compactification : SupersymmetricCompactification}
    {effectiveQuantumMechanics : SUSYQuantumMechanics.{u, v}}
    (bridge :
      RegulatorBridgeData theory compactification effectiveQuantumMechanics) :
    bridge.boundaryConditionSupport ∈ bridge.supportDependencies := by
  simp [supportDependencies]

theorem bridgeSupport_mem_supportDependencies
    {theory : FourDimensionalN1SYMData.{u, v, w, x}}
    {compactification : SupersymmetricCompactification}
    {effectiveQuantumMechanics : SUSYQuantumMechanics.{u, v}}
    (bridge :
      RegulatorBridgeData theory compactification effectiveQuantumMechanics) :
    bridge.bridgeSupport ∈ bridge.supportDependencies := by
  simp [supportDependencies]

end RegulatorBridgeData

structure HasSupersymmetricVacuum
    (theory : FourDimensionalN1SYMData.{u, v, w, x}) : Prop where
  vacuumExists : ∃ state, theory.vacuumCriterion.isVacuum state
  selectedVacuaZeroEnergy :
    ∀ {state}, theory.vacuumCriterion.isVacuum state ->
      theory.vacuumCriterion.zeroEnergyCondition state
  selectedVacuaAnnihilatedBySupercharges :
    ∀ {state}, theory.vacuumCriterion.isVacuum state ->
      theory.vacuumCriterion.annihilatedBySupercharges state

theorem FourDimensionalN1SYMData.hasSupersymmetricVacuum_of_label
    (theory : FourDimensionalN1SYMData.{u, v, w, x})
    (label : theory.vacuumCriterion.VacuumLabel) :
    HasSupersymmetricVacuum theory := by
  let state := theory.vacuumCriterion.vacuumState label
  have h_state : theory.vacuumCriterion.isVacuum state :=
    ⟨⟨label, rfl⟩⟩
  exact
    { vacuumExists := ⟨state, h_state⟩
      selectedVacuaZeroEnergy := by
        intro state h_vacuum
        exact theory.vacuumCriterion.isVacuum_zeroEnergy h_vacuum
      selectedVacuaAnnihilatedBySupercharges := by
        intro state h_vacuum
        exact
          theory.vacuumCriterion.isVacuum_annihilatedBySupercharges h_vacuum }

structure SupersymmetrySpontaneouslyBroken
    (theory : FourDimensionalN1SYMData.{u, v, w, x}) : Prop where
  noSupersymmetricVacuum : ¬ HasSupersymmetricVacuum theory

end PhysicsLogic.QFT.Supersymmetry
