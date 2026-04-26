import PhysicsLogic.QFT.Supersymmetry.Index
import PhysicsLogic.QFT.Supersymmetry.SYM4d

/-!
# Reusable Witten-Index Claim Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

structure WittenIndexFramework where
  id : String
  theory : FourDimensionalN1SYMData
  regulator : CompactifiedSYMRegulator
  /-- The finite-volume regulator is the regulator for this exact 4d theory,
      not an unrelated compactified system. -/
  regulator_theory_matches : regulator.theory = theory
  indexData : WittenIndexData
  /-- The Witten index is computed for the effective supersymmetric quantum
      mechanics produced by the regulator bridge. -/
  index_system_matches_effectiveQuantumMechanics :
    indexData.system = regulator.effectiveQuantumMechanics
  support : WittenIndexSupport
  /-- The support package refers to this exact index datum. -/
  support_index_matches : support.index = indexData
  notes : String := ""

structure IndexObstructionData where
  id : String
  framework : WittenIndexFramework
  nonzeroIndexSupport : SupportId
  obstructionSupport : SupportId
  targetStatement : String
  notes : String := ""

def WittenIndexFramework.hasRegulatorBridge
    (framework : WittenIndexFramework) : Prop :=
  framework.regulator.HasBridge

def IndexObstructionData.supportDependencies
    (data : IndexObstructionData) :
    List SupportId :=
  [data.nonzeroIndexSupport, data.obstructionSupport]

def IndexObstructsSUSYBreaking
    (data : IndexObstructionData) : Prop :=
  WittenIndexNonzero data.framework.indexData ->
    ¬ SupersymmetrySpontaneouslyBroken data.framework.theory

end PhysicsLogic.QFT.Supersymmetry
