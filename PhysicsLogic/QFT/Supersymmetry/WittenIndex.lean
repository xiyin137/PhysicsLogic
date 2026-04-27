import PhysicsLogic.Assumptions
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

def WittenIndexFramework.hasRegulatorBridge
    (framework : WittenIndexFramework) : Prop :=
  framework.regulator.HasBridge

/-- The compact spatial regulator used for the Witten-index computation
preserves the supersymmetry needed by the target four-dimensional theory. -/
def T3RegulatorPreservesSupersymmetry
    (framework : WittenIndexFramework) : Prop :=
  framework.hasRegulatorBridge

/-- Witten 1982 gap 2: the regulated theory has the discrete/trace-class
analytic control needed for a well-defined, beta-independent integer index.
The trace-class and discrete-spectrum support ids live in the regulated
quantum-mechanics datum that this proposition ranges over. -/
def RegulatedWittenIndexAnalyticControl
    (framework : WittenIndexFramework) : Prop :=
  WittenIndexDefined framework.indexData ∧
    WittenIndexBetaIndependent framework.indexData

/-- Witten 1982 gap 3: continuum/vacuum bridge used by the obstruction
argument.

This is intentionally conditional on the regulator and analytic-control
statements, so a paper benchmark cannot hide those obligations inside a single
"nonzero index gives a vacuum" function. -/
def ContinuumIndexVacuumBridge
    (framework : WittenIndexFramework) : Prop :=
  T3RegulatorPreservesSupersymmetry framework ->
    RegulatedWittenIndexAnalyticControl framework ->
      WittenIndexNonzero framework.indexData ->
        HasSupersymmetricVacuum framework.theory

structure IndexObstructionData where
  id : String
  framework : WittenIndexFramework
  /-- The finite-volume/T3 regulator preserves the supersymmetry used by the
      index argument. -/
  regulatorPreservesSUSY :
    MathSupportAssumption AssumptionId.wittenT3RegulatorPreservesSUSY
      (T3RegulatorPreservesSupersymmetry framework)
  /-- The regulated trace has the analytic control needed for an integer
      beta-independent Witten index. -/
  spectrumDiscrete :
    MathSupportAssumption AssumptionId.wittenT3SpectrumDiscrete
      (RegulatedWittenIndexAnalyticControl framework)
  /-- The nonzero regulated index implies a supersymmetric vacuum only through
      the explicit continuum/vacuum bridge, conditional on the previous two
      obligations. -/
  continuumLimit :
    MathSupportAssumption AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent
      (ContinuumIndexVacuumBridge framework)
  nonzeroIndexSupport : SupportId
  obstructionSupport : SupportId
  targetStatement : String
  notes : String := ""

def IndexObstructionData.supportDependencies
    (data : IndexObstructionData) :
    List SupportId :=
  [ data.nonzeroIndexSupport,
    data.obstructionSupport,
    mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY,
    mkSupportId AssumptionId.wittenT3SpectrumDiscrete,
    mkSupportId AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent ]

def IndexObstructsSUSYBreaking
    (data : IndexObstructionData) : Prop :=
  WittenIndexNonzero data.framework.indexData ->
    ¬ SupersymmetrySpontaneouslyBroken data.framework.theory

theorem IndexObstructionData.obstructsSUSYBreaking
    (data : IndexObstructionData) :
    IndexObstructsSUSYBreaking data := by
  intro h_nonzero h_broken
  exact h_broken
    (data.continuumLimit.proof
      data.regulatorPreservesSUSY.proof
      data.spectrumDiscrete.proof
      h_nonzero)

end PhysicsLogic.QFT.Supersymmetry
