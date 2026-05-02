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

/-- The compact spatial regulator used for the Witten-index computation
preserves the supersymmetry needed by the target four-dimensional theory. -/
structure T3RegulatorPreservesSupersymmetry
    (framework : WittenIndexFramework) : Prop where
  effectiveStateSpaceMatches :
    framework.regulator.effectiveQuantumMechanics.stateSpace =
      framework.regulator.theory.algebraStateSpace
  preservedSuperchargeWitnessNonempty :
    Nonempty
      framework.regulator.compactification.boundaryCondition.preservedSuperchargeWitness

/-- The selected compactified regulator preserves the relevant supersymmetry
whenever its bridge data identifies the effective state space and supplies a
nonempty preserved-supercharge family. -/
theorem WittenIndexFramework.t3RegulatorPreservesSupersymmetry
    (framework : WittenIndexFramework) :
    T3RegulatorPreservesSupersymmetry framework := by
  exact
    { effectiveStateSpaceMatches :=
        framework.regulator.regulatorBridge.effectiveStateSpaceMatches
      preservedSuperchargeWitnessNonempty :=
        framework.regulator.compactification.boundaryCondition.preservesSomeSupercharge }

/-- Witten 1982 gap 2: the regulated theory has the discrete/trace-class
analytic control needed for a well-defined, beta-independent integer index.
The trace-class and discrete-spectrum support ids live in the regulated
quantum-mechanics datum that this proposition ranges over. -/
structure RegulatedWittenIndexAnalyticControl
    (framework : WittenIndexFramework) : Prop where
  indexDefined : WittenIndexDefined framework.indexData
  betaIndependent : WittenIndexBetaIndependent framework.indexData

/-- Trace-definition plus beta-independence data give the analytic-control
predicate used by the obstruction theorem. -/
theorem WittenIndexFramework.regulatedAnalyticControl
    (framework : WittenIndexFramework)
    (h_beta : WittenIndexBetaIndependent framework.indexData) :
    RegulatedWittenIndexAnalyticControl framework := by
  exact
    { indexDefined :=
        { traceFormula := by
            intro beta h_beta_pos
            exact framework.indexData.traceFormula beta h_beta_pos }
      betaIndependent := h_beta }

/-- Witten 1982 gap 3: continuum/vacuum bridge used by the obstruction
argument.

This is intentionally conditional on the regulator and analytic-control
statements, so a paper benchmark cannot hide those obligations inside a single
"nonzero index gives a vacuum" function. -/
structure ContinuumIndexVacuumBridge
    (framework : WittenIndexFramework) : Prop where
  vacuumFromNonzeroIndex :
    T3RegulatorPreservesSupersymmetry framework ->
    RegulatedWittenIndexAnalyticControl framework ->
      NonzeroWittenIndexWitness framework.indexData ->
        HasSupersymmetricVacuum framework.theory

structure IndexObstructionData where
  id : String
  framework : WittenIndexFramework
  /-- The regulated trace has the analytic control needed for an integer
      beta-independent Witten index. -/
  analyticControl : RegulatedWittenIndexAnalyticControl framework
  /-- The nonzero regulated index implies a supersymmetric vacuum only through
      the explicit continuum/vacuum bridge, conditional on the regulator and
      analytic-control obligations. -/
  continuumBridge : ContinuumIndexVacuumBridge framework
  nonzeroIndexSupport : SupportId
  obstructionSupport : SupportId
  regulatorPreservesSupport : SupportId
  analyticControlSupport : SupportId
  continuumBridgeSupport : SupportId
  targetStatement : String
  notes : String := ""

def IndexObstructionData.supportDependencies
    (data : IndexObstructionData) :
    List SupportId :=
  [ data.nonzeroIndexSupport,
    data.obstructionSupport,
    data.regulatorPreservesSupport,
    data.analyticControlSupport,
    data.continuumBridgeSupport ]

structure IndexObstructsSUSYBreaking
    (data : IndexObstructionData) : Prop where
  obstruction :
    NonzeroWittenIndexWitness data.framework.indexData ->
      ¬ SupersymmetrySpontaneouslyBroken data.framework.theory

theorem IndexObstructionData.obstructsSUSYBreaking
    (data : IndexObstructionData) :
    IndexObstructsSUSYBreaking data := by
  exact
    { obstruction := by
        intro h_nonzero h_broken
        exact h_broken.noSupersymmetricVacuum
          (data.continuumBridge.vacuumFromNonzeroIndex
            data.framework.t3RegulatorPreservesSupersymmetry
            data.analyticControl
            h_nonzero) }

end PhysicsLogic.QFT.Supersymmetry
