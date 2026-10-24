import Mathlib.Data.Complex.Basic
import PhysicsLogic.Framework.GaugeFieldMassGeneration

/-!
# Formal Logic of Englert and Brout 1964

This module parses the original three-page Letter on gauge-vector mass in a
degenerate vacuum. The phenomenological broken vacuum is assumed rather than
derived. The Abelian vacuum-polarization calculation, compact-group
generalization, chiral pseudovector example, rotated-vacuum interpretation,
and lack of an arbitrary-order proof remain separate proposition-valued
routes. In particular, the one-parameter Abelian mass is not identified with
the selected mass produced by the compact-group mass matrix.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EnglertBrout1964

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe
  uSystem uGroup uGenerator uField uGaugeField uCurrent uVacuum uOrder
  uCoupling uPropagator uPolarization uMass uApproximation uFermion uVertex
  uIdentity

inductive Regime where
  | phenomenologicalBrokenVacuum
  | abelianLowestOrder
  | compactGroupLowestOrder
  | chiralSelfConsistent
  | zeroMomentumInterpretation
  | allOrderScope
deriving DecidableEq, Repr

inductive Theory where
  | brokenGaugeFieldTheory
deriving DecidableEq, Repr

inductive World where
  | selectedGaugeMatterSystem
deriving DecidableEq, Repr

/-- Englert-Brout's lowest-order polarization and compact-group derivation. -/
inductive EnglertBroutGaugeMassDerivation where
  | lowestOrderPolarizationCompactSelectionRotatedVacuaAndQualifiedScope
deriving DecidableEq, Repr

structure EnglertBroutTypes where
  System : Type uSystem
  SymmetryGroup : Type uGroup
  Generator : Type uGenerator
  MatterField : Type uField
  GaugeField : Type uGaugeField
  Current : Type uCurrent
  Vacuum : Type uVacuum
  OrderParameter : Type uOrder
  Coupling : Type uCoupling
  Propagator : Type uPropagator
  Polarization : Type uPolarization
  Mass : Type uMass
  Approximation : Type uApproximation
  FermionField : Type uFermion
  Vertex : Type uVertex
  Identity : Type uIdentity

/-!
The record stores physical data and proposition-valued relations only.
Calculations and conclusions are explicit theorem inputs below.
-/
structure Framework (T : EnglertBroutTypes) where
  system : T.System
  compactGroup : T.SymmetryGroup
  brokenGenerator : T.Generator
  stabilizingGenerator : T.Generator
  matterField : T.MatterField
  orthogonalMode : T.MatterField
  massiveGaugeField : T.GaugeField
  masslessGaugeField : T.GaugeField
  brokenCurrent : T.Current
  vacuum : T.Vacuum
  vacuumOrder : T.OrderParameter
  gaugeCoupling : T.Coupling
  orthogonalPropagator : T.Propagator
  brokenPolarization : T.Polarization
  abelianGeneratedMass : T.Mass
  generatedMass : T.Mass
  lowestOrder : T.Approximation
  fermion : T.FermionField
  vectorGaugeField : T.GaugeField
  pseudovectorGaugeField : T.GaugeField
  longitudinalVertex : T.Vertex
  chiralWardIdentity : T.Identity
  pseudovectorPolarization : T.Polarization
  pseudovectorMass : T.Mass

  /-
  Paper-local value readouts for journal p. 322. The loop calculation itself
  remains an imported physical calculation below; these fields make its
  displayed tensor and mass formulae literal propositions rather than names.
  -/
  momentumSquareValueAt : (Fin 4 -> Real) -> Real
  metricComponentValueAt : Fin 4 -> Fin 4 -> Real
  couplingValueAt : T.Coupling -> Real
  vacuumOrderValueAt : T.OrderParameter -> Real
  polarizationComponentValueAt :
    T.Polarization -> (Fin 4 -> Real) -> Fin 4 -> Fin 4 -> Complex
  compactPolarizationComponentValueAt :
    T.Polarization -> T.Generator -> (Fin 4 -> Real) -> Fin 4 -> Fin 4 ->
      Complex
  massSquareValueAt : T.Mass -> Real
  vacuumGeneratorSquareExpectationValueAt :
    T.Vacuum -> T.Generator -> Real

  validity : ValidityContext T.System Regime

  compactLieGroupSelectedAt : T.SymmetryGroup -> T.System -> Regime -> Prop
  matterFieldRepresentsGroupAt :
    T.MatterField -> T.SymmetryGroup -> T.System -> Regime -> Prop
  localGaugeInvarianceSelectedAt :
    T.SymmetryGroup -> T.System -> Regime -> Prop
  degenerateVacuumSelectedAt :
    T.Vacuum -> T.SymmetryGroup -> T.System -> Regime -> Prop
  nonzeroVacuumOrderAt :
    T.OrderParameter -> T.Vacuum -> T.MatterField -> T.System -> Regime -> Prop
  symmetryBreakingMechanismAssumedAt : T.System -> Regime -> Prop
  phenomenologicalMechanismUnspecifiedAt : T.System -> Regime -> Prop

  abelianSubgroupSelectedAt :
    T.SymmetryGroup -> T.Generator -> T.System -> Regime -> Prop
  gaugeFieldCoupledToCurrentAt :
    T.GaugeField -> T.Current -> T.Coupling -> T.System -> Regime -> Prop
  orthogonalModePropagatorHasZeroMomentumPoleAt :
    T.Propagator -> T.MatterField -> T.System -> Regime -> Prop
  brokenVacuumPolarizationCalculatedAt :
    T.Polarization -> T.GaugeField -> T.Propagator -> T.OrderParameter ->
      T.Coupling -> T.Approximation -> T.System -> Regime -> Prop
  polarizationTransverseAt :
    T.Polarization -> T.GaugeField -> T.System -> Regime -> Prop
  conventionalTermsDoNotGenerateMassAt :
    T.GaugeField -> T.Approximation -> T.System -> Regime -> Prop
  gaugeFieldPoleShiftCalculatedAt :
    T.Polarization -> T.GaugeField -> T.Mass -> T.System -> Regime -> Prop
  massFromCouplingAndVacuumOrderCalculatedAt :
    T.Mass -> T.Coupling -> T.OrderParameter -> T.System -> Regime -> Prop
  gaugeInvarianceMaintainedWithGeneratedMassAt :
    T.Polarization -> T.GaugeField -> T.Mass -> T.System -> Regime -> Prop

  generatorRotatesVacuumAt :
    T.Generator -> T.Vacuum -> T.OrderParameter -> T.System -> Regime -> Prop
  generatorStabilizesVacuumAt :
    T.Generator -> T.Vacuum -> T.System -> Regime -> Prop
  gaugeFieldAssociatedToGeneratorAt :
    T.GaugeField -> T.Generator -> T.SymmetryGroup -> T.System -> Regime -> Prop
  compactGroupPolarizationCalculatedAt :
    T.Polarization -> T.GaugeField -> T.Generator -> T.OrderParameter ->
      T.Approximation -> T.System -> Regime -> Prop
  compactGroupMassCalculatedAt :
    T.Mass -> T.GaugeField -> T.Generator -> T.OrderParameter ->
      T.System -> Regime -> Prop
  compactGroupGaugeInvarianceMaintainedWithMassAt :
    T.SymmetryGroup -> T.GaugeField -> T.Mass -> T.System -> Regime -> Prop
  rotatingGeneratorGaugeFieldMassiveAt :
    T.GaugeField -> T.Generator -> T.Mass -> T.System -> Regime -> Prop
  stabilizingGeneratorGaugeFieldMasslessAt :
    T.GaugeField -> T.Generator -> T.System -> Regime -> Prop

  chiralInvariantModelSelectedAt :
    T.FermionField -> T.GaugeField -> T.GaugeField -> T.System -> Regime -> Prop
  selfConsistentFermionMassSolutionAt :
    T.FermionField -> T.System -> Regime -> Prop
  gaugeInvariantCurrentConstructedAt :
    T.Current -> T.FermionField -> T.System -> Regime -> Prop
  chiralWardIdentitySatisfiedAt :
    T.Identity -> T.Vertex -> T.FermionField -> T.System -> Regime -> Prop
  longitudinalVertexSingularityCalculatedAt :
    T.Vertex -> T.Identity -> T.System -> Regime -> Prop
  pseudovectorPolarizationNonzeroAtZeroMomentumAt :
    T.Polarization -> T.GaugeField -> T.Vertex -> T.System -> Regime -> Prop
  spuriousVectorMassCancelsAt :
    T.GaugeField -> T.Polarization -> T.System -> Regime -> Prop
  pseudovectorMassEstimatedAt :
    T.Mass -> T.Polarization -> T.GaugeField -> T.Approximation -> T.System ->
      Regime -> Prop

  homogeneousGaugeQuantumNormallyCostsNoEnergyAt :
    T.GaugeField -> T.System -> Regime -> Prop
  vacuumSymmetryBrokenWhileLocalGaugeInvarianceMaintainedAt :
    T.Vacuum -> T.SymmetryGroup -> T.System -> Regime -> Prop
  gaugePropagatorConnectsRotatedVacuaAt :
    T.GaugeField -> T.Vacuum -> T.Generator -> T.System -> Regime -> Prop
  rotatedVacuumEffectPersistsAtZeroMomentumAt :
    T.Vacuum -> T.Generator -> T.System -> Regime -> Prop
  generatedMassInterpretedThroughRotatedVacuaAt :
    T.Mass -> T.GaugeField -> T.Vacuum -> T.System -> Regime -> Prop

  calculationIsLowestOrderAt :
    T.Approximation -> T.System -> Regime -> Prop
  arbitraryOrderProofAbsentAt : T.System -> Regime -> Prop
  allOrderValiditySurmisedAt : T.System -> Regime -> Prop
  strongInteractionApplicationHopedAt : T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace Framework

variable {T : EnglertBroutTypes}

/-! ## Assumed phenomenological broken vacuum, journal p. 321 -/

def BrokenVacuumSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
      framework.system .phenomenologicalBrokenVacuum ∧
    framework.compactLieGroupSelectedAt
        framework.compactGroup framework.system
          .phenomenologicalBrokenVacuum ∧
      framework.matterFieldRepresentsGroupAt
          framework.matterField framework.compactGroup framework.system
            .phenomenologicalBrokenVacuum ∧
        framework.localGaugeInvarianceSelectedAt
            framework.compactGroup framework.system
              .phenomenologicalBrokenVacuum

def BrokenVacuumAssessment (framework : Framework T) : Prop :=
  framework.BrokenVacuumSetup ->
    framework.degenerateVacuumSelectedAt
        framework.vacuum framework.compactGroup framework.system
          .phenomenologicalBrokenVacuum ∧
      framework.nonzeroVacuumOrderAt
          framework.vacuumOrder framework.vacuum framework.matterField
            framework.system .phenomenologicalBrokenVacuum ∧
        framework.symmetryBreakingMechanismAssumedAt
            framework.system .phenomenologicalBrokenVacuum ∧
          framework.phenomenologicalMechanismUnspecifiedAt
            framework.system .phenomenologicalBrokenVacuum

def EstablishedBrokenVacuum (framework : Framework T) : Prop :=
  framework.BrokenVacuumSetup ∧
    framework.BrokenVacuumAssessment ∧
      framework.degenerateVacuumSelectedAt
          framework.vacuum framework.compactGroup framework.system
            .phenomenologicalBrokenVacuum ∧
        framework.nonzeroVacuumOrderAt
            framework.vacuumOrder framework.vacuum framework.matterField
              framework.system .phenomenologicalBrokenVacuum ∧
          framework.symmetryBreakingMechanismAssumedAt
              framework.system .phenomenologicalBrokenVacuum ∧
            framework.phenomenologicalMechanismUnspecifiedAt
              framework.system .phenomenologicalBrokenVacuum

theorem assumed_mechanism_selects_degenerate_broken_vacuum
    (framework : Framework T)
    (setup : framework.BrokenVacuumSetup)
    (assessment : framework.BrokenVacuumAssessment) :
    framework.EstablishedBrokenVacuum := by
  rcases assessment setup with
    ⟨vacuum, order, assumed, unspecified⟩
  exact ⟨setup, assessment, vacuum, order, assumed, unspecified⟩

/-! ## Abelian vacuum-polarization mass calculation, pp. 321-322 -/

/--
Journal p. 322, equation (2). For each selected non-null four-momentum, the
broken-vacuum contribution is the printed transverse tensor

`Pi_munu(q) = (2 pi)^4 i e^2
  [g_munu <phi_1>^2 - (q_mu q_nu / q^2) <phi_1>^2]`.

The value of `q^2`, the metric convention, and the loop calculation are
paper-local imported mathematical/physical inputs. The proposition keeps the
displayed complex prefactor and both tensor terms instead of replacing the
calculation by the name "polarization".
-/
def PrintedEquationTwoAbelianPolarizationAt
    (framework : Framework T) : Prop :=
  ∀ momentum : Fin 4 -> Real,
    framework.momentumSquareValueAt momentum ≠ 0 ->
      ∀ mu nu : Fin 4,
        framework.polarizationComponentValueAt
            framework.brokenPolarization momentum mu nu =
          (((2 * Real.pi) ^ 4 : Real) : Complex) *
            Complex.I *
              (framework.couplingValueAt framework.gaugeCoupling :
                Complex) ^ 2 *
                ((framework.metricComponentValueAt mu nu : Complex) *
                    (framework.vacuumOrderValueAt framework.vacuumOrder :
                      Complex) ^ 2 -
                  ((momentum mu : Complex) * (momentum nu : Complex) /
                      (framework.momentumSquareValueAt momentum :
                        Complex)) *
                    (framework.vacuumOrderValueAt framework.vacuumOrder :
                      Complex) ^ 2)

/--
Journal p. 322, equation (3): the Abelian gauge-vector pole mass obeys
`mu^2 = e^2 <phi_1>^2`.
-/
def PrintedEquationThreeAbelianMassAt
    (framework : Framework T) : Prop :=
  framework.massSquareValueAt framework.abelianGeneratedMass =
    framework.couplingValueAt framework.gaugeCoupling ^ 2 *
      framework.vacuumOrderValueAt framework.vacuumOrder ^ 2

def PrintedAbelianGaugeMassFormulaeAt
    (framework : Framework T) : Prop :=
  framework.PrintedEquationTwoAbelianPolarizationAt ∧
    framework.PrintedEquationThreeAbelianMassAt

def AbelianMassLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .abelianLowestOrder ∧
    framework.abelianSubgroupSelectedAt
        framework.compactGroup framework.brokenGenerator framework.system
          .abelianLowestOrder ∧
      framework.gaugeFieldCoupledToCurrentAt
          framework.massiveGaugeField framework.brokenCurrent
            framework.gaugeCoupling framework.system .abelianLowestOrder ∧
        framework.orthogonalModePropagatorHasZeroMomentumPoleAt
          framework.orthogonalPropagator framework.orthogonalMode
            framework.system .abelianLowestOrder

def AbelianMassSetup (framework : Framework T) : Prop :=
  framework.EstablishedBrokenVacuum ∧
    framework.AbelianMassLocalSetup

def AbelianPolarizationCalculation (framework : Framework T) : Prop :=
  framework.AbelianMassSetup ->
    framework.brokenVacuumPolarizationCalculatedAt
        framework.brokenPolarization framework.massiveGaugeField
          framework.orthogonalPropagator framework.vacuumOrder
            framework.gaugeCoupling framework.lowestOrder framework.system
              .abelianLowestOrder ∧
      framework.PrintedAbelianGaugeMassFormulaeAt ∧
        framework.polarizationTransverseAt
            framework.brokenPolarization framework.massiveGaugeField
              framework.system .abelianLowestOrder ∧
          framework.conventionalTermsDoNotGenerateMassAt
              framework.massiveGaugeField framework.lowestOrder
                framework.system .abelianLowestOrder ∧
            framework.gaugeFieldPoleShiftCalculatedAt
                framework.brokenPolarization framework.massiveGaugeField
                  framework.abelianGeneratedMass framework.system
                    .abelianLowestOrder ∧
              framework.massFromCouplingAndVacuumOrderCalculatedAt
                  framework.abelianGeneratedMass framework.gaugeCoupling
                    framework.vacuumOrder framework.system
                      .abelianLowestOrder ∧
                framework.gaugeInvarianceMaintainedWithGeneratedMassAt
                  framework.brokenPolarization framework.massiveGaugeField
                    framework.abelianGeneratedMass framework.system
                      .abelianLowestOrder

def EstablishedAbelianMassGeneration (framework : Framework T) : Prop :=
  framework.AbelianMassSetup ∧
    framework.AbelianPolarizationCalculation ∧
      framework.brokenVacuumPolarizationCalculatedAt
          framework.brokenPolarization framework.massiveGaugeField
            framework.orthogonalPropagator framework.vacuumOrder
              framework.gaugeCoupling framework.lowestOrder framework.system
                .abelianLowestOrder ∧
        framework.PrintedAbelianGaugeMassFormulaeAt ∧
          framework.polarizationTransverseAt
              framework.brokenPolarization framework.massiveGaugeField
                framework.system .abelianLowestOrder ∧
            framework.conventionalTermsDoNotGenerateMassAt
                framework.massiveGaugeField framework.lowestOrder
                  framework.system .abelianLowestOrder ∧
              framework.gaugeFieldPoleShiftCalculatedAt
                  framework.brokenPolarization framework.massiveGaugeField
                    framework.abelianGeneratedMass framework.system
                      .abelianLowestOrder ∧
                framework.massFromCouplingAndVacuumOrderCalculatedAt
                    framework.abelianGeneratedMass framework.gaugeCoupling
                      framework.vacuumOrder framework.system
                        .abelianLowestOrder ∧
                  framework.gaugeInvarianceMaintainedWithGeneratedMassAt
                    framework.brokenPolarization framework.massiveGaugeField
                      framework.abelianGeneratedMass framework.system
                        .abelianLowestOrder

theorem transverse_broken_vacuum_polarization_generates_abelian_mass
    (framework : Framework T)
    (setup : framework.AbelianMassSetup)
    (calculation : framework.AbelianPolarizationCalculation) :
    framework.EstablishedAbelianMassGeneration := by
  rcases calculation setup with
    ⟨polarization, formulae, transverse, conventional, poleShift, mass,
      invariant⟩
  exact
    ⟨setup, calculation, polarization, formulae, transverse, conventional,
      poleShift, mass, invariant⟩

theorem established_abelian_mass_retains_printed_equations_two_and_three
    (framework : Framework T)
    (result : framework.EstablishedAbelianMassGeneration) :
    framework.PrintedAbelianGaugeMassFormulaeAt := by
  rcases result with
    ⟨_setup, _calculation, _polarization, formulae, _transverse,
      _conventional, _poleShift, _mass, _invariant⟩
  exact formulae

/-! ## Compact-group selection rule, journal p. 322 -/

/--
Journal p. 322, the displayed compact-group polarization immediately before
equation (6):

`Pi^a_munu(q) = -i (2 pi)^4 lambda^2
  <phi|T_a T_a|phi> [g_munu - q_mu q_nu/q^2]`.

The generator-square vacuum expectation is retained as its own physical
readout. In particular it is not silently identified with the preceding
Abelian order parameter.
-/
def PrintedCompactPolarizationFormulaAt
    (framework : Framework T) : Prop :=
  ∀ momentum : Fin 4 -> Real,
    framework.momentumSquareValueAt momentum ≠ 0 ->
      ∀ mu nu : Fin 4,
        framework.compactPolarizationComponentValueAt
            framework.brokenPolarization framework.brokenGenerator
              momentum mu nu =
          -Complex.I *
            (((2 * Real.pi) ^ 4 : Real) : Complex) *
              (framework.couplingValueAt framework.gaugeCoupling :
                Complex) ^ 2 *
                (framework.vacuumGeneratorSquareExpectationValueAt
                    framework.vacuum framework.brokenGenerator :
                  Complex) *
                  ((framework.metricComponentValueAt mu nu : Complex) -
                    (momentum mu : Complex) * (momentum nu : Complex) /
                      (framework.momentumSquareValueAt momentum : Complex))

/--
Journal p. 322, equation (6):
`mu_a^2 = -<phi|T_a T_a|phi>`.
-/
def PrintedEquationSixCompactMassAt
    (framework : Framework T) : Prop :=
  framework.massSquareValueAt framework.generatedMass =
    -framework.vacuumGeneratorSquareExpectationValueAt
      framework.vacuum framework.brokenGenerator

def PrintedCompactGaugeMassFormulaeAt
    (framework : Framework T) : Prop :=
  framework.PrintedCompactPolarizationFormulaAt ∧
    framework.PrintedEquationSixCompactMassAt

/--
On journal p. 322 the mass formula separates generators that rotate the vacuum
from generators that stabilize it, and therefore separates their massive and
massless associated gauge fields.
-/
def DistinctCompactGaugeDirections (framework : Framework T) : Prop :=
  framework.brokenGenerator ≠ framework.stabilizingGenerator ∧
    framework.massiveGaugeField ≠ framework.masslessGaugeField

def CompactGroupMassLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .compactGroupLowestOrder ∧
    framework.generatorRotatesVacuumAt
        framework.brokenGenerator framework.vacuum framework.vacuumOrder
          framework.system .compactGroupLowestOrder ∧
      framework.generatorStabilizesVacuumAt
          framework.stabilizingGenerator framework.vacuum framework.system
            .compactGroupLowestOrder ∧
        framework.gaugeFieldAssociatedToGeneratorAt
            framework.massiveGaugeField framework.brokenGenerator
              framework.compactGroup framework.system
                .compactGroupLowestOrder ∧
          framework.gaugeFieldAssociatedToGeneratorAt
            framework.masslessGaugeField framework.stabilizingGenerator
              framework.compactGroup framework.system
                .compactGroupLowestOrder ∧
            framework.DistinctCompactGaugeDirections

def CompactGroupMassSetup (framework : Framework T) : Prop :=
  framework.EstablishedBrokenVacuum ∧
    framework.CompactGroupMassLocalSetup

/--
The compact-group formula is a new mass-matrix calculation, not an
identification with the preceding one-parameter Abelian mass. For a selected
generator that rotates the vacuum, the calculated compact-group mass gives
the corresponding massive gauge direction.
-/
def CompactGroupMassiveDirectionBridge (framework : Framework T) : Prop :=
  framework.compactGroupMassCalculatedAt
      framework.generatedMass framework.massiveGaugeField
        framework.brokenGenerator framework.vacuumOrder framework.system
          .compactGroupLowestOrder ->
    framework.rotatingGeneratorGaugeFieldMassiveAt
      framework.massiveGaugeField framework.brokenGenerator
        framework.generatedMass framework.system .compactGroupLowestOrder

def CompactGroupMassCalculation (framework : Framework T) : Prop :=
  framework.CompactGroupMassSetup ->
    framework.compactGroupPolarizationCalculatedAt
        framework.brokenPolarization framework.massiveGaugeField
          framework.brokenGenerator framework.vacuumOrder
            framework.lowestOrder framework.system .compactGroupLowestOrder ∧
      framework.PrintedCompactGaugeMassFormulaeAt ∧
        framework.compactGroupMassCalculatedAt
            framework.generatedMass framework.massiveGaugeField
              framework.brokenGenerator framework.vacuumOrder framework.system
                .compactGroupLowestOrder ∧
          framework.compactGroupGaugeInvarianceMaintainedWithMassAt
              framework.compactGroup framework.massiveGaugeField
                framework.generatedMass framework.system
                  .compactGroupLowestOrder ∧
            framework.CompactGroupMassiveDirectionBridge ∧
              framework.stabilizingGeneratorGaugeFieldMasslessAt
                framework.masslessGaugeField framework.stabilizingGenerator
                  framework.system .compactGroupLowestOrder

def EstablishedCompactGroupMassSelection (framework : Framework T) : Prop :=
  framework.CompactGroupMassSetup ∧
    framework.CompactGroupMassCalculation ∧
      framework.compactGroupPolarizationCalculatedAt
          framework.brokenPolarization framework.massiveGaugeField
            framework.brokenGenerator framework.vacuumOrder
              framework.lowestOrder framework.system
                .compactGroupLowestOrder ∧
        framework.PrintedCompactGaugeMassFormulaeAt ∧
          framework.compactGroupMassCalculatedAt
              framework.generatedMass framework.massiveGaugeField
                framework.brokenGenerator framework.vacuumOrder
                  framework.system .compactGroupLowestOrder ∧
            framework.compactGroupGaugeInvarianceMaintainedWithMassAt
                framework.compactGroup framework.massiveGaugeField
                  framework.generatedMass framework.system
                    .compactGroupLowestOrder ∧
              framework.CompactGroupMassiveDirectionBridge ∧
                framework.rotatingGeneratorGaugeFieldMassiveAt
                    framework.massiveGaugeField framework.brokenGenerator
                      framework.generatedMass framework.system
                        .compactGroupLowestOrder ∧
                  framework.stabilizingGeneratorGaugeFieldMasslessAt
                    framework.masslessGaugeField
                      framework.stabilizingGenerator framework.system
                        .compactGroupLowestOrder

theorem only_gauge_fields_for_generators_rotating_vacuum_acquire_mass
    (framework : Framework T)
    (setup : framework.CompactGroupMassSetup)
    (calculation : framework.CompactGroupMassCalculation) :
    framework.EstablishedCompactGroupMassSelection := by
  rcases calculation setup with
    ⟨polarization, formulae, mass, invariant, bridge, massless⟩
  exact
    ⟨setup, calculation, polarization, formulae, mass, invariant, bridge,
      bridge mass, massless⟩

theorem established_compact_selection_retains_printed_polarization_and_equation_six
    (framework : Framework T)
    (result : framework.EstablishedCompactGroupMassSelection) :
    framework.PrintedCompactGaugeMassFormulaeAt := by
  rcases result with
    ⟨_setup, _calculation, _polarization, formulae, _mass, _invariant,
      _bridge, _massive, _massless⟩
  exact formulae

/-! ## Chiral fermion and pseudovector example, pp. 322-323 -/

def ChiralModelLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .chiralSelfConsistent ∧
    framework.chiralInvariantModelSelectedAt
        framework.fermion framework.vectorGaugeField
          framework.pseudovectorGaugeField framework.system
            .chiralSelfConsistent ∧
      framework.selfConsistentFermionMassSolutionAt
          framework.fermion framework.system .chiralSelfConsistent ∧
        framework.gaugeInvariantCurrentConstructedAt
          framework.brokenCurrent framework.fermion framework.system
            .chiralSelfConsistent

def ChiralModelSetup (framework : Framework T) : Prop :=
  framework.ChiralModelLocalSetup

def ChiralWardCalculation (framework : Framework T) : Prop :=
  framework.ChiralModelSetup ->
    framework.chiralWardIdentitySatisfiedAt
        framework.chiralWardIdentity framework.longitudinalVertex
          framework.fermion framework.system .chiralSelfConsistent ∧
      framework.longitudinalVertexSingularityCalculatedAt
          framework.longitudinalVertex framework.chiralWardIdentity
            framework.system .chiralSelfConsistent ∧
        framework.pseudovectorPolarizationNonzeroAtZeroMomentumAt
            framework.pseudovectorPolarization
              framework.pseudovectorGaugeField framework.longitudinalVertex
                framework.system .chiralSelfConsistent ∧
          framework.spuriousVectorMassCancelsAt
              framework.vectorGaugeField framework.pseudovectorPolarization
                framework.system .chiralSelfConsistent ∧
            framework.pseudovectorMassEstimatedAt
              framework.pseudovectorMass framework.pseudovectorPolarization
                framework.pseudovectorGaugeField framework.lowestOrder
                  framework.system .chiralSelfConsistent

def EstablishedChiralPseudovectorMass (framework : Framework T) : Prop :=
  framework.ChiralModelSetup ∧
    framework.ChiralWardCalculation ∧
      framework.chiralWardIdentitySatisfiedAt
          framework.chiralWardIdentity framework.longitudinalVertex
            framework.fermion framework.system .chiralSelfConsistent ∧
        framework.longitudinalVertexSingularityCalculatedAt
            framework.longitudinalVertex framework.chiralWardIdentity
              framework.system .chiralSelfConsistent ∧
          framework.pseudovectorPolarizationNonzeroAtZeroMomentumAt
              framework.pseudovectorPolarization
                framework.pseudovectorGaugeField framework.longitudinalVertex
                  framework.system .chiralSelfConsistent ∧
            framework.spuriousVectorMassCancelsAt
                framework.vectorGaugeField framework.pseudovectorPolarization
                  framework.system .chiralSelfConsistent ∧
              framework.pseudovectorMassEstimatedAt
                framework.pseudovectorMass framework.pseudovectorPolarization
                  framework.pseudovectorGaugeField framework.lowestOrder
                    framework.system .chiralSelfConsistent

theorem ward_identity_singularity_generates_pseudovector_not_spurious_vector_mass
    (framework : Framework T)
    (setup : framework.ChiralModelSetup)
    (calculation : framework.ChiralWardCalculation) :
    framework.EstablishedChiralPseudovectorMass := by
  rcases calculation setup with
    ⟨ward, singularity, polarization, vectorCancellation, mass⟩
  exact
    ⟨setup, calculation, ward, singularity, polarization,
      vectorCancellation, mass⟩

/-! ## Rotated-vacuum interpretation, journal p. 323 -/

def RotatedVacuumInterpretationLocalSetup
    (framework : Framework T) : Prop :=
  framework.validity.validAt
    framework.system .zeroMomentumInterpretation

def RotatedVacuumInterpretationSetup (framework : Framework T) : Prop :=
  framework.EstablishedCompactGroupMassSelection ∧
    framework.RotatedVacuumInterpretationLocalSetup

def RotatedVacuumInterpretationBridge (framework : Framework T) : Prop :=
  framework.RotatedVacuumInterpretationSetup ->
    framework.homogeneousGaugeQuantumNormallyCostsNoEnergyAt
        framework.masslessGaugeField framework.system
          .zeroMomentumInterpretation ∧
      framework.vacuumSymmetryBrokenWhileLocalGaugeInvarianceMaintainedAt
          framework.vacuum framework.compactGroup framework.system
            .zeroMomentumInterpretation ∧
        framework.gaugePropagatorConnectsRotatedVacuaAt
            framework.massiveGaugeField framework.vacuum
              framework.brokenGenerator framework.system
                .zeroMomentumInterpretation ∧
          framework.rotatedVacuumEffectPersistsAtZeroMomentumAt
              framework.vacuum framework.brokenGenerator framework.system
                .zeroMomentumInterpretation ∧
            framework.generatedMassInterpretedThroughRotatedVacuaAt
              framework.generatedMass framework.massiveGaugeField
                framework.vacuum framework.system .zeroMomentumInterpretation

def EstablishedRotatedVacuumInterpretation (framework : Framework T) : Prop :=
  framework.RotatedVacuumInterpretationSetup ∧
    framework.RotatedVacuumInterpretationBridge ∧
      framework.homogeneousGaugeQuantumNormallyCostsNoEnergyAt
          framework.masslessGaugeField framework.system
            .zeroMomentumInterpretation ∧
        framework.vacuumSymmetryBrokenWhileLocalGaugeInvarianceMaintainedAt
            framework.vacuum framework.compactGroup framework.system
              .zeroMomentumInterpretation ∧
          framework.gaugePropagatorConnectsRotatedVacuaAt
              framework.massiveGaugeField framework.vacuum
                framework.brokenGenerator framework.system
                  .zeroMomentumInterpretation ∧
            framework.rotatedVacuumEffectPersistsAtZeroMomentumAt
                framework.vacuum framework.brokenGenerator framework.system
                  .zeroMomentumInterpretation ∧
              framework.generatedMassInterpretedThroughRotatedVacuaAt
                framework.generatedMass framework.massiveGaugeField
                  framework.vacuum framework.system
                    .zeroMomentumInterpretation

theorem rotated_vacuum_intermediate_states_explain_zero_momentum_mass_effect
    (framework : Framework T)
    (setup : framework.RotatedVacuumInterpretationSetup)
    (bridge : framework.RotatedVacuumInterpretationBridge) :
    framework.EstablishedRotatedVacuumInterpretation := by
  rcases bridge setup with
    ⟨ordinary, brokenInvariant, connects, persists, interpretation⟩
  exact
    ⟨setup, bridge, ordinary, brokenInvariant, connects, persists,
      interpretation⟩

/-! ## Perturbative and phenomenological scope, pp. 321-323 -/

def ScopeAssessmentSetup (framework : Framework T) : Prop :=
  framework.EstablishedAbelianMassGeneration ∧
    framework.EstablishedCompactGroupMassSelection ∧
      framework.EstablishedChiralPseudovectorMass ∧
        framework.EstablishedRotatedVacuumInterpretation

def ScopeAssessmentCalculation (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ->
    framework.calculationIsLowestOrderAt
        framework.lowestOrder framework.system .abelianLowestOrder ∧
      framework.arbitraryOrderProofAbsentAt framework.system .allOrderScope ∧
        framework.allOrderValiditySurmisedAt framework.system .allOrderScope ∧
          framework.strongInteractionApplicationHopedAt
            framework.system .allOrderScope

def EstablishedScopeAssessment (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ∧
    framework.ScopeAssessmentCalculation ∧
      framework.calculationIsLowestOrderAt
          framework.lowestOrder framework.system .abelianLowestOrder ∧
        framework.arbitraryOrderProofAbsentAt
            framework.system .allOrderScope ∧
          framework.allOrderValiditySurmisedAt
              framework.system .allOrderScope ∧
            framework.strongInteractionApplicationHopedAt
              framework.system .allOrderScope

theorem lowest_order_result_retains_absent_all_order_proof_and_hoped_application
    (framework : Framework T)
    (setup : framework.ScopeAssessmentSetup)
    (calculation : framework.ScopeAssessmentCalculation) :
    framework.EstablishedScopeAssessment := by
  rcases calculation setup with ⟨lowest, absent, surmised, hoped⟩
  exact ⟨setup, calculation, lowest, absent, surmised, hoped⟩

def CompleteResult (framework : Framework T) : Prop :=
  framework.EstablishedBrokenVacuum ∧
    framework.EstablishedAbelianMassGeneration ∧
      framework.EstablishedCompactGroupMassSelection ∧
        framework.EstablishedChiralPseudovectorMass ∧
          framework.EstablishedRotatedVacuumInterpretation ∧
            framework.EstablishedScopeAssessment

theorem complete_englert_brout_1964_logic
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenVacuum)
    (abelian : framework.EstablishedAbelianMassGeneration)
    (compact : framework.EstablishedCompactGroupMassSelection)
    (chiral : framework.EstablishedChiralPseudovectorMass)
    (interpretation : framework.EstablishedRotatedVacuumInterpretation)
    (scope : framework.EstablishedScopeAssessment) :
    framework.CompleteResult :=
  ⟨vacuum, abelian, compact, chiral, interpretation, scope⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesSystem .brokenGaugeFieldTheory framework.system ∧
    framework.systemRepresentsWorld
      framework.system .selectedGaugeMatterSystem

def GroundedCompleteResult (framework : Framework T) : Prop :=
  framework.CompleteResult ∧ framework.TheoryModelGrounding

theorem complete_logic_and_grounding_establish_grounded_result
    (framework : Framework T)
    (result : framework.CompleteResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteResult :=
  ⟨result, grounding⟩

/-! ## Shared gauge-field mass-generation realization -/

def selectedGaugeFieldMassGenerationContext
    (framework : Framework T) :
    GaugeFieldMassGenerationContext T.System T.SymmetryGroup T.Generator
      T.Vacuum T.OrderParameter T.GaugeField T.MatterField T.Mass Regime where
  selectedSystem := framework.system
  selectedSymmetryGroup := framework.compactGroup
  selectedBrokenGenerator := framework.brokenGenerator
  selectedResidualGenerator := framework.stabilizingGenerator
  selectedVacuum := framework.vacuum
  selectedVacuumOrder := framework.vacuumOrder
  selectedMassiveGaugeField := framework.massiveGaugeField
  selectedResidualGaugeField := framework.masslessGaugeField
  selectedLongitudinalModeSource := framework.orthogonalMode
  selectedGeneratedMass := framework.generatedMass
  selectedRegime := .compactGroupLowestOrder
  validAt := fun system regime =>
    system = framework.system ∧ regime = .compactGroupLowestOrder ∧
      framework.validity.validAt system regime
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .compactGroupLowestOrder ∧
      framework.compactLieGroupSelectedAt
        framework.compactGroup system .phenomenologicalBrokenVacuum
  localGaugeInvariantAt := fun group system regime =>
    group = framework.compactGroup ∧ system = framework.system ∧
      regime = .compactGroupLowestOrder ∧
        framework.localGaugeInvarianceSelectedAt
          group system .phenomenologicalBrokenVacuum
  brokenVacuumSelectedAt := fun vacuum group system regime =>
    vacuum = framework.vacuum ∧ group = framework.compactGroup ∧
      system = framework.system ∧ regime = .compactGroupLowestOrder ∧
        framework.degenerateVacuumSelectedAt
          vacuum group system .phenomenologicalBrokenVacuum
  nonzeroOrderAt := fun order vacuum system regime =>
    order = framework.vacuumOrder ∧ vacuum = framework.vacuum ∧
      system = framework.system ∧ regime = .compactGroupLowestOrder ∧
        framework.nonzeroVacuumOrderAt
          order vacuum framework.matterField system
            .phenomenologicalBrokenVacuum
  brokenGeneratorRotatesVacuumAt := fun generator vacuum order system regime =>
    generator = framework.brokenGenerator ∧ vacuum = framework.vacuum ∧
      order = framework.vacuumOrder ∧ system = framework.system ∧
        regime = .compactGroupLowestOrder ∧
          framework.generatorRotatesVacuumAt
            generator vacuum order system .compactGroupLowestOrder
  residualGeneratorStabilizesVacuumAt := fun generator vacuum system regime =>
    generator = framework.stabilizingGenerator ∧ vacuum = framework.vacuum ∧
      system = framework.system ∧ regime = .compactGroupLowestOrder ∧
        framework.generatorStabilizesVacuumAt
          generator vacuum system .compactGroupLowestOrder
  gaugeFieldAssociatedToGeneratorAt := fun field generator group system regime =>
    group = framework.compactGroup ∧ system = framework.system ∧
      regime = .compactGroupLowestOrder ∧
        framework.gaugeFieldAssociatedToGeneratorAt
          field generator group system .compactGroupLowestOrder
  massGenerationCalculatedAt := fun mass field order system regime =>
    mass = framework.generatedMass ∧ field = framework.massiveGaugeField ∧
      order = framework.vacuumOrder ∧ system = framework.system ∧
        regime = .compactGroupLowestOrder ∧
          framework.compactGroupMassCalculatedAt
            mass field framework.brokenGenerator order system
              .compactGroupLowestOrder
  gaugeInvarianceMaintainedAt := fun group field mass system regime =>
    group = framework.compactGroup ∧ field = framework.massiveGaugeField ∧
      mass = framework.generatedMass ∧ system = framework.system ∧
        regime = .compactGroupLowestOrder ∧
          framework.compactGroupGaugeInvarianceMaintainedWithMassAt
            group field mass system .compactGroupLowestOrder
  brokenDirectionGaugeFieldMassiveAt :=
    fun field generator mass system regime =>
      field = framework.massiveGaugeField ∧
        generator = framework.brokenGenerator ∧
          mass = framework.generatedMass ∧ system = framework.system ∧
            regime = .compactGroupLowestOrder ∧
              framework.rotatingGeneratorGaugeFieldMassiveAt
                field generator mass system .compactGroupLowestOrder
  residualDirectionGaugeFieldMasslessAt :=
    fun field generator system regime =>
      field = framework.masslessGaugeField ∧
        generator = framework.stabilizingGenerator ∧
          system = framework.system ∧ regime = .compactGroupLowestOrder ∧
            framework.stabilizingGeneratorGaugeFieldMasslessAt
              field generator system .compactGroupLowestOrder
  brokenVacuumModeSuppliesLongitudinalResponseAt :=
    fun mode field generator system regime =>
      mode = framework.orthogonalMode ∧ field = framework.massiveGaugeField ∧
        generator = framework.brokenGenerator ∧ system = framework.system ∧
          regime = .compactGroupLowestOrder ∧
            framework.orthogonalModePropagatorHasZeroMomentumPoleAt
                framework.orthogonalPropagator mode system
                  .abelianLowestOrder ∧
              framework.generatedMassInterpretedThroughRotatedVacuaAt
                framework.generatedMass field framework.vacuum system
                  .zeroMomentumInterpretation
  scopeQualifiedAt := fun system regime =>
    system = framework.system ∧ regime = .compactGroupLowestOrder ∧
      framework.calculationIsLowestOrderAt
          framework.lowestOrder system .abelianLowestOrder ∧
        framework.arbitraryOrderProofAbsentAt system .allOrderScope ∧
          framework.allOrderValiditySurmisedAt system .allOrderScope ∧
            framework.strongInteractionApplicationHopedAt
              system .allOrderScope

def selectedGaugeFieldMassGenerationModel
    (framework : Framework T) :
    GaugeFieldMassGenerationModel T.System T.SymmetryGroup T.Generator
      T.Vacuum T.OrderParameter T.GaugeField T.MatterField T.Mass Regime :=
  framework.selectedGaugeFieldMassGenerationContext.selectedModel

theorem gauge_mass_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.SelectedGaugeMassSemanticsAt
        framework.selectedGaugeFieldMassGenerationModel :=
  rfl

/--
The raw paper-local inputs constituting Englert-Brout's gauge-mass derivation.
The chiral calculation remains present because their final lowest-order scope
assessment explicitly consumes it; no shared established endpoint is stored.
-/
def EnglertBroutGaugeMassDerivationObtains
    (framework : Framework T) : EnglertBroutGaugeMassDerivation -> Prop
  | .lowestOrderPolarizationCompactSelectionRotatedVacuaAndQualifiedScope =>
      framework.BrokenVacuumSetup ∧
        framework.BrokenVacuumAssessment ∧
          framework.AbelianMassLocalSetup ∧
            framework.AbelianPolarizationCalculation ∧
              framework.CompactGroupMassLocalSetup ∧
                framework.CompactGroupMassCalculation ∧
                  framework.ChiralModelLocalSetup ∧
                    framework.ChiralWardCalculation ∧
                      framework.RotatedVacuumInterpretationLocalSetup ∧
                        framework.RotatedVacuumInterpretationBridge ∧
                          framework.ScopeAssessmentCalculation

def selectedGaugeFieldMassGenerationInterpretation
    (framework : Framework T) :
    GaugeFieldMassGenerationInterpretation Theory World T.System
      T.SymmetryGroup T.Generator T.Vacuum T.OrderParameter T.GaugeField
        T.MatterField T.Mass Regime where
  theoryUsesGaugeMassModel := fun theory model =>
    theory = .brokenGaugeFieldTheory ∧
      framework.theoryUsesSystem theory model.system
  gaugeMassModelRepresentsWorld := fun model world =>
    world = .selectedGaugeMatterSystem ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .brokenGaugeFieldTheory ∧
      (framework.selectedGaugeFieldMassGenerationContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedGaugeMatterSystem ∧
      (framework.selectedGaugeFieldMassGenerationContext
        |>.SharedClaimHoldsAt model claim)

/--
The shared setup retains exactly the compact-group premises needed to replay
the paper-local group calculation, including distinct broken and residual
directions. The compact formula generalizes the same selected broken vacuum;
it does not consume the preceding one-parameter Abelian mass result.
-/
theorem shared_gauge_mass_setup_recovers_compact_group_setup
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenVacuum)
    (sharedSetup :
      framework.selectedGaugeFieldMassGenerationContext
        |>.GaugeMassSetupAt
          framework.selectedGaugeFieldMassGenerationModel) :
    framework.CompactGroupMassSetup := by
  rcases sharedSetup with
    ⟨valid, _selected, _localGauge, _brokenVacuum, _nonzeroOrder,
      rotates, stabilizes, massiveAssociated, residualAssociated,
      distinctGenerators, distinctGaugeFields⟩
  rcases valid with ⟨_system, _regime, validCompact⟩
  rcases rotates with
    ⟨_generator, _vacuum, _order, _system, _regime, rotates⟩
  rcases stabilizes with
    ⟨_generator, _vacuum, _system, _regime, stabilizes⟩
  rcases massiveAssociated with
    ⟨_group, _system, _regime, massiveAssociated⟩
  rcases residualAssociated with
    ⟨_group, _system, _regime, residualAssociated⟩
  exact
    ⟨vacuum, validCompact, rotates, stabilizes, massiveAssociated,
      residualAssociated, distinctGenerators, distinctGaugeFields⟩

theorem englert_brout_routes_make_shared_gauge_mass_route_applicable
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenVacuum)
    (abelian : framework.EstablishedAbelianMassGeneration)
    (compact : framework.EstablishedCompactGroupMassSelection)
    (interpretation : framework.EstablishedRotatedVacuumInterpretation)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.GaugeFieldMassGenerationRouteApplicableAt
        framework.selectedGaugeFieldMassGenerationModel := by
  have vacuumResult := vacuum
  have abelianResult := abelian
  have interpretationResult := interpretation
  rcases vacuum with
    ⟨vacuumSetup, _vacuumAssessment, degenerate, nonzero, _assumed,
      _unspecified⟩
  rcases vacuumSetup with
    ⟨_validBroken, compactSelected, _representation, localGauge⟩
  rcases abelian with
    ⟨abelianSetup, _abelianCalculation, _polarization, _abelianFormulae,
      _transverse, _conventional, _abelianPoleShift, _abelianMass,
      _abelianInvariant⟩
  rcases abelianSetup with
    ⟨_vacuumAgain, _validAbelian, _abelianGroup, _coupled, zeroPole⟩
  rcases compact with
    ⟨compactSetup, compactCalculation, _compactPolarization,
      _compactFormulae, _compactMass, _compactInvariant, _massBridge,
      _massive, _massless⟩
  rcases compactSetup with
    ⟨_vacuumAgain, validCompact, rotates, stabilizes, massiveAssociated,
      residualAssociated, distinctDirections⟩
  rcases interpretation with
    ⟨_interpretationSetup, _interpretationBridge, _ordinary,
      _brokenInvariant, _connects, _persists, massInterpreted⟩
  rcases scope with
    ⟨scopeSetup, scopeCalculation, _lowest, _absent, _surmised, _hoped⟩
  rcases scopeSetup with
    ⟨_scopeAbelian, _scopeCompact, chiral, _scopeInterpretation⟩
  have sharedSetup :
      framework.selectedGaugeFieldMassGenerationContext
        |>.GaugeMassSetupAt
          framework.selectedGaugeFieldMassGenerationModel :=
    ⟨⟨rfl, rfl, validCompact⟩,
      ⟨rfl, rfl, compactSelected⟩,
      ⟨rfl, rfl, rfl, localGauge⟩,
      ⟨rfl, rfl, rfl, rfl, degenerate⟩,
      ⟨rfl, rfl, rfl, rfl, nonzero⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rotates⟩,
      ⟨rfl, rfl, rfl, rfl, stabilizes⟩,
      ⟨rfl, rfl, rfl, massiveAssociated⟩,
      ⟨rfl, rfl, rfl, residualAssociated⟩,
      distinctDirections.1, distinctDirections.2⟩
  have massRoute :
      framework.selectedGaugeFieldMassGenerationContext
        |>.MassGenerationCalculationAt
          framework.selectedGaugeFieldMassGenerationModel := by
    intro setup
    have compactSetupFromShared :=
      framework.shared_gauge_mass_setup_recovers_compact_group_setup
        vacuumResult setup
    rcases compactCalculation compactSetupFromShared with
      ⟨_polarization, _formulae, compactMass, compactInvariant, _bridge,
        _massless⟩
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, compactMass⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, compactInvariant⟩⟩
  have brokenBridge :
      framework.selectedGaugeFieldMassGenerationContext
        |>.BrokenDirectionMassBridgeAt
          framework.selectedGaugeFieldMassGenerationModel := by
    intro setup sharedMass
    have compactSetupFromShared :=
      framework.shared_gauge_mass_setup_recovers_compact_group_setup
        vacuumResult setup
    rcases compactCalculation compactSetupFromShared with
      ⟨_polarization, _formulae, _replayedMass, _invariant, massBridge,
        _massless⟩
    rcases sharedMass with
      ⟨_mass, _field, _order, _system, _regime, compactMass⟩
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, massBridge compactMass⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, zeroPole, massInterpreted⟩⟩
  have residualRoute :
      framework.selectedGaugeFieldMassGenerationContext
        |>.ResidualMasslessnessCalculationAt
          framework.selectedGaugeFieldMassGenerationModel := by
    intro setup
    have compactSetupFromShared :=
      framework.shared_gauge_mass_setup_recovers_compact_group_setup
        vacuumResult setup
    rcases compactCalculation compactSetupFromShared with
      ⟨_polarization, _formulae, _mass, _invariant, _bridge, massless⟩
    exact ⟨rfl, rfl, rfl, rfl, massless⟩
  have scopeRoute :
      framework.selectedGaugeFieldMassGenerationContext
        |>.ScopeAssessmentAt
          framework.selectedGaugeFieldMassGenerationModel := by
    intro setup
    have compactSetupFromShared :=
      framework.shared_gauge_mass_setup_recovers_compact_group_setup
        vacuumResult setup
    have reconstructedCompact :=
      framework.only_gauge_fields_for_generators_rotating_vacuum_acquire_mass
        compactSetupFromShared compactCalculation
    have reconstructedScope : framework.ScopeAssessmentSetup :=
      ⟨abelianResult, reconstructedCompact, chiral, interpretationResult⟩
    rcases scopeCalculation reconstructedScope with
      ⟨lowest, absent, surmised, hoped⟩
    exact ⟨rfl, rfl, lowest, absent, surmised, hoped⟩
  exact
    framework.selectedGaugeFieldMassGenerationContext
      |>.setup_and_calculations_make_gauge_mass_route_applicable
        framework.gauge_mass_model_retains_paper_semantics sharedSetup
          massRoute brokenBridge residualRoute scopeRoute

/--
The source-ordered broken vacuum, polarization, compact selection, chiral,
rotated-vacuum, and scope inputs reconstruct the shared route without
accepting a shared established or nonvacuous endpoint.
-/
theorem englert_brout_source_inputs_make_shared_gauge_mass_route_applicable
    (framework : Framework T)
    (vacuumSetup : framework.BrokenVacuumSetup)
    (vacuumAssessment : framework.BrokenVacuumAssessment)
    (abelianLocalSetup : framework.AbelianMassLocalSetup)
    (abelianCalculation : framework.AbelianPolarizationCalculation)
    (compactLocalSetup : framework.CompactGroupMassLocalSetup)
    (compactCalculation : framework.CompactGroupMassCalculation)
    (chiralLocalSetup : framework.ChiralModelLocalSetup)
    (chiralCalculation : framework.ChiralWardCalculation)
    (rotatedLocalSetup : framework.RotatedVacuumInterpretationLocalSetup)
    (rotatedBridge : framework.RotatedVacuumInterpretationBridge)
    (scopeCalculation : framework.ScopeAssessmentCalculation) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.GaugeFieldMassGenerationRouteApplicableAt
        framework.selectedGaugeFieldMassGenerationModel := by
  have vacuum :=
    framework.assumed_mechanism_selects_degenerate_broken_vacuum
      vacuumSetup vacuumAssessment
  have abelian :=
    framework.transverse_broken_vacuum_polarization_generates_abelian_mass
      ⟨vacuum, abelianLocalSetup⟩ abelianCalculation
  have compact :=
    framework.only_gauge_fields_for_generators_rotating_vacuum_acquire_mass
      ⟨vacuum, compactLocalSetup⟩ compactCalculation
  have chiral :=
    framework.ward_identity_singularity_generates_pseudovector_not_spurious_vector_mass
      chiralLocalSetup chiralCalculation
  have interpretation :=
    framework.rotated_vacuum_intermediate_states_explain_zero_momentum_mass_effect
      ⟨compact, rotatedLocalSetup⟩ rotatedBridge
  have scope :=
    framework.lowest_order_result_retains_absent_all_order_proof_and_hoped_application
      ⟨abelian, compact, chiral, interpretation⟩ scopeCalculation
  exact
    framework.englert_brout_routes_make_shared_gauge_mass_route_applicable
      vacuum abelian compact interpretation scope

/--
The raw Englert-Brout stages realize the shared mechanistic explanation
without accepting any packaged paper or shared terminal result as a premise.
-/
theorem
    englert_brout_source_inputs_realize_mechanistic_gauge_field_mass_generation
    (framework : Framework T)
    (vacuumSetup : framework.BrokenVacuumSetup)
    (vacuumAssessment : framework.BrokenVacuumAssessment)
    (abelianLocalSetup : framework.AbelianMassLocalSetup)
    (abelianCalculation : framework.AbelianPolarizationCalculation)
    (compactLocalSetup : framework.CompactGroupMassLocalSetup)
    (compactCalculation : framework.CompactGroupMassCalculation)
    (chiralLocalSetup : framework.ChiralModelLocalSetup)
    (chiralCalculation : framework.ChiralWardCalculation)
    (rotatedLocalSetup : framework.RotatedVacuumInterpretationLocalSetup)
    (rotatedBridge : framework.RotatedVacuumInterpretationBridge)
    (scopeCalculation : framework.ScopeAssessmentCalculation) :
    framework.selectedGaugeFieldMassGenerationModel
      |>.DirectMechanisticGaugeFieldMassGenerationExplanationAt :=
  framework.selectedGaugeFieldMassGenerationContext
    |>.applicable_route_realizes_mechanistic_gauge_field_mass_generation
      (framework
        |>.englert_brout_source_inputs_make_shared_gauge_mass_route_applicable
          vacuumSetup vacuumAssessment abelianLocalSetup abelianCalculation
            compactLocalSetup compactCalculation chiralLocalSetup
              chiralCalculation rotatedLocalSetup rotatedBridge
                scopeCalculation)

/--
Englert-Brout's lowest-order vacuum-polarization and compact-generator route
realizes a source-sensitive explanation without identifying it with Higgs's
linearized classical field-equation derivation.

Primary-source anchors: journal pp. 321-322 for the broken-vacuum pole and
compact-group mass matrix, and p. 323 for rotated vacua and the absence of an
arbitrary-order proof.
-/
theorem
    englert_brout_source_inputs_realize_source_structural_gauge_field_mass_generation_explanation
    (framework : Framework T)
    (vacuumSetup : framework.BrokenVacuumSetup)
    (vacuumAssessment : framework.BrokenVacuumAssessment)
    (abelianLocalSetup : framework.AbelianMassLocalSetup)
    (abelianCalculation : framework.AbelianPolarizationCalculation)
    (compactLocalSetup : framework.CompactGroupMassLocalSetup)
    (compactCalculation : framework.CompactGroupMassCalculation)
    (chiralLocalSetup : framework.ChiralModelLocalSetup)
    (chiralCalculation : framework.ChiralWardCalculation)
    (rotatedLocalSetup : framework.RotatedVacuumInterpretationLocalSetup)
    (rotatedBridge : framework.RotatedVacuumInterpretationBridge)
    (scopeCalculation : framework.ScopeAssessmentCalculation) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.SourceStructuralGaugeFieldMassGenerationExplanationAt
        framework.selectedGaugeFieldMassGenerationModel
          .lowestOrderPolarizationCompactSelectionRotatedVacuaAndQualifiedScope
            framework.EnglertBroutGaugeMassDerivationObtains := by
  have route :=
    framework.englert_brout_source_inputs_make_shared_gauge_mass_route_applicable
      vacuumSetup vacuumAssessment abelianLocalSetup abelianCalculation
        compactLocalSetup compactCalculation chiralLocalSetup
          chiralCalculation rotatedLocalSetup rotatedBridge scopeCalculation
  exact
    framework.selectedGaugeFieldMassGenerationContext
      |>.source_derivation_and_applicable_route_realize_structural_gauge_field_mass_generation_explanation
        .lowestOrderPolarizationCompactSelectionRotatedVacuaAndQualifiedScope
          framework.EnglertBroutGaugeMassDerivationObtains
            ⟨vacuumSetup, vacuumAssessment, abelianLocalSetup,
              abelianCalculation, compactLocalSetup, compactCalculation,
              chiralLocalSetup, chiralCalculation, rotatedLocalSetup,
              rotatedBridge, scopeCalculation⟩ route

theorem englert_brout_routes_establish_shared_gauge_field_mass_generation
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenVacuum)
    (abelian : framework.EstablishedAbelianMassGeneration)
    (compact : framework.EstablishedCompactGroupMassSelection)
    (interpretation : framework.EstablishedRotatedVacuumInterpretation)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.EstablishedGaugeFieldMassGenerationAt
        framework.selectedGaugeFieldMassGenerationModel :=
  framework.selectedGaugeFieldMassGenerationContext
    |>.applicable_route_establishes_gauge_field_mass_generation
      (framework.englert_brout_routes_make_shared_gauge_mass_route_applicable
        vacuum abelian compact interpretation scope)

theorem englert_brout_routes_establish_nonvacuous_shared_gauge_mass_generation
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenVacuum)
    (abelian : framework.EstablishedAbelianMassGeneration)
    (compact : framework.EstablishedCompactGroupMassSelection)
    (interpretation : framework.EstablishedRotatedVacuumInterpretation)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.NonvacuousGaugeFieldMassGenerationAt
        framework.selectedGaugeFieldMassGenerationModel :=
  framework.selectedGaugeFieldMassGenerationContext
    |>.established_gauge_mass_exhibits_nonvacuous_generation
      (framework
        |>.englert_brout_routes_establish_shared_gauge_field_mass_generation
          vacuum abelian compact interpretation scope)

theorem
    englert_brout_routes_realize_mechanistic_gauge_field_mass_generation
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenVacuum)
    (abelian : framework.EstablishedAbelianMassGeneration)
    (compact : framework.EstablishedCompactGroupMassSelection)
    (interpretation : framework.EstablishedRotatedVacuumInterpretation)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedGaugeFieldMassGenerationModel
      |>.DirectMechanisticGaugeFieldMassGenerationExplanationAt :=
  framework.selectedGaugeFieldMassGenerationContext
    |>.established_gauge_mass_realizes_mechanistic_explanation
      (framework
        |>.englert_brout_routes_establish_shared_gauge_field_mass_generation
          vacuum abelian compact interpretation scope)

theorem gauge_mass_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (setup :
      framework.selectedGaugeFieldMassGenerationContext
        |>.GaugeMassSetupAt
          framework.selectedGaugeFieldMassGenerationModel)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.TheoryModelGroundingAt
        framework.selectedGaugeFieldMassGenerationInterpretation
          .brokenGaugeFieldTheory .selectedGaugeMatterSystem
            framework.selectedGaugeFieldMassGenerationModel := by
  apply
    framework.selectedGaugeFieldMassGenerationContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedGaugeFieldMassGenerationInterpretation
  · exact framework.gauge_mass_model_retains_paper_semantics
  · exact setup
  · exact ⟨rfl, grounding.1⟩
  · exact ⟨rfl, grounding.2⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem englert_brout_routes_establish_grounded_shared_gauge_mass_generation
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenVacuum)
    (abelian : framework.EstablishedAbelianMassGeneration)
    (compact : framework.EstablishedCompactGroupMassSelection)
    (interpretation : framework.EstablishedRotatedVacuumInterpretation)
    (scope : framework.EstablishedScopeAssessment)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.TheoryModelGroundedGaugeFieldMassGenerationAt
        framework.selectedGaugeFieldMassGenerationInterpretation
          .brokenGaugeFieldTheory .selectedGaugeMatterSystem
            framework.selectedGaugeFieldMassGenerationModel := by
  have route :=
    framework.englert_brout_routes_make_shared_gauge_mass_route_applicable
      vacuum abelian compact interpretation scope
  apply
    framework.selectedGaugeFieldMassGenerationContext
      |>.established_gauge_mass_and_grounding_establish_grounded_result
        framework.selectedGaugeFieldMassGenerationInterpretation
  · exact
      framework.selectedGaugeFieldMassGenerationContext
        |>.applicable_route_establishes_gauge_field_mass_generation route
  · exact framework.gauge_mass_model_inputs_establish_theory_model_grounding
      route.2.1 grounding

theorem grounded_englert_brout_gauge_mass_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedGaugeFieldMassGenerationContext
        |>.TheoryModelGroundedGaugeFieldMassGenerationAt
          framework.selectedGaugeFieldMassGenerationInterpretation
            .brokenGaugeFieldTheory .selectedGaugeMatterSystem
              framework.selectedGaugeFieldMassGenerationModel) :
    forall claim : GaugeFieldMassGenerationClaim,
      ((framework.selectedGaugeFieldMassGenerationContext
        |>.toTheoryModelContext
          framework.selectedGaugeFieldMassGenerationInterpretation)
        |>.theoryEntails
          (GaugeFieldMassGenerationContext.gaugeMassTheoryAt
            Theory.brokenGaugeFieldTheory
              framework.selectedGaugeFieldMassGenerationModel) claim ()) ∧
        ((framework.selectedGaugeFieldMassGenerationContext
          |>.toTheoryModelContext
            framework.selectedGaugeFieldMassGenerationInterpretation)
          |>.trueIn
            (GaugeFieldMassGenerationContext.gaugeMassWorldAt
              World.selectedGaugeMatterSystem
                framework.selectedGaugeFieldMassGenerationModel) claim ()) :=
  framework.selectedGaugeFieldMassGenerationContext
    |>.grounded_gauge_mass_transfers_all_claims_to_theory_and_world
      framework.selectedGaugeFieldMassGenerationInterpretation grounded

namespace Countermodels

/--
A reduced value model for the two displayed mass formulae. It deliberately
forgets the full tensor calculation so that a name for "gauge-mass
calculation" cannot certify either printed equality by itself.
-/
structure ReducedPrintedGaugeMassModel where
  couplingValue : Real
  vacuumOrderValue : Real
  abelianMassSquareValue : Real
  generatorSquareVacuumExpectationValue : Real
  compactMassSquareValue : Real

def NamedGaugeMassCalculationAt
    (model : ReducedPrintedGaugeMassModel) : Prop :=
  model.couplingValue ≠ 0 ∧
    model.vacuumOrderValue ≠ 0 ∧
      model.generatorSquareVacuumExpectationValue ≤ 0

def RealizesPrintedMassFormulaeAt
    (model : ReducedPrintedGaugeMassModel) : Prop :=
  model.abelianMassSquareValue =
      model.couplingValue ^ 2 * model.vacuumOrderValue ^ 2 ∧
    model.compactMassSquareValue =
      -model.generatorSquareVacuumExpectationValue

def wrongNamedGaugeMassCalculation : ReducedPrintedGaugeMassModel where
  couplingValue := 1
  vacuumOrderValue := 1
  abelianMassSquareValue := 0
  generatorSquareVacuumExpectationValue := -1
  compactMassSquareValue := 0

theorem named_gauge_mass_calculation_does_not_supply_printed_mass_formulae :
    NamedGaugeMassCalculationAt wrongNamedGaugeMassCalculation ∧
      ¬RealizesPrintedMassFormulaeAt wrongNamedGaugeMassCalculation := by
  norm_num [NamedGaugeMassCalculationAt, RealizesPrintedMassFormulaeAt,
    wrongNamedGaugeMassCalculation]

/- A two-component reduction is sufficient to retain the tensor and pole
   content of equations (2)-(3) in the following finite countermodels. -/
structure ReducedAbelianPolarizationPoleModel where
  couplingValue : Real
  vacuumOrderValue : Real
  momentumZero : Real
  momentumOne : Real
  polarizationZeroZero : Real
  polarizationZeroOne : Real
  polarizationOneZero : Real
  polarizationOneOne : Real
  poleMassSquareValue : Real

def HasDegenerateBrokenVacuumAt
    (model : ReducedAbelianPolarizationPoleModel) : Prop :=
  model.couplingValue ≠ 0 ∧ model.vacuumOrderValue ≠ 0

def RealizesReducedPrintedPolarizationAt
    (model : ReducedAbelianPolarizationPoleModel) : Prop :=
  let momentumSquare := model.momentumZero ^ 2 + model.momentumOne ^ 2
  momentumSquare ≠ 0 ∧
    model.polarizationZeroZero =
        model.couplingValue ^ 2 * model.vacuumOrderValue ^ 2 *
          (1 - model.momentumZero ^ 2 / momentumSquare) ∧
      model.polarizationZeroOne =
          -(model.couplingValue ^ 2 * model.vacuumOrderValue ^ 2 *
            (model.momentumZero * model.momentumOne / momentumSquare)) ∧
        model.polarizationOneZero =
            -(model.couplingValue ^ 2 * model.vacuumOrderValue ^ 2 *
              (model.momentumOne * model.momentumZero / momentumSquare)) ∧
          model.polarizationOneOne =
            model.couplingValue ^ 2 * model.vacuumOrderValue ^ 2 *
              (1 - model.momentumOne ^ 2 / momentumSquare)

def HasTransverseReducedPolarizationAt
    (model : ReducedAbelianPolarizationPoleModel) : Prop :=
  (model.momentumZero ≠ 0 ∨ model.momentumOne ≠ 0) ∧
    model.polarizationZeroZero * model.momentumZero +
        model.polarizationZeroOne * model.momentumOne = 0 ∧
      model.polarizationOneZero * model.momentumZero +
          model.polarizationOneOne * model.momentumOne = 0

def RealizesAbelianPoleShiftAt
    (model : ReducedAbelianPolarizationPoleModel) : Prop :=
  model.poleMassSquareValue =
    model.couplingValue ^ 2 * model.vacuumOrderValue ^ 2

def brokenVacuumWithoutPolarizationOrPole :
    ReducedAbelianPolarizationPoleModel where
  couplingValue := 1
  vacuumOrderValue := 1
  momentumZero := 1
  momentumOne := 0
  polarizationZeroZero := 0
  polarizationZeroOne := 0
  polarizationOneZero := 0
  polarizationOneOne := 0
  poleMassSquareValue := 0

theorem broken_vacuum_does_not_supply_polarization_calculation :
    HasDegenerateBrokenVacuumAt brokenVacuumWithoutPolarizationOrPole ∧
      ¬RealizesReducedPrintedPolarizationAt
        brokenVacuumWithoutPolarizationOrPole := by
  norm_num [HasDegenerateBrokenVacuumAt,
    RealizesReducedPrintedPolarizationAt,
    brokenVacuumWithoutPolarizationOrPole]

theorem transversality_does_not_supply_mass_pole_shift :
    HasTransverseReducedPolarizationAt brokenVacuumWithoutPolarizationOrPole ∧
      ¬RealizesAbelianPoleShiftAt brokenVacuumWithoutPolarizationOrPole := by
  norm_num [HasTransverseReducedPolarizationAt, RealizesAbelianPoleShiftAt,
    brokenVacuumWithoutPolarizationOrPole]

def abelianMassWithoutCompactComponentMass :
    ReducedPrintedGaugeMassModel where
  couplingValue := 1
  vacuumOrderValue := 1
  abelianMassSquareValue := 1
  generatorSquareVacuumExpectationValue := -1
  compactMassSquareValue := 0

theorem abelian_mass_does_not_supply_a_compact_group_component_mass :
    abelianMassWithoutCompactComponentMass.abelianMassSquareValue =
        abelianMassWithoutCompactComponentMass.couplingValue ^ 2 *
          abelianMassWithoutCompactComponentMass.vacuumOrderValue ^ 2 ∧
      ¬(abelianMassWithoutCompactComponentMass.compactMassSquareValue =
        -abelianMassWithoutCompactComponentMass.generatorSquareVacuumExpectationValue) := by
  norm_num [abelianMassWithoutCompactComponentMass]

/- Equation (6) distinguishes a generator with a nonzero vacuum action from
   one that stabilizes the same vacuum. Both direction masses are physical
   readouts, not truth values assigned to generator names. -/
structure ReducedCompactGeneratorMassModel where
  couplingValue : Real
  vacuumOrderValue : Real
  rotatingGeneratorSquareVacuumExpectationValue : Real
  stabilizingGeneratorSquareVacuumExpectationValue : Real
  rotatingGaugeMassSquareValue : Real
  stabilizingGaugeMassSquareValue : Real

def RealizesRotatingGeneratorMassAt
    (model : ReducedCompactGeneratorMassModel) : Prop :=
  model.couplingValue ≠ 0 ∧
    model.vacuumOrderValue ≠ 0 ∧
      model.rotatingGeneratorSquareVacuumExpectationValue < 0 ∧
        model.rotatingGaugeMassSquareValue =
          -model.rotatingGeneratorSquareVacuumExpectationValue

def RealizesStabilizingGeneratorMassAt
    (model : ReducedCompactGeneratorMassModel) : Prop :=
  model.stabilizingGeneratorSquareVacuumExpectationValue = 0 ∧
    model.stabilizingGaugeMassSquareValue =
      -model.stabilizingGeneratorSquareVacuumExpectationValue

def rotatingGeneratorWithMasslessStabilizer :
    ReducedCompactGeneratorMassModel where
  couplingValue := 1
  vacuumOrderValue := 1
  rotatingGeneratorSquareVacuumExpectationValue := -1
  stabilizingGeneratorSquareVacuumExpectationValue := 0
  rotatingGaugeMassSquareValue := 1
  stabilizingGaugeMassSquareValue := 0

theorem one_broken_generator_does_not_make_every_gauge_field_massive :
    RealizesRotatingGeneratorMassAt rotatingGeneratorWithMasslessStabilizer ∧
      RealizesStabilizingGeneratorMassAt
          rotatingGeneratorWithMasslessStabilizer ∧
        0 < rotatingGeneratorWithMasslessStabilizer.rotatingGaugeMassSquareValue ∧
          ¬(0 <
            rotatingGeneratorWithMasslessStabilizer.stabilizingGaugeMassSquareValue) := by
  norm_num [RealizesRotatingGeneratorMassAt,
    RealizesStabilizingGeneratorMassAt,
    rotatingGeneratorWithMasslessStabilizer]

structure ReducedChiralWardMassModel where
  brokenWardTermValue : Real
  longitudinalResidueValue : Real
  pseudovectorMassSquareValue : Real
  spuriousVectorContributionValue : Real
  subtractionContributionValue : Real

def RealizesBrokenChiralWardRouteAt
    (model : ReducedChiralWardMassModel) : Prop :=
  model.brokenWardTermValue ≠ 0 ∧
    model.longitudinalResidueValue = model.brokenWardTermValue ∧
      model.pseudovectorMassSquareValue ≠ 0 ∧
        model.spuriousVectorContributionValue +
            model.subtractionContributionValue = 0

def GeneratesNetSpuriousVectorMassAt
    (model : ReducedChiralWardMassModel) : Prop :=
  model.spuriousVectorContributionValue +
      model.subtractionContributionValue ≠ 0

def chiralWardRouteWithVectorCancellation : ReducedChiralWardMassModel where
  brokenWardTermValue := 1
  longitudinalResidueValue := 1
  pseudovectorMassSquareValue := 1
  spuriousVectorContributionValue := 1
  subtractionContributionValue := -1

theorem chiral_ward_identity_does_not_generate_spurious_vector_mass :
    RealizesBrokenChiralWardRouteAt chiralWardRouteWithVectorCancellation ∧
      ¬GeneratesNetSpuriousVectorMassAt
        chiralWardRouteWithVectorCancellation := by
  norm_num [RealizesBrokenChiralWardRouteAt,
    GeneratesNetSpuriousVectorMassAt, chiralWardRouteWithVectorCancellation]

structure ReducedPerturbativeMassModel where
  couplingValue : Real
  vacuumOrderValue : Real
  momentumZeroValue : Real
  momentumOneValue : Real
  polarizationAtOrder : Nat -> ReducedAbelianPolarizationPoleModel

def HasSelectedPerturbativeVacuumAt
    (model : ReducedPerturbativeMassModel) (order : Nat) : Prop :=
  (model.polarizationAtOrder order).couplingValue = model.couplingValue ∧
    (model.polarizationAtOrder order).vacuumOrderValue =
        model.vacuumOrderValue ∧
      (model.polarizationAtOrder order).momentumZero =
          model.momentumZeroValue ∧
        (model.polarizationAtOrder order).momentumOne =
          model.momentumOneValue

def RealizesLowestOrderMassAt
    (model : ReducedPerturbativeMassModel) : Prop :=
  model.couplingValue ≠ 0 ∧ model.vacuumOrderValue ≠ 0 ∧
    HasSelectedPerturbativeVacuumAt model 0 ∧
      RealizesReducedPrintedPolarizationAt (model.polarizationAtOrder 0) ∧
        HasTransverseReducedPolarizationAt (model.polarizationAtOrder 0) ∧
          RealizesAbelianPoleShiftAt (model.polarizationAtOrder 0)

def HasArbitraryOrderProofAt
    (model : ReducedPerturbativeMassModel) : Prop :=
  ∀ order : Nat,
    HasSelectedPerturbativeVacuumAt model order ∧
      HasTransverseReducedPolarizationAt
          (model.polarizationAtOrder order) ∧
        0 < (model.polarizationAtOrder order).poleMassSquareValue

def lowestOrderMassWithoutAllOrderProof : ReducedPerturbativeMassModel where
  couplingValue := 1
  vacuumOrderValue := 1
  momentumZeroValue := 1
  momentumOneValue := 0
  polarizationAtOrder := fun order =>
    { couplingValue := 1
      vacuumOrderValue := 1
      momentumZero := 1
      momentumOne := 0
      polarizationZeroZero := 0
      polarizationZeroOne := 0
      polarizationOneZero := 0
      polarizationOneOne := if order = 0 then 1 else 0
      poleMassSquareValue := if order = 0 then 1 else 0 }

theorem lowest_order_mass_result_does_not_supply_arbitrary_order_proof :
    RealizesLowestOrderMassAt lowestOrderMassWithoutAllOrderProof ∧
      ¬HasArbitraryOrderProofAt lowestOrderMassWithoutAllOrderProof := by
  constructor
  · norm_num [RealizesLowestOrderMassAt, HasSelectedPerturbativeVacuumAt,
      RealizesReducedPrintedPolarizationAt,
      HasTransverseReducedPolarizationAt, RealizesAbelianPoleShiftAt,
      lowestOrderMassWithoutAllOrderProof]
  · intro allOrders
    have positiveHigherOrder := (allOrders 1).2.2
    norm_num [lowestOrderMassWithoutAllOrderProof] at positiveHigherOrder

theorem technical_completion_does_not_supply_theory_world_grounding :
    PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedContext.EstablishedGaugeFieldMassGenerationAt
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedModel ∧
      ¬PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedContext.TheoryModelGroundingAt
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.rejectingInterpretation
          () ()
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedModel :=
  PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completed_technical_route_does_not_supply_grounding

theorem theory_world_grounding_does_not_reconstruct_technical_route :
    PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteContext.TheoryModelGroundingAt
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.allClaimsDeclaredTrue
          () ()
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteModel ∧
      ¬PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteContext.GaugeFieldMassGenerationRouteApplicableAt
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteModel :=
  PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.theory_model_grounding_does_not_supply_the_technical_route

end Countermodels

end Framework

end PhysicsLogic.Papers.EnglertBrout1964
