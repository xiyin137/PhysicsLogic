import PhysicsLogic.Framework.GaugeFieldMassGeneration
import Mathlib.Data.Real.Basic

/-!
# Formal Logic of Higgs 1964

This module parses Higgs's original two-page Letter. It keeps the classical
linearized field-equation calculation distinct from the zero-coupling mode
interpretation, the semisimple-group extension, the phenomenological outlook,
and the explicit statement that nothing is proved about the quantized theory.
The U(1) bare mass and the selected semisimple component mass remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Higgs1964

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe
  uSystem uGroup uGenerator uScalar uGaugeField uVacuum uOrder uPotential
  uCoupling uLagrangian uEquation uTransformation uFieldStrength uMass
  uRepresentation uMultiplet uApproximation uSpacetimePoint uLorentzIndex

inductive Regime where
  | gaugeInvariantU1Model
  | linearizedBrokenVacuum
  | zeroCouplingLimit
  | semisimpleExtension
  | phenomenologicalOutlook
  | quantizationScope
deriving DecidableEq, Repr

inductive Theory where
  | brokenGaugeScalarTheory
deriving DecidableEq, Repr

inductive World where
  | selectedGaugeScalarSystem
deriving DecidableEq, Repr

/-- Higgs's linearized classical and semisimple gauge-mass derivation. -/
inductive HiggsGaugeMassDerivation where
  | linearizedU1ModeConversionSemisimpleSelectionAndConjecturalQuantumScope
deriving DecidableEq, Repr

structure HiggsTypes where
  System : Type uSystem
  SymmetryGroup : Type uGroup
  Generator : Type uGenerator
  ScalarField : Type uScalar
  GaugeField : Type uGaugeField
  Vacuum : Type uVacuum
  OrderParameter : Type uOrder
  Potential : Type uPotential
  Coupling : Type uCoupling
  Lagrangian : Type uLagrangian
  Equation : Type uEquation
  Transformation : Type uTransformation
  FieldStrength : Type uFieldStrength
  Mass : Type uMass
  Representation : Type uRepresentation
  Multiplet : Type uMultiplet
  Approximation : Type uApproximation
  SpacetimePoint : Type uSpacetimePoint
  LorentzIndex : Type uLorentzIndex

/-!
The record contains physical data and proposition-valued relations. The
paper's calculations, expectations, and scope qualifications remain explicit
theorem inputs rather than proof fields.
-/
structure Framework (T : HiggsTypes) where
  system : T.System
  u1Group : T.SymmetryGroup
  semisimpleGroup : T.SymmetryGroup
  residualGroup : T.SymmetryGroup
  brokenGenerator : T.Generator
  residualGenerator : T.Generator
  firstScalar : T.ScalarField
  secondScalar : T.ScalarField
  radialScalar : T.ScalarField
  goldstoneScalar : T.ScalarField
  massiveGaugeField : T.GaugeField
  residualGaugeField : T.GaugeField
  vacuum : T.Vacuum
  vacuumOrder : T.OrderParameter
  scalarPotential : T.Potential
  gaugeCoupling : T.Coupling
  gaugeInvariantLagrangian : T.Lagrangian
  scalarEquation : T.Equation
  vectorEquation : T.Equation
  transformedVectorEquation : T.Equation
  gaugeTransformation : T.Transformation
  vectorRedefinition : T.Transformation
  fieldStrength : T.FieldStrength
  radialMass : T.Mass
  gaugeBosonMass : T.Mass
  semisimpleGaugeBosonMass : T.Mass
  scalarRepresentation : T.Representation
  adjointRepresentation : T.Representation
  incompleteScalarMultiplet : T.Multiplet
  linearApproximation : T.Approximation

  couplingValueAt : T.Coupling -> Real
  vacuumOrderValueAt : T.OrderParameter -> Real
  massValueAt : T.Mass -> Real
  vectorRedefinitionGradientCoefficientValueAt :
    T.Transformation -> Real
  transformedVectorMassSquaredCoefficientValueAt :
    T.Equation -> Real
  gaugePotentialComponentValueAt :
    T.GaugeField -> T.LorentzIndex -> T.SpacetimePoint -> Real
  goldstoneGradientComponentValueAt :
    T.ScalarField -> T.LorentzIndex -> T.SpacetimePoint -> Real
  transformedVectorComponentValueAt :
    T.GaugeField -> T.Transformation -> T.LorentzIndex ->
      T.SpacetimePoint -> Real
  transformedVectorDivergenceValueAt :
    T.GaugeField -> T.Transformation -> T.SpacetimePoint -> Real
  transformedFieldStrengthDivergenceValueAt :
    T.FieldStrength -> T.GaugeField -> T.Transformation ->
      T.LorentzIndex -> T.SpacetimePoint -> Real

  validity : ValidityContext T.System Regime

  u1GaugeTheorySelectedAt :
    T.SymmetryGroup -> T.System -> Regime -> Prop
  twoRealScalarsSelectedAt :
    T.ScalarField -> T.ScalarField -> T.System -> Regime -> Prop
  vectorGaugeFieldSelectedAt : T.GaugeField -> T.System -> Regime -> Prop
  covariantGaugeTransformationDefinedAt :
    T.Transformation -> T.ScalarField -> T.ScalarField -> T.GaugeField ->
      T.Coupling -> T.System -> Regime -> Prop
  fieldStrengthDefinedAt :
    T.FieldStrength -> T.GaugeField -> T.System -> Regime -> Prop
  localGaugeInvariantLagrangianAt :
    T.Lagrangian -> T.ScalarField -> T.ScalarField -> T.GaugeField ->
      T.Potential -> T.System -> Regime -> Prop

  potentialStationaryAt :
    T.Potential -> T.OrderParameter -> T.System -> Regime -> Prop
  positiveRadialCurvatureAt :
    T.Potential -> T.OrderParameter -> T.System -> Regime -> Prop
  nonzeroVacuumOrderAt :
    T.OrderParameter -> T.Vacuum -> T.ScalarField -> T.System -> Regime -> Prop
  spontaneousU1BreakingAt :
    T.SymmetryGroup -> T.Vacuum -> T.OrderParameter -> T.System -> Regime ->
      Prop

  smallOscillationApproximationSelectedAt :
    T.Approximation -> T.Vacuum -> T.System -> Regime -> Prop
  linearizedFieldEquationsCalculatedAt :
    T.Equation -> T.Equation -> T.Lagrangian -> T.Approximation ->
      T.System -> Regime -> Prop
  gaugeInvariantVectorCombinationDefinedAt :
    T.Transformation -> T.GaugeField -> T.ScalarField -> T.Coupling ->
      T.OrderParameter -> T.System -> Regime -> Prop
  transformedVectorEquationCalculatedAt :
    T.Equation -> T.Equation -> T.Transformation -> T.System -> Regime -> Prop
  transformedVectorFieldTransverseAt :
    T.GaugeField -> T.Transformation -> T.System -> Regime -> Prop
  gaugeBosonMassFromCouplingAndOrderCalculatedAt :
    T.Mass -> T.Coupling -> T.OrderParameter -> T.GaugeField -> T.System ->
      Regime -> Prop
  radialScalarMassFromPotentialCalculatedAt :
    T.Mass -> T.Potential -> T.OrderParameter -> T.ScalarField -> T.System ->
      Regime -> Prop
  gradientTermMaintainsGaugeInvarianceAt :
    T.ScalarField -> T.GaugeField -> T.Transformation -> T.System -> Regime ->
      Prop

  zeroGaugeCouplingLimitSelectedAt :
    T.Coupling -> T.System -> Regime -> Prop
  uncoupledGoldstoneScalarMasslessAt :
    T.ScalarField -> T.System -> Regime -> Prop
  uncoupledVectorGaugeFieldMasslessAt :
    T.GaugeField -> T.System -> Regime -> Prop
  massiveVectorLongitudinalModeIdentifiedAt :
    T.GaugeField -> T.ScalarField -> T.System -> Regime -> Prop
  longitudinalModeTendsToGoldstoneAt :
    T.GaugeField -> T.ScalarField -> T.Coupling -> T.System -> Regime -> Prop
  degreesOfFreedomReassignedAt :
    T.ScalarField -> T.GaugeField -> T.System -> Regime -> Prop

  semisimpleGaugeTheorySelectedAt :
    T.SymmetryGroup -> T.System -> Regime -> Prop
  semisimpleLocalGaugeInvarianceAt :
    T.SymmetryGroup -> T.System -> Regime -> Prop
  scalarRepresentationSelectedAt :
    T.Representation -> T.ScalarField -> T.SymmetryGroup -> T.System ->
      Regime -> Prop
  gaugeFieldAdjointRepresentationAt :
    T.Representation -> T.GaugeField -> T.SymmetryGroup -> T.System ->
      Regime -> Prop
  generatorBrokenByVacuumAt :
    T.Generator -> T.Vacuum -> T.OrderParameter -> T.System -> Regime -> Prop
  generatorPreservesVacuumAt :
    T.Generator -> T.Vacuum -> T.System -> Regime -> Prop
  gaugeFieldAssociatedToGeneratorAt :
    T.GaugeField -> T.Generator -> T.SymmetryGroup -> T.System -> Regime ->
      Prop
  scalarComponentCombinesWithGaugeFieldAt :
    T.ScalarField -> T.GaugeField -> T.Generator -> T.System -> Regime -> Prop
  semisimpleGaugeBosonMassCalculatedAt :
    T.Mass -> T.GaugeField -> T.Generator -> T.System -> Regime -> Prop
  semisimpleGaugeInvarianceMaintainedWithMassAt :
    T.SymmetryGroup -> T.GaugeField -> T.Mass -> T.System -> Regime -> Prop
  brokenDirectionGaugeFieldMassiveAt :
    T.GaugeField -> T.Generator -> T.Mass -> T.System -> Regime -> Prop
  residualGaugeFieldMasslessAt :
    T.GaugeField -> T.Generator -> T.System -> Regime -> Prop
  residualUnbrokenSymmetryAt :
    T.SymmetryGroup -> T.Generator -> T.Vacuum -> T.System -> Regime -> Prop

  furtherSymmetryBreakingExpectedAt : T.System -> Regime -> Prop
  oneResidualGaugeFieldExpectedToAcquireMassAt :
    T.GaugeField -> T.System -> Regime -> Prop
  photonOnlyMasslessVectorExpectedAt : T.System -> Regime -> Prop
  incompleteMultipletsPredictedAt :
    T.Multiplet -> T.System -> Regime -> Prop
  compositeSymmetryBreakingScalarsExpectedAt : T.System -> Regime -> Prop
  detailedPhenomenologyDeferredAt : T.System -> Regime -> Prop

  modelDiscussedMainlyClassicallyAt : T.System -> Regime -> Prop
  quantizedTheoryProofAbsentAt : T.System -> Regime -> Prop
  particleMassClaimsConjecturalAt :
    T.Mass -> T.System -> Regime -> Prop
  conjectureBasedOnQuantizedLinearEquationsAt :
    T.Approximation -> T.System -> Regime -> Prop
  independentLowestOrderQuantumAgreementNotedAt : T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace Framework

variable {T : HiggsTypes}

/-! ## Gauge-invariant U(1) model and broken vacuum, journal p. 508 -/

def BrokenU1Setup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .gaugeInvariantU1Model ∧
    framework.u1GaugeTheorySelectedAt
        framework.u1Group framework.system .gaugeInvariantU1Model ∧
      framework.twoRealScalarsSelectedAt
          framework.firstScalar framework.secondScalar framework.system
            .gaugeInvariantU1Model ∧
        framework.vectorGaugeFieldSelectedAt
            framework.massiveGaugeField framework.system
              .gaugeInvariantU1Model ∧
          framework.covariantGaugeTransformationDefinedAt
              framework.gaugeTransformation framework.firstScalar
                framework.secondScalar framework.massiveGaugeField
                  framework.gaugeCoupling framework.system
                    .gaugeInvariantU1Model ∧
            framework.fieldStrengthDefinedAt
                framework.fieldStrength framework.massiveGaugeField
                  framework.system .gaugeInvariantU1Model ∧
              framework.localGaugeInvariantLagrangianAt
                framework.gaugeInvariantLagrangian framework.firstScalar
                  framework.secondScalar framework.massiveGaugeField
                    framework.scalarPotential framework.system
                      .gaugeInvariantU1Model

def BrokenU1VacuumSelection (framework : Framework T) : Prop :=
  framework.BrokenU1Setup ->
    framework.potentialStationaryAt
        framework.scalarPotential framework.vacuumOrder framework.system
          .gaugeInvariantU1Model ∧
      framework.positiveRadialCurvatureAt
          framework.scalarPotential framework.vacuumOrder framework.system
            .gaugeInvariantU1Model ∧
        framework.nonzeroVacuumOrderAt
            framework.vacuumOrder framework.vacuum framework.secondScalar
              framework.system .gaugeInvariantU1Model ∧
          framework.spontaneousU1BreakingAt
            framework.u1Group framework.vacuum framework.vacuumOrder
              framework.system .gaugeInvariantU1Model

def EstablishedBrokenU1Vacuum (framework : Framework T) : Prop :=
  framework.BrokenU1Setup ∧
    framework.BrokenU1VacuumSelection ∧
      framework.potentialStationaryAt
          framework.scalarPotential framework.vacuumOrder framework.system
            .gaugeInvariantU1Model ∧
        framework.positiveRadialCurvatureAt
            framework.scalarPotential framework.vacuumOrder framework.system
              .gaugeInvariantU1Model ∧
          framework.nonzeroVacuumOrderAt
              framework.vacuumOrder framework.vacuum framework.secondScalar
                framework.system .gaugeInvariantU1Model ∧
            framework.spontaneousU1BreakingAt
              framework.u1Group framework.vacuum framework.vacuumOrder
                framework.system .gaugeInvariantU1Model

theorem stationary_nonzero_vacuum_breaks_the_u1_symmetry
    (framework : Framework T)
    (setup : framework.BrokenU1Setup)
    (selection : framework.BrokenU1VacuumSelection) :
    framework.EstablishedBrokenU1Vacuum := by
  rcases selection setup with
    ⟨stationary, positive, nonzero, broken⟩
  exact ⟨setup, selection, stationary, positive, nonzero, broken⟩

/-! ## Linearized classical mass calculation, journal p. 508 -/

/-- The scalar coefficient multiplying the Goldstone-gradient term in
Higgs's journal p. 508 equation (3):
`B_mu = A_mu - (e phi_0)^(-1) partial_mu Delta phi_1`. -/
noncomputable def equationThreeGradientCoefficientValue
    (coupling vacuumOrder : Real) : Real :=
  (coupling * vacuumOrder)⁻¹

/-- The scalar mass-squared coefficient in Higgs's journal p. 508 equation
(4): `e^2 phi_0^2`. -/
noncomputable def equationFourVectorMassSquaredCoefficientValue
    (coupling vacuumOrder : Real) : Real :=
  coupling ^ 2 * vacuumOrder ^ 2

/-- Componentwise journal p. 508 equation (3), with the transformed
vector component interpreted as `B_mu`, the selected gauge component as
`A_mu`, and the selected Goldstone-gradient component as
`partial_mu Delta phi_1`. -/
def EquationThreeTransformedVectorFormulaAt
    (framework : Framework T) : Prop :=
  ∀ index point,
    framework.transformedVectorComponentValueAt
        framework.massiveGaugeField framework.vectorRedefinition index point =
      framework.gaugePotentialComponentValueAt
          framework.massiveGaugeField index point -
        framework.vectorRedefinitionGradientCoefficientValueAt
            framework.vectorRedefinition *
          framework.goldstoneGradientComponentValueAt
            framework.goldstoneScalar index point

/-- Componentwise journal p. 508 equation (4): the transformed vector is
transverse, and its field-strength divergence plus the selected mass-squared
coefficient times `B^mu` vanishes. The derivative values remain imported
mathematical data rather than silently proved here. -/
def EquationFourTransverseVectorFormulaAt
    (framework : Framework T) : Prop :=
  (∀ point,
    framework.transformedVectorDivergenceValueAt
        framework.massiveGaugeField framework.vectorRedefinition point = 0) ∧
    ∀ index point,
      framework.transformedFieldStrengthDivergenceValueAt
          framework.fieldStrength framework.massiveGaugeField
            framework.vectorRedefinition index point +
        framework.transformedVectorMassSquaredCoefficientValueAt
            framework.transformedVectorEquation *
          framework.transformedVectorComponentValueAt
            framework.massiveGaugeField framework.vectorRedefinition
              index point = 0

/-- The componentwise value-level shadow of journal p. 508 equations (3)-(4)
and the sentence immediately following equation (4). The tensor differential
derivative values remain imported mathematical data and their derivation stays
in the explicit transformed-field-equation calculation; this proposition
prevents the displayed equations and their mass coefficients
from collapsing into a named `gaugeBosonMassFromCouplingAndOrderCalculatedAt`
label. -/
def EquationsThreeAndFourGaugeMassFormulaAt
    (framework : Framework T) : Prop :=
  framework.couplingValueAt framework.gaugeCoupling ≠ 0 ∧
    framework.vacuumOrderValueAt framework.vacuumOrder ≠ 0 ∧
      framework.vectorRedefinitionGradientCoefficientValueAt
          framework.vectorRedefinition =
        equationThreeGradientCoefficientValue
          (framework.couplingValueAt framework.gaugeCoupling)
          (framework.vacuumOrderValueAt framework.vacuumOrder) ∧
        framework.transformedVectorMassSquaredCoefficientValueAt
            framework.transformedVectorEquation =
          equationFourVectorMassSquaredCoefficientValue
            (framework.couplingValueAt framework.gaugeCoupling)
            (framework.vacuumOrderValueAt framework.vacuumOrder) ∧
          framework.EquationThreeTransformedVectorFormulaAt ∧
            framework.EquationFourTransverseVectorFormulaAt ∧
              framework.massValueAt framework.gaugeBosonMass =
                framework.couplingValueAt framework.gaugeCoupling *
                  framework.vacuumOrderValueAt framework.vacuumOrder

def LinearizedMassSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .linearizedBrokenVacuum ∧
    framework.smallOscillationApproximationSelectedAt
      framework.linearApproximation framework.vacuum framework.system
        .linearizedBrokenVacuum

def LinearizedMassCalculation (framework : Framework T) : Prop :=
  framework.EstablishedBrokenU1Vacuum ->
    framework.LinearizedMassSetup ->
      framework.linearizedFieldEquationsCalculatedAt
          framework.scalarEquation framework.vectorEquation
            framework.gaugeInvariantLagrangian framework.linearApproximation
              framework.system .linearizedBrokenVacuum ∧
        framework.gaugeInvariantVectorCombinationDefinedAt
            framework.vectorRedefinition framework.massiveGaugeField
              framework.goldstoneScalar framework.gaugeCoupling
                framework.vacuumOrder framework.system
                  .linearizedBrokenVacuum ∧
          framework.transformedVectorEquationCalculatedAt
              framework.transformedVectorEquation framework.vectorEquation
                framework.vectorRedefinition framework.system
                  .linearizedBrokenVacuum ∧
            framework.transformedVectorFieldTransverseAt
                framework.massiveGaugeField framework.vectorRedefinition
                  framework.system .linearizedBrokenVacuum ∧
              framework.gaugeBosonMassFromCouplingAndOrderCalculatedAt
                  framework.gaugeBosonMass framework.gaugeCoupling
                    framework.vacuumOrder framework.massiveGaugeField
                      framework.system .linearizedBrokenVacuum ∧
                framework.radialScalarMassFromPotentialCalculatedAt
                    framework.radialMass framework.scalarPotential
                      framework.vacuumOrder framework.radialScalar
                        framework.system .linearizedBrokenVacuum ∧
                  framework.gradientTermMaintainsGaugeInvarianceAt
                    framework.goldstoneScalar framework.massiveGaugeField
                      framework.vectorRedefinition framework.system
                        .linearizedBrokenVacuum ∧
                    framework.EquationsThreeAndFourGaugeMassFormulaAt

def EstablishedLinearizedMassGeneration (framework : Framework T) : Prop :=
  framework.EstablishedBrokenU1Vacuum ∧
    framework.LinearizedMassSetup ∧
      framework.LinearizedMassCalculation ∧
        framework.linearizedFieldEquationsCalculatedAt
            framework.scalarEquation framework.vectorEquation
              framework.gaugeInvariantLagrangian framework.linearApproximation
                framework.system .linearizedBrokenVacuum ∧
          framework.gaugeInvariantVectorCombinationDefinedAt
              framework.vectorRedefinition framework.massiveGaugeField
                framework.goldstoneScalar framework.gaugeCoupling
                  framework.vacuumOrder framework.system
                    .linearizedBrokenVacuum ∧
            framework.transformedVectorEquationCalculatedAt
                framework.transformedVectorEquation framework.vectorEquation
                  framework.vectorRedefinition framework.system
                    .linearizedBrokenVacuum ∧
              framework.transformedVectorFieldTransverseAt
                  framework.massiveGaugeField framework.vectorRedefinition
                    framework.system .linearizedBrokenVacuum ∧
                framework.gaugeBosonMassFromCouplingAndOrderCalculatedAt
                    framework.gaugeBosonMass framework.gaugeCoupling
                      framework.vacuumOrder framework.massiveGaugeField
                        framework.system .linearizedBrokenVacuum ∧
                  framework.radialScalarMassFromPotentialCalculatedAt
                      framework.radialMass framework.scalarPotential
                        framework.vacuumOrder framework.radialScalar
                          framework.system .linearizedBrokenVacuum ∧
                    framework.gradientTermMaintainsGaugeInvarianceAt
                      framework.goldstoneScalar framework.massiveGaugeField
                        framework.vectorRedefinition framework.system
                          .linearizedBrokenVacuum ∧
                      framework.EquationsThreeAndFourGaugeMassFormulaAt

/-- The imported linearized calculation retains Higgs's literal p. 508
equations (3)-(4) mass coefficients and the stated bare mass, not only a
named gauge-mass relation. -/
theorem linearized_calculation_retains_equations_three_and_four_gauge_mass_formula
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenU1Vacuum)
    (setup : framework.LinearizedMassSetup)
    (calculation : framework.LinearizedMassCalculation) :
    framework.EquationsThreeAndFourGaugeMassFormulaAt := by
  rcases calculation vacuum setup with
    ⟨_equations, _redefinition, _transformed, _transverse, _vectorMass,
      _radialMass, _invariant, formula⟩
  exact formula

theorem linearized_equations_give_a_transverse_massive_vector
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenU1Vacuum)
    (setup : framework.LinearizedMassSetup)
    (calculation : framework.LinearizedMassCalculation)
    (formula : framework.EquationsThreeAndFourGaugeMassFormulaAt) :
    framework.EstablishedLinearizedMassGeneration := by
  rcases calculation vacuum setup with
    ⟨equations, redefinition, transformed, transverse, vectorMass,
      radialMass, invariant, _formulaFromCalculation⟩
  exact
    ⟨vacuum, setup, calculation, equations, redefinition, transformed,
      transverse, vectorMass, radialMass, invariant, formula⟩

/-! ## Zero-coupling Goldstone limit, journal p. 508 -/

def ZeroCouplingSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .zeroCouplingLimit ∧
    framework.zeroGaugeCouplingLimitSelectedAt
      framework.gaugeCoupling framework.system .zeroCouplingLimit

def ZeroCouplingModeBridge (framework : Framework T) : Prop :=
  framework.EstablishedLinearizedMassGeneration ->
    framework.ZeroCouplingSetup ->
      framework.uncoupledGoldstoneScalarMasslessAt
          framework.goldstoneScalar framework.system .zeroCouplingLimit ∧
        framework.uncoupledVectorGaugeFieldMasslessAt
            framework.massiveGaugeField framework.system .zeroCouplingLimit ∧
          framework.massiveVectorLongitudinalModeIdentifiedAt
              framework.massiveGaugeField framework.goldstoneScalar
                framework.system .linearizedBrokenVacuum ∧
            framework.longitudinalModeTendsToGoldstoneAt
                framework.massiveGaugeField framework.goldstoneScalar
                  framework.gaugeCoupling framework.system
                    .zeroCouplingLimit ∧
              framework.degreesOfFreedomReassignedAt
                framework.goldstoneScalar framework.massiveGaugeField
                  framework.system .zeroCouplingLimit

def EstablishedZeroCouplingModeConversion (framework : Framework T) : Prop :=
  framework.EstablishedLinearizedMassGeneration ∧
    framework.ZeroCouplingSetup ∧
      framework.ZeroCouplingModeBridge ∧
        framework.uncoupledGoldstoneScalarMasslessAt
            framework.goldstoneScalar framework.system .zeroCouplingLimit ∧
          framework.uncoupledVectorGaugeFieldMasslessAt
              framework.massiveGaugeField framework.system .zeroCouplingLimit ∧
            framework.massiveVectorLongitudinalModeIdentifiedAt
                framework.massiveGaugeField framework.goldstoneScalar
                  framework.system .linearizedBrokenVacuum ∧
              framework.longitudinalModeTendsToGoldstoneAt
                  framework.massiveGaugeField framework.goldstoneScalar
                    framework.gaugeCoupling framework.system
                      .zeroCouplingLimit ∧
                framework.degreesOfFreedomReassignedAt
                  framework.goldstoneScalar framework.massiveGaugeField
                    framework.system .zeroCouplingLimit

theorem longitudinal_vector_mode_returns_to_the_goldstone_scalar
    (framework : Framework T)
    (linearized : framework.EstablishedLinearizedMassGeneration)
    (setup : framework.ZeroCouplingSetup)
    (bridge : framework.ZeroCouplingModeBridge) :
    framework.EstablishedZeroCouplingModeConversion := by
  rcases bridge linearized setup with
    ⟨scalarMassless, vectorMassless, longitudinal, limit, reassigned⟩
  exact
    ⟨linearized, setup, bridge, scalarMassless, vectorMassless,
      longitudinal, limit, reassigned⟩

/-! ## Semisimple-group extension and residual symmetry, pp. 508-509 -/

/--
The SU(3) example on journal pp. 508-509 separates gauge components that join
the broken scalar directions from the two fields of the residual unbroken
subgroup that remain massless.
-/
def DistinctSemisimpleGaugeDirections (framework : Framework T) : Prop :=
  framework.brokenGenerator ≠ framework.residualGenerator ∧
    framework.massiveGaugeField ≠ framework.residualGaugeField

def SemisimpleExtensionSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .semisimpleExtension ∧
    framework.semisimpleGaugeTheorySelectedAt
        framework.semisimpleGroup framework.system .semisimpleExtension ∧
      framework.semisimpleLocalGaugeInvarianceAt
          framework.semisimpleGroup framework.system
            .semisimpleExtension ∧
        framework.scalarRepresentationSelectedAt
            framework.scalarRepresentation framework.secondScalar
              framework.semisimpleGroup framework.system
                .semisimpleExtension ∧
          framework.gaugeFieldAdjointRepresentationAt
              framework.adjointRepresentation framework.massiveGaugeField
                framework.semisimpleGroup framework.system
                  .semisimpleExtension ∧
            framework.generatorBrokenByVacuumAt
                framework.brokenGenerator framework.vacuum
                  framework.vacuumOrder framework.system
                    .semisimpleExtension ∧
              framework.generatorPreservesVacuumAt
                  framework.residualGenerator framework.vacuum
                    framework.system .semisimpleExtension ∧
                framework.gaugeFieldAssociatedToGeneratorAt
                    framework.massiveGaugeField framework.brokenGenerator
                      framework.semisimpleGroup framework.system
                        .semisimpleExtension ∧
                  framework.gaugeFieldAssociatedToGeneratorAt
                    framework.residualGaugeField framework.residualGenerator
                      framework.semisimpleGroup framework.system
                        .semisimpleExtension ∧
                    framework.DistinctSemisimpleGaugeDirections

/--
The SU(3) discussion gives a mass pattern for selected broken components; it
does not identify that component mass with the earlier U(1) bare mass.
The selected semisimple mass therefore has its own calculation and only then
supports the massive broken-direction conclusion.
-/
def SemisimpleMassiveDirectionBridge (framework : Framework T) : Prop :=
  framework.semisimpleGaugeBosonMassCalculatedAt
      framework.semisimpleGaugeBosonMass framework.massiveGaugeField
        framework.brokenGenerator framework.system .semisimpleExtension ->
    framework.brokenDirectionGaugeFieldMassiveAt
      framework.massiveGaugeField framework.brokenGenerator
        framework.semisimpleGaugeBosonMass framework.system
          .semisimpleExtension

def SemisimpleMassCalculation (framework : Framework T) : Prop :=
  framework.EstablishedLinearizedMassGeneration ->
    framework.SemisimpleExtensionSetup ->
      framework.scalarComponentCombinesWithGaugeFieldAt
          framework.goldstoneScalar framework.massiveGaugeField
            framework.brokenGenerator framework.system .semisimpleExtension ∧
        framework.semisimpleGaugeBosonMassCalculatedAt
            framework.semisimpleGaugeBosonMass framework.massiveGaugeField
              framework.brokenGenerator framework.system
                .semisimpleExtension ∧
          framework.semisimpleGaugeInvarianceMaintainedWithMassAt
              framework.semisimpleGroup framework.massiveGaugeField
                framework.semisimpleGaugeBosonMass framework.system
                  .semisimpleExtension ∧
            framework.SemisimpleMassiveDirectionBridge ∧
              framework.residualGaugeFieldMasslessAt
                  framework.residualGaugeField framework.residualGenerator
                    framework.system .semisimpleExtension ∧
                framework.residualUnbrokenSymmetryAt
                  framework.residualGroup framework.residualGenerator
                    framework.vacuum framework.system .semisimpleExtension

def EstablishedSemisimpleMassSelection (framework : Framework T) : Prop :=
  framework.EstablishedLinearizedMassGeneration ∧
    framework.SemisimpleExtensionSetup ∧
      framework.SemisimpleMassCalculation ∧
        framework.scalarComponentCombinesWithGaugeFieldAt
            framework.goldstoneScalar framework.massiveGaugeField
              framework.brokenGenerator framework.system
                .semisimpleExtension ∧
          framework.semisimpleGaugeBosonMassCalculatedAt
              framework.semisimpleGaugeBosonMass framework.massiveGaugeField
                framework.brokenGenerator framework.system
                  .semisimpleExtension ∧
            framework.semisimpleGaugeInvarianceMaintainedWithMassAt
                framework.semisimpleGroup framework.massiveGaugeField
                  framework.semisimpleGaugeBosonMass framework.system
                    .semisimpleExtension ∧
              framework.SemisimpleMassiveDirectionBridge ∧
                framework.brokenDirectionGaugeFieldMassiveAt
                    framework.massiveGaugeField framework.brokenGenerator
                      framework.semisimpleGaugeBosonMass framework.system
                        .semisimpleExtension ∧
                  framework.residualGaugeFieldMasslessAt
                      framework.residualGaugeField framework.residualGenerator
                        framework.system .semisimpleExtension ∧
                    framework.residualUnbrokenSymmetryAt
                      framework.residualGroup framework.residualGenerator
                        framework.vacuum framework.system .semisimpleExtension

theorem broken_directions_become_massive_while_residual_directions_stay_massless
    (framework : Framework T)
    (linearized : framework.EstablishedLinearizedMassGeneration)
    (setup : framework.SemisimpleExtensionSetup)
    (calculation : framework.SemisimpleMassCalculation) :
    framework.EstablishedSemisimpleMassSelection := by
  rcases calculation linearized setup with
    ⟨combined, mass, invariant, bridge, massless, residual⟩
  exact
    ⟨linearized, setup, calculation, combined, mass, invariant, bridge,
      bridge mass, massless, residual⟩

/-! ## Phenomenological extensions stated as expectations, journal p. 509 -/

def PhenomenologicalOutlookSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .phenomenologicalOutlook

def PhenomenologicalOutlookExpectation (framework : Framework T) : Prop :=
  framework.EstablishedSemisimpleMassSelection ->
    framework.PhenomenologicalOutlookSetup ->
      framework.furtherSymmetryBreakingExpectedAt
          framework.system .phenomenologicalOutlook ∧
        framework.oneResidualGaugeFieldExpectedToAcquireMassAt
            framework.residualGaugeField framework.system
              .phenomenologicalOutlook ∧
          framework.photonOnlyMasslessVectorExpectedAt
              framework.system .phenomenologicalOutlook ∧
            framework.incompleteMultipletsPredictedAt
                framework.incompleteScalarMultiplet framework.system
                  .phenomenologicalOutlook ∧
              framework.compositeSymmetryBreakingScalarsExpectedAt
                  framework.system .phenomenologicalOutlook

def PhenomenologicalOutlookDeferral (framework : Framework T) : Prop :=
  framework.EstablishedSemisimpleMassSelection ->
    framework.PhenomenologicalOutlookSetup ->
      framework.detailedPhenomenologyDeferredAt
        framework.system .phenomenologicalOutlook

def EstablishedPhenomenologicalOutlook (framework : Framework T) : Prop :=
  framework.EstablishedSemisimpleMassSelection ∧
    framework.PhenomenologicalOutlookSetup ∧
      framework.PhenomenologicalOutlookExpectation ∧
        framework.PhenomenologicalOutlookDeferral ∧
          framework.furtherSymmetryBreakingExpectedAt
              framework.system .phenomenologicalOutlook ∧
            framework.oneResidualGaugeFieldExpectedToAcquireMassAt
                framework.residualGaugeField framework.system
                  .phenomenologicalOutlook ∧
              framework.photonOnlyMasslessVectorExpectedAt
                framework.system .phenomenologicalOutlook ∧
                framework.incompleteMultipletsPredictedAt
                    framework.incompleteScalarMultiplet framework.system
                      .phenomenologicalOutlook ∧
                  framework.compositeSymmetryBreakingScalarsExpectedAt
                    framework.system .phenomenologicalOutlook ∧
                    framework.detailedPhenomenologyDeferredAt
                      framework.system .phenomenologicalOutlook

theorem phenomenological_extensions_remain_predictions_and_expectations
    (framework : Framework T)
    (semisimple : framework.EstablishedSemisimpleMassSelection)
    (setup : framework.PhenomenologicalOutlookSetup)
    (expectation : framework.PhenomenologicalOutlookExpectation)
    (deferral : framework.PhenomenologicalOutlookDeferral) :
    framework.EstablishedPhenomenologicalOutlook := by
  rcases expectation semisimple setup with
    ⟨breaking, residualMass, photon, multiplets, composite⟩
  have deferred := deferral semisimple setup
  exact
    ⟨semisimple, setup, expectation, deferral, breaking, residualMass,
      photon, multiplets, composite, deferred⟩

/-! ## Classical and quantized-theory scope, journal p. 509, footnote 4 -/

def QuantizationScopeSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .quantizationScope

def ClassicalScopeAssessment (framework : Framework T) : Prop :=
  framework.EstablishedLinearizedMassGeneration ->
    framework.EstablishedZeroCouplingModeConversion ->
      framework.EstablishedSemisimpleMassSelection ->
        framework.QuantizationScopeSetup ->
          framework.modelDiscussedMainlyClassicallyAt
              framework.system .quantizationScope ∧
            framework.quantizedTheoryProofAbsentAt
                framework.system .quantizationScope

def QuantumMassConjecture (framework : Framework T) : Prop :=
  framework.EstablishedLinearizedMassGeneration ->
    framework.EstablishedZeroCouplingModeConversion ->
      framework.EstablishedSemisimpleMassSelection ->
        framework.QuantizationScopeSetup ->
          framework.particleMassClaimsConjecturalAt
              framework.gaugeBosonMass framework.system
                .quantizationScope ∧
            framework.particleMassClaimsConjecturalAt
                framework.semisimpleGaugeBosonMass framework.system
                  .quantizationScope ∧
              framework.conjectureBasedOnQuantizedLinearEquationsAt
                  framework.linearApproximation framework.system
                    .quantizationScope ∧
                framework.independentLowestOrderQuantumAgreementNotedAt
                  framework.system .quantizationScope

def EstablishedQuantizationScope (framework : Framework T) : Prop :=
  framework.EstablishedLinearizedMassGeneration ∧
    framework.EstablishedZeroCouplingModeConversion ∧
      framework.EstablishedSemisimpleMassSelection ∧
        framework.QuantizationScopeSetup ∧
          framework.ClassicalScopeAssessment ∧
            framework.QuantumMassConjecture ∧
              framework.modelDiscussedMainlyClassicallyAt
                  framework.system .quantizationScope ∧
                framework.quantizedTheoryProofAbsentAt
                    framework.system .quantizationScope ∧
                  framework.particleMassClaimsConjecturalAt
                      framework.gaugeBosonMass framework.system
                        .quantizationScope ∧
                    framework.particleMassClaimsConjecturalAt
                        framework.semisimpleGaugeBosonMass framework.system
                          .quantizationScope ∧
                      framework.conjectureBasedOnQuantizedLinearEquationsAt
                          framework.linearApproximation framework.system
                            .quantizationScope ∧
                        framework.independentLowestOrderQuantumAgreementNotedAt
                          framework.system .quantizationScope

theorem classical_linearized_result_retains_conjectural_quantum_scope
    (framework : Framework T)
    (linearized : framework.EstablishedLinearizedMassGeneration)
    (zeroCoupling : framework.EstablishedZeroCouplingModeConversion)
    (semisimple : framework.EstablishedSemisimpleMassSelection)
    (setup : framework.QuantizationScopeSetup)
    (classicalScope : framework.ClassicalScopeAssessment)
    (quantumConjecture : framework.QuantumMassConjecture) :
    framework.EstablishedQuantizationScope := by
  rcases classicalScope linearized zeroCoupling semisimple setup with
    ⟨classical, absent⟩
  rcases quantumConjecture linearized zeroCoupling semisimple setup with
    ⟨u1Conjectural, semisimpleConjectural, basedOnLinearization,
      agreement⟩
  exact
    ⟨linearized, zeroCoupling, semisimple, setup, classicalScope,
      quantumConjecture, classical, absent, u1Conjectural,
      semisimpleConjectural, basedOnLinearization, agreement⟩

def CompleteResult (framework : Framework T) : Prop :=
  framework.EstablishedBrokenU1Vacuum ∧
    framework.EstablishedLinearizedMassGeneration ∧
      framework.EstablishedZeroCouplingModeConversion ∧
        framework.EstablishedSemisimpleMassSelection ∧
          framework.EstablishedPhenomenologicalOutlook ∧
            framework.EstablishedQuantizationScope

theorem complete_higgs_1964_logic
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenU1Vacuum)
    (linearized : framework.EstablishedLinearizedMassGeneration)
    (zeroCoupling : framework.EstablishedZeroCouplingModeConversion)
    (semisimple : framework.EstablishedSemisimpleMassSelection)
    (outlook : framework.EstablishedPhenomenologicalOutlook)
    (scope : framework.EstablishedQuantizationScope) :
    framework.CompleteResult :=
  ⟨vacuum, linearized, zeroCoupling, semisimple, outlook, scope⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesSystem .brokenGaugeScalarTheory framework.system ∧
    framework.systemRepresentsWorld
      framework.system .selectedGaugeScalarSystem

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
      T.Vacuum T.OrderParameter T.GaugeField T.ScalarField T.Mass Regime where
  selectedSystem := framework.system
  selectedSymmetryGroup := framework.semisimpleGroup
  selectedBrokenGenerator := framework.brokenGenerator
  selectedResidualGenerator := framework.residualGenerator
  selectedVacuum := framework.vacuum
  selectedVacuumOrder := framework.vacuumOrder
  selectedMassiveGaugeField := framework.massiveGaugeField
  selectedResidualGaugeField := framework.residualGaugeField
  selectedLongitudinalModeSource := framework.goldstoneScalar
  selectedGeneratedMass := framework.semisimpleGaugeBosonMass
  selectedRegime := .semisimpleExtension
  validAt := fun system regime =>
    system = framework.system ∧ regime = .semisimpleExtension ∧
      framework.validity.validAt system regime
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .semisimpleExtension ∧
      framework.semisimpleGaugeTheorySelectedAt
        framework.semisimpleGroup system regime
  localGaugeInvariantAt := fun group system regime =>
    group = framework.semisimpleGroup ∧ system = framework.system ∧
      regime = .semisimpleExtension ∧
        framework.semisimpleLocalGaugeInvarianceAt group system regime
  brokenVacuumSelectedAt := fun vacuum group system regime =>
    vacuum = framework.vacuum ∧ group = framework.semisimpleGroup ∧
      system = framework.system ∧ regime = .semisimpleExtension ∧
        framework.generatorBrokenByVacuumAt
          framework.brokenGenerator vacuum framework.vacuumOrder system regime
  nonzeroOrderAt := fun order vacuum system regime =>
    order = framework.vacuumOrder ∧ vacuum = framework.vacuum ∧
      system = framework.system ∧ regime = .semisimpleExtension ∧
        framework.nonzeroVacuumOrderAt
          order vacuum framework.secondScalar system .gaugeInvariantU1Model
  brokenGeneratorRotatesVacuumAt := fun generator vacuum order system regime =>
    generator = framework.brokenGenerator ∧ vacuum = framework.vacuum ∧
      order = framework.vacuumOrder ∧ system = framework.system ∧
        regime = .semisimpleExtension ∧
          framework.generatorBrokenByVacuumAt
            generator vacuum order system regime
  residualGeneratorStabilizesVacuumAt := fun generator vacuum system regime =>
    generator = framework.residualGenerator ∧ vacuum = framework.vacuum ∧
      system = framework.system ∧ regime = .semisimpleExtension ∧
        framework.generatorPreservesVacuumAt generator vacuum system regime
  gaugeFieldAssociatedToGeneratorAt := fun field generator group system regime =>
    group = framework.semisimpleGroup ∧ system = framework.system ∧
      regime = .semisimpleExtension ∧
        framework.gaugeFieldAssociatedToGeneratorAt
          field generator group system regime
  massGenerationCalculatedAt := fun mass field order system regime =>
    mass = framework.semisimpleGaugeBosonMass ∧
      field = framework.massiveGaugeField ∧
      order = framework.vacuumOrder ∧ system = framework.system ∧
        regime = .semisimpleExtension ∧
          framework.semisimpleGaugeBosonMassCalculatedAt
            mass field framework.brokenGenerator system .semisimpleExtension
  gaugeInvarianceMaintainedAt := fun group field mass system regime =>
    group = framework.semisimpleGroup ∧ field = framework.massiveGaugeField ∧
      mass = framework.semisimpleGaugeBosonMass ∧ system = framework.system ∧
        regime = .semisimpleExtension ∧
          framework.semisimpleGaugeInvarianceMaintainedWithMassAt
            group field mass system regime
  brokenDirectionGaugeFieldMassiveAt :=
    fun field generator mass system regime =>
      field = framework.massiveGaugeField ∧
        generator = framework.brokenGenerator ∧
          mass = framework.semisimpleGaugeBosonMass ∧
            system = framework.system ∧
            regime = .semisimpleExtension ∧
              framework.brokenDirectionGaugeFieldMassiveAt
                field generator mass system regime
  residualDirectionGaugeFieldMasslessAt :=
    fun field generator system regime =>
      field = framework.residualGaugeField ∧
        generator = framework.residualGenerator ∧
          system = framework.system ∧ regime = .semisimpleExtension ∧
            framework.residualGaugeFieldMasslessAt
              field generator system regime
  brokenVacuumModeSuppliesLongitudinalResponseAt :=
    fun mode field generator system regime =>
      mode = framework.goldstoneScalar ∧ field = framework.massiveGaugeField ∧
        generator = framework.brokenGenerator ∧ system = framework.system ∧
          regime = .semisimpleExtension ∧
            framework.massiveVectorLongitudinalModeIdentifiedAt
                field mode system .linearizedBrokenVacuum ∧
              framework.longitudinalModeTendsToGoldstoneAt
                  field mode framework.gaugeCoupling system
                    .zeroCouplingLimit ∧
                framework.degreesOfFreedomReassignedAt
                  mode field system .zeroCouplingLimit
  scopeQualifiedAt := fun system regime =>
    system = framework.system ∧ regime = .semisimpleExtension ∧
      framework.modelDiscussedMainlyClassicallyAt
          system .quantizationScope ∧
        framework.quantizedTheoryProofAbsentAt system .quantizationScope ∧
          framework.particleMassClaimsConjecturalAt
              framework.semisimpleGaugeBosonMass system .quantizationScope ∧
            framework.conjectureBasedOnQuantizedLinearEquationsAt
                framework.linearApproximation system .quantizationScope ∧
              framework.independentLowestOrderQuantumAgreementNotedAt
                system .quantizationScope

def selectedGaugeFieldMassGenerationModel
    (framework : Framework T) :
    GaugeFieldMassGenerationModel T.System T.SymmetryGroup T.Generator
      T.Vacuum T.OrderParameter T.GaugeField T.ScalarField T.Mass Regime :=
  framework.selectedGaugeFieldMassGenerationContext.selectedModel

theorem gauge_mass_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.SelectedGaugeMassSemanticsAt
        framework.selectedGaugeFieldMassGenerationModel :=
  rfl

/--
The raw paper-local inputs constituting Higgs's gauge-mass derivation. They
retain the classical linearization, zero-coupling mode conversion, semisimple
selection, and explicitly conjectural quantized-theory scope.
-/
def HiggsGaugeMassDerivationObtains
    (framework : Framework T) : HiggsGaugeMassDerivation -> Prop
  | .linearizedU1ModeConversionSemisimpleSelectionAndConjecturalQuantumScope =>
      framework.BrokenU1Setup ∧
        framework.BrokenU1VacuumSelection ∧
          framework.LinearizedMassSetup ∧
            framework.LinearizedMassCalculation ∧
              framework.ZeroCouplingSetup ∧
                framework.ZeroCouplingModeBridge ∧
                  framework.SemisimpleExtensionSetup ∧
                    framework.SemisimpleMassCalculation ∧
                      framework.QuantizationScopeSetup ∧
                        framework.ClassicalScopeAssessment ∧
                          framework.QuantumMassConjecture

def selectedGaugeFieldMassGenerationInterpretation
    (framework : Framework T) :
    GaugeFieldMassGenerationInterpretation Theory World T.System
      T.SymmetryGroup T.Generator T.Vacuum T.OrderParameter T.GaugeField
        T.ScalarField T.Mass Regime where
  theoryUsesGaugeMassModel := fun theory model =>
    theory = .brokenGaugeScalarTheory ∧
      framework.theoryUsesSystem theory model.system
  gaugeMassModelRepresentsWorld := fun model world =>
    world = .selectedGaugeScalarSystem ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .brokenGaugeScalarTheory ∧
      (framework.selectedGaugeFieldMassGenerationContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedGaugeScalarSystem ∧
      (framework.selectedGaugeFieldMassGenerationContext
        |>.SharedClaimHoldsAt model claim)

/--
The shared setup recovers the semisimple premises that are genuinely common
to the adapter. Representation choices remain paper-local, while distinct
broken and residual directions are retained directly by the generic
gauge-mass setup.
-/
theorem shared_gauge_mass_setup_recovers_semisimple_extension_setup
    (framework : Framework T)
    (scalarRepresentation :
      framework.scalarRepresentationSelectedAt
        framework.scalarRepresentation framework.secondScalar
          framework.semisimpleGroup framework.system .semisimpleExtension)
    (adjointRepresentation :
      framework.gaugeFieldAdjointRepresentationAt
        framework.adjointRepresentation framework.massiveGaugeField
          framework.semisimpleGroup framework.system .semisimpleExtension)
    (sharedSetup :
      framework.selectedGaugeFieldMassGenerationContext
        |>.GaugeMassSetupAt
          framework.selectedGaugeFieldMassGenerationModel) :
    framework.SemisimpleExtensionSetup := by
  rcases sharedSetup with
    ⟨valid, selected, localGauge, _brokenVacuum, _nonzeroOrder,
      broken, residual, massiveAssociated, residualAssociated,
      distinctGenerators, distinctGaugeFields⟩
  rcases valid with ⟨_system, _regime, validSemisimple⟩
  rcases selected with ⟨_system, _regime, semisimpleSelected⟩
  rcases localGauge with
    ⟨_group, _system, _regime, semisimpleInvariant⟩
  rcases broken with
    ⟨_generator, _vacuum, _order, _system, _regime, brokenGenerator⟩
  rcases residual with
    ⟨_generator, _vacuum, _system, _regime, residualGenerator⟩
  rcases massiveAssociated with
    ⟨_group, _system, _regime, massiveAssociated⟩
  rcases residualAssociated with
    ⟨_group, _system, _regime, residualAssociated⟩
  exact
    ⟨validSemisimple, semisimpleSelected, semisimpleInvariant,
      scalarRepresentation, adjointRepresentation, brokenGenerator,
      residualGenerator, massiveAssociated, residualAssociated,
      distinctGenerators, distinctGaugeFields⟩

theorem higgs_routes_make_shared_gauge_mass_route_applicable
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenU1Vacuum)
    (linearized : framework.EstablishedLinearizedMassGeneration)
    (zeroCoupling : framework.EstablishedZeroCouplingModeConversion)
    (semisimple : framework.EstablishedSemisimpleMassSelection)
    (scope : framework.EstablishedQuantizationScope) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.GaugeFieldMassGenerationRouteApplicableAt
        framework.selectedGaugeFieldMassGenerationModel := by
  have linearizedResult := linearized
  have zeroCouplingResult := zeroCoupling
  rcases vacuum with
    ⟨_vacuumSetup, _vacuumSelection, _stationary, _positive, nonzero,
      _brokenU1⟩
  rcases linearized with
    ⟨_linearizedVacuum, linearizedSetup, _linearizedCalculation, _equations,
      _redefinition, _transformed, _transverse, _vectorMass, _radialMass,
      _gradientInvariant, _formula⟩
  rcases linearizedSetup with
    ⟨_validLinearized, _smallOscillation⟩
  rcases zeroCoupling with
    ⟨_zeroLinearized, _zeroSetup, _zeroBridge, _scalarMassless,
      _vectorMassless, longitudinal, longitudinalLimit, reassigned⟩
  rcases semisimple with
    ⟨_semisimpleLinearized, semisimpleSetup, semisimpleCalculation,
      _combined, _semisimpleMass, _semisimpleInvariant, _massBridge,
      _massive, _massless, _residualSymmetry⟩
  rcases semisimpleSetup with
    ⟨validSemisimple, semisimpleSelected, semisimpleInvariant,
      scalarRepresentation, adjointRepresentation, brokenGenerator,
      residualGenerator, massiveAssociated, residualAssociated,
      distinctDirections⟩
  rcases scope with
    ⟨_scopeLinearized, _scopeZeroCoupling, _scopeSemisimple, scopeSetup,
      classicalScope, quantumConjecture, _classical, _absent,
      _u1Conjectural, _semisimpleConjectural, _basedOnLinearization,
      _agreement⟩
  have sharedSetup :
      framework.selectedGaugeFieldMassGenerationContext
        |>.GaugeMassSetupAt
          framework.selectedGaugeFieldMassGenerationModel :=
    ⟨⟨rfl, rfl, validSemisimple⟩,
      ⟨rfl, rfl, semisimpleSelected⟩,
      ⟨rfl, rfl, rfl, semisimpleInvariant⟩,
      ⟨rfl, rfl, rfl, rfl, brokenGenerator⟩,
      ⟨rfl, rfl, rfl, rfl, nonzero⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, brokenGenerator⟩,
      ⟨rfl, rfl, rfl, rfl, residualGenerator⟩,
      ⟨rfl, rfl, rfl, massiveAssociated⟩,
      ⟨rfl, rfl, rfl, residualAssociated⟩,
      distinctDirections.1, distinctDirections.2⟩
  have massRoute :
      framework.selectedGaugeFieldMassGenerationContext
        |>.MassGenerationCalculationAt
          framework.selectedGaugeFieldMassGenerationModel := by
    intro setup
    have semisimpleSetupFromShared :=
      framework.shared_gauge_mass_setup_recovers_semisimple_extension_setup
        scalarRepresentation adjointRepresentation setup
    rcases semisimpleCalculation linearizedResult semisimpleSetupFromShared with
      ⟨_combined, semisimpleMass, semisimpleInvariant, _bridge,
        _massless, _residual⟩
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, semisimpleMass⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, semisimpleInvariant⟩⟩
  have brokenBridge :
      framework.selectedGaugeFieldMassGenerationContext
        |>.BrokenDirectionMassBridgeAt
          framework.selectedGaugeFieldMassGenerationModel := by
    intro setup sharedMass
    have semisimpleSetupFromShared :=
      framework.shared_gauge_mass_setup_recovers_semisimple_extension_setup
        scalarRepresentation adjointRepresentation setup
    rcases semisimpleCalculation linearizedResult semisimpleSetupFromShared with
      ⟨_combined, _replayedMass, _invariant, massBridge,
        _massless, _residual⟩
    rcases sharedMass with
      ⟨_mass, _field, _order, _system, _regime, semisimpleMass⟩
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, massBridge semisimpleMass⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, longitudinal, longitudinalLimit,
          reassigned⟩⟩
  have residualRoute :
      framework.selectedGaugeFieldMassGenerationContext
        |>.ResidualMasslessnessCalculationAt
          framework.selectedGaugeFieldMassGenerationModel := by
    intro setup
    have semisimpleSetupFromShared :=
      framework.shared_gauge_mass_setup_recovers_semisimple_extension_setup
        scalarRepresentation adjointRepresentation setup
    rcases semisimpleCalculation linearizedResult semisimpleSetupFromShared with
      ⟨_combined, _mass, _invariant, _bridge, massless, _residual⟩
    exact ⟨rfl, rfl, rfl, rfl, massless⟩
  have scopeRoute :
      framework.selectedGaugeFieldMassGenerationContext
        |>.ScopeAssessmentAt
          framework.selectedGaugeFieldMassGenerationModel := by
    intro setup
    have semisimpleSetupFromShared :=
      framework.shared_gauge_mass_setup_recovers_semisimple_extension_setup
        scalarRepresentation adjointRepresentation setup
    have reconstructedSemisimple :=
      framework.broken_directions_become_massive_while_residual_directions_stay_massless
        linearizedResult semisimpleSetupFromShared semisimpleCalculation
    rcases classicalScope linearizedResult zeroCouplingResult
        reconstructedSemisimple scopeSetup with
      ⟨classical, absent⟩
    rcases quantumConjecture linearizedResult zeroCouplingResult
        reconstructedSemisimple scopeSetup with
      ⟨_u1Conjectural, semisimpleConjectural, basedOnLinearization,
        agreement⟩
    exact
      ⟨rfl, rfl, classical, absent, semisimpleConjectural,
        basedOnLinearization, agreement⟩
  exact
    framework.selectedGaugeFieldMassGenerationContext
      |>.setup_and_calculations_make_gauge_mass_route_applicable
        framework.gauge_mass_model_retains_paper_semantics sharedSetup
          massRoute brokenBridge residualRoute scopeRoute

/--
The source-ordered U(1), linearized, zero-coupling, semisimple, and scope
inputs reconstruct the shared route without accepting a shared established or
nonvacuous endpoint.
-/
theorem higgs_source_inputs_make_shared_gauge_mass_route_applicable
    (framework : Framework T)
    (vacuumSetup : framework.BrokenU1Setup)
    (vacuumSelection : framework.BrokenU1VacuumSelection)
    (linearizedSetup : framework.LinearizedMassSetup)
    (linearizedCalculation : framework.LinearizedMassCalculation)
    (zeroCouplingSetup : framework.ZeroCouplingSetup)
    (zeroCouplingBridge : framework.ZeroCouplingModeBridge)
    (semisimpleSetup : framework.SemisimpleExtensionSetup)
    (semisimpleCalculation : framework.SemisimpleMassCalculation)
    (scopeSetup : framework.QuantizationScopeSetup)
    (classicalScope : framework.ClassicalScopeAssessment)
    (quantumConjecture : framework.QuantumMassConjecture) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.GaugeFieldMassGenerationRouteApplicableAt
        framework.selectedGaugeFieldMassGenerationModel := by
  have vacuum :=
    framework.stationary_nonzero_vacuum_breaks_the_u1_symmetry
      vacuumSetup vacuumSelection
  have formula :=
    framework
      |>.linearized_calculation_retains_equations_three_and_four_gauge_mass_formula
        vacuum linearizedSetup linearizedCalculation
  have linearized :=
    framework.linearized_equations_give_a_transverse_massive_vector
      vacuum linearizedSetup linearizedCalculation formula
  have zeroCoupling :=
    framework.longitudinal_vector_mode_returns_to_the_goldstone_scalar
      linearized zeroCouplingSetup zeroCouplingBridge
  have semisimple :=
    framework.broken_directions_become_massive_while_residual_directions_stay_massless
      linearized semisimpleSetup semisimpleCalculation
  have scope :=
    framework.classical_linearized_result_retains_conjectural_quantum_scope
      linearized zeroCoupling semisimple scopeSetup classicalScope
        quantumConjecture
  exact
    framework.higgs_routes_make_shared_gauge_mass_route_applicable
      vacuum linearized zeroCoupling semisimple scope

/--
The raw Higgs stages realize the shared mechanistic explanation without
accepting any packaged paper or shared terminal result as a premise.
-/
theorem higgs_source_inputs_realize_mechanistic_gauge_field_mass_generation
    (framework : Framework T)
    (vacuumSetup : framework.BrokenU1Setup)
    (vacuumSelection : framework.BrokenU1VacuumSelection)
    (linearizedSetup : framework.LinearizedMassSetup)
    (linearizedCalculation : framework.LinearizedMassCalculation)
    (zeroCouplingSetup : framework.ZeroCouplingSetup)
    (zeroCouplingBridge : framework.ZeroCouplingModeBridge)
    (semisimpleSetup : framework.SemisimpleExtensionSetup)
    (semisimpleCalculation : framework.SemisimpleMassCalculation)
    (scopeSetup : framework.QuantizationScopeSetup)
    (classicalScope : framework.ClassicalScopeAssessment)
    (quantumConjecture : framework.QuantumMassConjecture) :
    framework.selectedGaugeFieldMassGenerationModel
      |>.DirectMechanisticGaugeFieldMassGenerationExplanationAt :=
  framework.selectedGaugeFieldMassGenerationContext
    |>.applicable_route_realizes_mechanistic_gauge_field_mass_generation
      (framework.higgs_source_inputs_make_shared_gauge_mass_route_applicable
        vacuumSetup vacuumSelection linearizedSetup linearizedCalculation
          zeroCouplingSetup zeroCouplingBridge semisimpleSetup
            semisimpleCalculation scopeSetup classicalScope quantumConjecture)

/--
Higgs's linearized U(1), Goldstone-mode-conversion, and semisimple route
realizes a source-sensitive explanation without identifying it with
Englert-Brout's lowest-order vacuum-polarization derivation.

Primary-source anchors: journal p. 508, Eqs. (1)-(4), for the linearized
classical calculation and zero-coupling mode conversion, and pp. 508-509 for
the semisimple residual pattern and conjectural quantized-theory scope.
-/
theorem
    higgs_source_inputs_realize_source_structural_gauge_field_mass_generation_explanation
    (framework : Framework T)
    (vacuumSetup : framework.BrokenU1Setup)
    (vacuumSelection : framework.BrokenU1VacuumSelection)
    (linearizedSetup : framework.LinearizedMassSetup)
    (linearizedCalculation : framework.LinearizedMassCalculation)
    (zeroCouplingSetup : framework.ZeroCouplingSetup)
    (zeroCouplingBridge : framework.ZeroCouplingModeBridge)
    (semisimpleSetup : framework.SemisimpleExtensionSetup)
    (semisimpleCalculation : framework.SemisimpleMassCalculation)
    (scopeSetup : framework.QuantizationScopeSetup)
    (classicalScope : framework.ClassicalScopeAssessment)
    (quantumConjecture : framework.QuantumMassConjecture) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.SourceStructuralGaugeFieldMassGenerationExplanationAt
        framework.selectedGaugeFieldMassGenerationModel
          .linearizedU1ModeConversionSemisimpleSelectionAndConjecturalQuantumScope
            framework.HiggsGaugeMassDerivationObtains := by
  have route :=
    framework.higgs_source_inputs_make_shared_gauge_mass_route_applicable
      vacuumSetup vacuumSelection linearizedSetup linearizedCalculation
        zeroCouplingSetup zeroCouplingBridge semisimpleSetup
          semisimpleCalculation scopeSetup classicalScope quantumConjecture
  exact
    framework.selectedGaugeFieldMassGenerationContext
      |>.source_derivation_and_applicable_route_realize_structural_gauge_field_mass_generation_explanation
        .linearizedU1ModeConversionSemisimpleSelectionAndConjecturalQuantumScope
          framework.HiggsGaugeMassDerivationObtains
            ⟨vacuumSetup, vacuumSelection, linearizedSetup,
              linearizedCalculation, zeroCouplingSetup, zeroCouplingBridge,
              semisimpleSetup, semisimpleCalculation, scopeSetup,
              classicalScope, quantumConjecture⟩ route

theorem higgs_routes_establish_shared_gauge_field_mass_generation
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenU1Vacuum)
    (linearized : framework.EstablishedLinearizedMassGeneration)
    (zeroCoupling : framework.EstablishedZeroCouplingModeConversion)
    (semisimple : framework.EstablishedSemisimpleMassSelection)
    (scope : framework.EstablishedQuantizationScope) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.EstablishedGaugeFieldMassGenerationAt
        framework.selectedGaugeFieldMassGenerationModel :=
  framework.selectedGaugeFieldMassGenerationContext
    |>.applicable_route_establishes_gauge_field_mass_generation
      (framework.higgs_routes_make_shared_gauge_mass_route_applicable
        vacuum linearized zeroCoupling semisimple scope)

theorem higgs_routes_establish_nonvacuous_shared_gauge_mass_generation
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenU1Vacuum)
    (linearized : framework.EstablishedLinearizedMassGeneration)
    (zeroCoupling : framework.EstablishedZeroCouplingModeConversion)
    (semisimple : framework.EstablishedSemisimpleMassSelection)
    (scope : framework.EstablishedQuantizationScope) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.NonvacuousGaugeFieldMassGenerationAt
        framework.selectedGaugeFieldMassGenerationModel :=
  framework.selectedGaugeFieldMassGenerationContext
    |>.established_gauge_mass_exhibits_nonvacuous_generation
      (framework
        |>.higgs_routes_establish_shared_gauge_field_mass_generation
          vacuum linearized zeroCoupling semisimple scope)

theorem higgs_routes_realize_mechanistic_gauge_field_mass_generation
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenU1Vacuum)
    (linearized : framework.EstablishedLinearizedMassGeneration)
    (zeroCoupling : framework.EstablishedZeroCouplingModeConversion)
    (semisimple : framework.EstablishedSemisimpleMassSelection)
    (scope : framework.EstablishedQuantizationScope) :
    framework.selectedGaugeFieldMassGenerationModel
      |>.DirectMechanisticGaugeFieldMassGenerationExplanationAt :=
  framework.selectedGaugeFieldMassGenerationContext
    |>.established_gauge_mass_realizes_mechanistic_explanation
      (framework
        |>.higgs_routes_establish_shared_gauge_field_mass_generation
          vacuum linearized zeroCoupling semisimple scope)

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
          .brokenGaugeScalarTheory .selectedGaugeScalarSystem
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

theorem higgs_routes_establish_grounded_shared_gauge_mass_generation
    (framework : Framework T)
    (vacuum : framework.EstablishedBrokenU1Vacuum)
    (linearized : framework.EstablishedLinearizedMassGeneration)
    (zeroCoupling : framework.EstablishedZeroCouplingModeConversion)
    (semisimple : framework.EstablishedSemisimpleMassSelection)
    (scope : framework.EstablishedQuantizationScope)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedGaugeFieldMassGenerationContext
      |>.TheoryModelGroundedGaugeFieldMassGenerationAt
        framework.selectedGaugeFieldMassGenerationInterpretation
          .brokenGaugeScalarTheory .selectedGaugeScalarSystem
            framework.selectedGaugeFieldMassGenerationModel := by
  have route :=
    framework.higgs_routes_make_shared_gauge_mass_route_applicable
      vacuum linearized zeroCoupling semisimple scope
  apply
    framework.selectedGaugeFieldMassGenerationContext
      |>.established_gauge_mass_and_grounding_establish_grounded_result
        framework.selectedGaugeFieldMassGenerationInterpretation
  · exact
      framework.selectedGaugeFieldMassGenerationContext
        |>.applicable_route_establishes_gauge_field_mass_generation route
  · exact framework.gauge_mass_model_inputs_establish_theory_model_grounding
      route.2.1 grounding

theorem grounded_higgs_gauge_mass_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedGaugeFieldMassGenerationContext
        |>.TheoryModelGroundedGaugeFieldMassGenerationAt
          framework.selectedGaugeFieldMassGenerationInterpretation
            .brokenGaugeScalarTheory .selectedGaugeScalarSystem
              framework.selectedGaugeFieldMassGenerationModel) :
    forall claim : GaugeFieldMassGenerationClaim,
      ((framework.selectedGaugeFieldMassGenerationContext
        |>.toTheoryModelContext
          framework.selectedGaugeFieldMassGenerationInterpretation)
        |>.theoryEntails
          (GaugeFieldMassGenerationContext.gaugeMassTheoryAt
            Theory.brokenGaugeScalarTheory
              framework.selectedGaugeFieldMassGenerationModel) claim ()) ∧
        ((framework.selectedGaugeFieldMassGenerationContext
          |>.toTheoryModelContext
            framework.selectedGaugeFieldMassGenerationInterpretation)
          |>.trueIn
            (GaugeFieldMassGenerationContext.gaugeMassWorldAt
              World.selectedGaugeScalarSystem
                framework.selectedGaugeFieldMassGenerationModel) claim ()) :=
  framework.selectedGaugeFieldMassGenerationContext
    |>.grounded_gauge_mass_transfers_all_claims_to_theory_and_world
      framework.selectedGaugeFieldMassGenerationInterpretation grounded

namespace Countermodels

/- The reduced component model retains the transformed field, its divergence,
   and the equation-(4) field-strength divergence needed for the finite
   counterexamples below. -/
structure ReducedLinearizedGaugeMassModel where
  couplingValue : Real
  vacuumOrderValue : Real
  gaugePotentialValue : Real
  goldstoneGradientValue : Real
  transformedVectorValue : Real
  transformedVectorDivergenceValue : Real
  fieldStrengthDivergenceValue : Real

def HasBrokenU1VacuumAt
    (model : ReducedLinearizedGaugeMassModel) : Prop :=
  model.couplingValue ≠ 0 ∧ model.vacuumOrderValue ≠ 0

def RealizesPrintedVectorEquationFourAt
    (model : ReducedLinearizedGaugeMassModel) : Prop :=
  model.transformedVectorDivergenceValue = 0 ∧
    model.fieldStrengthDivergenceValue +
        equationFourVectorMassSquaredCoefficientValue model.couplingValue
          model.vacuumOrderValue * model.transformedVectorValue = 0

def namedGaugeMassCalculationWithoutEquationFour :
    ReducedLinearizedGaugeMassModel where
  couplingValue := 1
  vacuumOrderValue := 1
  gaugePotentialValue := 1
  goldstoneGradientValue := 0
  transformedVectorValue := 1
  transformedVectorDivergenceValue := 0
  fieldStrengthDivergenceValue := 0

theorem named_gauge_mass_calculation_does_not_supply_equation_four_coefficient :
    HasBrokenU1VacuumAt namedGaugeMassCalculationWithoutEquationFour ∧
      namedGaugeMassCalculationWithoutEquationFour.transformedVectorValue ≠ 0 ∧
        ¬RealizesPrintedVectorEquationFourAt
          namedGaugeMassCalculationWithoutEquationFour := by
  norm_num [HasBrokenU1VacuumAt, RealizesPrintedVectorEquationFourAt,
    equationFourVectorMassSquaredCoefficientValue,
    namedGaugeMassCalculationWithoutEquationFour]

def RealizesReducedEquationsThreeAndFourAt
    (model : ReducedLinearizedGaugeMassModel) : Prop :=
  model.transformedVectorValue =
      model.gaugePotentialValue -
        equationThreeGradientCoefficientValue model.couplingValue
            model.vacuumOrderValue * model.goldstoneGradientValue ∧
    model.transformedVectorDivergenceValue = 0 ∧
      model.fieldStrengthDivergenceValue +
          equationFourVectorMassSquaredCoefficientValue model.couplingValue
              model.vacuumOrderValue * model.transformedVectorValue = 0

def brokenVacuumWithoutLinearizedEquation :
    ReducedLinearizedGaugeMassModel where
  couplingValue := 1
  vacuumOrderValue := 1
  gaugePotentialValue := 1
  goldstoneGradientValue := 0
  transformedVectorValue := 1
  transformedVectorDivergenceValue := 0
  fieldStrengthDivergenceValue := 0

theorem broken_vacuum_does_not_supply_linearized_field_equations :
    HasBrokenU1VacuumAt brokenVacuumWithoutLinearizedEquation ∧
      ¬RealizesReducedEquationsThreeAndFourAt
        brokenVacuumWithoutLinearizedEquation := by
  norm_num [HasBrokenU1VacuumAt, RealizesReducedEquationsThreeAndFourAt,
    equationThreeGradientCoefficientValue,
    equationFourVectorMassSquaredCoefficientValue,
    brokenVacuumWithoutLinearizedEquation]

structure ReducedCouplingLimitModel where
  couplingValue : Real
  vacuumOrderValue : Real
  finiteCouplingVectorMassSquareValue : Real
  uncoupledScalarMassSquareValue : Real
  uncoupledVectorMassSquareValue : Real
  longitudinalModeAmplitudeValue : Real
  goldstoneModeAmplitudeValue : Real

def RealizesFiniteCouplingVectorMassAt
    (model : ReducedCouplingLimitModel) : Prop :=
  model.couplingValue ≠ 0 ∧ model.vacuumOrderValue ≠ 0 ∧
    model.finiteCouplingVectorMassSquareValue =
      equationFourVectorMassSquaredCoefficientValue model.couplingValue
        model.vacuumOrderValue

def RealizesZeroCouplingModeBridgeAt
    (model : ReducedCouplingLimitModel) : Prop :=
  model.uncoupledScalarMassSquareValue = 0 ∧
    model.uncoupledVectorMassSquareValue = 0 ∧
      model.longitudinalModeAmplitudeValue =
        model.goldstoneModeAmplitudeValue

def finiteVectorMassWithoutZeroCouplingBridge : ReducedCouplingLimitModel where
  couplingValue := 1
  vacuumOrderValue := 1
  finiteCouplingVectorMassSquareValue := 1
  uncoupledScalarMassSquareValue := 1
  uncoupledVectorMassSquareValue := 0
  longitudinalModeAmplitudeValue := 1
  goldstoneModeAmplitudeValue := 0

theorem massive_vector_does_not_supply_the_zero_coupling_mode_bridge :
    RealizesFiniteCouplingVectorMassAt finiteVectorMassWithoutZeroCouplingBridge ∧
      ¬RealizesZeroCouplingModeBridgeAt
        finiteVectorMassWithoutZeroCouplingBridge := by
  norm_num [RealizesFiniteCouplingVectorMassAt,
    RealizesZeroCouplingModeBridgeAt,
    equationFourVectorMassSquaredCoefficientValue,
    finiteVectorMassWithoutZeroCouplingBridge]

structure ReducedU1SemisimpleMassModel where
  couplingValue : Real
  vacuumOrderValue : Real
  u1VectorMassSquareValue : Real
  brokenDirectionMassSquareValue : Real
  residualDirectionMassSquareValue : Real

def RealizesU1VectorMassAt
    (model : ReducedU1SemisimpleMassModel) : Prop :=
  model.couplingValue ≠ 0 ∧ model.vacuumOrderValue ≠ 0 ∧
    model.u1VectorMassSquareValue =
      equationFourVectorMassSquaredCoefficientValue model.couplingValue
        model.vacuumOrderValue

def RealizesSemisimpleMassPatternAt
    (model : ReducedU1SemisimpleMassModel) : Prop :=
  0 < model.brokenDirectionMassSquareValue ∧
    model.residualDirectionMassSquareValue = 0

def u1MassWithoutSemisimplePattern : ReducedU1SemisimpleMassModel where
  couplingValue := 1
  vacuumOrderValue := 1
  u1VectorMassSquareValue := 1
  brokenDirectionMassSquareValue := 0
  residualDirectionMassSquareValue := 1

theorem u1_mass_does_not_supply_a_semisimple_component_mass :
    RealizesU1VectorMassAt u1MassWithoutSemisimplePattern ∧
      ¬RealizesSemisimpleMassPatternAt u1MassWithoutSemisimplePattern := by
  norm_num [RealizesU1VectorMassAt, RealizesSemisimpleMassPatternAt,
    equationFourVectorMassSquaredCoefficientValue,
    u1MassWithoutSemisimplePattern]

def brokenDirectionWithMasslessResidual : ReducedU1SemisimpleMassModel where
  couplingValue := 1
  vacuumOrderValue := 1
  u1VectorMassSquareValue := 1
  brokenDirectionMassSquareValue := 1
  residualDirectionMassSquareValue := 0

theorem a_broken_direction_does_not_make_residual_gauge_fields_massive :
    RealizesU1VectorMassAt brokenDirectionWithMasslessResidual ∧
      RealizesSemisimpleMassPatternAt brokenDirectionWithMasslessResidual ∧
        ¬(0 < brokenDirectionWithMasslessResidual.residualDirectionMassSquareValue) := by
  norm_num [RealizesU1VectorMassAt, RealizesSemisimpleMassPatternAt,
    equationFourVectorMassSquaredCoefficientValue,
    brokenDirectionWithMasslessResidual]

structure ReducedClassicalMassClaimModel where
  couplingValue : Real
  vacuumOrderValue : Real
  classicalLinearizedData : ReducedLinearizedGaugeMassModel
  classicalVectorMassSquareValue : Real
  quantizedInversePropagatorAt : Real -> Real
  quantizedPoleMassSquareValue : Real
  quantizedPoleResidueValue : Real

def RealizesLinearizedClassicalMassAt
    (model : ReducedClassicalMassClaimModel) : Prop :=
  model.classicalLinearizedData.couplingValue = model.couplingValue ∧
    model.classicalLinearizedData.vacuumOrderValue = model.vacuumOrderValue ∧
      HasBrokenU1VacuumAt model.classicalLinearizedData ∧
        RealizesReducedEquationsThreeAndFourAt
            model.classicalLinearizedData ∧
          model.classicalVectorMassSquareValue =
            equationFourVectorMassSquaredCoefficientValue
              model.couplingValue model.vacuumOrderValue

def RealizesQuantizedVectorMassPoleAt
    (model : ReducedClassicalMassClaimModel) : Prop :=
  model.quantizedPoleMassSquareValue =
      model.classicalVectorMassSquareValue ∧
    model.quantizedInversePropagatorAt
        model.quantizedPoleMassSquareValue = 0 ∧
      0 < model.quantizedPoleResidueValue

def classicalMassWithoutQuantizedProof : ReducedClassicalMassClaimModel where
  couplingValue := 1
  vacuumOrderValue := 1
  classicalLinearizedData :=
    { couplingValue := 1
      vacuumOrderValue := 1
      gaugePotentialValue := 1
      goldstoneGradientValue := 0
      transformedVectorValue := 1
      transformedVectorDivergenceValue := 0
      fieldStrengthDivergenceValue := -1 }
  classicalVectorMassSquareValue := 1
  quantizedInversePropagatorAt := fun invariantMassSquare =>
    invariantMassSquare
  quantizedPoleMassSquareValue := 1
  quantizedPoleResidueValue := 1

theorem linearized_classical_mass_does_not_supply_a_quantized_theory_proof :
    RealizesLinearizedClassicalMassAt classicalMassWithoutQuantizedProof ∧
      ¬RealizesQuantizedVectorMassPoleAt classicalMassWithoutQuantizedProof := by
  constructor
  · norm_num [RealizesLinearizedClassicalMassAt,
      HasBrokenU1VacuumAt, RealizesReducedEquationsThreeAndFourAt,
      equationThreeGradientCoefficientValue,
      equationFourVectorMassSquaredCoefficientValue,
      classicalMassWithoutQuantizedProof]
  · norm_num [RealizesQuantizedVectorMassPoleAt,
      classicalMassWithoutQuantizedProof]

theorem technical_completion_does_not_supply_theory_world_grounding :
    PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedContext.EstablishedGaugeFieldMassGenerationAt
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedModel ∧
      ¬PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedContext.TheoryModelGroundingAt
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.rejectingInterpretation
          () ()
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completedModel :=
  PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.completed_technical_route_does_not_supply_grounding

theorem theory_world_grounding_does_not_reconstruct_technical_routes :
    PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteContext.TheoryModelGroundingAt
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.allClaimsDeclaredTrue
          () ()
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteModel ∧
      ¬PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteContext.GaugeFieldMassGenerationRouteApplicableAt
        PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.groundingWithoutRouteModel :=
  PhysicsLogic.Framework.GaugeFieldMassGenerationContext.Countermodels.theory_model_grounding_does_not_supply_the_technical_route

end Countermodels

end Framework

end PhysicsLogic.Papers.Higgs1964
