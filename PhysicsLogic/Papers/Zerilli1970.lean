import PhysicsLogic.Framework.SchwarzschildMasterEquationReduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic

/-!
# Formal Logic of Zerilli 1970

This module parses the original two-page Letter deriving a single
Schrodinger-type master equation for even-parity perturbations of the
Schwarzschild background. The inherited parity setup, corrected coupled
equations, transformation construction, effective potential, and limited
application claim remain separate routes. No stability theorem is attributed
to the paper.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zerilli1970

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe
  uSystem uMetric uPerturbation uParity uAngularMode uGauge uEquation
  uTransformation uCoordinate uPotential uFrequency uCoefficient
  uApplication

inductive Regime where
  | inheritedParitySetup
  | correctedEvenSystem
  | transformationConstruction
  | evenMasterEquation
  | applicationScope
deriving DecidableEq, Repr

inductive Theory where
  | linearizedVacuumGeneralRelativity
deriving DecidableEq, Repr

inductive World where
  | evenParitySchwarzschildPerturbation
deriving DecidableEq, Repr

/-- The paper-local route to the even-parity Schwarzschild master equation. -/
inductive ZerilliEvenMasterDerivation where
  | correctedCoupledSystemNonuniqueTransformAndPotential
deriving DecidableEq, Repr

structure ZerilliTypes where
  System : Type uSystem
  Metric : Type uMetric
  Perturbation : Type uPerturbation
  Parity : Type uParity
  AngularMode : Type uAngularMode
  Gauge : Type uGauge
  Equation : Type uEquation
  Transformation : Type uTransformation
  Coordinate : Type uCoordinate
  Potential : Type uPotential
  Frequency : Type uFrequency
  CoefficientFunction : Type uCoefficient
  Application : Type uApplication

structure Framework (T : ZerilliTypes) where
  system : T.System
  schwarzschildMetric : T.Metric
  evenPerturbation : T.Perturbation
  evenParity : T.Parity
  angularMode : T.AngularMode
  canonicalGauge : T.Gauge
  correctedEvenEquations : T.Equation
  coupledFirstOrderSystem : T.Equation
  algebraicIdentity : T.Equation
  transformedFirstOrderSystem : T.Equation
  evenMasterEquation : T.Equation
  transformation : T.Transformation
  tortoiseCoordinate : T.Coordinate
  evenEffectivePotential : T.Potential
  frequency : T.Frequency
  selectedCoefficientFunction : T.CoefficientFunction
  radiationApplication : T.Application

  schwarzschildMassValueAt : T.Metric -> Real
  angularMomentumNumberAt : T.AngularMode -> Nat
  separationParameterValueAt : T.AngularMode -> Real
  frequencyValueAt : T.Frequency -> Complex
  transformationFValueAt : T.Transformation -> Real -> Complex
  transformationGValueAt : T.Transformation -> Real -> Complex
  transformationHValueAt : T.Transformation -> Real -> Complex
  transformationKValueAt : T.Transformation -> Real -> Complex
  radialDerivativeWithRespectToTortoiseValueAt :
    T.Coordinate -> T.Metric -> Real -> Real
  tortoiseCoordinateValueAt : T.Coordinate -> Real -> Real
  transformedKValueAt : T.Transformation -> Real -> Complex
  transformedRValueAt : T.Transformation -> Real -> Complex
  transformedKFirstTortoiseDerivativeValueAt :
    T.Transformation -> T.Coordinate -> Real -> Complex
  transformedRFirstTortoiseDerivativeValueAt :
    T.Transformation -> T.Coordinate -> Real -> Complex
  transformedKSecondTortoiseDerivativeValueAt :
    T.Transformation -> T.Coordinate -> Real -> Complex
  evenEffectivePotentialValueAt : T.Potential -> Real -> Real

  validity : ValidityContext T.System Regime

  schwarzschildBackgroundSelectedAt :
    T.Metric -> T.System -> Regime -> Prop
  priorTensorHarmonicDecompositionAdoptedAt :
    T.Perturbation -> T.AngularMode -> T.System -> Regime -> Prop
  evenParitySectorSelectedAt :
    T.Perturbation -> T.Parity -> T.System -> Regime -> Prop
  canonicalGaugeSelectedAt :
    T.Gauge -> T.Perturbation -> T.System -> Regime -> Prop
  linearVacuumPerturbationEquationsSelectedAt :
    T.Perturbation -> T.Metric -> T.System -> Regime -> Prop

  errorsInPriorEvenEquationsIdentifiedAt : T.System -> Regime -> Prop
  correctedEvenEquationsAvailableAt :
    T.Equation -> T.Perturbation -> T.System -> Regime -> Prop
  coupledFirstOrderSystemDerivedAt :
    T.Equation -> T.Equation -> T.System -> Regime -> Prop
  algebraicIdentityDerivedAt :
    T.Equation -> T.Equation -> T.System -> Regime -> Prop
  correctedSystemConsistencyVerifiedAt :
    T.Equation -> T.Equation -> T.System -> Regime -> Prop

  masterTransformationAnsatzDefinedAt :
    T.Transformation -> T.Equation -> T.System -> Regime -> Prop
  oneTransformationFunctionMayBeChosenArbitrarilyAt :
    T.Transformation -> T.System -> Regime -> Prop
  tortoiseCoordinateChoiceMadeAt :
    T.Coordinate -> T.Metric -> T.System -> Regime -> Prop
  coefficientFunctionsSolvedAt :
    T.CoefficientFunction -> T.Transformation -> T.Coordinate -> T.System ->
      Regime -> Prop
  transformedFirstOrderPairDerivedAt :
    T.Equation -> T.Transformation -> T.Coordinate -> T.System -> Regime ->
      Prop

  evenMasterEquationDerivedAt :
    T.Equation -> T.Equation -> T.Coordinate -> T.Frequency -> T.Potential ->
      T.System -> Regime -> Prop
  evenEffectivePotentialCalculatedAt :
    T.Potential -> T.Metric -> T.AngularMode -> T.System -> Regime -> Prop
  homogeneousEquationHasSchrodingerFormAt :
    T.Equation -> T.Potential -> T.System -> Regime -> Prop

  multipleValidTransformationsRemainAt :
    T.Transformation -> T.System -> Regime -> Prop
  radiationCalculationsExpectedToSimplifyAt :
    T.Application -> T.Equation -> T.System -> Regime -> Prop
  stabilityConclusionNotDerivedAt : T.System -> Regime -> Prop
  nonlinearPerturbationScopeNotClaimedAt : T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace Framework

variable {T : ZerilliTypes}

/-! ## Inherited even-parity Schwarzschild setup, journal p. 737 -/

def InheritedParitySetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .inheritedParitySetup ∧
    framework.schwarzschildBackgroundSelectedAt
        framework.schwarzschildMetric framework.system
          .inheritedParitySetup ∧
      framework.priorTensorHarmonicDecompositionAdoptedAt
          framework.evenPerturbation framework.angularMode framework.system
            .inheritedParitySetup ∧
        framework.evenParitySectorSelectedAt
            framework.evenPerturbation framework.evenParity framework.system
              .inheritedParitySetup ∧
          framework.canonicalGaugeSelectedAt
              framework.canonicalGauge framework.evenPerturbation
                framework.system .inheritedParitySetup ∧
            framework.linearVacuumPerturbationEquationsSelectedAt
              framework.evenPerturbation framework.schwarzschildMetric
                framework.system .inheritedParitySetup

def EstablishedInheritedParitySetup (framework : Framework T) : Prop :=
  framework.InheritedParitySetup

theorem inherited_decomposition_selects_the_even_canonical_system
    (framework : Framework T)
    (setup : framework.InheritedParitySetup) :
    framework.EstablishedInheritedParitySetup :=
  setup

/-! ## Corrected coupled equations and algebraic identity, p. 737 -/

def CorrectedEvenSystemSetup (framework : Framework T) : Prop :=
  framework.EstablishedInheritedParitySetup ∧
    framework.validity.validAt framework.system .correctedEvenSystem ∧
      framework.errorsInPriorEvenEquationsIdentifiedAt
        framework.system .correctedEvenSystem

def CorrectedEvenSystemLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .correctedEvenSystem ∧
    framework.errorsInPriorEvenEquationsIdentifiedAt
      framework.system .correctedEvenSystem

theorem corrected_even_system_setup_of_inherited_and_local
    (framework : Framework T)
    (inherited : framework.EstablishedInheritedParitySetup)
    (localSetup : framework.CorrectedEvenSystemLocalSetup) :
    framework.CorrectedEvenSystemSetup :=
  ⟨inherited, localSetup.1, localSetup.2⟩

def CorrectedEvenSystemCalculation (framework : Framework T) : Prop :=
  framework.CorrectedEvenSystemSetup ->
    framework.correctedEvenEquationsAvailableAt
        framework.correctedEvenEquations framework.evenPerturbation
          framework.system .correctedEvenSystem ∧
      framework.coupledFirstOrderSystemDerivedAt
          framework.coupledFirstOrderSystem framework.correctedEvenEquations
            framework.system .correctedEvenSystem ∧
        framework.algebraicIdentityDerivedAt
            framework.algebraicIdentity framework.correctedEvenEquations
              framework.system .correctedEvenSystem ∧
          framework.correctedSystemConsistencyVerifiedAt
            framework.coupledFirstOrderSystem framework.algebraicIdentity
              framework.system .correctedEvenSystem

def EstablishedCorrectedEvenSystem (framework : Framework T) : Prop :=
  framework.CorrectedEvenSystemSetup ∧
    framework.CorrectedEvenSystemCalculation ∧
      framework.correctedEvenEquationsAvailableAt
          framework.correctedEvenEquations framework.evenPerturbation
            framework.system .correctedEvenSystem ∧
        framework.coupledFirstOrderSystemDerivedAt
            framework.coupledFirstOrderSystem framework.correctedEvenEquations
              framework.system .correctedEvenSystem ∧
          framework.algebraicIdentityDerivedAt
              framework.algebraicIdentity framework.correctedEvenEquations
                framework.system .correctedEvenSystem ∧
            framework.correctedSystemConsistencyVerifiedAt
              framework.coupledFirstOrderSystem framework.algebraicIdentity
                framework.system .correctedEvenSystem

theorem corrected_equations_yield_a_consistent_coupled_even_system
    (framework : Framework T)
    (setup : framework.CorrectedEvenSystemSetup)
    (calculation : framework.CorrectedEvenSystemCalculation) :
    framework.EstablishedCorrectedEvenSystem := by
  rcases calculation setup with ⟨corrected, coupled, identity, consistent⟩
  exact ⟨setup, calculation, corrected, coupled, identity, consistent⟩

/-! ## Master-variable transformation construction, pp. 737-738 -/

def TransformationSetup (framework : Framework T) : Prop :=
  framework.EstablishedCorrectedEvenSystem ∧
    framework.validity.validAt framework.system .transformationConstruction

def TransformationLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .transformationConstruction

theorem transformation_setup_of_corrected_system_and_local
    (framework : Framework T)
    (corrected : framework.EstablishedCorrectedEvenSystem)
    (localSetup : framework.TransformationLocalSetup) :
    framework.TransformationSetup :=
  ⟨corrected, localSetup⟩

def TransformationCalculation (framework : Framework T) : Prop :=
  framework.TransformationSetup ->
    framework.masterTransformationAnsatzDefinedAt
        framework.transformation framework.coupledFirstOrderSystem
          framework.system .transformationConstruction ∧
      framework.oneTransformationFunctionMayBeChosenArbitrarilyAt
          framework.transformation framework.system
            .transformationConstruction ∧
        framework.tortoiseCoordinateChoiceMadeAt
            framework.tortoiseCoordinate framework.schwarzschildMetric
              framework.system .transformationConstruction ∧
          framework.coefficientFunctionsSolvedAt
              framework.selectedCoefficientFunction framework.transformation
                framework.tortoiseCoordinate framework.system
                  .transformationConstruction ∧
            framework.transformedFirstOrderPairDerivedAt
              framework.transformedFirstOrderSystem framework.transformation
                framework.tortoiseCoordinate framework.system
                  .transformationConstruction

def EstablishedTransformation (framework : Framework T) : Prop :=
  framework.TransformationSetup ∧
    framework.TransformationCalculation ∧
      framework.masterTransformationAnsatzDefinedAt
          framework.transformation framework.coupledFirstOrderSystem
            framework.system .transformationConstruction ∧
        framework.oneTransformationFunctionMayBeChosenArbitrarilyAt
            framework.transformation framework.system
              .transformationConstruction ∧
          framework.tortoiseCoordinateChoiceMadeAt
              framework.tortoiseCoordinate framework.schwarzschildMetric
                framework.system .transformationConstruction ∧
            framework.coefficientFunctionsSolvedAt
                framework.selectedCoefficientFunction
                  framework.transformation framework.tortoiseCoordinate
                    framework.system .transformationConstruction ∧
              framework.transformedFirstOrderPairDerivedAt
                framework.transformedFirstOrderSystem framework.transformation
                  framework.tortoiseCoordinate framework.system
                    .transformationConstruction

theorem solved_transformation_converts_the_coupled_system_to_master_variables
    (framework : Framework T)
    (setup : framework.TransformationSetup)
    (calculation : framework.TransformationCalculation) :
    framework.EstablishedTransformation := by
  rcases calculation setup with
    ⟨ansatz, arbitrary, tortoise, coefficients, transformed⟩
  exact
    ⟨setup, calculation, ansatz, arbitrary, tortoise, coefficients,
      transformed⟩

/-! ## Even-parity Schrodinger equation and effective potential, p. 738 -/

def EvenMasterSetup (framework : Framework T) : Prop :=
  framework.EstablishedTransformation ∧
    framework.validity.validAt framework.system .evenMasterEquation

def EvenMasterLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .evenMasterEquation

theorem even_master_setup_of_transformation_and_local
    (framework : Framework T)
    (transformation : framework.EstablishedTransformation)
    (localSetup : framework.EvenMasterLocalSetup) :
    framework.EvenMasterSetup :=
  ⟨transformation, localSetup⟩

/--
Original journal p. 738, equations (2)-(5) and the displayed second-order
equation immediately below them. The transformation coefficients, tortoise
coordinate, transformed amplitudes, derivative readouts, and potential values
are imported paper-local data. This proposition retains Zerilli's printed
relations without claiming that Lean differentiates the amplitudes or solves
the coupled radial system.
-/
noncomputable def PrintedEvenMasterEquationsTwoThroughFive
    (framework : Framework T) : Prop :=
  let mass :=
    framework.schwarzschildMassValueAt framework.schwarzschildMetric
  let ell : Real :=
    framework.angularMomentumNumberAt framework.angularMode
  let lambda := framework.separationParameterValueAt framework.angularMode
  let frequency := framework.frequencyValueAt framework.frequency
  0 < mass ∧
    lambda = (ell - 1) * (ell + 2) / 2 ∧
      ∀ radius : Real,
        2 * mass < radius ->
          framework.transformationFValueAt framework.transformation radius =
              Complex.ofReal
                ((lambda * (lambda + 1) * radius ^ 2 +
                      3 * lambda * mass * radius + 6 * mass ^ 2) /
                  (radius ^ 2 * (lambda * radius + 3 * mass))) ∧
            framework.transformationGValueAt
                framework.transformation radius = 1 ∧
              framework.transformationHValueAt
                  framework.transformation radius =
                Complex.I *
                  Complex.ofReal
                    ((-lambda * radius ^ 2 +
                          3 * lambda * mass * radius + 3 * mass ^ 2) /
                      ((radius - 2 * mass) *
                        (lambda * radius + 3 * mass))) ∧
                framework.transformationKValueAt
                    framework.transformation radius =
                  -Complex.I *
                    Complex.ofReal
                      (radius ^ 2 / (radius - 2 * mass)) ∧
                  framework.radialDerivativeWithRespectToTortoiseValueAt
                      framework.tortoiseCoordinate
                        framework.schwarzschildMetric radius =
                    1 - 2 * mass / radius ∧
                    framework.tortoiseCoordinateValueAt
                        framework.tortoiseCoordinate radius =
                      radius +
                        2 * mass *
                          Real.log (radius / (2 * mass) - 1) ∧
                      framework.transformedKFirstTortoiseDerivativeValueAt
                          framework.transformation
                            framework.tortoiseCoordinate radius =
                        framework.transformedRValueAt
                          framework.transformation radius ∧
                        framework.transformedRFirstTortoiseDerivativeValueAt
                            framework.transformation
                              framework.tortoiseCoordinate radius =
                          (Complex.ofReal
                              (framework.evenEffectivePotentialValueAt
                                framework.evenEffectivePotential radius) -
                            frequency ^ 2) *
                            framework.transformedKValueAt
                              framework.transformation radius ∧
                          framework.evenEffectivePotentialValueAt
                              framework.evenEffectivePotential radius =
                            (1 - 2 * mass / radius) *
                              ((2 * lambda ^ 2 * (lambda + 1) *
                                    radius ^ 3 +
                                  6 * lambda ^ 2 * mass * radius ^ 2 +
                                  18 * lambda * mass ^ 2 * radius +
                                  18 * mass ^ 3) /
                                (radius ^ 3 *
                                  (lambda * radius + 3 * mass) ^ 2)) ∧
                            framework.transformedKSecondTortoiseDerivativeValueAt
                                framework.transformation
                                  framework.tortoiseCoordinate radius +
                              (frequency ^ 2 -
                                  Complex.ofReal
                                    (framework.evenEffectivePotentialValueAt
                                      framework.evenEffectivePotential
                                        radius)) *
                                framework.transformedKValueAt
                                  framework.transformation radius = 0

def EvenMasterCalculation (framework : Framework T) : Prop :=
  framework.EvenMasterSetup ->
    framework.evenEffectivePotentialCalculatedAt
        framework.evenEffectivePotential framework.schwarzschildMetric
          framework.angularMode framework.system .evenMasterEquation ∧
      framework.evenMasterEquationDerivedAt
          framework.evenMasterEquation framework.transformedFirstOrderSystem
            framework.tortoiseCoordinate framework.frequency
              framework.evenEffectivePotential framework.system
                .evenMasterEquation ∧
        framework.PrintedEvenMasterEquationsTwoThroughFive ∧
          framework.homogeneousEquationHasSchrodingerFormAt
            framework.evenMasterEquation framework.evenEffectivePotential
              framework.system .evenMasterEquation

/-- The selected master calculation retains Zerilli's literal equations
(2)-(5), not only a named potential and Schrodinger-form result. -/
theorem even_master_calculation_retains_printed_equations_two_through_five
    (framework : Framework T)
    (setup : framework.EvenMasterSetup)
    (calculation : framework.EvenMasterCalculation) :
    framework.PrintedEvenMasterEquationsTwoThroughFive := by
  exact (calculation setup).2.2.1

def EstablishedEvenMasterReduction (framework : Framework T) : Prop :=
  framework.EvenMasterSetup ∧
    framework.EvenMasterCalculation ∧
      framework.evenEffectivePotentialCalculatedAt
          framework.evenEffectivePotential framework.schwarzschildMetric
            framework.angularMode framework.system .evenMasterEquation ∧
        framework.evenMasterEquationDerivedAt
            framework.evenMasterEquation
              framework.transformedFirstOrderSystem
                framework.tortoiseCoordinate framework.frequency
                  framework.evenEffectivePotential framework.system
                    .evenMasterEquation ∧
          framework.PrintedEvenMasterEquationsTwoThroughFive ∧
            framework.homogeneousEquationHasSchrodingerFormAt
              framework.evenMasterEquation framework.evenEffectivePotential
                framework.system .evenMasterEquation

theorem transformed_even_equations_have_a_single_effective_potential_form
    (framework : Framework T)
    (setup : framework.EvenMasterSetup)
    (calculation : framework.EvenMasterCalculation)
    (printedEquations :
      framework.PrintedEvenMasterEquationsTwoThroughFive) :
    framework.EstablishedEvenMasterReduction := by
  rcases calculation setup with
    ⟨potential, equation, _calculatedEquations, form⟩
  exact ⟨setup, calculation, potential, equation, printedEquations, form⟩

/-! ## Multiplicity and application scope, pp. 737-738 -/

def ApplicationScopeSetup (framework : Framework T) : Prop :=
  framework.EstablishedEvenMasterReduction ∧
    framework.validity.validAt framework.system .applicationScope

def ApplicationScopeLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .applicationScope

theorem application_scope_setup_of_master_and_local
    (framework : Framework T)
    (master : framework.EstablishedEvenMasterReduction)
    (localSetup : framework.ApplicationScopeLocalSetup) :
    framework.ApplicationScopeSetup :=
  ⟨master, localSetup⟩

def ApplicationScopeAssessment (framework : Framework T) : Prop :=
  framework.ApplicationScopeSetup ->
    framework.multipleValidTransformationsRemainAt
        framework.transformation framework.system .applicationScope ∧
      framework.radiationCalculationsExpectedToSimplifyAt
          framework.radiationApplication framework.evenMasterEquation
            framework.system .applicationScope ∧
        framework.stabilityConclusionNotDerivedAt
            framework.system .applicationScope ∧
          framework.nonlinearPerturbationScopeNotClaimedAt
            framework.system .applicationScope

def ApplicationExpectationCalculation (framework : Framework T) : Prop :=
  framework.ApplicationScopeSetup ->
    framework.multipleValidTransformationsRemainAt
        framework.transformation framework.system .applicationScope ∧
      framework.radiationCalculationsExpectedToSimplifyAt
        framework.radiationApplication framework.evenMasterEquation
          framework.system .applicationScope

def ApplicationScopeLimitation (framework : Framework T) : Prop :=
  framework.ApplicationScopeSetup ->
    framework.stabilityConclusionNotDerivedAt
        framework.system .applicationScope ∧
      framework.nonlinearPerturbationScopeNotClaimedAt
        framework.system .applicationScope

theorem application_scope_assessment_of_expectation_and_limitation
    (framework : Framework T)
    (expectation : framework.ApplicationExpectationCalculation)
    (limitation : framework.ApplicationScopeLimitation) :
    framework.ApplicationScopeAssessment := by
  intro setup
  rcases expectation setup with ⟨multiple, application⟩
  rcases limitation setup with ⟨noStability, noNonlinear⟩
  exact ⟨multiple, application, noStability, noNonlinear⟩

def EstablishedApplicationScope (framework : Framework T) : Prop :=
  framework.ApplicationScopeSetup ∧
    framework.ApplicationScopeAssessment ∧
      framework.multipleValidTransformationsRemainAt
          framework.transformation framework.system .applicationScope ∧
        framework.radiationCalculationsExpectedToSimplifyAt
            framework.radiationApplication framework.evenMasterEquation
              framework.system .applicationScope ∧
          framework.stabilityConclusionNotDerivedAt
              framework.system .applicationScope ∧
            framework.nonlinearPerturbationScopeNotClaimedAt
              framework.system .applicationScope

theorem master_equation_retains_transformational_and_application_scope
    (framework : Framework T)
    (setup : framework.ApplicationScopeSetup)
    (assessment : framework.ApplicationScopeAssessment) :
    framework.EstablishedApplicationScope := by
  rcases assessment setup with
    ⟨multiple, application, noStability, noNonlinear⟩
  exact
    ⟨setup, assessment, multiple, application, noStability, noNonlinear⟩

def CompleteResult (framework : Framework T) : Prop :=
  framework.EstablishedInheritedParitySetup ∧
    framework.EstablishedCorrectedEvenSystem ∧
      framework.EstablishedTransformation ∧
        framework.EstablishedEvenMasterReduction ∧
          framework.EstablishedApplicationScope

theorem complete_zerilli_1970_logic
    (framework : Framework T)
    (inherited : framework.EstablishedInheritedParitySetup)
    (corrected : framework.EstablishedCorrectedEvenSystem)
    (transformation : framework.EstablishedTransformation)
    (master : framework.EstablishedEvenMasterReduction)
    (scope : framework.EstablishedApplicationScope) :
    framework.CompleteResult :=
  ⟨inherited, corrected, transformation, master, scope⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesSystem
      .linearizedVacuumGeneralRelativity framework.system ∧
    framework.systemRepresentsWorld
      framework.system .evenParitySchwarzschildPerturbation

def GroundedCompleteResult (framework : Framework T) : Prop :=
  framework.CompleteResult ∧ framework.TheoryModelGrounding

theorem complete_logic_and_grounding_establish_grounded_result
    (framework : Framework T)
    (result : framework.CompleteResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteResult :=
  ⟨result, grounding⟩

/-! ## Shared Schwarzschild master-equation realization -/

/--
Raw paper-local inputs constituting Zerilli's even-parity derivation. The
token stores neither a shared applicable route nor an established or
nonvacuous shared endpoint.
-/
def ZerilliEvenMasterDerivationObtains
    (framework : Framework T) : ZerilliEvenMasterDerivation -> Prop
  | .correctedCoupledSystemNonuniqueTransformAndPotential =>
      framework.CorrectedEvenSystemSetup ∧
        framework.CorrectedEvenSystemCalculation ∧
          framework.validity.validAt framework.system
              .transformationConstruction ∧
            framework.TransformationCalculation ∧
              framework.validity.validAt framework.system
                  .evenMasterEquation ∧
                framework.EvenMasterCalculation ∧
                  framework.validity.validAt framework.system
                      .applicationScope ∧
                    framework.ApplicationScopeAssessment

def selectedSchwarzschildMasterEquationContext
    (framework : Framework T) :
    SchwarzschildMasterEquationContext T.System T.Metric T.Perturbation
      T.Parity T.AngularMode T.Gauge T.Equation T.Equation T.Coordinate
        T.Potential T.Equation T.Frequency Regime where
  selectedSystem := framework.system
  selectedBackgroundMetric := framework.schwarzschildMetric
  selectedPerturbation := framework.evenPerturbation
  selectedParity := framework.evenParity
  selectedAngularMode := framework.angularMode
  selectedCanonicalGauge := framework.canonicalGauge
  selectedCoupledEquations := framework.coupledFirstOrderSystem
  selectedMasterVariable := framework.transformedFirstOrderSystem
  selectedTortoiseCoordinate := framework.tortoiseCoordinate
  selectedEffectivePotential := framework.evenEffectivePotential
  selectedMasterEquation := framework.evenMasterEquation
  selectedFrequency := framework.frequency
  selectedRegime := .evenMasterEquation
  validity := framework.validity
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .evenMasterEquation
  schwarzschildVacuumBackgroundSelectedAt := fun metric system regime =>
    metric = framework.schwarzschildMetric ∧
      system = framework.system ∧ regime = .evenMasterEquation ∧
        framework.schwarzschildBackgroundSelectedAt
          framework.schwarzschildMetric framework.system
            .inheritedParitySetup
  linearPerturbationSelectedAt := fun perturbation metric system regime =>
    perturbation = framework.evenPerturbation ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .evenMasterEquation ∧
          framework.linearVacuumPerturbationEquationsSelectedAt
            framework.evenPerturbation framework.schwarzschildMetric
              framework.system .inheritedParitySetup
  parityAngularModeSelectedAt :=
    fun perturbation parity angularMode system regime =>
      perturbation = framework.evenPerturbation ∧
        parity = framework.evenParity ∧
          angularMode = framework.angularMode ∧
            system = framework.system ∧ regime = .evenMasterEquation ∧
              framework.priorTensorHarmonicDecompositionAdoptedAt
                  framework.evenPerturbation framework.angularMode
                    framework.system .inheritedParitySetup ∧
                framework.evenParitySectorSelectedAt
                  framework.evenPerturbation framework.evenParity
                    framework.system .inheritedParitySetup
  canonicalGaugeSelectedAt := fun gauge perturbation system regime =>
    gauge = framework.canonicalGauge ∧
      perturbation = framework.evenPerturbation ∧
        system = framework.system ∧ regime = .evenMasterEquation ∧
          framework.canonicalGaugeSelectedAt
            framework.canonicalGauge framework.evenPerturbation
              framework.system .inheritedParitySetup
  coupledEquationSystemObtainedAt :=
    fun equation perturbation gauge system regime =>
      equation = framework.coupledFirstOrderSystem ∧
        perturbation = framework.evenPerturbation ∧
          gauge = framework.canonicalGauge ∧
            system = framework.system ∧ regime = .evenMasterEquation ∧
              framework.coupledFirstOrderSystemDerivedAt
                framework.coupledFirstOrderSystem
                  framework.correctedEvenEquations framework.system
                    .correctedEvenSystem
  masterVariableTransformationCalculatedAt :=
    fun masterVariable equation perturbation system regime =>
      masterVariable = framework.transformedFirstOrderSystem ∧
        equation = framework.coupledFirstOrderSystem ∧
          perturbation = framework.evenPerturbation ∧
            system = framework.system ∧ regime = .evenMasterEquation ∧
              framework.transformedFirstOrderPairDerivedAt
                framework.transformedFirstOrderSystem framework.transformation
                  framework.tortoiseCoordinate framework.system
                    .transformationConstruction
  tortoiseCoordinateIntroducedAt := fun coordinate metric system regime =>
    coordinate = framework.tortoiseCoordinate ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .evenMasterEquation ∧
          framework.tortoiseCoordinateChoiceMadeAt
            framework.tortoiseCoordinate framework.schwarzschildMetric
              framework.system .transformationConstruction
  effectivePotentialCalculatedAt :=
    fun potential masterVariable metric angularMode system regime =>
      potential = framework.evenEffectivePotential ∧
        masterVariable = framework.transformedFirstOrderSystem ∧
          metric = framework.schwarzschildMetric ∧
            angularMode = framework.angularMode ∧
              system = framework.system ∧
                regime = .evenMasterEquation ∧
                  framework.evenEffectivePotentialCalculatedAt
                    framework.evenEffectivePotential
                      framework.schwarzschildMetric framework.angularMode
                        framework.system .evenMasterEquation
  schrodingerMasterEquationDerivedAt :=
    fun equation masterVariable coordinate potential frequency system regime =>
      equation = framework.evenMasterEquation ∧
        masterVariable = framework.transformedFirstOrderSystem ∧
          coordinate = framework.tortoiseCoordinate ∧
            potential = framework.evenEffectivePotential ∧
              frequency = framework.frequency ∧
                system = framework.system ∧ regime = .evenMasterEquation ∧
                  framework.evenMasterEquationDerivedAt
                      framework.evenMasterEquation
                        framework.transformedFirstOrderSystem
                          framework.tortoiseCoordinate framework.frequency
                            framework.evenEffectivePotential framework.system
                              .evenMasterEquation ∧
                    framework.homogeneousEquationHasSchrodingerFormAt
                      framework.evenMasterEquation
                        framework.evenEffectivePotential framework.system
                          .evenMasterEquation
  homogeneousLinearScopeRetainedAt :=
    fun equation perturbation system regime =>
      equation = framework.evenMasterEquation ∧
        perturbation = framework.evenPerturbation ∧
          system = framework.system ∧ regime = .evenMasterEquation ∧
            framework.homogeneousEquationHasSchrodingerFormAt
              framework.evenMasterEquation framework.evenEffectivePotential
                framework.system .evenMasterEquation
  stabilityConclusionNotSuppliedAt := fun equation metric system regime =>
    equation = framework.evenMasterEquation ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .evenMasterEquation ∧
          framework.stabilityConclusionNotDerivedAt
            framework.system .applicationScope

def selectedSchwarzschildMasterEquationModel
    (framework : Framework T) :
    SchwarzschildMasterEquationModel T.System T.Metric T.Perturbation
      T.Parity T.AngularMode T.Gauge T.Equation T.Equation T.Coordinate
        T.Potential T.Equation T.Frequency Regime :=
  framework.selectedSchwarzschildMasterEquationContext.selectedModel

theorem schwarzschild_master_equation_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SelectedMasterEquationSemanticsAt
        framework.selectedSchwarzschildMasterEquationModel :=
  rfl

def selectedSchwarzschildMasterEquationInterpretation
    (framework : Framework T) :
    SchwarzschildMasterEquationInterpretation Theory World T.System T.Metric
      T.Perturbation T.Parity T.AngularMode T.Gauge T.Equation T.Equation
        T.Coordinate T.Potential T.Equation T.Frequency Regime where
  theoryUsesMasterEquationModel := fun theory model =>
    theory = .linearizedVacuumGeneralRelativity ∧
      framework.theoryUsesSystem theory model.system
  masterEquationModelRepresentsWorld := fun model world =>
    world = .evenParitySchwarzschildPerturbation ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .linearizedVacuumGeneralRelativity ∧
      (framework.selectedSchwarzschildMasterEquationContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .evenParitySchwarzschildPerturbation ∧
      (framework.selectedSchwarzschildMasterEquationContext
        |>.SharedClaimHoldsAt model claim)

theorem zerilli_setup_realizes_shared_selected_linear_mode_setup
    (framework : Framework T)
    (inherited : framework.EstablishedInheritedParitySetup)
    (validMaster :
      framework.validity.validAt framework.system .evenMasterEquation) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SelectedLinearModeSetupAt
        framework.selectedSchwarzschildMasterEquationModel := by
  rcases inherited with
    ⟨_validInherited, background, harmonic, parity, gauge, linear⟩
  exact
    ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
      validMaster, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, background⟩,
      ⟨rfl, rfl, rfl, rfl, linear⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, harmonic, parity⟩,
      ⟨rfl, rfl, rfl, rfl, gauge⟩⟩

/--
Execute Zerilli's corrected-equation, transformation, master-equation, and
scope calculations in source order, then project only the shared
Schwarzschild master-equation route. Correction data, transformation
multiplicity, and radiation expectations remain paper-local.
-/
theorem zerilli_source_inputs_make_shared_master_equation_route_applicable
    (framework : Framework T)
    (correctedSetup : framework.CorrectedEvenSystemSetup)
    (correctedCalculation : framework.CorrectedEvenSystemCalculation)
    (transformationValid :
      framework.validity.validAt framework.system
        .transformationConstruction)
    (transformationCalculation : framework.TransformationCalculation)
    (masterValid :
      framework.validity.validAt framework.system .evenMasterEquation)
    (masterCalculation : framework.EvenMasterCalculation)
    (applicationValid :
      framework.validity.validAt framework.system .applicationScope)
    (applicationAssessment : framework.ApplicationScopeAssessment) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SchwarzschildMasterEquationRouteApplicableAt
        framework.selectedSchwarzschildMasterEquationModel := by
  rcases correctedCalculation correctedSetup with
    ⟨correctedEquations, coupled, identity, consistent⟩
  have corrected : framework.EstablishedCorrectedEvenSystem :=
    ⟨correctedSetup, correctedCalculation, correctedEquations, coupled,
      identity, consistent⟩
  have transformationSetup : framework.TransformationSetup :=
    ⟨corrected, transformationValid⟩
  rcases transformationCalculation transformationSetup with
    ⟨ansatz, arbitrary, tortoise, coefficients, transformed⟩
  have transformation : framework.EstablishedTransformation :=
    ⟨transformationSetup, transformationCalculation, ansatz, arbitrary,
      tortoise, coefficients, transformed⟩
  have masterSetup : framework.EvenMasterSetup :=
    ⟨transformation, masterValid⟩
  rcases masterCalculation masterSetup with
    ⟨potential, equation, printedEquations, form⟩
  have master : framework.EstablishedEvenMasterReduction :=
    ⟨masterSetup, masterCalculation, potential, equation, printedEquations,
      form⟩
  have applicationSetup : framework.ApplicationScopeSetup :=
    ⟨master, applicationValid⟩
  rcases applicationAssessment applicationSetup with
    ⟨_multiple, _application, noStability, _noNonlinear⟩
  have sharedSelectedSetup :=
    framework.zerilli_setup_realizes_shared_selected_linear_mode_setup
      correctedSetup.1 masterValid
  apply
    framework.selectedSchwarzschildMasterEquationContext
      |>.setup_and_calculations_make_master_equation_route_applicable
        sharedSelectedSetup.1 sharedSelectedSetup.2
  · intro _sharedSetup
    exact ⟨rfl, rfl, rfl, rfl, rfl, coupled⟩
  · intro _sharedSetup _coupled
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, transformed⟩,
        ⟨rfl, rfl, rfl, rfl, tortoise⟩⟩
  · intro _sharedSetup _transformation _coordinate
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, potential⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, equation, form⟩⟩
  · intro _sharedSetup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, form⟩,
        ⟨rfl, rfl, rfl, rfl, noStability⟩⟩

/--
The raw corrected-even-system, transformation, master-equation, and scope
inputs structurally explain the selected scoped homogeneous master equation
without consuming an established endpoint or derivational-reduction wrapper.
-/
theorem
    zerilli_source_inputs_realize_structural_master_equation_explanation
    (framework : Framework T)
    (correctedSetup : framework.CorrectedEvenSystemSetup)
    (correctedCalculation : framework.CorrectedEvenSystemCalculation)
    (transformationValid :
      framework.validity.validAt framework.system
        .transformationConstruction)
    (transformationCalculation : framework.TransformationCalculation)
    (masterValid :
      framework.validity.validAt framework.system .evenMasterEquation)
    (masterCalculation : framework.EvenMasterCalculation)
    (applicationValid :
      framework.validity.validAt framework.system .applicationScope)
    (applicationAssessment : framework.ApplicationScopeAssessment) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.DirectStructuralSchwarzschildMasterEquationExplanationAt
        framework.selectedSchwarzschildMasterEquationModel :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.applicable_route_realizes_structural_schwarzschild_master_equation_explanation
      (framework
        |>.zerilli_source_inputs_make_shared_master_equation_route_applicable
          correctedSetup correctedCalculation transformationValid
            transformationCalculation masterValid masterCalculation
              applicationValid applicationAssessment)

/--
The typed Zerilli source reconstructs the raw shared route rather than storing
an established master equation or ordinary explanation.
-/
theorem zerilli_source_derivation_makes_shared_master_equation_route_applicable
    (framework : Framework T)
    (source :
      framework.ZerilliEvenMasterDerivationObtains
        .correctedCoupledSystemNonuniqueTransformAndPotential) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SchwarzschildMasterEquationRouteApplicableAt
        framework.selectedSchwarzschildMasterEquationModel := by
  rcases source with
    ⟨correctedSetup, correctedCalculation, transformationValid,
      transformationCalculation, masterValid, masterCalculation,
      applicationValid, applicationAssessment⟩
  exact
    framework
      |>.zerilli_source_inputs_make_shared_master_equation_route_applicable
        correctedSetup correctedCalculation transformationValid
          transformationCalculation masterValid masterCalculation
            applicationValid applicationAssessment

/--
The typed even-parity source realizes the stronger source-sensitive structural
explanation without identifying it with Regge and Wheeler's odd-parity radial
calculation.
-/
theorem
    zerilli_source_inputs_realize_source_structural_master_equation_explanation
    (framework : Framework T)
    (source :
      framework.ZerilliEvenMasterDerivationObtains
        .correctedCoupledSystemNonuniqueTransformAndPotential) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.DirectSourceStructuralSchwarzschildMasterEquationExplanationAt
        framework.selectedSchwarzschildMasterEquationModel
        .correctedCoupledSystemNonuniqueTransformAndPotential
        framework.ZerilliEvenMasterDerivationObtains := by
  apply
    framework.selectedSchwarzschildMasterEquationContext
      |>.source_derivation_and_applicable_route_realize_source_structural_schwarzschild_master_equation_explanation
        framework.selectedSchwarzschildMasterEquationModel
        .correctedCoupledSystemNonuniqueTransformAndPotential
        framework.ZerilliEvenMasterDerivationObtains
  · exact source
  · exact
      framework
        |>.zerilli_source_derivation_makes_shared_master_equation_route_applicable
          source

/--
Zerilli's source-ordered calculation route realizes the exact even-parity
derivational reduction without assuming any completed shared endpoint.
-/
theorem zerilli_source_inputs_realize_master_derivational_reduction
    (framework : Framework T)
    (correctedSetup : framework.CorrectedEvenSystemSetup)
    (correctedCalculation : framework.CorrectedEvenSystemCalculation)
    (transformationValid :
      framework.validity.validAt framework.system
        .transformationConstruction)
    (transformationCalculation : framework.TransformationCalculation)
    (masterValid :
      framework.validity.validAt framework.system .evenMasterEquation)
    (masterCalculation : framework.EvenMasterCalculation)
    (applicationValid :
      framework.validity.validAt framework.system .applicationScope)
    (applicationAssessment : framework.ApplicationScopeAssessment) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.DirectSchwarzschildMasterDerivationalReductionAt :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.applicable_route_realizes_schwarzschild_master_derivational_reduction
      (framework
        |>.zerilli_source_inputs_make_shared_master_equation_route_applicable
          correctedSetup correctedCalculation transformationValid
            transformationCalculation masterValid masterCalculation
              applicationValid applicationAssessment)

/--
Zerilli's raw corrected-even-system inputs realize the source-sensitive
master reduction without identifying this nonunique transformation route with
Regge and Wheeler's odd-parity radial calculation.

Primary-source anchors: original paper text lines 14-35 for the inherited
parity problem and corrected even system, lines 35-56 for the coupled system
and algebraic identity, and lines 57-79 for the transformation, tortoise
coordinate, potential, and Schrodinger-form equation.
-/
theorem zerilli_source_inputs_realize_source_master_derivational_reduction
    (framework : Framework T)
    (correctedSetup : framework.CorrectedEvenSystemSetup)
    (correctedCalculation : framework.CorrectedEvenSystemCalculation)
    (transformationValid :
      framework.validity.validAt framework.system
        .transformationConstruction)
    (transformationCalculation : framework.TransformationCalculation)
    (masterValid :
      framework.validity.validAt framework.system .evenMasterEquation)
    (masterCalculation : framework.EvenMasterCalculation)
    (applicationValid :
      framework.validity.validAt framework.system .applicationScope)
    (applicationAssessment : framework.ApplicationScopeAssessment) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.DirectSourceSchwarzschildMasterDerivationalReductionAt
        .correctedCoupledSystemNonuniqueTransformAndPotential
        framework.ZerilliEvenMasterDerivationObtains := by
  have route :=
    framework.zerilli_source_inputs_make_shared_master_equation_route_applicable
      correctedSetup correctedCalculation transformationValid
        transformationCalculation masterValid masterCalculation
          applicationValid applicationAssessment
  exact
    framework.selectedSchwarzschildMasterEquationContext
      |>.source_derivation_and_applicable_route_realize_source_schwarzschild_master_derivational_reduction
        .correctedCoupledSystemNonuniqueTransformAndPotential
        framework.ZerilliEvenMasterDerivationObtains
        ⟨correctedSetup, correctedCalculation, transformationValid,
          transformationCalculation, masterValid, masterCalculation,
          applicationValid, applicationAssessment⟩ route

theorem zerilli_results_realize_shared_nonvacuous_master_equation_reduction
    (framework : Framework T)
    (inherited : framework.EstablishedInheritedParitySetup)
    (corrected : framework.EstablishedCorrectedEvenSystem)
    (transformation : framework.EstablishedTransformation)
    (master : framework.EstablishedEvenMasterReduction)
    (scope : framework.EstablishedApplicationScope) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.NonvacuousSchwarzschildMasterEquationReductionAt := by
  have validMaster := master.1.2
  rcases corrected with
    ⟨_correctedSetup, _correctedCalculation, _corrected, coupled,
      _identity, _consistent⟩
  rcases transformation with
    ⟨_transformationSetup, _transformationCalculation, _ansatz, _arbitrary,
      tortoise, _coefficients, transformed⟩
  rcases master with
    ⟨_masterSetup, _masterCalculation, potential, equation,
      _printedEquations, form⟩
  rcases scope with
    ⟨_scopeSetup, _scopeAssessment, _multiple, _application, noStability,
      _noNonlinear⟩
  have sharedSetup :
      framework.selectedSchwarzschildMasterEquationContext
        |>.LinearModeSetupAt
          framework.selectedSchwarzschildMasterEquationModel :=
    (framework
      |>.zerilli_setup_realizes_shared_selected_linear_mode_setup
        inherited validMaster).2
  have coupledRoute :
      framework.selectedSchwarzschildMasterEquationContext
        |>.CoupledEquationCalculationAt
          framework.selectedSchwarzschildMasterEquationModel := by
    intro _setup
    exact ⟨rfl, rfl, rfl, rfl, rfl, coupled⟩
  have transformationRoute :
      framework.selectedSchwarzschildMasterEquationContext
        |>.MasterTransformationCalculationAt
          framework.selectedSchwarzschildMasterEquationModel := by
    intro _setup _coupled
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, transformed⟩,
        ⟨rfl, rfl, rfl, rfl, tortoise⟩⟩
  have potentialRoute :
      framework.selectedSchwarzschildMasterEquationContext
        |>.EffectivePotentialCalculationAt
          framework.selectedSchwarzschildMasterEquationModel := by
    intro _setup _transformation _coordinate
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, potential⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, equation, form⟩⟩
  have scopeRoute :
      framework.selectedSchwarzschildMasterEquationContext
        |>.ScopeAssessmentAt
          framework.selectedSchwarzschildMasterEquationModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, form⟩,
        ⟨rfl, rfl, rfl, rfl, noStability⟩⟩
  have coupledOutput := coupledRoute sharedSetup
  rcases transformationRoute sharedSetup coupledOutput with
    ⟨transformationOutput, coordinateOutput⟩
  rcases potentialRoute sharedSetup transformationOutput coordinateOutput with
    ⟨potentialOutput, equationOutput⟩
  rcases scopeRoute sharedSetup with ⟨linearScope, noStabilityOutput⟩
  exact
    ⟨sharedSetup, coupledOutput, transformationOutput, coordinateOutput,
      potentialOutput, equationOutput, linearScope, noStabilityOutput⟩

theorem zerilli_routes_make_shared_master_equation_route_applicable
    (framework : Framework T)
    (inherited : framework.EstablishedInheritedParitySetup)
    (corrected : framework.EstablishedCorrectedEvenSystem)
    (transformation : framework.EstablishedTransformation)
    (master : framework.EstablishedEvenMasterReduction)
    (scope : framework.EstablishedApplicationScope) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SchwarzschildMasterEquationRouteApplicableAt
        framework.selectedSchwarzschildMasterEquationModel :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.established_master_reduction_exposes_complete_route
      ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
        framework
          |>.zerilli_results_realize_shared_nonvacuous_master_equation_reduction
            inherited corrected transformation master scope⟩

theorem zerilli_routes_establish_shared_schwarzschild_master_equation
    (framework : Framework T)
    (inherited : framework.EstablishedInheritedParitySetup)
    (corrected : framework.EstablishedCorrectedEvenSystem)
    (transformation : framework.EstablishedTransformation)
    (master : framework.EstablishedEvenMasterReduction)
    (scope : framework.EstablishedApplicationScope) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.EstablishedSchwarzschildMasterEquationReductionAt
        framework.selectedSchwarzschildMasterEquationModel :=
  ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
    framework
      |>.zerilli_results_realize_shared_nonvacuous_master_equation_reduction
        inherited corrected transformation master scope⟩

/--
The corrected even-parity radial system and its calculated transformation
realize an exact derivational reduction to the Zerilli master equation. The
paper's separate application scope supplies no stability theorem here.
-/
theorem zerilli_master_reduction_realizes_derivational_reduction
    (framework : Framework T)
    (inherited : framework.EstablishedInheritedParitySetup)
    (corrected : framework.EstablishedCorrectedEvenSystem)
    (transformation : framework.EstablishedTransformation)
    (master : framework.EstablishedEvenMasterReduction)
    (scope : framework.EstablishedApplicationScope) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.DirectSchwarzschildMasterDerivationalReductionAt :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.established_master_equation_reduction_realizes_derivational_reduction
      (framework
        |>.zerilli_routes_establish_shared_schwarzschild_master_equation
          inherited corrected transformation master scope)

theorem
    zerilli_routes_exhibit_nonvacuous_shared_master_equation_reduction
    (framework : Framework T)
    (inherited : framework.EstablishedInheritedParitySetup)
    (corrected : framework.EstablishedCorrectedEvenSystem)
    (transformation : framework.EstablishedTransformation)
    (master : framework.EstablishedEvenMasterReduction)
    (scope : framework.EstablishedApplicationScope) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.NonvacuousSchwarzschildMasterEquationReductionAt :=
  framework.zerilli_results_realize_shared_nonvacuous_master_equation_reduction
    inherited corrected transformation master scope

theorem master_equation_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (inherited : framework.EstablishedInheritedParitySetup)
    (validMaster :
      framework.validity.validAt framework.system .evenMasterEquation)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.TheoryModelGroundingAt
        framework.selectedSchwarzschildMasterEquationInterpretation
          .linearizedVacuumGeneralRelativity
            .evenParitySchwarzschildPerturbation
              framework.selectedSchwarzschildMasterEquationModel := by
  apply
    framework.selectedSchwarzschildMasterEquationContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedSchwarzschildMasterEquationInterpretation
  · exact
      framework.zerilli_setup_realizes_shared_selected_linear_mode_setup
        inherited validMaster
  · exact ⟨rfl, grounding.1⟩
  · exact ⟨rfl, grounding.2⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem zerilli_routes_establish_grounded_shared_master_equation
    (framework : Framework T)
    (inherited : framework.EstablishedInheritedParitySetup)
    (corrected : framework.EstablishedCorrectedEvenSystem)
    (transformation : framework.EstablishedTransformation)
    (master : framework.EstablishedEvenMasterReduction)
    (scope : framework.EstablishedApplicationScope)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.TheoryModelGroundedSchwarzschildMasterEquationReductionAt
        framework.selectedSchwarzschildMasterEquationInterpretation
          .linearizedVacuumGeneralRelativity
            .evenParitySchwarzschildPerturbation
              framework.selectedSchwarzschildMasterEquationModel := by
  apply
    framework.selectedSchwarzschildMasterEquationContext
      |>.established_master_reduction_and_grounding_establish_grounded_result
        framework.selectedSchwarzschildMasterEquationInterpretation
  · exact framework.zerilli_routes_establish_shared_schwarzschild_master_equation
      inherited corrected transformation master scope
  · exact framework.master_equation_model_inputs_establish_theory_model_grounding
      inherited master.1.2 grounding

theorem grounded_zerilli_master_equation_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedSchwarzschildMasterEquationContext
        |>.TheoryModelGroundedSchwarzschildMasterEquationReductionAt
          framework.selectedSchwarzschildMasterEquationInterpretation
            .linearizedVacuumGeneralRelativity
              .evenParitySchwarzschildPerturbation
                framework.selectedSchwarzschildMasterEquationModel) :
    forall claim : SchwarzschildMasterEquationClaim,
      ((framework.selectedSchwarzschildMasterEquationContext
        |>.toTheoryModelContext
          framework.selectedSchwarzschildMasterEquationInterpretation)
        |>.theoryEntails
          (SchwarzschildMasterEquationContext.masterEquationTheoryAt
            Theory.linearizedVacuumGeneralRelativity
              framework.selectedSchwarzschildMasterEquationModel) claim ()) ∧
        ((framework.selectedSchwarzschildMasterEquationContext
          |>.toTheoryModelContext
            framework.selectedSchwarzschildMasterEquationInterpretation)
          |>.trueIn
            (SchwarzschildMasterEquationContext.masterEquationWorldAt
              World.evenParitySchwarzschildPerturbation
                framework.selectedSchwarzschildMasterEquationModel) claim ()) :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.grounded_master_reduction_transfers_all_claims_to_theory_and_world
      framework.selectedSchwarzschildMasterEquationInterpretation grounded

namespace Countermodels

structure ReducedEvenEquationConsistencyModel where
  firstRadialResidualValue : Real
  secondRadialResidualValue : Real
  algebraicIdentityResidualValue : Real

def HasCorrectedEvenEquationsAt
    (model : ReducedEvenEquationConsistencyModel) : Prop :=
  model.firstRadialResidualValue = 0 ∧
    model.secondRadialResidualValue = 0

def HasConsistentAlgebraicIdentityAt
    (model : ReducedEvenEquationConsistencyModel) : Prop :=
  model.algebraicIdentityResidualValue = 0

def correctedEquationsWithoutIdentity :
    ReducedEvenEquationConsistencyModel where
  firstRadialResidualValue := 0
  secondRadialResidualValue := 0
  algebraicIdentityResidualValue := 1

theorem corrected_equations_do_not_supply_their_consistency_check :
    HasCorrectedEvenEquationsAt correctedEquationsWithoutIdentity ∧
      ¬HasConsistentAlgebraicIdentityAt
        correctedEquationsWithoutIdentity := by
  norm_num [HasCorrectedEvenEquationsAt, HasConsistentAlgebraicIdentityAt,
    correctedEquationsWithoutIdentity]

structure ReducedEvenMasterTransformationModel where
  firstCoupledResidualValue : Real
  secondCoupledResidualValue : Real
  transformationDeterminantValue : Real
  masterEquationResidualValue : Real

def HasCoupledEvenSystemAt
    (model : ReducedEvenMasterTransformationModel) : Prop :=
  model.firstCoupledResidualValue = 0 ∧
    model.secondCoupledResidualValue = 0

def HasSolvedMasterTransformationAt
    (model : ReducedEvenMasterTransformationModel) : Prop :=
  model.transformationDeterminantValue ≠ 0 ∧
    model.masterEquationResidualValue = 0

def coupledSystemWithoutMasterTransformation :
    ReducedEvenMasterTransformationModel where
  firstCoupledResidualValue := 0
  secondCoupledResidualValue := 0
  transformationDeterminantValue := 0
  masterEquationResidualValue := 1

theorem a_coupled_system_does_not_supply_a_master_transformation :
    HasCoupledEvenSystemAt coupledSystemWithoutMasterTransformation ∧
      ¬HasSolvedMasterTransformationAt
        coupledSystemWithoutMasterTransformation := by
  norm_num [HasCoupledEvenSystemAt, HasSolvedMasterTransformationAt,
    coupledSystemWithoutMasterTransformation]

structure ReducedPrintedEvenMasterEquationModel where
  mass : Real
  radius : Real
  lambda : Real
  frequency : Real
  potential : Real
  transformedK : Real
  transformedKSecondDerivative : Real

def hasNamedEvenMasterEquation
    (model : ReducedPrintedEvenMasterEquationModel) : Prop :=
  0 < model.mass ∧
    2 * model.mass < model.radius ∧
      0 < model.lambda ∧
        model.transformedK ≠ 0 ∧
          model.transformedKSecondDerivative +
            (model.frequency ^ 2 - model.potential) *
              model.transformedK = 0

def realizesPrintedEvenMasterEquation
    (model : ReducedPrintedEvenMasterEquationModel) : Prop :=
  0 < model.mass ∧
    2 * model.mass < model.radius ∧
      model.potential =
        (1 - 2 * model.mass / model.radius) *
          ((2 * model.lambda ^ 2 * (model.lambda + 1) *
                model.radius ^ 3 +
              6 * model.lambda ^ 2 * model.mass * model.radius ^ 2 +
              18 * model.lambda * model.mass ^ 2 * model.radius +
              18 * model.mass ^ 3) /
            (model.radius ^ 3 *
              (model.lambda * model.radius + 3 * model.mass) ^ 2)) ∧
        model.transformedKSecondDerivative +
          (model.frequency ^ 2 - model.potential) *
            model.transformedK = 0

def wrongPrintedEvenMasterEquationModel :
    ReducedPrintedEvenMasterEquationModel where
  mass := 1
  radius := 3
  lambda := 1
  frequency := 0
  potential := 0
  transformedK := 1
  transformedKSecondDerivative := 0

/-- A name for an even master equation does not reconstruct Zerilli's
potential coefficient or the displayed second-order equation. -/
theorem
    named_even_master_equation_does_not_supply_printed_equations_two_through_five :
    hasNamedEvenMasterEquation wrongPrintedEvenMasterEquationModel ∧
      ¬realizesPrintedEvenMasterEquation
        wrongPrintedEvenMasterEquationModel := by
  norm_num [hasNamedEvenMasterEquation, realizesPrintedEvenMasterEquation,
    wrongPrintedEvenMasterEquationModel]

inductive EvenBoundaryBehavior where
  | unresolved
  | decaying
  | regular
  | divergent
deriving DecidableEq, Repr

structure ReducedEvenBoundaryExclusionModel where
  masterEquation : ReducedPrintedEvenMasterEquationModel
  outerBehavior : EvenBoundaryBehavior
  innerBehavior : EvenBoundaryBehavior

def evenBoundaryMismatchCalculatedAt
    (model : ReducedEvenBoundaryExclusionModel) : Prop :=
  model.outerBehavior = .decaying ∧ model.innerBehavior = .divergent

noncomputable def evenMasterEquationWithoutBoundaryAnalysis :
    ReducedEvenBoundaryExclusionModel where
  masterEquation :=
    { mass := 1
      radius := 3
      lambda := 2
      frequency := 0
      potential := 110 / 729
      transformedK := 1
      transformedKSecondDerivative := 110 / 729 }
  outerBehavior := .unresolved
  innerBehavior := .unresolved

/--
Zerilli's printed even potential and homogeneous master equation can hold for
a nonzero `ell = 2` master variable while the boundary mismatch needed for a
stability conclusion remains unresolved.
-/
theorem an_effective_potential_does_not_by_itself_prove_stability :
    realizesPrintedEvenMasterEquation
        evenMasterEquationWithoutBoundaryAnalysis.masterEquation ∧
      evenMasterEquationWithoutBoundaryAnalysis.masterEquation.transformedK ≠ 0 ∧
        ¬evenBoundaryMismatchCalculatedAt
          evenMasterEquationWithoutBoundaryAnalysis := by
  norm_num [realizesPrintedEvenMasterEquation,
    evenBoundaryMismatchCalculatedAt,
    evenMasterEquationWithoutBoundaryAnalysis]
  decide

noncomputable def zerilliMasterWithoutBoundaryExclusionReadout :
    PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout Unit
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  system := ()
  backgroundMetric := ()
  perturbation := ()
  parity := ()
  angularMode := ()
  masterVariable := ()
  tortoiseCoordinate := ()
  effectivePotential := ()
  masterEquation := ()
  frequency := ()
  regime := ()
  effectivePotentialValue :=
    evenMasterEquationWithoutBoundaryAnalysis.masterEquation.potential
  potentialFormulaResidualValue := 0
  masterAmplitudeValue :=
    evenMasterEquationWithoutBoundaryAnalysis.masterEquation.transformedK
  homogeneousResidualValue := 0
  boundaryCalculationCount := 0
  outerDecayResidualValue := 1
  innerRegularityResidualValue := 0
  admissibleGrowingModeCount := 1

/--
Zerilli's printed even potential and homogeneous equation leave the separate
boundary-stability calculation and growing-mode exclusion unresolved.
-/
theorem zerilli_realizes_shared_master_stability_boundary :
    zerilliMasterWithoutBoundaryExclusionReadout.HasHomogeneousMasterEquationAt ∧
      realizesPrintedEvenMasterEquation
          evenMasterEquationWithoutBoundaryAnalysis.masterEquation ∧
        ¬zerilliMasterWithoutBoundaryExclusionReadout.HasGrowingModeBoundaryExclusionAt ∧
          ¬evenBoundaryMismatchCalculatedAt
            evenMasterEquationWithoutBoundaryAnalysis := by
  refine ⟨?_,
    an_effective_potential_does_not_by_itself_prove_stability.1,
    ?_,
    an_effective_potential_does_not_by_itself_prove_stability.2.2⟩
  · norm_num [PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout.HasHomogeneousMasterEquationAt,
      PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout.HasCalculatedEffectivePotentialAt,
      zerilliMasterWithoutBoundaryExclusionReadout,
      evenMasterEquationWithoutBoundaryAnalysis]
  · norm_num [PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout.HasGrowingModeBoundaryExclusionAt,
      zerilliMasterWithoutBoundaryExclusionReadout]

structure ReducedSourcedMasterEquationModel where
  homogeneousResidualValue : Real
  radiationSourceValue : Real

def SatisfiesHomogeneousMasterEquationAt
    (model : ReducedSourcedMasterEquationModel) : Prop :=
  model.homogeneousResidualValue = 0

def SatisfiesSourcedRadiationEquationAt
    (model : ReducedSourcedMasterEquationModel) : Prop :=
  model.radiationSourceValue ≠ 0 ∧
    model.homogeneousResidualValue = model.radiationSourceValue

def homogeneousEquationWithUnresolvedSource :
    ReducedSourcedMasterEquationModel where
  homogeneousResidualValue := 0
  radiationSourceValue := 1

theorem a_homogeneous_master_equation_does_not_solve_a_sourced_problem :
    SatisfiesHomogeneousMasterEquationAt
        homogeneousEquationWithUnresolvedSource ∧
      ¬SatisfiesSourcedRadiationEquationAt
        homogeneousEquationWithUnresolvedSource := by
  norm_num [SatisfiesHomogeneousMasterEquationAt,
    SatisfiesSourcedRadiationEquationAt,
    homogeneousEquationWithUnresolvedSource]

theorem technical_completion_does_not_supply_theory_world_grounding :
    PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.completedContext.EstablishedSchwarzschildMasterEquationReductionAt
        PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.completedModel ∧
      ¬PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.completedContext.TheoryModelGroundingAt
        PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.rejectingInterpretation
          () ()
        PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.completedModel :=
  PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.completed_technical_route_does_not_supply_grounding

theorem theory_world_grounding_does_not_reconstruct_the_reduction_route :
    PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.groundingWithoutRouteContext.TheoryModelGroundingAt
        PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.allClaimsDeclaredTrue
          () ()
        PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.groundingWithoutRouteModel ∧
      ¬PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.groundingWithoutRouteContext.SchwarzschildMasterEquationRouteApplicableAt
        PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.groundingWithoutRouteModel :=
  PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels.theory_model_grounding_does_not_supply_the_master_equation_route

end Countermodels

end Framework

end PhysicsLogic.Papers.Zerilli1970
