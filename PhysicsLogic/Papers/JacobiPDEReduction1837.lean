import PhysicsLogic.Framework.CompleteIntegralDynamics
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Jacobi's 1837 First-Order PDE Reduction

This module parses Jacobi's reconstruction of mechanical trajectories from a
complete integral, his autonomous reduction and critique of Hamilton's second
endpoint equation, the homogeneous-force and Kepler applications, and his
general reduction of a first-order partial differential equation to one
characteristic ordinary-differential system. The broader Pfaffian comparison
is retained as a separate route.

Differentiation, characteristic integration, elimination, quadrature,
stability, and Kepler calculations remain explicit proposition-valued inputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.JacobiPDEReduction1837

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe u

/-- Jacobi's reconstruction theorem from an arbitrary complete integral. -/
inductive JacobiCompleteIntegralDerivation where
  | arbitraryCompleteIntegralReconstructionTheorem
deriving DecidableEq, Repr

inductive JacobiTheory where
  | completeIntegralMechanics

inductive JacobiWorld where
  | selectedMechanicalEvolution

structure JacobiTypes where
  Description : Type u
  System : Type u
  Configuration : Type u
  Coordinate : Type u
  Motion : Type u
  Momentum : Type u
  Time : Type u
  Energy : Type u
  ScalarFunction : Type u
  Equation : Type u
  Parameter : Type u
  ParameterFamily : Type u
  Constant : Type u
  ConstantFamily : Type u
  ConstraintFamily : Type u
  Potential : Type u
  Degree : Type u
  Orbit : Type u
  CharacteristicSystem : Type u
  IntegralFamily : Type u
  PfaffForm : Type u
  Regime : Type u

/--
Paper-local value readout for the time-dependent Hamilton-Jacobi equation on
printed p. 104. The coordinate sum is an imported analytic operation, while
the displayed kinetic and time-derivative algebra remains a proposition.
-/
structure PrincipalEquationFormulaReadout (T : JacobiTypes) where
  principalFunction : T.ScalarFunction
  equation : T.Equation
  forceFunction : T.Potential
  system : T.System
  configuration : T.Configuration
  time : T.Time
  regime : T.Regime
  coordinateSumValueAt : (T.Coordinate -> Real) -> Real
  massValueAt : T.Coordinate -> Real
  coordinateDerivativeValueAt : T.Coordinate -> Real
  timeDerivativeValue : Real
  potentialValue : Real

namespace PrincipalEquationFormulaReadout

variable {T : JacobiTypes}

def FormulaDomainAt
    (readout : PrincipalEquationFormulaReadout T) : Prop :=
  ∀ coordinate, 0 < readout.massValueAt coordinate

/--
Printed p. 104: U equals the time derivative of S plus one half of the
inverse-mass weighted coordinate-gradient square sum.
-/
def TimeDependentHamiltonJacobiEquationAt
    (readout : PrincipalEquationFormulaReadout T) : Prop :=
  readout.potentialValue =
    readout.timeDerivativeValue +
      (1 / 2 : Real) *
        readout.coordinateSumValueAt
          (fun coordinate =>
            readout.coordinateDerivativeValueAt coordinate ^ 2 /
              readout.massValueAt coordinate)

def SourceFormulaAt
    (readout : PrincipalEquationFormulaReadout T) : Prop :=
  readout.FormulaDomainAt ∧
    readout.TimeDependentHamiltonJacobiEquationAt

theorem equation_exposes_potential_minus_time_derivative_as_kinetic_sum
    (readout : PrincipalEquationFormulaReadout T)
    (formula : readout.TimeDependentHamiltonJacobiEquationAt) :
    readout.potentialValue - readout.timeDerivativeValue =
      (1 / 2 : Real) *
        readout.coordinateSumValueAt
          (fun coordinate =>
            readout.coordinateDerivativeValueAt coordinate ^ 2 /
              readout.massValueAt coordinate) := by
  rw [formula]
  ring

theorem zero_imported_kinetic_sum_reduces_equation_to_time_derivative
    (readout : PrincipalEquationFormulaReadout T)
    (formula : readout.TimeDependentHamiltonJacobiEquationAt)
    (zeroKineticSum :
      readout.coordinateSumValueAt
          (fun coordinate =>
            readout.coordinateDerivativeValueAt coordinate ^ 2 /
              readout.massValueAt coordinate) = 0) :
    readout.potentialValue = readout.timeDerivativeValue := by
  rw [formula, zeroKineticSum]
  ring

namespace Countermodels

def formulaTestTypes : JacobiTypes where
  Description := Unit
  System := Unit
  Configuration := Unit
  Coordinate := Unit
  Motion := Unit
  Momentum := Unit
  Time := Unit
  Energy := Unit
  ScalarFunction := Unit
  Equation := Unit
  Parameter := Unit
  ParameterFamily := Unit
  Constant := Unit
  ConstantFamily := Unit
  ConstraintFamily := Unit
  Potential := Unit
  Degree := Unit
  Orbit := Unit
  CharacteristicSystem := Unit
  IntegralFamily := Unit
  PfaffForm := Unit
  Regime := Unit

def wrongNamedPrincipalEquationReadout :
    PrincipalEquationFormulaReadout formulaTestTypes where
  principalFunction := ()
  equation := ()
  forceFunction := ()
  system := ()
  configuration := ()
  time := ()
  regime := ()
  coordinateSumValueAt := fun _ => 0
  massValueAt := fun _ => 1
  coordinateDerivativeValueAt := fun _ => 0
  timeDerivativeValue := 1
  potentialValue := 0

def NamedPrincipalEquationOutputAt
    (readout : PrincipalEquationFormulaReadout formulaTestTypes) : Prop :=
  readout.FormulaDomainAt ∧
    (∀ coordinate, readout.coordinateDerivativeValueAt coordinate = 0) ∧
      readout.coordinateSumValueAt
          (fun coordinate =>
            readout.coordinateDerivativeValueAt coordinate ^ 2 /
              readout.massValueAt coordinate) = 0

/--
A named first-order principal-equation output does not supply Jacobi's printed
Hamilton-Jacobi value formula.
-/
theorem named_principal_equation_does_not_supply_printed_hamilton_jacobi_formula :
    NamedPrincipalEquationOutputAt wrongNamedPrincipalEquationReadout ∧
      Not wrongNamedPrincipalEquationReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedPrincipalEquationOutputAt, FormulaDomainAt,
      wrongNamedPrincipalEquationReadout]
  · intro formulas
    have equation := formulas.2
    norm_num [wrongNamedPrincipalEquationReadout,
      TimeDependentHamiltonJacobiEquationAt] at equation

end Countermodels

end PrincipalEquationFormulaReadout

/--
Paper-local value readout for the complete-integral recovery theorem on
printed pp. 107-109. The selected coordinate and parameter make the printed
derivative equations inspectable without claiming to carry out differentiation.
-/
structure CompleteIntegralRecoveryFormulaReadout (T : JacobiTypes) where
  completeIntegral : T.ScalarFunction
  equation : T.Equation
  selectedCoordinate : T.Coordinate
  selectedParameter : T.Parameter
  selectedConstant : T.Constant
  selectedMotion : T.Motion
  selectedMomentum : T.Momentum
  forceFunction : T.Potential
  system : T.System
  configuration : T.Configuration
  time : T.Time
  regime : T.Regime
  massValueAt : T.Coordinate -> Real
  coordinateDerivativeValueAt : T.Coordinate -> Real
  momentumValue : Real
  velocityValue : Real
  parameterDerivativeValueAt : T.Parameter -> Real
  constantValueAt : T.Constant -> Real
  accelerationValue : Real
  potentialDerivativeValue : Real

namespace CompleteIntegralRecoveryFormulaReadout

variable {T : JacobiTypes}

def FormulaDomainAt
    (readout : CompleteIntegralRecoveryFormulaReadout T) : Prop :=
  0 < readout.massValueAt readout.selectedCoordinate

/-- Printed p. 109: the selected parameter derivative equals beta. -/
def ParameterDerivativeConstantEquationAt
    (readout : CompleteIntegralRecoveryFormulaReadout T) : Prop :=
  readout.parameterDerivativeValueAt readout.selectedParameter =
    readout.constantValueAt readout.selectedConstant

/-- Printed pp. 108-109: q-dot equals the coordinate derivative divided by m. -/
def VelocityRecoveryEquationAt
    (readout : CompleteIntegralRecoveryFormulaReadout T) : Prop :=
  readout.velocityValue =
    readout.coordinateDerivativeValueAt readout.selectedCoordinate /
      readout.massValueAt readout.selectedCoordinate

/-- The selected configuration derivative is the selected momentum readout. -/
def MomentumReadoutEquationAt
    (readout : CompleteIntegralRecoveryFormulaReadout T) : Prop :=
  readout.momentumValue =
    readout.coordinateDerivativeValueAt readout.selectedCoordinate

/-- Printed p. 109: the recovered motion satisfies m q-double-dot = dU/dq. -/
def NewtonRecoveryEquationAt
    (readout : CompleteIntegralRecoveryFormulaReadout T) : Prop :=
  readout.massValueAt readout.selectedCoordinate *
      readout.accelerationValue =
    readout.potentialDerivativeValue

def SourceFormulaAt
    (readout : CompleteIntegralRecoveryFormulaReadout T) : Prop :=
  readout.FormulaDomainAt ∧
    readout.ParameterDerivativeConstantEquationAt ∧
      readout.VelocityRecoveryEquationAt ∧
        readout.MomentumReadoutEquationAt ∧
          readout.NewtonRecoveryEquationAt

theorem velocity_and_momentum_recovery_give_momentum_equals_mass_times_velocity
    (readout : CompleteIntegralRecoveryFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (velocity : readout.VelocityRecoveryEquationAt)
    (momentum : readout.MomentumReadoutEquationAt) :
    readout.momentumValue =
      readout.massValueAt readout.selectedCoordinate *
        readout.velocityValue := by
  have massNonzero :
      readout.massValueAt readout.selectedCoordinate ≠ 0 :=
    ne_of_gt domain
  rw [momentum, velocity]
  field_simp

theorem zero_coordinate_derivative_gives_zero_recovered_velocity
    (readout : CompleteIntegralRecoveryFormulaReadout T)
    (velocity : readout.VelocityRecoveryEquationAt)
    (zeroDerivative :
      readout.coordinateDerivativeValueAt readout.selectedCoordinate = 0) :
    readout.velocityValue = 0 := by
  rw [velocity, zeroDerivative]
  simp

theorem zero_acceleration_forces_zero_selected_potential_derivative
    (readout : CompleteIntegralRecoveryFormulaReadout T)
    (newton : readout.NewtonRecoveryEquationAt)
    (zeroAcceleration : readout.accelerationValue = 0) :
    readout.potentialDerivativeValue = 0 := by
  unfold NewtonRecoveryEquationAt at newton
  rw [zeroAcceleration] at newton
  simpa using newton.symm

namespace Countermodels

def wrongNamedRecoveryReadout :
    CompleteIntegralRecoveryFormulaReadout
      PrincipalEquationFormulaReadout.Countermodels.formulaTestTypes where
  completeIntegral := ()
  equation := ()
  selectedCoordinate := ()
  selectedParameter := ()
  selectedConstant := ()
  selectedMotion := ()
  selectedMomentum := ()
  forceFunction := ()
  system := ()
  configuration := ()
  time := ()
  regime := ()
  massValueAt := fun _ => 1
  coordinateDerivativeValueAt := fun _ => 0
  momentumValue := 0
  velocityValue := 0
  parameterDerivativeValueAt := fun _ => 0
  constantValueAt := fun _ => 1
  accelerationValue := 0
  potentialDerivativeValue := 0

def NamedCompleteIntegralRecoveryOutputAt
    (readout :
      CompleteIntegralRecoveryFormulaReadout
        PrincipalEquationFormulaReadout.Countermodels.formulaTestTypes) : Prop :=
  readout.FormulaDomainAt ∧
    readout.VelocityRecoveryEquationAt ∧
      readout.MomentumReadoutEquationAt ∧ readout.NewtonRecoveryEquationAt

/-- The printed velocity, momentum, and Newton equations do not supply the
independent parameter-derivative constant equation. -/
theorem named_recovery_does_not_supply_printed_derivative_equations :
    NamedCompleteIntegralRecoveryOutputAt wrongNamedRecoveryReadout ∧
      Not wrongNamedRecoveryReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedCompleteIntegralRecoveryOutputAt, FormulaDomainAt,
      VelocityRecoveryEquationAt, MomentumReadoutEquationAt,
      NewtonRecoveryEquationAt, wrongNamedRecoveryReadout]
  · intro formulas
    have parameter := formulas.2.1
    norm_num [wrongNamedRecoveryReadout,
      ParameterDerivativeConstantEquationAt] at parameter

end Countermodels

end CompleteIntegralRecoveryFormulaReadout

structure JacobiFramework (T : JacobiTypes) where
  description : T.Description
  mechanicalSystem : T.System
  constrainedSystem : T.System
  keplerSystem : T.System
  initialConfiguration : T.Configuration
  finalConfiguration : T.Configuration
  selectedMotion : T.Motion
  selectedMomentum : T.Momentum
  selectedCoordinate : T.Coordinate
  selectedParameter : T.Parameter
  selectedConstant : T.Constant
  elapsedTime : T.Time
  energyParameter : T.Energy
  principalFunction : T.ScalarFunction
  arbitraryCompleteIntegral : T.ScalarFunction
  reducedCharacteristic : T.ScalarFunction
  hamiltonEndpointFunction : T.ScalarFunction
  timeDependentEquation : T.Equation
  autonomousEquation : T.Equation
  hamiltonSecondEquation : T.Equation
  generalFirstOrderPDE : T.Equation
  parameterFamily : T.ParameterFamily
  integrationConstants : T.ConstantFamily
  constraints : T.ConstraintFamily
  forceFunction : T.Potential
  homogeneousDegree : T.Degree
  keplerOrbit : T.Orbit
  mechanicalCharacteristicSystem : T.CharacteristicSystem
  generalCharacteristicSystem : T.CharacteristicSystem
  pfaffCharacteristicSystem : T.CharacteristicSystem
  characteristicIntegrals : T.IntegralFamily
  pfaffIntegrals : T.IntegralFamily
  pfaffForm : T.PfaffForm
  timeDependentRegime : T.Regime
  constrainedRegime : T.Regime
  autonomousRegime : T.Regime
  homogeneousRegime : T.Regime
  keplerRegime : T.Regime
  generalPDERegime : T.Regime
  pfaffRegime : T.Regime

  principalEquationFormulaReadout : PrincipalEquationFormulaReadout T
  completeIntegralRecoveryFormulaReadout :
    CompleteIntegralRecoveryFormulaReadout T
  coordinateSumValueAt : (T.Coordinate -> Real) -> Real
  massValueAt : T.Coordinate -> Real
  coordinateDerivativeValueAt :
    T.ScalarFunction -> T.Configuration -> T.Time -> T.Coordinate -> Real
  timeDerivativeValueAt :
    T.ScalarFunction -> T.Configuration -> T.Time -> Real
  potentialValueAt : T.Potential -> T.Configuration -> T.Time -> Real
  momentumValueAt : T.Momentum -> T.Coordinate -> Real
  velocityValueAt : T.Motion -> T.Time -> T.Coordinate -> Real
  parameterDerivativeValueAt :
    T.ScalarFunction -> T.Configuration -> T.Time -> T.Parameter -> Real
  constantValueAt : T.Constant -> Real
  accelerationValueAt : T.Motion -> T.Time -> T.Coordinate -> Real
  potentialDerivativeValueAt :
    T.Potential -> T.Configuration -> T.Time -> T.Coordinate -> Real

  validity : ValidityContext T.Description T.Regime
  systemDescribedByAt : T.System -> T.Description -> T.Regime -> Prop
  evolvesAt :
    T.Time -> T.Configuration -> T.Configuration -> T.System -> T.Regime -> Prop
  mechanicalEquationsAt :
    T.System -> T.CharacteristicSystem -> T.Regime -> Prop
  principalActionIntegralAt :
    T.ScalarFunction -> T.Motion -> T.Configuration -> T.Configuration ->
      T.Regime -> Prop
  endpointVariationCalculatedAt :
    T.ScalarFunction -> T.Configuration -> T.Configuration -> T.Momentum ->
      T.Energy -> T.Time -> T.Regime -> Prop
  timeDependentFirstOrderEquationAt :
    T.Equation -> T.ScalarFunction -> T.System -> T.Regime -> Prop
  parameterFamilyCompleteAt :
    T.ScalarFunction -> T.Equation -> T.ParameterFamily -> T.Regime -> Prop
  configurationDerivativeRepresentsMomentumAt :
    T.ScalarFunction -> T.Configuration -> T.Momentum -> T.Regime -> Prop
  parameterDerivativesSelectMotionAt :
    T.ScalarFunction -> T.ParameterFamily -> T.ConstantFamily -> T.Motion ->
      T.Regime -> Prop
  selectedMotionSolvesDynamicsAt :
    T.Motion -> T.System -> T.Description -> T.Regime -> Prop
  completeFiniteIntegralsRecoveredAt :
    T.ScalarFunction -> T.ParameterFamily -> T.ConstantFamily -> T.System ->
      T.Regime -> Prop

  constrainedByAt : T.System -> T.ConstraintFamily -> T.Regime -> Prop
  forceExplicitlyDependsOnTimeAt : T.Potential -> T.Regime -> Prop
  principalReconstructionSurvivesConstraintsAt :
    T.ScalarFunction -> T.ConstraintFamily -> T.System -> T.Regime -> Prop
  principalReconstructionSurvivesTimeDependenceAt :
    T.ScalarFunction -> T.Potential -> T.System -> T.Regime -> Prop
  autonomousEnergyReductionAvailableAt :
    T.ScalarFunction -> T.Potential -> T.Regime -> Prop

  forceIndependentOfTimeAt : T.Potential -> T.Regime -> Prop
  energyConservedAt : T.Motion -> T.Energy -> T.Regime -> Prop
  autonomousReducedFunctionAt :
    T.ScalarFunction -> T.ScalarFunction -> T.Energy -> T.Time ->
      T.Regime -> Prop
  autonomousEquationForAt :
    T.Equation -> T.ScalarFunction -> T.System -> T.Regime -> Prop
  energyDerivativeRepresentsTimeAt :
    T.ScalarFunction -> T.Energy -> T.Time -> T.Regime -> Prop
  autonomousMomentumRecoveredAt :
    T.ScalarFunction -> T.Configuration -> T.Momentum -> T.Regime -> Prop
  autonomousMotionIntegralsRecoveredAt :
    T.ScalarFunction -> T.ParameterFamily -> T.ConstantFamily -> T.System ->
      T.Regime -> Prop

  hamiltonEndpointFunctionAt :
    T.ScalarFunction -> T.Configuration -> T.Configuration -> T.Regime -> Prop
  satisfiesSecondEndpointEquationAt :
    T.ScalarFunction -> T.Equation -> T.Regime -> Prop
  hamiltonPairSufficientForRecoveryAt :
    T.ScalarFunction -> T.Equation -> T.Equation -> T.System -> T.Regime -> Prop
  secondEndpointEquationRequiredForRecoveryAt :
    T.Equation -> T.System -> T.Regime -> Prop
  doubledEndpointVariablesRequiredForRecoveryAt :
    T.ScalarFunction -> T.System -> T.Regime -> Prop

  homogeneousPotentialAt : T.Potential -> T.Degree -> T.System -> T.Regime -> Prop
  homogeneityIdentityCalculatedAt :
    T.Potential -> T.Degree -> T.Motion -> T.Regime -> Prop
  actionTimeRelationCalculatedAt :
    T.ScalarFunction -> T.Time -> T.Degree -> T.Regime -> Prop
  newtonianStabilityConditionsCalculatedAt :
    T.System -> T.Potential -> T.Regime -> Prop
  stabilityConditionsSufficientAt : T.System -> T.Regime -> Prop

  keplerLambertTimeAt : T.Orbit -> T.Time -> T.Regime -> Prop
  keplerCharacteristicCalculatedAt :
    T.ScalarFunction -> T.Orbit -> T.Regime -> Prop
  keplerEndpointVelocitiesRecoveredAt :
    T.ScalarFunction -> T.Momentum -> T.Regime -> Prop
  keplerCharacteristicEquationVerifiedAt :
    T.ScalarFunction -> T.Equation -> T.Regime -> Prop
  keplerLimitsRecoveredAt : T.ScalarFunction -> T.Orbit -> T.Regime -> Prop

  firstOrderPDEAt : T.Equation -> T.Regime -> Prop
  characteristicSystemConstructedForAt :
    T.CharacteristicSystem -> T.Equation -> T.Regime -> Prop
  characteristicSystemFullyIntegratedAt :
    T.CharacteristicSystem -> T.IntegralFamily -> T.Regime -> Prop
  characteristicInvariantsProduceCompleteIntegralAt :
    T.IntegralFamily -> T.ScalarFunction -> T.Equation -> T.Regime -> Prop
  oneQuadratureRecoversScalarFunctionAt :
    T.CharacteristicSystem -> T.ScalarFunction -> T.Regime -> Prop
  additionalCharacteristicSystemsRequiredAt :
    T.Equation -> T.Regime -> Prop
  completeIntegralRecoversCharacteristicSystemAt :
    T.ScalarFunction -> T.CharacteristicSystem -> T.IntegralFamily ->
      T.Regime -> Prop

  pfaffProblemAt : T.PfaffForm -> T.Regime -> Prop
  pfaffCharacteristicSystemForAt :
    T.CharacteristicSystem -> T.PfaffForm -> T.Regime -> Prop
  pfaffCompleteRelationsAt :
    T.IntegralFamily -> T.PfaffForm -> T.Regime -> Prop
  pfaffRelationsRecoverCharacteristicIntegralsAt :
    T.IntegralFamily -> T.CharacteristicSystem -> T.Regime -> Prop
  pfaffReductionSequenceRequiredAt : T.PfaffForm -> T.Regime -> Prop

namespace JacobiFramework

variable {T : JacobiTypes}

/--
The printed p. 104 Hamilton-Jacobi formula is attached to the selected
principal function, equation, force function, system, and time-dependent
regime used by the principal-variation route.
-/
def PrincipalEquationFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : JacobiFramework T) : Prop :=
  let readout := framework.principalEquationFormulaReadout
  readout.principalFunction = framework.principalFunction ∧
    readout.equation = framework.timeDependentEquation ∧
      readout.forceFunction = framework.forceFunction ∧
        readout.system = framework.mechanicalSystem ∧
          readout.configuration = framework.finalConfiguration ∧
            readout.time = framework.elapsedTime ∧
              readout.regime = framework.timeDependentRegime ∧
                readout.coordinateSumValueAt = framework.coordinateSumValueAt ∧
                  readout.massValueAt = framework.massValueAt ∧
                    readout.coordinateDerivativeValueAt =
                      framework.coordinateDerivativeValueAt
                        framework.principalFunction framework.finalConfiguration
                          framework.elapsedTime ∧
                      readout.timeDerivativeValue =
                        framework.timeDerivativeValueAt
                          framework.principalFunction framework.finalConfiguration
                            framework.elapsedTime ∧
                        readout.potentialValue =
                          framework.potentialValueAt framework.forceFunction
                            framework.finalConfiguration framework.elapsedTime

def SelectedPrincipalEquationFormulaPackageAt
    (framework : JacobiFramework T) : Prop :=
  framework.PrincipalEquationFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.principalEquationFormulaReadout.SourceFormulaAt

/--
The printed pp. 107-109 derivative formulas are attached to the separately
selected arbitrary complete integral, not to the endpoint-defined principal
function.
-/
def CompleteIntegralRecoveryFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : JacobiFramework T) : Prop :=
  let readout := framework.completeIntegralRecoveryFormulaReadout
  readout.completeIntegral = framework.arbitraryCompleteIntegral ∧
    readout.equation = framework.timeDependentEquation ∧
      readout.selectedCoordinate = framework.selectedCoordinate ∧
        readout.selectedParameter = framework.selectedParameter ∧
          readout.selectedConstant = framework.selectedConstant ∧
            readout.selectedMotion = framework.selectedMotion ∧
              readout.selectedMomentum = framework.selectedMomentum ∧
                readout.forceFunction = framework.forceFunction ∧
                  readout.system = framework.mechanicalSystem ∧
                    readout.configuration = framework.finalConfiguration ∧
                      readout.time = framework.elapsedTime ∧
                        readout.regime = framework.timeDependentRegime ∧
                          readout.massValueAt = framework.massValueAt ∧
                            readout.coordinateDerivativeValueAt =
                              framework.coordinateDerivativeValueAt
                                framework.arbitraryCompleteIntegral
                                  framework.finalConfiguration
                                    framework.elapsedTime ∧
                              readout.momentumValue =
                                framework.momentumValueAt
                                  framework.selectedMomentum
                                    framework.selectedCoordinate ∧
                                readout.velocityValue =
                                  framework.velocityValueAt
                                    framework.selectedMotion framework.elapsedTime
                                      framework.selectedCoordinate ∧
                                  readout.parameterDerivativeValueAt =
                                    framework.parameterDerivativeValueAt
                                      framework.arbitraryCompleteIntegral
                                        framework.finalConfiguration
                                          framework.elapsedTime ∧
                                    readout.constantValueAt =
                                      framework.constantValueAt ∧
                                      readout.accelerationValue =
                                        framework.accelerationValueAt
                                          framework.selectedMotion
                                            framework.elapsedTime
                                              framework.selectedCoordinate ∧
                                        readout.potentialDerivativeValue =
                                          framework.potentialDerivativeValueAt
                                            framework.forceFunction
                                              framework.finalConfiguration
                                                framework.elapsedTime
                                                  framework.selectedCoordinate

def SelectedCompleteIntegralRecoveryFormulaPackageAt
    (framework : JacobiFramework T) : Prop :=
  framework.CompleteIntegralRecoveryFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.completeIntegralRecoveryFormulaReadout.SourceFormulaAt

def toValidityContext (framework : JacobiFramework T) :
    ValidityContext T.Description T.Regime :=
  framework.validity

def TimeDependentMechanicalSetup (framework : JacobiFramework T) : Prop :=
  framework.validity.validAt
      framework.description framework.timeDependentRegime ∧
    framework.systemDescribedByAt
      framework.mechanicalSystem framework.description
        framework.timeDependentRegime ∧
    framework.evolvesAt
      framework.elapsedTime framework.initialConfiguration
        framework.finalConfiguration framework.mechanicalSystem
          framework.timeDependentRegime ∧
    framework.mechanicalEquationsAt
      framework.mechanicalSystem framework.mechanicalCharacteristicSystem
        framework.timeDependentRegime ∧
    framework.principalActionIntegralAt
      framework.principalFunction framework.selectedMotion
        framework.initialConfiguration framework.finalConfiguration
          framework.timeDependentRegime

def PrincipalVariationCalculation (framework : JacobiFramework T) : Prop :=
  framework.TimeDependentMechanicalSetup ->
    framework.endpointVariationCalculatedAt
        framework.principalFunction framework.initialConfiguration
          framework.finalConfiguration framework.selectedMomentum
            framework.energyParameter framework.elapsedTime
              framework.timeDependentRegime ∧
      framework.timeDependentFirstOrderEquationAt
        framework.timeDependentEquation framework.principalFunction
          framework.mechanicalSystem framework.timeDependentRegime ∧
        framework.SelectedPrincipalEquationFormulaPackageAt

def EstablishedPrincipalEquation (framework : JacobiFramework T) : Prop :=
  framework.TimeDependentMechanicalSetup ∧
    framework.endpointVariationCalculatedAt
        framework.principalFunction framework.initialConfiguration
          framework.finalConfiguration framework.selectedMomentum
            framework.energyParameter framework.elapsedTime
              framework.timeDependentRegime ∧
      framework.timeDependentFirstOrderEquationAt
        framework.timeDependentEquation framework.principalFunction
          framework.mechanicalSystem framework.timeDependentRegime ∧
        framework.SelectedPrincipalEquationFormulaPackageAt

theorem endpoint_variation_establishes_time_dependent_principal_equation
    (framework : JacobiFramework T)
    (setup : framework.TimeDependentMechanicalSetup)
    (calculation : framework.PrincipalVariationCalculation) :
    framework.EstablishedPrincipalEquation :=
  ⟨setup, calculation setup⟩

theorem principal_variation_retains_printed_hamilton_jacobi_formula_package
    (framework : JacobiFramework T)
    (setup : framework.TimeDependentMechanicalSetup)
    (calculation : framework.PrincipalVariationCalculation) :
    framework.SelectedPrincipalEquationFormulaPackageAt :=
  (calculation setup).2.2

def CompleteIntegralRecoverySetup (framework : JacobiFramework T) : Prop :=
  framework.EstablishedPrincipalEquation ∧
    framework.timeDependentFirstOrderEquationAt
      framework.timeDependentEquation framework.arbitraryCompleteIntegral
        framework.mechanicalSystem framework.timeDependentRegime ∧
      framework.parameterFamilyCompleteAt
        framework.arbitraryCompleteIntegral framework.timeDependentEquation
          framework.parameterFamily framework.timeDependentRegime

def CompleteIntegralRecoveryLocalData
    (framework : JacobiFramework T) : Prop :=
  framework.timeDependentFirstOrderEquationAt
      framework.timeDependentEquation framework.arbitraryCompleteIntegral
        framework.mechanicalSystem framework.timeDependentRegime ∧
    framework.parameterFamilyCompleteAt
      framework.arbitraryCompleteIntegral framework.timeDependentEquation
        framework.parameterFamily framework.timeDependentRegime

theorem principal_equation_and_complete_integral_data_yield_recovery_setup
    (framework : JacobiFramework T)
    (principal : framework.EstablishedPrincipalEquation)
    (localData : framework.CompleteIntegralRecoveryLocalData) :
    framework.CompleteIntegralRecoverySetup :=
  ⟨principal, localData⟩

def CompleteIntegralRecoveryCalculation
    (framework : JacobiFramework T) : Prop :=
  framework.CompleteIntegralRecoverySetup ->
    framework.configurationDerivativeRepresentsMomentumAt
        framework.arbitraryCompleteIntegral framework.finalConfiguration
          framework.selectedMomentum framework.timeDependentRegime ∧
      framework.parameterDerivativesSelectMotionAt
        framework.arbitraryCompleteIntegral framework.parameterFamily
          framework.integrationConstants framework.selectedMotion
            framework.timeDependentRegime ∧
      framework.selectedMotionSolvesDynamicsAt
        framework.selectedMotion framework.mechanicalSystem framework.description
          framework.timeDependentRegime ∧
      framework.completeFiniteIntegralsRecoveredAt
        framework.arbitraryCompleteIntegral framework.parameterFamily
          framework.integrationConstants framework.mechanicalSystem
            framework.timeDependentRegime ∧
        framework.SelectedCompleteIntegralRecoveryFormulaPackageAt

def EstablishedCompleteIntegralRecovery
    (framework : JacobiFramework T) : Prop :=
  framework.CompleteIntegralRecoverySetup ∧
    framework.configurationDerivativeRepresentsMomentumAt
        framework.arbitraryCompleteIntegral framework.finalConfiguration
          framework.selectedMomentum framework.timeDependentRegime ∧
      framework.parameterDerivativesSelectMotionAt
        framework.arbitraryCompleteIntegral framework.parameterFamily
          framework.integrationConstants framework.selectedMotion
            framework.timeDependentRegime ∧
      framework.selectedMotionSolvesDynamicsAt
        framework.selectedMotion framework.mechanicalSystem framework.description
          framework.timeDependentRegime ∧
      framework.completeFiniteIntegralsRecoveredAt
        framework.arbitraryCompleteIntegral framework.parameterFamily
          framework.integrationConstants framework.mechanicalSystem
            framework.timeDependentRegime ∧
        framework.SelectedCompleteIntegralRecoveryFormulaPackageAt

theorem any_complete_integral_recovers_momenta_and_complete_motion_integrals
    (framework : JacobiFramework T)
    (setup : framework.CompleteIntegralRecoverySetup)
    (calculation : framework.CompleteIntegralRecoveryCalculation) :
    framework.EstablishedCompleteIntegralRecovery :=
  ⟨setup, calculation setup⟩

theorem complete_integral_recovery_retains_printed_derivative_formula_package
    (framework : JacobiFramework T)
    (setup : framework.CompleteIntegralRecoverySetup)
    (calculation : framework.CompleteIntegralRecoveryCalculation) :
    framework.SelectedCompleteIntegralRecoveryFormulaPackageAt :=
  (calculation setup).2.2.2.2

/-- Jacobi's complete-integral theorem is downstream of the endpoint-derived
principal equation, but its reconstruction uses a separately selected
arbitrary complete integral. The two solution roles are retained rather than
identified by notation. -/
theorem complete_recovery_retains_endpoint_and_arbitrary_solution_roles
    (framework : JacobiFramework T)
    (recovery : framework.EstablishedCompleteIntegralRecovery) :
    framework.timeDependentFirstOrderEquationAt
        framework.timeDependentEquation framework.principalFunction
          framework.mechanicalSystem framework.timeDependentRegime ∧
      framework.timeDependentFirstOrderEquationAt
        framework.timeDependentEquation framework.arbitraryCompleteIntegral
          framework.mechanicalSystem framework.timeDependentRegime := by
  rcases recovery with
    ⟨⟨principal, arbitraryFirstOrder, _completeIntegral⟩,
      _momentum, _parameterSelection, _solves, _complete, _formulaPackage⟩
  exact ⟨principal.2.2.1, arbitraryFirstOrder⟩

def ConstraintAndTimeDependenceSetup (framework : JacobiFramework T) : Prop :=
  framework.EstablishedCompleteIntegralRecovery ∧
    framework.validity.validAt
      framework.description framework.constrainedRegime ∧
    framework.constrainedByAt
      framework.constrainedSystem framework.constraints framework.constrainedRegime ∧
    framework.forceExplicitlyDependsOnTimeAt
      framework.forceFunction framework.constrainedRegime

def ConstraintAndTimeDependenceLocalData
    (framework : JacobiFramework T) : Prop :=
  framework.validity.validAt
      framework.description framework.constrainedRegime ∧
    framework.constrainedByAt
      framework.constrainedSystem framework.constraints framework.constrainedRegime ∧
      framework.forceExplicitlyDependsOnTimeAt
        framework.forceFunction framework.constrainedRegime

theorem complete_recovery_and_extension_data_yield_extension_setup
    (framework : JacobiFramework T)
    (recovery : framework.EstablishedCompleteIntegralRecovery)
    (localData : framework.ConstraintAndTimeDependenceLocalData) :
    framework.ConstraintAndTimeDependenceSetup :=
  ⟨recovery, localData⟩

def ConstraintAndTimeDependenceCalculation
    (framework : JacobiFramework T) : Prop :=
  framework.ConstraintAndTimeDependenceSetup ->
    framework.principalReconstructionSurvivesConstraintsAt
        framework.principalFunction framework.constraints
          framework.constrainedSystem framework.constrainedRegime ∧
      framework.principalReconstructionSurvivesTimeDependenceAt
        framework.principalFunction framework.forceFunction
          framework.constrainedSystem framework.constrainedRegime ∧
      ¬framework.autonomousEnergyReductionAvailableAt
        framework.principalFunction framework.forceFunction
          framework.constrainedRegime

def EstablishedConstraintAndTimeDependenceExtension
    (framework : JacobiFramework T) : Prop :=
  framework.ConstraintAndTimeDependenceSetup ∧
    framework.principalReconstructionSurvivesConstraintsAt
        framework.principalFunction framework.constraints
          framework.constrainedSystem framework.constrainedRegime ∧
      framework.principalReconstructionSurvivesTimeDependenceAt
        framework.principalFunction framework.forceFunction
          framework.constrainedSystem framework.constrainedRegime ∧
      ¬framework.autonomousEnergyReductionAvailableAt
        framework.principalFunction framework.forceFunction
          framework.constrainedRegime

theorem principal_reconstruction_extends_beyond_autonomous_free_systems
    (framework : JacobiFramework T)
    (setup : framework.ConstraintAndTimeDependenceSetup)
    (calculation : framework.ConstraintAndTimeDependenceCalculation) :
    framework.EstablishedConstraintAndTimeDependenceExtension :=
  ⟨setup, calculation setup⟩

def AutonomousReductionSetup (framework : JacobiFramework T) : Prop :=
  framework.validity.validAt framework.description framework.autonomousRegime ∧
    framework.systemDescribedByAt
      framework.mechanicalSystem framework.description
        framework.autonomousRegime ∧
    framework.forceIndependentOfTimeAt
      framework.forceFunction framework.autonomousRegime ∧
    framework.energyConservedAt
      framework.selectedMotion framework.energyParameter
        framework.autonomousRegime ∧
    framework.autonomousReducedFunctionAt
      framework.principalFunction framework.reducedCharacteristic
        framework.energyParameter framework.elapsedTime
          framework.autonomousRegime ∧
    framework.autonomousEquationForAt
      framework.autonomousEquation framework.reducedCharacteristic
        framework.mechanicalSystem framework.autonomousRegime ∧
    framework.parameterFamilyCompleteAt
      framework.reducedCharacteristic framework.autonomousEquation
        framework.parameterFamily framework.autonomousRegime

def AutonomousReductionCalculation
    (framework : JacobiFramework T) : Prop :=
  framework.AutonomousReductionSetup ->
    framework.autonomousMomentumRecoveredAt
        framework.reducedCharacteristic framework.finalConfiguration
          framework.selectedMomentum framework.autonomousRegime ∧
      framework.parameterDerivativesSelectMotionAt
        framework.reducedCharacteristic framework.parameterFamily
          framework.integrationConstants framework.selectedMotion
            framework.autonomousRegime ∧
      framework.energyDerivativeRepresentsTimeAt
        framework.reducedCharacteristic framework.energyParameter
          framework.elapsedTime framework.autonomousRegime ∧
      framework.autonomousMotionIntegralsRecoveredAt
        framework.reducedCharacteristic framework.parameterFamily
          framework.integrationConstants framework.mechanicalSystem
            framework.autonomousRegime

def EstablishedAutonomousReduction (framework : JacobiFramework T) : Prop :=
  framework.AutonomousReductionSetup ∧
    framework.autonomousMomentumRecoveredAt
        framework.reducedCharacteristic framework.finalConfiguration
          framework.selectedMomentum framework.autonomousRegime ∧
      framework.parameterDerivativesSelectMotionAt
        framework.reducedCharacteristic framework.parameterFamily
          framework.integrationConstants framework.selectedMotion
            framework.autonomousRegime ∧
      framework.energyDerivativeRepresentsTimeAt
        framework.reducedCharacteristic framework.energyParameter
          framework.elapsedTime framework.autonomousRegime ∧
      framework.autonomousMotionIntegralsRecoveredAt
        framework.reducedCharacteristic framework.parameterFamily
          framework.integrationConstants framework.mechanicalSystem
            framework.autonomousRegime

theorem conserved_energy_reduces_the_principal_equation_and_recovers_time
    (framework : JacobiFramework T)
    (setup : framework.AutonomousReductionSetup)
    (calculation : framework.AutonomousReductionCalculation) :
    framework.EstablishedAutonomousReduction :=
  ⟨setup, calculation setup⟩

def HamiltonScopeSetup (framework : JacobiFramework T) : Prop :=
  framework.EstablishedAutonomousReduction ∧
    framework.hamiltonEndpointFunctionAt
      framework.hamiltonEndpointFunction framework.initialConfiguration
        framework.finalConfiguration framework.autonomousRegime ∧
    framework.satisfiesSecondEndpointEquationAt
      framework.hamiltonEndpointFunction framework.hamiltonSecondEquation
        framework.autonomousRegime

def HamiltonScopeLocalData (framework : JacobiFramework T) : Prop :=
  framework.hamiltonEndpointFunctionAt
      framework.hamiltonEndpointFunction framework.initialConfiguration
        framework.finalConfiguration framework.autonomousRegime ∧
    framework.satisfiesSecondEndpointEquationAt
      framework.hamiltonEndpointFunction framework.hamiltonSecondEquation
        framework.autonomousRegime

theorem autonomous_reduction_and_hamilton_data_yield_scope_setup
    (framework : JacobiFramework T)
    (autonomous : framework.EstablishedAutonomousReduction)
    (localData : framework.HamiltonScopeLocalData) :
    framework.HamiltonScopeSetup :=
  ⟨autonomous, localData⟩

def HamiltonScopeCalculation (framework : JacobiFramework T) : Prop :=
  framework.HamiltonScopeSetup ->
    framework.hamiltonPairSufficientForRecoveryAt
        framework.hamiltonEndpointFunction framework.autonomousEquation
          framework.hamiltonSecondEquation framework.mechanicalSystem
            framework.autonomousRegime ∧
      ¬framework.secondEndpointEquationRequiredForRecoveryAt
        framework.hamiltonSecondEquation framework.mechanicalSystem
          framework.autonomousRegime ∧
      ¬framework.doubledEndpointVariablesRequiredForRecoveryAt
        framework.hamiltonEndpointFunction framework.mechanicalSystem
          framework.autonomousRegime

def EstablishedHamiltonScopeAssessment
    (framework : JacobiFramework T) : Prop :=
  framework.HamiltonScopeSetup ∧
    framework.hamiltonPairSufficientForRecoveryAt
        framework.hamiltonEndpointFunction framework.autonomousEquation
          framework.hamiltonSecondEquation framework.mechanicalSystem
            framework.autonomousRegime ∧
      ¬framework.secondEndpointEquationRequiredForRecoveryAt
        framework.hamiltonSecondEquation framework.mechanicalSystem
          framework.autonomousRegime ∧
      ¬framework.doubledEndpointVariablesRequiredForRecoveryAt
        framework.hamiltonEndpointFunction framework.mechanicalSystem
          framework.autonomousRegime

theorem hamilton_endpoint_pair_is_sufficient_but_not_required_for_recovery
    (framework : JacobiFramework T)
    (setup : framework.HamiltonScopeSetup)
    (calculation : framework.HamiltonScopeCalculation) :
    framework.EstablishedHamiltonScopeAssessment :=
  ⟨setup, calculation setup⟩

def HomogeneousStabilitySetup (framework : JacobiFramework T) : Prop :=
  framework.EstablishedAutonomousReduction ∧
    framework.validity.validAt framework.description framework.homogeneousRegime ∧
    framework.homogeneousPotentialAt
      framework.forceFunction framework.homogeneousDegree
        framework.mechanicalSystem framework.homogeneousRegime

def HomogeneousStabilityLocalData (framework : JacobiFramework T) : Prop :=
  framework.validity.validAt framework.description framework.homogeneousRegime ∧
    framework.homogeneousPotentialAt
      framework.forceFunction framework.homogeneousDegree
        framework.mechanicalSystem framework.homogeneousRegime

theorem autonomous_reduction_and_homogeneous_data_yield_stability_setup
    (framework : JacobiFramework T)
    (autonomous : framework.EstablishedAutonomousReduction)
    (localData : framework.HomogeneousStabilityLocalData) :
    framework.HomogeneousStabilitySetup :=
  ⟨autonomous, localData⟩

def HomogeneousStabilityCalculation
    (framework : JacobiFramework T) : Prop :=
  framework.HomogeneousStabilitySetup ->
    framework.homogeneityIdentityCalculatedAt
        framework.forceFunction framework.homogeneousDegree
          framework.selectedMotion framework.homogeneousRegime ∧
      framework.actionTimeRelationCalculatedAt
        framework.reducedCharacteristic framework.elapsedTime
          framework.homogeneousDegree framework.homogeneousRegime ∧
      framework.newtonianStabilityConditionsCalculatedAt
        framework.mechanicalSystem framework.forceFunction
          framework.homogeneousRegime ∧
      ¬framework.stabilityConditionsSufficientAt
        framework.mechanicalSystem framework.homogeneousRegime

def EstablishedHomogeneousStabilityResult
    (framework : JacobiFramework T) : Prop :=
  framework.HomogeneousStabilitySetup ∧
    framework.homogeneityIdentityCalculatedAt
        framework.forceFunction framework.homogeneousDegree
          framework.selectedMotion framework.homogeneousRegime ∧
      framework.actionTimeRelationCalculatedAt
        framework.reducedCharacteristic framework.elapsedTime
          framework.homogeneousDegree framework.homogeneousRegime ∧
      framework.newtonianStabilityConditionsCalculatedAt
        framework.mechanicalSystem framework.forceFunction
          framework.homogeneousRegime ∧
      ¬framework.stabilityConditionsSufficientAt
        framework.mechanicalSystem framework.homogeneousRegime

theorem homogeneity_yields_action_time_identity_and_necessary_stability_tests
    (framework : JacobiFramework T)
    (setup : framework.HomogeneousStabilitySetup)
    (calculation : framework.HomogeneousStabilityCalculation) :
    framework.EstablishedHomogeneousStabilityResult :=
  ⟨setup, calculation setup⟩

def KeplerExampleSetup (framework : JacobiFramework T) : Prop :=
  framework.EstablishedAutonomousReduction ∧
    framework.validity.validAt framework.description framework.keplerRegime ∧
    framework.keplerLambertTimeAt
      framework.keplerOrbit framework.elapsedTime framework.keplerRegime

def KeplerExampleLocalData (framework : JacobiFramework T) : Prop :=
  framework.validity.validAt framework.description framework.keplerRegime ∧
    framework.keplerLambertTimeAt
      framework.keplerOrbit framework.elapsedTime framework.keplerRegime

theorem autonomous_reduction_and_kepler_data_yield_example_setup
    (framework : JacobiFramework T)
    (autonomous : framework.EstablishedAutonomousReduction)
    (localData : framework.KeplerExampleLocalData) :
    framework.KeplerExampleSetup :=
  ⟨autonomous, localData⟩

def KeplerExampleCalculation (framework : JacobiFramework T) : Prop :=
  framework.KeplerExampleSetup ->
    framework.keplerCharacteristicCalculatedAt
        framework.reducedCharacteristic framework.keplerOrbit
          framework.keplerRegime ∧
      framework.keplerEndpointVelocitiesRecoveredAt
        framework.reducedCharacteristic framework.selectedMomentum
          framework.keplerRegime ∧
      framework.keplerCharacteristicEquationVerifiedAt
        framework.reducedCharacteristic framework.autonomousEquation
          framework.keplerRegime ∧
      framework.keplerLimitsRecoveredAt
        framework.reducedCharacteristic framework.keplerOrbit
          framework.keplerRegime

def EstablishedKeplerExample (framework : JacobiFramework T) : Prop :=
  framework.KeplerExampleSetup ∧
    framework.keplerCharacteristicCalculatedAt
        framework.reducedCharacteristic framework.keplerOrbit
          framework.keplerRegime ∧
      framework.keplerEndpointVelocitiesRecoveredAt
        framework.reducedCharacteristic framework.selectedMomentum
          framework.keplerRegime ∧
      framework.keplerCharacteristicEquationVerifiedAt
        framework.reducedCharacteristic framework.autonomousEquation
          framework.keplerRegime ∧
      framework.keplerLimitsRecoveredAt
        framework.reducedCharacteristic framework.keplerOrbit
          framework.keplerRegime

theorem lambert_time_yields_verified_kepler_characteristic_function
    (framework : JacobiFramework T)
    (setup : framework.KeplerExampleSetup)
    (calculation : framework.KeplerExampleCalculation) :
    framework.EstablishedKeplerExample :=
  ⟨setup, calculation setup⟩

def GeneralCharacteristicSetup (framework : JacobiFramework T) : Prop :=
  framework.validity.validAt framework.description framework.generalPDERegime ∧
    framework.firstOrderPDEAt
      framework.generalFirstOrderPDE framework.generalPDERegime ∧
    framework.characteristicSystemConstructedForAt
      framework.generalCharacteristicSystem framework.generalFirstOrderPDE
        framework.generalPDERegime

def GeneralCharacteristicCalculation
    (framework : JacobiFramework T) : Prop :=
  framework.GeneralCharacteristicSetup ->
    framework.characteristicSystemFullyIntegratedAt
        framework.generalCharacteristicSystem framework.characteristicIntegrals
          framework.generalPDERegime ∧
      framework.characteristicInvariantsProduceCompleteIntegralAt
        framework.characteristicIntegrals framework.principalFunction
          framework.generalFirstOrderPDE framework.generalPDERegime ∧
      framework.oneQuadratureRecoversScalarFunctionAt
        framework.generalCharacteristicSystem framework.principalFunction
          framework.generalPDERegime ∧
      ¬framework.additionalCharacteristicSystemsRequiredAt
        framework.generalFirstOrderPDE framework.generalPDERegime

def EstablishedGeneralCharacteristicReduction
    (framework : JacobiFramework T) : Prop :=
  framework.GeneralCharacteristicSetup ∧
    framework.characteristicSystemFullyIntegratedAt
        framework.generalCharacteristicSystem framework.characteristicIntegrals
          framework.generalPDERegime ∧
      framework.characteristicInvariantsProduceCompleteIntegralAt
        framework.characteristicIntegrals framework.principalFunction
          framework.generalFirstOrderPDE framework.generalPDERegime ∧
      framework.oneQuadratureRecoversScalarFunctionAt
        framework.generalCharacteristicSystem framework.principalFunction
          framework.generalPDERegime ∧
      ¬framework.additionalCharacteristicSystemsRequiredAt
        framework.generalFirstOrderPDE framework.generalPDERegime

theorem one_fully_integrated_characteristic_system_yields_complete_pde_integral
    (framework : JacobiFramework T)
    (setup : framework.GeneralCharacteristicSetup)
    (calculation : framework.GeneralCharacteristicCalculation) :
    framework.EstablishedGeneralCharacteristicReduction :=
  ⟨setup, calculation setup⟩

def CharacteristicConverseSetup (framework : JacobiFramework T) : Prop :=
  framework.EstablishedGeneralCharacteristicReduction ∧
    framework.parameterFamilyCompleteAt
      framework.principalFunction framework.generalFirstOrderPDE
        framework.parameterFamily framework.generalPDERegime

def CharacteristicConverseLocalData
    (framework : JacobiFramework T) : Prop :=
  framework.parameterFamilyCompleteAt
    framework.principalFunction framework.generalFirstOrderPDE
      framework.parameterFamily framework.generalPDERegime

theorem general_reduction_and_converse_data_yield_converse_setup
    (framework : JacobiFramework T)
    (general : framework.EstablishedGeneralCharacteristicReduction)
    (localData : framework.CharacteristicConverseLocalData) :
    framework.CharacteristicConverseSetup :=
  ⟨general, localData⟩

def CharacteristicConverseCalculation
    (framework : JacobiFramework T) : Prop :=
  framework.CharacteristicConverseSetup ->
    framework.completeIntegralRecoversCharacteristicSystemAt
      framework.principalFunction framework.generalCharacteristicSystem
        framework.characteristicIntegrals framework.generalPDERegime

def EstablishedCharacteristicConverse
    (framework : JacobiFramework T) : Prop :=
  framework.CharacteristicConverseSetup ∧
    framework.completeIntegralRecoversCharacteristicSystemAt
      framework.principalFunction framework.generalCharacteristicSystem
        framework.characteristicIntegrals framework.generalPDERegime

theorem complete_pde_integral_recovers_complete_characteristic_integrals
    (framework : JacobiFramework T)
    (setup : framework.CharacteristicConverseSetup)
    (calculation : framework.CharacteristicConverseCalculation) :
    framework.EstablishedCharacteristicConverse :=
  ⟨setup, calculation setup⟩

def PfaffComparisonSetup (framework : JacobiFramework T) : Prop :=
  framework.EstablishedGeneralCharacteristicReduction ∧
    framework.validity.validAt framework.description framework.pfaffRegime ∧
    framework.pfaffProblemAt framework.pfaffForm framework.pfaffRegime ∧
    framework.pfaffCharacteristicSystemForAt
      framework.pfaffCharacteristicSystem framework.pfaffForm
        framework.pfaffRegime ∧
    framework.pfaffCompleteRelationsAt
      framework.pfaffIntegrals framework.pfaffForm framework.pfaffRegime

def PfaffComparisonLocalData (framework : JacobiFramework T) : Prop :=
  framework.validity.validAt framework.description framework.pfaffRegime ∧
    framework.pfaffProblemAt framework.pfaffForm framework.pfaffRegime ∧
      framework.pfaffCharacteristicSystemForAt
        framework.pfaffCharacteristicSystem framework.pfaffForm
          framework.pfaffRegime ∧
        framework.pfaffCompleteRelationsAt
          framework.pfaffIntegrals framework.pfaffForm framework.pfaffRegime

theorem general_reduction_and_pfaff_data_yield_comparison_setup
    (framework : JacobiFramework T)
    (general : framework.EstablishedGeneralCharacteristicReduction)
    (localData : framework.PfaffComparisonLocalData) :
    framework.PfaffComparisonSetup :=
  ⟨general, localData⟩

def PfaffComparisonCalculation (framework : JacobiFramework T) : Prop :=
  framework.PfaffComparisonSetup ->
    framework.pfaffRelationsRecoverCharacteristicIntegralsAt
        framework.pfaffIntegrals framework.pfaffCharacteristicSystem
          framework.pfaffRegime ∧
      framework.pfaffReductionSequenceRequiredAt
        framework.pfaffForm framework.pfaffRegime

def EstablishedPfaffComparison (framework : JacobiFramework T) : Prop :=
  framework.PfaffComparisonSetup ∧
    framework.pfaffRelationsRecoverCharacteristicIntegralsAt
        framework.pfaffIntegrals framework.pfaffCharacteristicSystem
          framework.pfaffRegime ∧
      framework.pfaffReductionSequenceRequiredAt
        framework.pfaffForm framework.pfaffRegime

theorem general_pfaff_problem_retains_a_sequence_beyond_the_pde_special_case
    (framework : JacobiFramework T)
    (setup : framework.PfaffComparisonSetup)
    (calculation : framework.PfaffComparisonCalculation) :
    framework.EstablishedPfaffComparison :=
  ⟨setup, calculation setup⟩

def CompletePaperResult (framework : JacobiFramework T) : Prop :=
  framework.EstablishedPrincipalEquation ∧
    framework.EstablishedCompleteIntegralRecovery ∧
    framework.EstablishedConstraintAndTimeDependenceExtension ∧
    framework.EstablishedAutonomousReduction ∧
    framework.EstablishedHamiltonScopeAssessment ∧
    framework.EstablishedHomogeneousStabilityResult ∧
    framework.EstablishedKeplerExample ∧
    framework.EstablishedGeneralCharacteristicReduction ∧
    framework.EstablishedCharacteristicConverse ∧
    framework.EstablishedPfaffComparison

theorem paper_conclusions_from_distinct_routes
    (framework : JacobiFramework T)
    (principal : framework.EstablishedPrincipalEquation)
    (recovery : framework.EstablishedCompleteIntegralRecovery)
    (extension : framework.EstablishedConstraintAndTimeDependenceExtension)
    (autonomous : framework.EstablishedAutonomousReduction)
    (hamiltonScope : framework.EstablishedHamiltonScopeAssessment)
    (homogeneity : framework.EstablishedHomogeneousStabilityResult)
    (kepler : framework.EstablishedKeplerExample)
    (generalPDE : framework.EstablishedGeneralCharacteristicReduction)
    (converse : framework.EstablishedCharacteristicConverse)
    (pfaff : framework.EstablishedPfaffComparison) :
    framework.CompletePaperResult :=
  ⟨principal, recovery, extension, autonomous, hamiltonScope, homogeneity,
    kepler, generalPDE, converse, pfaff⟩

/-! ## Shared complete-integral dynamics adapter -/

def toSharedCompleteIntegralDynamicsContext
    (framework : JacobiFramework T) :
    CompleteIntegralDynamicsContext
      T.Description T.System T.Configuration T.Motion T.Momentum T.Time
        T.ScalarFunction T.Equation T.ParameterFamily T.ConstantFamily
          T.Regime where
  selectedDescription := framework.description
  selectedSystem := framework.mechanicalSystem
  selectedInitialConfiguration := framework.initialConfiguration
  selectedFinalConfiguration := framework.finalConfiguration
  selectedMotion := framework.selectedMotion
  selectedMomentum := framework.selectedMomentum
  selectedElapsedTime := framework.elapsedTime
  selectedCharacteristic := framework.arbitraryCompleteIntegral
  selectedEquation := framework.timeDependentEquation
  selectedParameters := framework.parameterFamily
  selectedConstants := framework.integrationConstants
  selectedRegime := framework.timeDependentRegime
  validAt := framework.validity.validAt
  systemDescribedByAt := framework.systemDescribedByAt
  evolvesAt := framework.evolvesAt
  firstOrderEquationForAt := framework.timeDependentFirstOrderEquationAt
  parameterFamilyCompleteAt := framework.parameterFamilyCompleteAt
  configurationDerivativeRepresentsMomentumAt :=
    framework.configurationDerivativeRepresentsMomentumAt
  parameterDerivativesSelectMotionAt :=
    framework.parameterDerivativesSelectMotionAt
  selectedMotionSolvesDynamicsAt := framework.selectedMotionSolvesDynamicsAt
  completeMotionIntegralsAt := framework.completeFiniteIntegralsRecoveredAt

def selectedCompleteIntegralDynamicsModel
    (framework : JacobiFramework T) :
    CompleteIntegralDynamicsModel
      T.Description T.System T.Configuration T.Motion T.Momentum T.Time
      T.ScalarFunction T.Equation T.ParameterFamily T.ConstantFamily
          T.Regime :=
  framework.toSharedCompleteIntegralDynamicsContext.modelAt

/--
Raw paper-local contracts for Jacobi's theorem. The endpoint-defined
principal function establishes the PDE, while a separately selected arbitrary
complete integral supplies the actual reconstruction.
-/
def JacobiCompleteIntegralDerivationObtains
    (framework : JacobiFramework T) :
    JacobiCompleteIntegralDerivation -> Prop
  | .arbitraryCompleteIntegralReconstructionTheorem =>
      framework.TimeDependentMechanicalSetup ∧
        framework.PrincipalVariationCalculation ∧
          framework.timeDependentFirstOrderEquationAt
              framework.timeDependentEquation
                framework.arbitraryCompleteIntegral framework.mechanicalSystem
                  framework.timeDependentRegime ∧
            framework.parameterFamilyCompleteAt
                framework.arbitraryCompleteIntegral
                  framework.timeDependentEquation framework.parameterFamily
                    framework.timeDependentRegime ∧
              framework.CompleteIntegralRecoveryCalculation

theorem shared_complete_integral_model_retains_paper_semantics
    (framework : JacobiFramework T) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.SelectedCompleteIntegralSemanticsAt
        framework.selectedCompleteIntegralDynamicsModel :=
  rfl

theorem paper_inputs_make_shared_complete_integral_route_applicable
    (framework : JacobiFramework T)
    (recovery : framework.EstablishedCompleteIntegralRecovery) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.CompleteIntegralDynamicsRouteApplicableAt
        framework.selectedCompleteIntegralDynamicsModel := by
  let context := framework.toSharedCompleteIntegralDynamicsContext
  let model := framework.selectedCompleteIntegralDynamicsModel
  rcases recovery with
    ⟨⟨principal, arbitraryFirstOrder, completeIntegral⟩,
      momentum, parameterSelection, solves, complete, _formulaPackage⟩
  rcases principal with
    ⟨timeSetup, _endpointVariation, _principalFirstOrder, _formulaPackage⟩
  rcases timeSetup with
    ⟨valid, described, evolution, _mechanicalEquations, _principalAction⟩
  have selected : context.SelectedCompleteIntegralSemanticsAt model :=
    framework.shared_complete_integral_model_retains_paper_semantics
  have sharedSetup : context.CompleteIntegralSetupAt model :=
    ⟨selected, valid, described, evolution,
      arbitraryFirstOrder, completeIntegral⟩
  have momentumCalculation : context.MomentumReadoutCalculationAt model := by
    intro _
    exact momentum
  have selectionCalculation : context.ParameterSelectionCalculationAt model := by
    intro _
    exact parameterSelection
  have dynamicsCalculation : context.DynamicsRecoveryCalculationAt model := by
    intro _ _ _
    exact solves
  have completenessCalculation : context.CompletenessCalculationAt model := by
    intro _ _
    exact complete
  exact context.inputs_make_complete_integral_route_applicable
    sharedSetup momentumCalculation selectionCalculation dynamicsCalculation
      completenessCalculation

/-
Source: Crelle's Journal 17 (1837), printed pp. 104-109, sections 2-3.
The endpoint-defined principal function first supplies the time-dependent PDE;
Jacobi then selects an arbitrary complete integral and proves that its
parameter derivatives recover all motion integrals.
-/
theorem jacobi_source_inputs_make_shared_complete_integral_route_applicable
    (framework : JacobiFramework T)
    (timeSetup : framework.TimeDependentMechanicalSetup)
    (principalCalculation : framework.PrincipalVariationCalculation)
    (arbitraryFirstOrder :
      framework.timeDependentFirstOrderEquationAt
        framework.timeDependentEquation framework.arbitraryCompleteIntegral
          framework.mechanicalSystem framework.timeDependentRegime)
    (completeFamily :
      framework.parameterFamilyCompleteAt
        framework.arbitraryCompleteIntegral framework.timeDependentEquation
          framework.parameterFamily framework.timeDependentRegime)
    (recoveryCalculation : framework.CompleteIntegralRecoveryCalculation) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.CompleteIntegralDynamicsRouteApplicableAt
        framework.selectedCompleteIntegralDynamicsModel := by
  have principal : framework.EstablishedPrincipalEquation :=
    framework.endpoint_variation_establishes_time_dependent_principal_equation
      timeSetup principalCalculation
  have recoverySetup : framework.CompleteIntegralRecoverySetup :=
    ⟨principal, arbitraryFirstOrder, completeFamily⟩
  have recovery : framework.EstablishedCompleteIntegralRecovery :=
    framework.any_complete_integral_recovers_momenta_and_complete_motion_integrals
      recoverySetup recoveryCalculation
  exact
    framework.paper_inputs_make_shared_complete_integral_route_applicable
      recovery

/--
Jacobi's time-dependent setup, endpoint variation, arbitrary complete integral,
and reconstruction calculation realize the shared structural explanation
without assuming an established complete-integral recovery or an output-led
shared result.

Primary-source anchors: printed pp. 104-109, sections 2-3.
-/
theorem
    paper_calculations_realize_shared_structural_complete_integral_reconstruction
    (framework : JacobiFramework T)
    (timeSetup : framework.TimeDependentMechanicalSetup)
    (principalCalculation : framework.PrincipalVariationCalculation)
    (arbitraryFirstOrder :
      framework.timeDependentFirstOrderEquationAt
        framework.timeDependentEquation framework.arbitraryCompleteIntegral
          framework.mechanicalSystem framework.timeDependentRegime)
    (completeFamily :
      framework.parameterFamilyCompleteAt
        framework.arbitraryCompleteIntegral framework.timeDependentEquation
          framework.parameterFamily framework.timeDependentRegime)
    (recoveryCalculation : framework.CompleteIntegralRecoveryCalculation) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.RouteStructuralCompleteIntegralReconstructionExplanationAt
        framework.selectedCompleteIntegralDynamicsModel := by
  let context := framework.toSharedCompleteIntegralDynamicsContext
  let model := framework.selectedCompleteIntegralDynamicsModel
  have principal : framework.EstablishedPrincipalEquation :=
    ⟨timeSetup, principalCalculation timeSetup⟩
  have recoverySetup : framework.CompleteIntegralRecoverySetup :=
    ⟨principal, arbitraryFirstOrder, completeFamily⟩
  rcases recoveryCalculation recoverySetup with
    ⟨momentum, parameterSelection, solves, complete, _formulaPackage⟩
  rcases timeSetup with
    ⟨valid, described, evolution, _mechanicalEquations, _principalAction⟩
  have selected : context.SelectedCompleteIntegralSemanticsAt model :=
    framework.shared_complete_integral_model_retains_paper_semantics
  have sharedSetup : context.CompleteIntegralSetupAt model :=
    ⟨selected, valid, described, evolution, arbitraryFirstOrder,
      completeFamily⟩
  have momentumCalculation : context.MomentumReadoutCalculationAt model := by
    intro _setup
    exact momentum
  have selectionCalculation : context.ParameterSelectionCalculationAt model := by
    intro _setup
    exact parameterSelection
  have dynamicsCalculation : context.DynamicsRecoveryCalculationAt model := by
    intro _setup _momentum _selection
    exact solves
  have completenessCalculation : context.CompletenessCalculationAt model := by
    intro _setup _solves
    exact complete
  apply context.applicable_route_realizes_structural_complete_integral_reconstruction
  exact
    context.inputs_make_complete_integral_route_applicable sharedSetup
      momentumCalculation selectionCalculation dynamicsCalculation
        completenessCalculation

/--
Jacobi's endpoint-PDE and arbitrary-complete-integral inputs realize a
source-sensitive explanation without consuming an established shared result.
-/
theorem
    jacobi_source_inputs_realize_source_structural_complete_integral_reconstruction
    (framework : JacobiFramework T)
    (timeSetup : framework.TimeDependentMechanicalSetup)
    (principalCalculation : framework.PrincipalVariationCalculation)
    (arbitraryFirstOrder :
      framework.timeDependentFirstOrderEquationAt
        framework.timeDependentEquation framework.arbitraryCompleteIntegral
          framework.mechanicalSystem framework.timeDependentRegime)
    (completeFamily :
      framework.parameterFamilyCompleteAt
        framework.arbitraryCompleteIntegral framework.timeDependentEquation
          framework.parameterFamily framework.timeDependentRegime)
    (recoveryCalculation : framework.CompleteIntegralRecoveryCalculation) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.SourceStructuralCompleteIntegralReconstructionExplanationAt
        framework.selectedCompleteIntegralDynamicsModel
          .arbitraryCompleteIntegralReconstructionTheorem
            framework.JacobiCompleteIntegralDerivationObtains := by
  have route :=
    framework
      |>.jacobi_source_inputs_make_shared_complete_integral_route_applicable
        timeSetup principalCalculation arbitraryFirstOrder completeFamily
          recoveryCalculation
  exact
    framework.toSharedCompleteIntegralDynamicsContext
      |>.source_derivation_and_applicable_route_realize_structural_complete_integral_reconstruction
        .arbitraryCompleteIntegralReconstructionTheorem
          framework.JacobiCompleteIntegralDerivationObtains
            ⟨timeSetup, principalCalculation, arbitraryFirstOrder,
              completeFamily, recoveryCalculation⟩ route

theorem paper_route_realizes_shared_complete_integral_dynamics
    (framework : JacobiFramework T)
    (recovery : framework.EstablishedCompleteIntegralRecovery) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.EstablishedCompleteIntegralDynamicsAt
        framework.selectedCompleteIntegralDynamicsModel :=
  framework.toSharedCompleteIntegralDynamicsContext
    |>.applicable_route_establishes_complete_integral_dynamics
      (framework.paper_inputs_make_shared_complete_integral_route_applicable
        recovery)

/--
Jacobi's arbitrary complete integral exercises the shared route on the
selected principal function: configuration derivatives represent momentum,
parameter derivatives select the motion, and the differentiated equations
recover both the mechanical dynamics and a complete family of finite
integrals.

Primary-source anchors: printed pp. 104-109, sections 2-3 and the theorem on
pp. 108-109.
-/
theorem paper_route_exhibits_nonvacuous_shared_complete_integral_dynamics
    (framework : JacobiFramework T)
    (recovery : framework.EstablishedCompleteIntegralRecovery) :
    framework.selectedCompleteIntegralDynamicsModel
      |>.NonvacuousCompleteIntegralDynamicsAt :=
  framework.toSharedCompleteIntegralDynamicsContext
    |>.established_complete_integral_dynamics_exhibits_nonvacuous_reconstruction
      (framework.paper_route_realizes_shared_complete_integral_dynamics
        recovery)

/--
Jacobi's arbitrary complete integral supplies an actual selected forward
continuation without upgrading reconstruction to deterministic uniqueness.
-/
theorem paper_route_realizes_shared_forward_evolution_existence
    (framework : JacobiFramework T)
    (recovery : framework.EstablishedCompleteIntegralRecovery) :
    (CompleteIntegralDynamicsContext.toParadigmDynamics
        framework.selectedCompleteIntegralDynamicsModel)
      |>.HasForwardEvolutionAt
        framework.selectedCompleteIntegralDynamicsModel.elapsedTime
          framework.selectedCompleteIntegralDynamicsModel.initialConfiguration :=
  framework.toSharedCompleteIntegralDynamicsContext
    |>.established_complete_integral_dynamics_realizes_forward_existence
      (framework.paper_route_realizes_shared_complete_integral_dynamics
        recovery)

def toCompleteIntegralDynamicsInterpretation
    (framework : JacobiFramework T) :
    CompleteIntegralDynamicsInterpretation
      JacobiTheory JacobiWorld T.Description T.System T.Configuration T.Motion
        T.Momentum T.Time T.ScalarFunction T.Equation T.ParameterFamily
          T.ConstantFamily T.Regime where
  theoryUsesCompleteIntegralModel := fun theory model =>
    theory = .completeIntegralMechanics ∧
      model = framework.selectedCompleteIntegralDynamicsModel
  completeIntegralModelRepresentsWorld := fun model world =>
    world = .selectedMechanicalEvolution ∧
      model = framework.selectedCompleteIntegralDynamicsModel
  theoryClaim := fun _ model claim =>
    framework.toSharedCompleteIntegralDynamicsContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedCompleteIntegralDynamicsContext.ClaimHoldsAt model claim

theorem complete_integral_model_inputs_establish_theory_model_grounding
    (framework : JacobiFramework T)
    (mechanicalSetup : framework.TimeDependentMechanicalSetup)
    (arbitraryFirstOrder :
      framework.timeDependentFirstOrderEquationAt
        framework.timeDependentEquation framework.arbitraryCompleteIntegral
          framework.mechanicalSystem framework.timeDependentRegime)
    (completeFamily :
      framework.parameterFamilyCompleteAt
        framework.arbitraryCompleteIntegral framework.timeDependentEquation
          framework.parameterFamily framework.timeDependentRegime) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.TheoryModelGroundingAt
        framework.toCompleteIntegralDynamicsInterpretation
        .completeIntegralMechanics .selectedMechanicalEvolution
        framework.selectedCompleteIntegralDynamicsModel := by
  let context := framework.toSharedCompleteIntegralDynamicsContext
  let model := framework.selectedCompleteIntegralDynamicsModel
  rcases mechanicalSetup with
    ⟨valid, described, evolution, _mechanicalEquations, _principalAction⟩
  have selected : context.SelectedCompleteIntegralSemanticsAt model :=
    framework.shared_complete_integral_model_retains_paper_semantics
  have sharedSetup : context.CompleteIntegralSetupAt model :=
    ⟨selected, valid, described, evolution, arbitraryFirstOrder,
      completeFamily⟩
  apply framework.toSharedCompleteIntegralDynamicsContext
    |>.theory_model_inputs_establish_grounding
      framework.toCompleteIntegralDynamicsInterpretation
  · exact selected
  · exact sharedSetup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _ claim
    exact claim
  · intro _ claim
    exact claim

theorem paper_route_establishes_grounded_shared_complete_integral_dynamics
    (framework : JacobiFramework T)
    (recovery : framework.EstablishedCompleteIntegralRecovery) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.TheoryModelGroundedCompleteIntegralDynamicsAt
        framework.toCompleteIntegralDynamicsInterpretation
        .completeIntegralMechanics .selectedMechanicalEvolution
        framework.selectedCompleteIntegralDynamicsModel :=
  framework.toSharedCompleteIntegralDynamicsContext
    |>.established_and_grounding_establish_grounded_result
      (framework.paper_route_realizes_shared_complete_integral_dynamics
        recovery)
      (framework.complete_integral_model_inputs_establish_theory_model_grounding
        recovery.1.1.1 recovery.1.2.1 recovery.1.2.2)

theorem grounded_complete_integral_result_transfers_every_shared_claim
    (framework : JacobiFramework T)
    (grounded :
      framework.toSharedCompleteIntegralDynamicsContext
        |>.TheoryModelGroundedCompleteIntegralDynamicsAt
          framework.toCompleteIntegralDynamicsInterpretation
          .completeIntegralMechanics .selectedMechanicalEvolution
          framework.selectedCompleteIntegralDynamicsModel) :
    forall claim,
      (framework.toSharedCompleteIntegralDynamicsContext
        |>.toTheoryModelContext
          framework.toCompleteIntegralDynamicsInterpretation
        |>.theoryEntails
          (CompleteIntegralDynamicsContext.completeIntegralTheoryAt
            JacobiTheory.completeIntegralMechanics
            framework.selectedCompleteIntegralDynamicsModel)
          claim ()) ∧
      (framework.toSharedCompleteIntegralDynamicsContext
        |>.toTheoryModelContext
          framework.toCompleteIntegralDynamicsInterpretation
        |>.trueIn
          (CompleteIntegralDynamicsContext.completeIntegralWorldAt
            JacobiWorld.selectedMechanicalEvolution
            framework.selectedCompleteIntegralDynamicsModel)
          claim ()) :=
  framework.toSharedCompleteIntegralDynamicsContext
    |>.grounded_complete_integral_dynamics_transfers_all_claims grounded

end JacobiFramework

namespace Countermodels

structure ReducedCompleteIntegralReadout where
  configurationDimension : Nat
  independentParameterCount : Nat
  hamiltonJacobiResidual : Real
  parameterJacobianRank : Nat

def ReducedCompleteIntegralReadout.HasHamiltonJacobiSolution
    (readout : ReducedCompleteIntegralReadout) : Prop :=
  0 < readout.configurationDimension ∧
    readout.hamiltonJacobiResidual = 0

def ReducedCompleteIntegralReadout.HasCompleteIntegral
    (readout : ReducedCompleteIntegralReadout) : Prop :=
  readout.independentParameterCount = readout.configurationDimension ∧
    readout.parameterJacobianRank = readout.configurationDimension

def pdeSolutionWithoutCompleteParameterFamily :
    ReducedCompleteIntegralReadout where
  configurationDimension := 1
  independentParameterCount := 0
  hamiltonJacobiResidual := 0
  parameterJacobianRank := 0

theorem a_pde_solution_need_not_be_a_complete_integral :
    pdeSolutionWithoutCompleteParameterFamily.HasHamiltonJacobiSolution ∧
      ¬pdeSolutionWithoutCompleteParameterFamily.HasCompleteIntegral := by
  norm_num [ReducedCompleteIntegralReadout.HasHamiltonJacobiSolution,
    ReducedCompleteIntegralReadout.HasCompleteIntegral,
    pdeSolutionWithoutCompleteParameterFamily]

structure ReducedEndpointPrincipalReadout where
  endpointBoundaryCount : Nat
  endpointVariationResidual : Real
  arbitraryParameterCount : Nat
  configurationDimension : Nat

def ReducedEndpointPrincipalReadout.HasEndpointPrincipalFunction
    (readout : ReducedEndpointPrincipalReadout) : Prop :=
  readout.endpointBoundaryCount = 2 ∧
    readout.endpointVariationResidual = 0

def ReducedEndpointPrincipalReadout.HasArbitraryCompleteIntegral
    (readout : ReducedEndpointPrincipalReadout) : Prop :=
  0 < readout.configurationDimension ∧
    readout.arbitraryParameterCount = readout.configurationDimension

def endpointPrincipalWithoutCompleteParameterFamily :
    ReducedEndpointPrincipalReadout where
  endpointBoundaryCount := 2
  endpointVariationResidual := 0
  arbitraryParameterCount := 0
  configurationDimension := 1

theorem endpoint_principal_function_does_not_supply_an_arbitrary_complete_integral :
    endpointPrincipalWithoutCompleteParameterFamily.HasEndpointPrincipalFunction ∧
      ¬endpointPrincipalWithoutCompleteParameterFamily.HasArbitraryCompleteIntegral := by
  norm_num [ReducedEndpointPrincipalReadout.HasEndpointPrincipalFunction,
    ReducedEndpointPrincipalReadout.HasArbitraryCompleteIntegral,
    endpointPrincipalWithoutCompleteParameterFamily]

structure ReducedTrajectoryFamilyReadout where
  momentumReadoutResidual : Real
  independentTrajectoryParameterCount : Nat
  configurationDimension : Nat

def ReducedTrajectoryFamilyReadout.HasMomentumReadout
    (readout : ReducedTrajectoryFamilyReadout) : Prop :=
  readout.momentumReadoutResidual = 0

def ReducedTrajectoryFamilyReadout.HasCompleteTrajectoryFamily
    (readout : ReducedTrajectoryFamilyReadout) : Prop :=
  0 < readout.configurationDimension ∧
    readout.independentTrajectoryParameterCount =
      readout.configurationDimension

def momentumReadoutWithoutTrajectoryFamily :
    ReducedTrajectoryFamilyReadout where
  momentumReadoutResidual := 0
  independentTrajectoryParameterCount := 0
  configurationDimension := 1

theorem momentum_readout_does_not_select_a_complete_trajectory_family :
    momentumReadoutWithoutTrajectoryFamily.HasMomentumReadout ∧
      ¬momentumReadoutWithoutTrajectoryFamily.HasCompleteTrajectoryFamily := by
  norm_num [ReducedTrajectoryFamilyReadout.HasMomentumReadout,
    ReducedTrajectoryFamilyReadout.HasCompleteTrajectoryFamily,
    momentumReadoutWithoutTrajectoryFamily]

structure ReducedTimeDependentPrincipalReadout where
  hamiltonJacobiResidual : Real
  explicitTimeDerivativeValue : Real
  energyDriftValue : Real

def ReducedTimeDependentPrincipalReadout.HasTimeDependentReconstruction
    (readout : ReducedTimeDependentPrincipalReadout) : Prop :=
  readout.hamiltonJacobiResidual = 0 ∧
    readout.explicitTimeDerivativeValue ≠ 0

def ReducedTimeDependentPrincipalReadout.HasConservedEnergy
    (readout : ReducedTimeDependentPrincipalReadout) : Prop :=
  readout.energyDriftValue = 0

def timeDependentReconstructionWithEnergyDrift :
    ReducedTimeDependentPrincipalReadout where
  hamiltonJacobiResidual := 0
  explicitTimeDerivativeValue := 1
  energyDriftValue := 1

theorem time_dependent_principal_reconstruction_does_not_require_conserved_energy :
    timeDependentReconstructionWithEnergyDrift.HasTimeDependentReconstruction ∧
      ¬timeDependentReconstructionWithEnergyDrift.HasConservedEnergy := by
  norm_num [ReducedTimeDependentPrincipalReadout.HasTimeDependentReconstruction,
    ReducedTimeDependentPrincipalReadout.HasConservedEnergy,
    timeDependentReconstructionWithEnergyDrift]

structure ReducedEndpointSufficiencyReadout where
  firstEndpointEquationResidual : Real
  secondEndpointEquationResidual : Real
  alternativeRecoveryConstructionCount : Nat

def ReducedEndpointSufficiencyReadout.HasSufficientSecondEndpointEquation
    (readout : ReducedEndpointSufficiencyReadout) : Prop :=
  readout.firstEndpointEquationResidual = 0 ∧
    readout.secondEndpointEquationResidual = 0

def ReducedEndpointSufficiencyReadout.RequiresSecondEndpointEquation
    (readout : ReducedEndpointSufficiencyReadout) : Prop :=
  readout.alternativeRecoveryConstructionCount = 0

def sufficientSecondEndpointWithAlternativeRecovery :
    ReducedEndpointSufficiencyReadout where
  firstEndpointEquationResidual := 0
  secondEndpointEquationResidual := 0
  alternativeRecoveryConstructionCount := 1

theorem a_sufficient_second_endpoint_equation_need_not_be_required :
    sufficientSecondEndpointWithAlternativeRecovery.HasSufficientSecondEndpointEquation ∧
      ¬sufficientSecondEndpointWithAlternativeRecovery.RequiresSecondEndpointEquation := by
  norm_num [
    ReducedEndpointSufficiencyReadout.HasSufficientSecondEndpointEquation,
    ReducedEndpointSufficiencyReadout.RequiresSecondEndpointEquation,
    sufficientSecondEndpointWithAlternativeRecovery]

structure ReducedPfaffReductionReadout where
  firstOrderPDECharacteristicSystemCount : Nat
  independentPfaffEquationCount : Nat
  requiredPfaffReductionSystemCount : Nat

def ReducedPfaffReductionReadout.HasSinglePDECharacteristicSystem
    (readout : ReducedPfaffReductionReadout) : Prop :=
  readout.firstOrderPDECharacteristicSystemCount = 1

def ReducedPfaffReductionReadout.HasSingleGeneralPfaffSystem
    (readout : ReducedPfaffReductionReadout) : Prop :=
  readout.requiredPfaffReductionSystemCount = 1

def singlePDEWithMultiplePfaffSystems :
    ReducedPfaffReductionReadout where
  firstOrderPDECharacteristicSystemCount := 1
  independentPfaffEquationCount := 2
  requiredPfaffReductionSystemCount := 2

theorem one_system_for_first_order_pdes_does_not_collapse_general_pfaff_reduction :
    singlePDEWithMultiplePfaffSystems.HasSinglePDECharacteristicSystem ∧
      ¬singlePDEWithMultiplePfaffSystems.HasSingleGeneralPfaffSystem := by
  norm_num [ReducedPfaffReductionReadout.HasSinglePDECharacteristicSystem,
    ReducedPfaffReductionReadout.HasSingleGeneralPfaffSystem,
    singlePDEWithMultiplePfaffSystems]

structure ReducedStabilityVariationReadout where
  firstVariationValue : Real
  secondVariationValue : Real

def ReducedStabilityVariationReadout.HasNecessaryStationarity
    (readout : ReducedStabilityVariationReadout) : Prop :=
  readout.firstVariationValue = 0

def ReducedStabilityVariationReadout.HasSufficientStableMinimum
    (readout : ReducedStabilityVariationReadout) : Prop :=
  readout.firstVariationValue = 0 ∧
    0 < readout.secondVariationValue

def stationaryPointWithNegativeSecondVariation :
    ReducedStabilityVariationReadout where
  firstVariationValue := 0
  secondVariationValue := -1

theorem necessary_stability_conditions_do_not_establish_stability :
    stationaryPointWithNegativeSecondVariation.HasNecessaryStationarity ∧
      ¬stationaryPointWithNegativeSecondVariation.HasSufficientStableMinimum := by
  norm_num [ReducedStabilityVariationReadout.HasNecessaryStationarity,
    ReducedStabilityVariationReadout.HasSufficientStableMinimum,
    stationaryPointWithNegativeSecondVariation]

end Countermodels

end PhysicsLogic.Papers.JacobiPDEReduction1837
