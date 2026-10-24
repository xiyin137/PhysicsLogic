import PhysicsLogic.Framework.CompleteIntegralDynamics
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Hamilton's 1834 General Method in Dynamics

This module parses Hamilton's first essay on the characteristic function of
motion. It separates the varying-action calculation, recovery of complete
motion integrals with oppositely signed endpoint momentum readouts, the two
characteristic equations, relative and binary reductions, the ternary
full/relative characteristic construction, the translation/rotation reduction
to invariant multiple-system geometry, the Newtonian two-body specialization,
the geometry-qualified predominant-mass perturbation scheme, and the
time-dependent principal function.

Variational identities, eliminations, quadratures, orbit calculations, and
perturbation estimates remain explicit proposition-valued inputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HamiltonGeneralMethod1834

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe u

/--
Hamilton's endpoint-defined varying-action derivation, followed by complete
parameter recovery and verification of the characteristic equations.
-/
inductive HamiltonCompleteIntegralDerivation where
  | varyingActionEndpointParameterAndEquationRoute
deriving DecidableEq, Repr

inductive HamiltonTheory where
  | characteristicActionDynamics

inductive HamiltonWorld where
  | selectedAttractingRepellingSystem

/-- Hamilton's variation formula distinguishes the two endpoints before any
later complete-integral reconstruction is performed. -/
inductive EndpointRole where
  | initial
  | final
deriving DecidableEq, Repr

/--
Selected real-valued content of Hamilton's relative-motion correction
formulas on journal p. 296. Equation (O^5) is rigorous and retains the
higher-order T_r2 term; equation (P^5) is the approximation that drops it.
-/
structure RelativeCorrectionFormulaReadout where
  elapsedTimeValue : Real
  relativeLivingForceValueAt : Real -> Real
  firstPartRelativeLivingForceValueAt : Real -> Real
  secondPartRelativeLivingForceValueAt : Real -> Real
  realIntervalIntegralValue : (Real -> Real) -> Real -> Real -> Real
  exactCorrectionValue : Real
  firstOrderCorrectionValue : Real

namespace RelativeCorrectionFormulaReadout

/-- Hamilton integrates from zero to the selected elapsed time. -/
def FormulaDomainAt
    (readout : RelativeCorrectionFormulaReadout) : Prop :=
  0 ≤ readout.elapsedTimeValue

/--
Journal p. 296, equation (O^5): the rigorous relative correction keeps the
second-part living-force term under the integral.
-/
def EquationOFiveAt
    (readout : RelativeCorrectionFormulaReadout) : Prop :=
  readout.exactCorrectionValue =
    readout.realIntervalIntegralValue
      (fun time =>
        readout.relativeLivingForceValueAt time -
            readout.firstPartRelativeLivingForceValueAt time +
          readout.secondPartRelativeLivingForceValueAt time)
      0 readout.elapsedTimeValue

/--
Journal p. 296, equation (P^5): the first-order expression drops the
second-part term and is explicitly approximate in the source.
-/
def EquationPFiveAt
    (readout : RelativeCorrectionFormulaReadout) : Prop :=
  readout.firstOrderCorrectionValue =
    readout.realIntervalIntegralValue
      (fun time =>
        readout.relativeLivingForceValueAt time -
          readout.firstPartRelativeLivingForceValueAt time)
      0 readout.elapsedTimeValue

/--
Imported mathematics used to compare the two printed formulas. This is kept
separate from the source formulas: the selected integral operator must split
the retained T_r2 summand on the selected interval.
-/
def IntegralLinearityAt
    (readout : RelativeCorrectionFormulaReadout) : Prop :=
  readout.realIntervalIntegralValue
      (fun time =>
        readout.relativeLivingForceValueAt time -
            readout.firstPartRelativeLivingForceValueAt time +
          readout.secondPartRelativeLivingForceValueAt time)
      0 readout.elapsedTimeValue =
    readout.realIntervalIntegralValue
        (fun time =>
          readout.relativeLivingForceValueAt time -
            readout.firstPartRelativeLivingForceValueAt time)
        0 readout.elapsedTimeValue +
      readout.realIntervalIntegralValue
        readout.secondPartRelativeLivingForceValueAt
        0 readout.elapsedTimeValue

noncomputable def HigherOrderRemainderValue
    (readout : RelativeCorrectionFormulaReadout) : Real :=
  readout.realIntervalIntegralValue
    readout.secondPartRelativeLivingForceValueAt
    0 readout.elapsedTimeValue

def ExactCorrectionRemainderAt
    (readout : RelativeCorrectionFormulaReadout) : Prop :=
  readout.exactCorrectionValue =
    readout.firstOrderCorrectionValue + readout.HigherOrderRemainderValue

def FirstOrderIsExactAt
    (readout : RelativeCorrectionFormulaReadout) : Prop :=
  readout.exactCorrectionValue = readout.firstOrderCorrectionValue

def SourceFormulaAt
    (readout : RelativeCorrectionFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationOFiveAt /\
      readout.EquationPFiveAt

/--
The rigorous and approximate formulas differ by the retained T_r2 integral.
Integral linearity is an explicit imported mathematical hypothesis rather than
being hidden in the source readout.
-/
theorem equations_O5_and_P5_retain_higher_order_remainder
    (readout : RelativeCorrectionFormulaReadout)
    (formulas : readout.SourceFormulaAt)
    (linearity : readout.IntegralLinearityAt) :
    readout.ExactCorrectionRemainderAt := by
  rcases formulas with ⟨_, equationOFive, equationPFive⟩
  unfold ExactCorrectionRemainderAt HigherOrderRemainderValue
  rw [equationOFive, equationPFive]
  exact linearity

theorem vanishing_higher_order_remainder_makes_first_order_exact
    (readout : RelativeCorrectionFormulaReadout)
    (remainder : readout.ExactCorrectionRemainderAt)
    (remainderVanishes : readout.HigherOrderRemainderValue = 0) :
    readout.FirstOrderIsExactAt := by
  unfold ExactCorrectionRemainderAt at remainder
  unfold FirstOrderIsExactAt
  linarith

namespace Countermodels

/--
The rigorous and approximate printed formulas can both hold while the
higher-order remainder is nonzero. This blocks replacing Hamilton's qualified
first-order approximation by an exact consequence of equation (O^5).
-/
def nonzeroHigherOrderRemainder : RelativeCorrectionFormulaReadout where
  elapsedTimeValue := 1
  relativeLivingForceValueAt := fun _ => 0
  firstPartRelativeLivingForceValueAt := fun _ => 0
  secondPartRelativeLivingForceValueAt := fun _ => 1
  realIntervalIntegralValue := fun integrand _ _ => integrand 0
  exactCorrectionValue := 1
  firstOrderCorrectionValue := 0

theorem equations_O5_and_P5_do_not_make_first_order_exact_without_remainder_control :
    nonzeroHigherOrderRemainder.SourceFormulaAt /\
      nonzeroHigherOrderRemainder.IntegralLinearityAt /\
        nonzeroHigherOrderRemainder.ExactCorrectionRemainderAt /\
          ¬nonzeroHigherOrderRemainder.FirstOrderIsExactAt := by
  norm_num [SourceFormulaAt, FormulaDomainAt, EquationOFiveAt,
    EquationPFiveAt, IntegralLinearityAt, ExactCorrectionRemainderAt,
    FirstOrderIsExactAt, HigherOrderRemainderValue,
    nonzeroHigherOrderRemainder]

end Countermodels

end RelativeCorrectionFormulaReadout

structure HamiltonTypes where
  Description : Type u
  System : Type u
  Configuration : Type u
  Motion : Type u
  Momentum : Type u
  Time : Type u
  Energy : Type u
  Action : Type u
  Equation : Type u
  ParameterFamily : Type u
  ConstantFamily : Type u
  CoordinateChart : Type u
  ConstraintFamily : Type u
  Centre : Type u
  Potential : Type u
  Orbit : Type u
  RelativeGeometry : Type u
  ApproximationOrder : Type u
  Regime : Type u

structure HamiltonFramework (T : HamiltonTypes) where
  description : T.Description
  selectedSystem : T.System
  constrainedForeignAgencySystem : T.System
  nonconservativeSystem : T.System
  relativeSystem : T.System
  binarySystem : T.System
  keplerSystem : T.System
  predominantMassSystem : T.System
  ternarySystem : T.System
  ternaryRelativeSystem : T.System
  fourPointSystem : T.System
  multipleSystemAt : Nat -> T.System
  initialConfiguration : T.Configuration
  finalConfiguration : T.Configuration
  actualMotion : T.Motion
  variedMotion : T.Motion
  stationaryVariedMotion : T.Motion
  ternaryMotion : T.Motion
  initialMomentum : T.Momentum
  finalMomentum : T.Momentum
  elapsedTime : T.Time
  totalEnergy : T.Energy
  ternaryTotalEnergy : T.Energy
  ternaryCentreEnergy : T.Energy
  ternaryRelativeEnergy : T.Energy
  forceFunction : T.Potential
  binaryPotential : T.Potential
  ternaryForceFunction : T.Potential
  characteristicAction : T.Action
  relativeAction : T.Action
  binaryAction : T.Action
  keplerAction : T.Action
  unperturbedAction : T.Action
  correctionAction : T.Action
  principalAction : T.Action
  ternaryAction : T.Action
  ternaryCentreAction : T.Action
  ternaryRelativeAction : T.Action
  fourPointRelativeAction : T.Action
  multipleRelativeActionAt : Nat -> T.Action
  finalCharacteristicEquation : T.Equation
  initialCharacteristicEquation : T.Equation
  principalEquation : T.Equation
  parameterFamily : T.ParameterFamily
  integrationConstants : T.ConstantFamily
  coordinateChart : T.CoordinateChart
  constraints : T.ConstraintFamily
  centreOfGravity : T.Centre
  binaryOrbit : T.Orbit
  keplerOrbit : T.Orbit
  ternaryRelativeGeometry : T.RelativeGeometry
  fourPointRelativeGeometry : T.RelativeGeometry
  multipleRelativeGeometryAt : Nat -> T.RelativeGeometry
  firstOrder : T.ApproximationOrder
  generalRegime : T.Regime
  relativeRegime : T.Regime
  binaryRegime : T.Regime
  keplerRegime : T.Regime
  perturbativeRegime : T.Regime
  principalRegime : T.Regime
  multipleSystemRegime : T.Regime

  validity : ValidityContext T.Description T.Regime
  actionVariationValueAt : T.Action -> Real
  endpointMomentumVariationPairingAt :
    EndpointRole -> T.Momentum -> T.Configuration -> Real
  energyVariationValueAt : T.Energy -> Real
  timeValueAt : T.Time -> Real
  relativeCorrectionFormulaReadout : RelativeCorrectionFormulaReadout
  formulaElapsedTimeRepresentsAt :
    Real -> T.Time -> Prop
  formulaRelativeLivingForceRepresentsSystemAt :
    (Real -> Real) -> T.System -> Prop
  formulaFirstPartRelativeLivingForceRepresentsActionAt :
    (Real -> Real) -> T.Action -> Prop
  formulaSecondPartRelativeLivingForceRepresentsActionAt :
    (Real -> Real) -> T.Action -> Prop
  formulaRealIntervalIntegralRepresentsRegimeAt :
    ((Real -> Real) -> Real -> Real -> Real) -> T.Regime -> Prop
  formulaExactCorrectionRepresentsActionAt :
    Real -> T.Action -> Prop
  formulaFirstOrderCorrectionRepresentsActionAt :
    Real -> T.Action -> T.ApproximationOrder -> Prop
  endpointActionDerivativeValueAt :
    T.Action -> EndpointRole -> T.Configuration -> Real
  momentumValueAt : T.Momentum -> Real
  energyActionDerivativeValueAt : T.Action -> T.Energy -> Real
  selectedParticleCount : Nat
  particleMassValueAt : Fin selectedParticleCount -> Real
  endpointActionCoordinateDerivativeValueAt :
    T.Action -> EndpointRole -> T.Configuration ->
      Fin selectedParticleCount -> Fin 3 -> Real
  particleIndexSumValueAt :
    (Fin selectedParticleCount -> Real) -> Real
  cartesianAxisSumValueAt : (Fin 3 -> Real) -> Real
  endpointPotentialValueAt :
    T.Potential -> EndpointRole -> T.Configuration -> Real
  energyValueAt : T.Energy -> Real

  systemDescribedByAt : T.System -> T.Description -> T.Regime -> Prop
  motionOfAt : T.Motion -> T.System -> T.Regime -> Prop
  evolvesAt :
    T.Time -> T.Configuration -> T.Configuration -> T.System -> T.Regime -> Prop
  forceFunctionForAt : T.Potential -> T.System -> T.Regime -> Prop
  obeysEquationsOfMotionAt : T.Motion -> T.System -> T.Regime -> Prop
  livingForceConservedAt :
    T.Motion -> T.Energy -> T.Potential -> T.Regime -> Prop
  geometricallyConstrainedAt : T.System -> T.Regime -> Prop
  foreignAgenciesActAt : T.System -> T.Regime -> Prop
  foreignAgenciesConsistentWithLivingForceAt :
    T.System -> T.Regime -> Prop
  characteristicMethodAppliesAt : T.System -> T.Regime -> Prop
  livingForceLawFailsAt : T.System -> T.Regime -> Prop
  applicationCombinesLivingForceAndVaryingActionAt :
    T.Action -> T.System -> T.Regime -> Prop
  actionIntegralBetweenAt :
    T.Action -> T.Motion -> T.Configuration -> T.Configuration ->
      T.Regime -> Prop
  neighboringDynamicallyPossibleAt :
    T.Motion -> T.Motion -> T.System -> T.Regime -> Prop
  stationaryVariationFixesExtremeConfigurationsAt :
    T.Motion -> T.Configuration -> T.Configuration -> T.Regime -> Prop
  stationaryVariationFixesLivingForceConstantAt :
    T.Motion -> T.Energy -> T.Regime -> Prop
  stationaryVariationGeometricallyAdmissibleAt :
    T.Motion -> T.System -> T.Regime -> Prop
  stationaryActionOnlyRecoversDifferentialEquationsAt :
    T.Action -> T.System -> T.Regime -> Prop

  parameterFamilyCompleteAt :
    T.Action -> T.Equation -> T.ParameterFamily -> T.Regime -> Prop
  parameterDerivativesSelectMotionAt :
    T.Action -> T.ParameterFamily -> T.ConstantFamily -> T.Motion ->
      T.Regime -> Prop
  selectedMotionSolvesDynamicsAt :
    T.Motion -> T.System -> T.Description -> T.Regime -> Prop
  derivativeRelationsGiveCompleteMotionIntegralsAt :
    T.Action -> T.ParameterFamily -> T.ConstantFamily -> T.System ->
      T.Regime -> Prop

  finalCharacteristicEquationForAt :
    T.Equation -> T.Action -> T.System -> T.Regime -> Prop
  initialCharacteristicEquationForAt :
    T.Equation -> T.Action -> T.System -> T.Regime -> Prop
  endpointEnergySubstitutionCalculatedAt :
    T.Action -> T.Equation -> T.Equation -> T.Energy -> T.Regime -> Prop
  differentiatingFinalEquationRecoversMotionEquationsAt :
    T.Equation -> T.Motion -> T.System -> T.Regime -> Prop
  translationRotationInvarianceRecoversKnownIntegralsAt :
    T.Action -> T.System -> T.Regime -> Prop

  coordinateTransformationPreservesVaryingActionAt :
    T.CoordinateChart -> T.Action -> T.Regime -> Prop
  constraintsHandledByMultipliersAt :
    T.ConstraintFamily -> T.Action -> T.Regime -> Prop
  relativeSystemObtainedFromCentreReductionAt :
    T.System -> T.System -> T.Centre -> T.Regime -> Prop
  centreAndRelativeActionDecompositionCalculatedAt :
    T.Action -> T.Action -> T.Centre -> T.System -> T.Regime -> Prop
  relativeCharacteristicReductionCalculatedAt :
    T.Action -> T.System -> T.Regime -> Prop

  ternarySystemSpecializesSelectedSystemAt :
    T.System -> T.System -> T.Regime -> Prop
  pointCountAt : T.System -> Nat -> T.Regime -> Prop
  pairwiseDistanceForceFunctionForAt :
    T.Potential -> T.System -> T.Regime -> Prop
  pairedCharacteristicEquationsCalculatedAt :
    T.Action -> T.System -> T.Regime -> Prop
  endpointIntegralCountsRecoveredAt :
    T.Action -> Nat -> Nat -> T.System -> T.Regime -> Prop

  actionAndEnergySplitIntoCentreAndRelativeAt :
    T.Action -> T.Action -> T.Action -> T.Energy -> T.Energy -> T.Energy ->
      T.System -> T.Regime -> Prop
  componentEnergiesConstantDuringMotionAt :
    T.Energy -> T.Energy -> T.Motion -> T.Regime -> Prop
  translationDerivativeConstraintsCalculatedAt :
    T.Action -> T.System -> T.Regime -> Prop
  rotationDerivativeConstraintsCalculatedAt :
    T.Action -> T.System -> T.Regime -> Prop
  relativeCharacteristicDependsOnlyOnShapeAndSizeAt :
    T.Action -> T.RelativeGeometry -> T.System -> T.Regime -> Prop
  relativeGeometryDistanceCountCalculatedAt :
    T.RelativeGeometry -> Nat -> Nat -> Nat -> Nat -> T.Regime -> Prop
  multipleSystemRelativeGeometryRuleAt :
    Nat -> T.System -> T.Action -> T.RelativeGeometry -> T.Regime -> Prop

  binarySystemSpecializesRelativeSystemAt :
    T.System -> T.System -> T.Regime -> Prop
  binaryPotentialForAt : T.Potential -> T.System -> T.Regime -> Prop
  binaryCharacteristicQuadratureCalculatedAt :
    T.Action -> T.Potential -> T.System -> T.Regime -> Prop
  binaryEndpointDerivativesRecoverCentreMotionAt :
    T.Action -> T.Centre -> T.System -> T.Regime -> Prop
  binaryEndpointDerivativesRecoverRelativeMotionAt :
    T.Action -> T.Orbit -> T.System -> T.Regime -> Prop
  binaryAreaAndPlaneLawsRecoveredAt :
    T.Action -> T.Orbit -> T.Regime -> Prop
  binaryOrbitAndTimeLawsRecoveredAt :
    T.Action -> T.Orbit -> T.Time -> T.Regime -> Prop

  keplerSystemSpecializesBinarySystemAt :
    T.System -> T.System -> T.Regime -> Prop
  newtonianAttractionAt : T.Potential -> T.System -> T.Regime -> Prop
  conicBranchCalculationAt : T.Orbit -> T.System -> T.Regime -> Prop
  chordAndRadiusSumCharacteristicCalculatedAt :
    T.Action -> T.Orbit -> T.Regime -> Prop
  lambertTimeDependenceRecoveredAt :
    T.Action -> T.Time -> T.Orbit -> T.Regime -> Prop
  parabolicAndHyperbolicLimitsRecoveredAt :
    T.Action -> T.Orbit -> T.Regime -> Prop

  actionSplitAt : T.Action -> T.Action -> T.Action -> T.Regime -> Prop
  predominantMassRegimeAt : T.System -> T.Regime -> Prop
  exactCorrectionIdentityCalculatedAt :
    T.Action -> T.Action -> T.Action -> T.Regime -> Prop
  higherOrderCorrectionNegligibleAt :
    T.Action -> T.ApproximationOrder -> T.Regime -> Prop
  firstOrderCorrectionCalculatedAt :
    T.Action -> T.Action -> T.ApproximationOrder -> T.Regime -> Prop
  perturbationsRecoveredFromCorrectedActionAt :
    T.Action -> T.System -> T.Regime -> Prop

  principalTransformationAt :
    T.Action -> T.Action -> T.Energy -> T.Time -> T.Regime -> Prop
  principalVariationCalculatedAt :
    T.Action -> T.Configuration -> T.Configuration -> T.Momentum ->
      T.Momentum -> T.Energy -> T.Time -> T.Regime -> Prop
  principalFirstOrderEquationAt :
    T.Equation -> T.Action -> T.System -> T.Regime -> Prop
  principalDerivativesRecoverMotionAt :
    T.Action -> T.Motion -> T.System -> T.Regime -> Prop
  principalApproximationRuleCalculatedAt :
    T.Action -> T.ApproximationOrder -> T.Regime -> Prop
  treatmentExplicitlyScopedAsSketchAt : T.Description -> T.Regime -> Prop

namespace HamiltonFramework

variable {T : HamiltonTypes}

def toValidityContext (framework : HamiltonFramework T) :
    ValidityContext T.Description T.Regime :=
  framework.validity

def selectedEndpointConfiguration
    (framework : HamiltonFramework T) :
    EndpointRole -> T.Configuration
  | .initial => framework.initialConfiguration
  | .final => framework.finalConfiguration

/-! ## Source-level varying-action and derivative relations -/

/--
Printed p. 251, equation (A). The endpoint pairings abbreviate Hamilton's
sums over the final and initial Cartesian momentum-coordinate variations.
The calculation remains imported, but its output is the signed value relation
instead of an opaque varying-action label.
-/
def varyingActionFormulaCalculatedAt
    (framework : HamiltonFramework T) (action : T.Action)
    (initialConfiguration finalConfiguration : T.Configuration)
    (initialMomentum finalMomentum : T.Momentum) (energy : T.Energy)
    (time : T.Time) (_regime : T.Regime) : Prop :=
  framework.actionVariationValueAt action =
    framework.endpointMomentumVariationPairingAt
        .final finalMomentum finalConfiguration -
      framework.endpointMomentumVariationPairingAt
        .initial initialMomentum initialConfiguration +
        framework.timeValueAt time * framework.energyVariationValueAt energy

/--
Printed p. 251, groups (C) and (D). The coefficient is retained explicitly:
final endpoint derivatives have coefficient +1 and initial endpoint
derivatives have coefficient -1.
-/
def configurationDerivativeRepresentsSignedMomentumAt
    (framework : HamiltonFramework T) (action : T.Action)
    (role : EndpointRole) (configuration : T.Configuration)
    (momentum : T.Momentum) (coefficient : Int) (_regime : T.Regime) : Prop :=
  framework.endpointActionDerivativeValueAt action role configuration =
    (coefficient : Real) * framework.momentumValueAt momentum

/-- Printed p. 251, equation (E): partial V / partial H = t. -/
def energyDerivativeRepresentsTimeAt
    (framework : HamiltonFramework T) (action : T.Action)
    (energy : T.Energy) (time : T.Time) (_regime : T.Regime) : Prop :=
  framework.energyActionDerivativeValueAt action energy =
    framework.timeValueAt time

/--
Printed p. 253, equations (F) and (G): each endpoint carries a first-order,
second-degree characteristic equation. The endpoint role distinguishes the
final potential U from the initial potential U_0 while keeping the same
energy constant H.
-/
def endpointCharacteristicEquationValueAt
    (framework : HamiltonFramework T) (action : T.Action)
    (potential : T.Potential) (energy : T.Energy)
    (role : EndpointRole) : Prop :=
  ((1 : Real) / 2) *
      framework.particleIndexSumValueAt (fun particle =>
        (1 / framework.particleMassValueAt particle) *
          framework.cartesianAxisSumValueAt (fun axis =>
            (framework.endpointActionCoordinateDerivativeValueAt
                action role (framework.selectedEndpointConfiguration role)
                  particle axis) ^ 2)) =
    framework.endpointPotentialValueAt
        potential role (framework.selectedEndpointConfiguration role) +
      framework.energyValueAt energy

/--
Hamilton's sum in (F)-(G) ranges over a nonempty finite system with positive
particle masses, so the reciprocal mass factors are physically meaningful.
-/
def characteristicEquationMassScopeAt
    (framework : HamiltonFramework T) : Prop :=
  framework.pointCountAt
      framework.selectedSystem framework.selectedParticleCount
        framework.generalRegime ∧
    0 < framework.selectedParticleCount ∧
      ∀ particle : Fin framework.selectedParticleCount,
        0 < framework.particleMassValueAt particle

def equationsFAndGCharacteristicFormulaBundleAt
    (framework : HamiltonFramework T) (action : T.Action)
    (potential : T.Potential) (energy : T.Energy) : Prop :=
  framework.characteristicEquationMassScopeAt ∧
    framework.endpointCharacteristicEquationValueAt
        action potential energy .final ∧
      framework.endpointCharacteristicEquationValueAt
        action potential energy .initial

def GeneralDynamicsSetup (framework : HamiltonFramework T) : Prop :=
  framework.validity.validAt framework.description framework.generalRegime ∧
    framework.systemDescribedByAt
      framework.selectedSystem framework.description framework.generalRegime ∧
    framework.motionOfAt
      framework.actualMotion framework.selectedSystem framework.generalRegime ∧
    framework.evolvesAt
      framework.elapsedTime framework.initialConfiguration
        framework.finalConfiguration framework.selectedSystem
          framework.generalRegime ∧
    framework.forceFunctionForAt
      framework.forceFunction framework.selectedSystem framework.generalRegime ∧
    framework.obeysEquationsOfMotionAt
      framework.actualMotion framework.selectedSystem framework.generalRegime ∧
    framework.livingForceConservedAt
      framework.actualMotion framework.totalEnergy framework.forceFunction
        framework.generalRegime ∧
    framework.actionIntegralBetweenAt
      framework.characteristicAction framework.actualMotion
        framework.initialConfiguration framework.finalConfiguration
          framework.generalRegime ∧
    framework.neighboringDynamicallyPossibleAt
      framework.variedMotion framework.actualMotion framework.selectedSystem
        framework.generalRegime

/--
Printed p. 262: constrained systems and foreign agencies remain within
Hamilton's method only when they are consistent with conservation of living
force; cases where that law fails are outside the method, and application
requires combining it with the law of varying action.
-/
def CharacteristicMethodApplicabilityScope
    (framework : HamiltonFramework T) : Prop :=
  framework.geometricallyConstrainedAt
      framework.constrainedForeignAgencySystem framework.generalRegime ∧
    framework.foreignAgenciesActAt
      framework.constrainedForeignAgencySystem framework.generalRegime ∧
    framework.foreignAgenciesConsistentWithLivingForceAt
      framework.constrainedForeignAgencySystem framework.generalRegime ∧
    framework.characteristicMethodAppliesAt
      framework.constrainedForeignAgencySystem framework.generalRegime ∧
    framework.livingForceLawFailsAt
      framework.nonconservativeSystem framework.generalRegime ∧
    ¬framework.characteristicMethodAppliesAt
      framework.nonconservativeSystem framework.generalRegime ∧
    framework.applicationCombinesLivingForceAndVaryingActionAt
      framework.characteristicAction framework.selectedSystem
        framework.generalRegime

theorem characteristic_method_scope_retains_conserved_extension_and_nonconservative_exclusion
    (framework : HamiltonFramework T)
    (scope : framework.CharacteristicMethodApplicabilityScope) :
    framework.geometricallyConstrainedAt
        framework.constrainedForeignAgencySystem framework.generalRegime ∧
      framework.foreignAgenciesActAt
        framework.constrainedForeignAgencySystem framework.generalRegime ∧
      framework.foreignAgenciesConsistentWithLivingForceAt
        framework.constrainedForeignAgencySystem framework.generalRegime ∧
      framework.characteristicMethodAppliesAt
        framework.constrainedForeignAgencySystem framework.generalRegime ∧
      framework.livingForceLawFailsAt
        framework.nonconservativeSystem framework.generalRegime ∧
      ¬framework.characteristicMethodAppliesAt
        framework.nonconservativeSystem framework.generalRegime ∧
      framework.applicationCombinesLivingForceAndVaryingActionAt
        framework.characteristicAction framework.selectedSystem
          framework.generalRegime := by
  simpa [CharacteristicMethodApplicabilityScope] using scope

/--
Printed pp. 252-253: stationary action compares the actual motion with a
geometrically admissible but dynamically impossible neighboring motion while
holding the extreme configurations and living-force constant fixed. Hamilton's
varying-action law instead moves to a distinct dynamically possible motion by
varying the endpoints and, in general, the living-force constant.
-/
def StationaryActionComparisonScope
    (framework : HamiltonFramework T) : Prop :=
  framework.stationaryVariationFixesExtremeConfigurationsAt
      framework.stationaryVariedMotion framework.initialConfiguration
        framework.finalConfiguration framework.generalRegime ∧
    framework.stationaryVariationFixesLivingForceConstantAt
      framework.stationaryVariedMotion framework.totalEnergy
        framework.generalRegime ∧
      framework.stationaryVariationGeometricallyAdmissibleAt
        framework.stationaryVariedMotion framework.selectedSystem
          framework.generalRegime ∧
        ¬framework.neighboringDynamicallyPossibleAt
          framework.stationaryVariedMotion framework.actualMotion
            framework.selectedSystem framework.generalRegime ∧
          framework.stationaryVariedMotion ≠ framework.variedMotion ∧
            framework.stationaryActionOnlyRecoversDifferentialEquationsAt
              framework.characteristicAction framework.selectedSystem
                framework.generalRegime

def VaryingActionCalculation (framework : HamiltonFramework T) : Prop :=
  framework.GeneralDynamicsSetup ->
    framework.StationaryActionComparisonScope ->
      framework.varyingActionFormulaCalculatedAt
        framework.characteristicAction framework.initialConfiguration
          framework.finalConfiguration framework.initialMomentum
            framework.finalMomentum framework.totalEnergy framework.elapsedTime
              framework.generalRegime

def EstablishedVaryingAction (framework : HamiltonFramework T) : Prop :=
  framework.GeneralDynamicsSetup ∧
    framework.StationaryActionComparisonScope ∧
      framework.varyingActionFormulaCalculatedAt
          framework.characteristicAction framework.initialConfiguration
            framework.finalConfiguration framework.initialMomentum
              framework.finalMomentum framework.totalEnergy framework.elapsedTime
                framework.generalRegime

theorem dynamically_possible_endpoint_variation_establishes_varying_action
    (framework : HamiltonFramework T)
    (setup : framework.GeneralDynamicsSetup)
    (stationary : framework.StationaryActionComparisonScope)
    (calculation : framework.VaryingActionCalculation) :
    framework.EstablishedVaryingAction :=
  ⟨setup, stationary, calculation setup stationary⟩

/--
Equation (A) retains final and initial endpoint pairings with opposite signs,
plus the elapsed-time times energy-variation term.
-/
theorem equation_A_retains_signed_endpoint_and_energy_variation_values
    (framework : HamiltonFramework T)
    (varying : framework.EstablishedVaryingAction) :
    framework.actionVariationValueAt framework.characteristicAction =
      framework.endpointMomentumVariationPairingAt
          .final framework.finalMomentum framework.finalConfiguration -
        framework.endpointMomentumVariationPairingAt
          .initial framework.initialMomentum framework.initialConfiguration +
          framework.timeValueAt framework.elapsedTime *
            framework.energyVariationValueAt framework.totalEnergy := by
  rcases varying with ⟨_setup, _stationary, formula⟩
  simpa [varyingActionFormulaCalculatedAt] using formula

/--
The completed varying-action result keeps Hamilton's two comparisons apart:
the stationary comparison is fixed-endpoint and dynamically impossible,
whereas the varying-action neighbor in the general setup is dynamically
possible.
-/
theorem
    varying_action_retains_stationary_and_dynamically_possible_variations_distinct
    (framework : HamiltonFramework T)
    (varying : framework.EstablishedVaryingAction) :
    framework.StationaryActionComparisonScope ∧
      framework.neighboringDynamicallyPossibleAt
        framework.variedMotion framework.actualMotion framework.selectedSystem
          framework.generalRegime := by
  rcases varying with ⟨setup, stationary, _formula⟩
  rcases setup with
    ⟨_valid, _described, _motion, _evolution, _force, _equations,
      _livingForce, _action, neighboring⟩
  exact ⟨stationary, neighboring⟩

def EndpointDerivativeCalculation
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ->
    framework.configurationDerivativeRepresentsSignedMomentumAt
        framework.characteristicAction .final framework.finalConfiguration
          framework.finalMomentum 1 framework.generalRegime ∧
      framework.configurationDerivativeRepresentsSignedMomentumAt
        framework.characteristicAction .initial framework.initialConfiguration
          framework.initialMomentum (-1) framework.generalRegime

def EstablishedEndpointDerivatives
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ∧
    framework.configurationDerivativeRepresentsSignedMomentumAt
        framework.characteristicAction .final framework.finalConfiguration
          framework.finalMomentum 1 framework.generalRegime ∧
      framework.configurationDerivativeRepresentsSignedMomentumAt
        framework.characteristicAction .initial framework.initialConfiguration
          framework.initialMomentum (-1) framework.generalRegime

theorem varying_action_recovers_opposite_signed_endpoint_momenta
    (framework : HamiltonFramework T)
    (varying : framework.EstablishedVaryingAction)
    (calculation : framework.EndpointDerivativeCalculation) :
    framework.EstablishedEndpointDerivatives :=
  ⟨varying, calculation varying⟩

/--
Groups (C) and (D) retain the value-level endpoint derivatives, not merely
the words "positive final" and "negative initial."
-/
theorem equations_C_and_D_retain_opposite_signed_derivative_values
    (framework : HamiltonFramework T)
    (endpoint : framework.EstablishedEndpointDerivatives) :
    framework.endpointActionDerivativeValueAt
        framework.characteristicAction .final framework.finalConfiguration =
        framework.momentumValueAt framework.finalMomentum ∧
      framework.endpointActionDerivativeValueAt
          framework.characteristicAction .initial
            framework.initialConfiguration =
        -framework.momentumValueAt framework.initialMomentum := by
  rcases endpoint with ⟨_varying, finalDerivative, initialDerivative⟩
  constructor
  · simpa [configurationDerivativeRepresentsSignedMomentumAt] using
      finalDerivative
  · simpa [configurationDerivativeRepresentsSignedMomentumAt] using
      initialDerivative

def CharacteristicRecoverySetup (framework : HamiltonFramework T) : Prop :=
  framework.parameterFamilyCompleteAt
    framework.characteristicAction framework.finalCharacteristicEquation
      framework.parameterFamily framework.generalRegime

def CharacteristicRecoveryCalculation
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedEndpointDerivatives ->
    framework.CharacteristicRecoverySetup ->
    framework.parameterDerivativesSelectMotionAt
        framework.characteristicAction framework.parameterFamily
          framework.integrationConstants framework.actualMotion
            framework.generalRegime ∧
      framework.energyDerivativeRepresentsTimeAt
        framework.characteristicAction framework.totalEnergy
          framework.elapsedTime framework.generalRegime ∧
      framework.selectedMotionSolvesDynamicsAt
        framework.actualMotion framework.selectedSystem framework.description
          framework.generalRegime ∧
      framework.derivativeRelationsGiveCompleteMotionIntegralsAt
        framework.characteristicAction framework.parameterFamily
          framework.integrationConstants framework.selectedSystem
            framework.generalRegime

def EstablishedCharacteristicRecovery
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedEndpointDerivatives ∧
    framework.CharacteristicRecoverySetup ∧
    framework.parameterDerivativesSelectMotionAt
        framework.characteristicAction framework.parameterFamily
          framework.integrationConstants framework.actualMotion
            framework.generalRegime ∧
      framework.energyDerivativeRepresentsTimeAt
        framework.characteristicAction framework.totalEnergy
          framework.elapsedTime framework.generalRegime ∧
      framework.selectedMotionSolvesDynamicsAt
        framework.actualMotion framework.selectedSystem framework.description
          framework.generalRegime ∧
      framework.derivativeRelationsGiveCompleteMotionIntegralsAt
        framework.characteristicAction framework.parameterFamily
          framework.integrationConstants framework.selectedSystem
            framework.generalRegime

theorem endpoint_and_parameter_derivatives_recover_complete_motion
    (framework : HamiltonFramework T)
    (endpoint : framework.EstablishedEndpointDerivatives)
    (setup : framework.CharacteristicRecoverySetup)
    (calculation : framework.CharacteristicRecoveryCalculation) :
    framework.EstablishedCharacteristicRecovery :=
  ⟨endpoint, setup, calculation endpoint setup⟩

/-- Equation (E) remains a separate energy-derivative/time equality. -/
theorem equation_E_retains_energy_derivative_time_value
    (framework : HamiltonFramework T)
    (recovery : framework.EstablishedCharacteristicRecovery) :
    framework.energyActionDerivativeValueAt
        framework.characteristicAction framework.totalEnergy =
      framework.timeValueAt framework.elapsedTime := by
  rcases recovery with
    ⟨_endpoint, _setup, _parameters, energyTime, _motion, _integrals⟩
  simpa [energyDerivativeRepresentsTimeAt] using energyTime

theorem characteristic_recovery_retains_opposite_endpoint_momentum_signs
    (framework : HamiltonFramework T)
    (recovery : framework.EstablishedCharacteristicRecovery) :
    framework.configurationDerivativeRepresentsSignedMomentumAt
        framework.characteristicAction .final framework.finalConfiguration
          framework.finalMomentum 1 framework.generalRegime ∧
      framework.configurationDerivativeRepresentsSignedMomentumAt
        framework.characteristicAction .initial framework.initialConfiguration
          framework.initialMomentum (-1) framework.generalRegime :=
  ⟨recovery.1.2.1, recovery.1.2.2⟩

def CharacteristicEquationSetup (framework : HamiltonFramework T) : Prop :=
  framework.finalCharacteristicEquationForAt
    framework.finalCharacteristicEquation framework.characteristicAction
      framework.selectedSystem framework.generalRegime ∧
  framework.initialCharacteristicEquationForAt
    framework.initialCharacteristicEquation framework.characteristicAction
      framework.selectedSystem framework.generalRegime

def CharacteristicEquationCalculation
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedEndpointDerivatives ->
    framework.CharacteristicEquationSetup ->
    framework.endpointEnergySubstitutionCalculatedAt
        framework.characteristicAction framework.finalCharacteristicEquation
          framework.initialCharacteristicEquation framework.totalEnergy
            framework.generalRegime ∧
      framework.equationsFAndGCharacteristicFormulaBundleAt
        framework.characteristicAction framework.forceFunction
          framework.totalEnergy ∧
        framework.differentiatingFinalEquationRecoversMotionEquationsAt
          framework.finalCharacteristicEquation framework.actualMotion
            framework.selectedSystem framework.generalRegime ∧
        framework.translationRotationInvarianceRecoversKnownIntegralsAt
          framework.characteristicAction framework.selectedSystem
            framework.generalRegime

def EstablishedCharacteristicEquationVerification
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedEndpointDerivatives ∧
    framework.CharacteristicEquationSetup ∧
    framework.endpointEnergySubstitutionCalculatedAt
        framework.characteristicAction framework.finalCharacteristicEquation
          framework.initialCharacteristicEquation framework.totalEnergy
            framework.generalRegime ∧
      framework.equationsFAndGCharacteristicFormulaBundleAt
        framework.characteristicAction framework.forceFunction
          framework.totalEnergy ∧
        framework.differentiatingFinalEquationRecoversMotionEquationsAt
          framework.finalCharacteristicEquation framework.actualMotion
            framework.selectedSystem framework.generalRegime ∧
        framework.translationRotationInvarianceRecoversKnownIntegralsAt
          framework.characteristicAction framework.selectedSystem
            framework.generalRegime

theorem endpoint_energy_equations_recover_motion_and_known_integrals
    (framework : HamiltonFramework T)
    (endpoint : framework.EstablishedEndpointDerivatives)
    (setup : framework.CharacteristicEquationSetup)
    (calculation : framework.CharacteristicEquationCalculation) :
    framework.EstablishedCharacteristicEquationVerification :=
  ⟨endpoint, setup, calculation endpoint setup⟩

/--
The verified characteristic-equation route retains Hamilton's displayed
endpoint PDEs (F) and (G), including the nonempty positive-mass scope.
-/
theorem equations_F_and_G_retain_endpoint_hamilton_jacobi_values
    (framework : HamiltonFramework T)
    (equations : framework.EstablishedCharacteristicEquationVerification) :
    framework.equationsFAndGCharacteristicFormulaBundleAt
      framework.characteristicAction framework.forceFunction
        framework.totalEnergy :=
  equations.2.2.2.1

def RelativeReductionSetup (framework : HamiltonFramework T) : Prop :=
  framework.validity.validAt framework.description framework.relativeRegime ∧
    framework.relativeSystemObtainedFromCentreReductionAt
      framework.relativeSystem framework.selectedSystem
        framework.centreOfGravity framework.relativeRegime

def RelativeReductionCalculation (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ->
    framework.RelativeReductionSetup ->
    framework.coordinateTransformationPreservesVaryingActionAt
        framework.coordinateChart framework.characteristicAction
          framework.relativeRegime ∧
      framework.constraintsHandledByMultipliersAt
        framework.constraints framework.characteristicAction
          framework.relativeRegime ∧
      framework.centreAndRelativeActionDecompositionCalculatedAt
        framework.characteristicAction framework.relativeAction
          framework.centreOfGravity framework.selectedSystem
            framework.relativeRegime ∧
      framework.relativeCharacteristicReductionCalculatedAt
        framework.relativeAction framework.relativeSystem framework.relativeRegime

def EstablishedRelativeReduction (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ∧
    framework.RelativeReductionSetup ∧
    framework.coordinateTransformationPreservesVaryingActionAt
        framework.coordinateChart framework.characteristicAction
          framework.relativeRegime ∧
      framework.constraintsHandledByMultipliersAt
        framework.constraints framework.characteristicAction
          framework.relativeRegime ∧
      framework.centreAndRelativeActionDecompositionCalculatedAt
        framework.characteristicAction framework.relativeAction
          framework.centreOfGravity framework.selectedSystem
            framework.relativeRegime ∧
      framework.relativeCharacteristicReductionCalculatedAt
        framework.relativeAction framework.relativeSystem framework.relativeRegime

theorem transformed_coordinates_separate_centre_and_relative_dynamics
    (framework : HamiltonFramework T)
    (varying : framework.EstablishedVaryingAction)
    (setup : framework.RelativeReductionSetup)
    (calculation : framework.RelativeReductionCalculation) :
    framework.EstablishedRelativeReduction :=
  ⟨varying, setup, calculation varying setup⟩

/-! ## Ternary and multiple systems -/

/--
Printed pp. 286-289, section 17: the three-point system specializes the
general force-function problem, with pairwise distance forces and a separate
centre-relative reduction.
-/
def TernaryCharacteristicSetup (framework : HamiltonFramework T) : Prop :=
  framework.validity.validAt
      framework.description framework.multipleSystemRegime ∧
    framework.systemDescribedByAt
      framework.ternarySystem framework.description
        framework.multipleSystemRegime ∧
    framework.ternarySystemSpecializesSelectedSystemAt
      framework.ternarySystem framework.selectedSystem
        framework.multipleSystemRegime ∧
    framework.pointCountAt
      framework.ternarySystem 3 framework.multipleSystemRegime ∧
    framework.motionOfAt
      framework.ternaryMotion framework.ternarySystem
        framework.multipleSystemRegime ∧
    framework.forceFunctionForAt
      framework.ternaryForceFunction framework.ternarySystem
        framework.multipleSystemRegime ∧
    framework.pairwiseDistanceForceFunctionForAt
      framework.ternaryForceFunction framework.ternarySystem
        framework.multipleSystemRegime ∧
    framework.livingForceConservedAt
      framework.ternaryMotion framework.ternaryTotalEnergy
        framework.ternaryForceFunction framework.multipleSystemRegime ∧
    framework.actionIntegralBetweenAt
      framework.ternaryAction framework.ternaryMotion
        framework.initialConfiguration framework.finalConfiguration
          framework.multipleSystemRegime ∧
    framework.relativeSystemObtainedFromCentreReductionAt
      framework.ternaryRelativeSystem framework.ternarySystem
        framework.centreOfGravity framework.multipleSystemRegime

def TernaryCharacteristicCalculation
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ->
    framework.EstablishedRelativeReduction ->
      framework.TernaryCharacteristicSetup ->
        framework.pairedCharacteristicEquationsCalculatedAt
            framework.ternaryAction framework.ternarySystem
              framework.multipleSystemRegime ∧
          framework.endpointIntegralCountsRecoveredAt
            framework.ternaryAction 9 9 framework.ternarySystem
              framework.multipleSystemRegime ∧
          framework.energyDerivativeRepresentsTimeAt
            framework.ternaryAction framework.ternaryTotalEnergy
              framework.elapsedTime framework.multipleSystemRegime ∧
          framework.pairedCharacteristicEquationsCalculatedAt
            framework.ternaryRelativeAction framework.ternaryRelativeSystem
              framework.multipleSystemRegime ∧
          framework.endpointIntegralCountsRecoveredAt
            framework.ternaryRelativeAction 6 6
              framework.ternaryRelativeSystem framework.multipleSystemRegime

def EstablishedTernaryCharacteristicRecovery
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ∧
    framework.EstablishedRelativeReduction ∧
    framework.TernaryCharacteristicSetup ∧
    framework.pairedCharacteristicEquationsCalculatedAt
        framework.ternaryAction framework.ternarySystem
          framework.multipleSystemRegime ∧
      framework.endpointIntegralCountsRecoveredAt
        framework.ternaryAction 9 9 framework.ternarySystem
          framework.multipleSystemRegime ∧
      framework.energyDerivativeRepresentsTimeAt
        framework.ternaryAction framework.ternaryTotalEnergy
          framework.elapsedTime framework.multipleSystemRegime ∧
      framework.pairedCharacteristicEquationsCalculatedAt
        framework.ternaryRelativeAction framework.ternaryRelativeSystem
          framework.multipleSystemRegime ∧
      framework.endpointIntegralCountsRecoveredAt
        framework.ternaryRelativeAction 6 6
          framework.ternaryRelativeSystem framework.multipleSystemRegime

theorem ternary_characteristic_action_recovers_full_and_relative_integrals
    (framework : HamiltonFramework T)
    (varying : framework.EstablishedVaryingAction)
    (relative : framework.EstablishedRelativeReduction)
    (setup : framework.TernaryCharacteristicSetup)
    (calculation : framework.TernaryCharacteristicCalculation) :
    framework.EstablishedTernaryCharacteristicRecovery :=
  ⟨varying, relative, setup, calculation varying relative setup⟩

theorem ternary_recovery_retains_nine_full_and_six_relative_integrals
    (framework : HamiltonFramework T)
    (recovery : framework.EstablishedTernaryCharacteristicRecovery) :
    framework.endpointIntegralCountsRecoveredAt
        framework.ternaryAction 9 9 framework.ternarySystem
          framework.multipleSystemRegime ∧
      framework.endpointIntegralCountsRecoveredAt
        framework.ternaryRelativeAction 6 6
          framework.ternaryRelativeSystem framework.multipleSystemRegime :=
  ⟨recovery.2.2.2.2.1, recovery.2.2.2.2.2.2.2⟩

/--
Printed pp. 290-293, section 18: centre and relative energies are recombined,
translation and rotation derivative constraints remove absolute placement and
orientation, and the relative characteristic function depends only on the
shape and size of the endpoint geometry.
-/
def MultipleSystemGeometrySetup (framework : HamiltonFramework T) : Prop :=
  framework.validity.validAt
      framework.description framework.multipleSystemRegime ∧
    framework.multipleSystemAt 3 = framework.ternarySystem ∧
    framework.multipleSystemAt 4 = framework.fourPointSystem ∧
    framework.multipleRelativeActionAt 3 = framework.ternaryRelativeAction ∧
    framework.multipleRelativeActionAt 4 = framework.fourPointRelativeAction ∧
    framework.multipleRelativeGeometryAt 3 =
      framework.ternaryRelativeGeometry ∧
    framework.multipleRelativeGeometryAt 4 =
      framework.fourPointRelativeGeometry ∧
    framework.pointCountAt
      framework.fourPointSystem 4 framework.multipleSystemRegime

def MultipleSystemGeometryCalculation
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedTernaryCharacteristicRecovery ->
    framework.MultipleSystemGeometrySetup ->
      framework.actionAndEnergySplitIntoCentreAndRelativeAt
          framework.ternaryAction framework.ternaryCentreAction
            framework.ternaryRelativeAction framework.ternaryTotalEnergy
              framework.ternaryCentreEnergy framework.ternaryRelativeEnergy
                framework.ternarySystem framework.multipleSystemRegime ∧
        framework.componentEnergiesConstantDuringMotionAt
          framework.ternaryCentreEnergy framework.ternaryRelativeEnergy
            framework.ternaryMotion framework.multipleSystemRegime ∧
        framework.translationDerivativeConstraintsCalculatedAt
          framework.ternaryRelativeAction framework.ternaryRelativeSystem
            framework.multipleSystemRegime ∧
        framework.rotationDerivativeConstraintsCalculatedAt
          framework.ternaryRelativeAction framework.ternaryRelativeSystem
            framework.multipleSystemRegime ∧
        framework.relativeCharacteristicDependsOnlyOnShapeAndSizeAt
          framework.ternaryRelativeAction framework.ternaryRelativeGeometry
            framework.ternaryRelativeSystem framework.multipleSystemRegime ∧
        framework.relativeGeometryDistanceCountCalculatedAt
          framework.ternaryRelativeGeometry 5 10 1 9
            framework.multipleSystemRegime ∧
        framework.relativeCharacteristicDependsOnlyOnShapeAndSizeAt
          framework.fourPointRelativeAction framework.fourPointRelativeGeometry
            framework.fourPointSystem framework.multipleSystemRegime ∧
        framework.relativeGeometryDistanceCountCalculatedAt
          framework.fourPointRelativeGeometry 7 21 6 15
            framework.multipleSystemRegime ∧
        ∀ n : Nat, 3 ≤ n ->
          framework.multipleSystemRelativeGeometryRuleAt
            n (framework.multipleSystemAt n)
              (framework.multipleRelativeActionAt n)
                (framework.multipleRelativeGeometryAt n)
                  framework.multipleSystemRegime

def EstablishedMultipleSystemGeometryReduction
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedTernaryCharacteristicRecovery ∧
    framework.MultipleSystemGeometrySetup ∧
    framework.actionAndEnergySplitIntoCentreAndRelativeAt
        framework.ternaryAction framework.ternaryCentreAction
          framework.ternaryRelativeAction framework.ternaryTotalEnergy
            framework.ternaryCentreEnergy framework.ternaryRelativeEnergy
              framework.ternarySystem framework.multipleSystemRegime ∧
      framework.componentEnergiesConstantDuringMotionAt
        framework.ternaryCentreEnergy framework.ternaryRelativeEnergy
          framework.ternaryMotion framework.multipleSystemRegime ∧
      framework.translationDerivativeConstraintsCalculatedAt
        framework.ternaryRelativeAction framework.ternaryRelativeSystem
          framework.multipleSystemRegime ∧
      framework.rotationDerivativeConstraintsCalculatedAt
        framework.ternaryRelativeAction framework.ternaryRelativeSystem
          framework.multipleSystemRegime ∧
      framework.relativeCharacteristicDependsOnlyOnShapeAndSizeAt
        framework.ternaryRelativeAction framework.ternaryRelativeGeometry
          framework.ternaryRelativeSystem framework.multipleSystemRegime ∧
      framework.relativeGeometryDistanceCountCalculatedAt
        framework.ternaryRelativeGeometry 5 10 1 9
          framework.multipleSystemRegime ∧
      framework.relativeCharacteristicDependsOnlyOnShapeAndSizeAt
        framework.fourPointRelativeAction framework.fourPointRelativeGeometry
          framework.fourPointSystem framework.multipleSystemRegime ∧
      framework.relativeGeometryDistanceCountCalculatedAt
        framework.fourPointRelativeGeometry 7 21 6 15
          framework.multipleSystemRegime ∧
      ∀ n : Nat, 3 ≤ n ->
        framework.multipleSystemRelativeGeometryRuleAt
          n (framework.multipleSystemAt n)
            (framework.multipleRelativeActionAt n)
              (framework.multipleRelativeGeometryAt n)
                framework.multipleSystemRegime

theorem translation_rotation_constraints_reduce_ternary_action_to_geometry
    (framework : HamiltonFramework T)
    (ternary : framework.EstablishedTernaryCharacteristicRecovery)
    (setup : framework.MultipleSystemGeometrySetup)
    (calculation : framework.MultipleSystemGeometryCalculation) :
    framework.EstablishedMultipleSystemGeometryReduction :=
  ⟨ternary, setup, calculation ternary setup⟩

theorem multiple_system_geometry_retains_pentagon_heptagon_and_general_extension
    (framework : HamiltonFramework T)
    (geometry : framework.EstablishedMultipleSystemGeometryReduction) :
    framework.relativeGeometryDistanceCountCalculatedAt
        framework.ternaryRelativeGeometry 5 10 1 9
          framework.multipleSystemRegime ∧
      framework.relativeGeometryDistanceCountCalculatedAt
        framework.fourPointRelativeGeometry 7 21 6 15
          framework.multipleSystemRegime ∧
      ∀ n : Nat, 3 ≤ n ->
        framework.multipleSystemRelativeGeometryRuleAt
          n (framework.multipleSystemAt n)
            (framework.multipleRelativeActionAt n)
              (framework.multipleRelativeGeometryAt n)
                framework.multipleSystemRegime :=
  ⟨geometry.2.2.2.2.2.2.2.1,
    geometry.2.2.2.2.2.2.2.2.2.1,
    geometry.2.2.2.2.2.2.2.2.2.2⟩

def BinaryReductionSetup (framework : HamiltonFramework T) : Prop :=
  framework.validity.validAt framework.description framework.binaryRegime ∧
    framework.binarySystemSpecializesRelativeSystemAt
      framework.binarySystem framework.relativeSystem framework.binaryRegime ∧
      framework.binaryPotentialForAt
        framework.binaryPotential framework.binarySystem framework.binaryRegime

def BinaryReductionCalculation (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedRelativeReduction ->
    framework.BinaryReductionSetup ->
    framework.binaryCharacteristicQuadratureCalculatedAt
        framework.binaryAction framework.binaryPotential framework.binarySystem
          framework.binaryRegime ∧
      framework.binaryEndpointDerivativesRecoverCentreMotionAt
        framework.binaryAction framework.centreOfGravity framework.binarySystem
          framework.binaryRegime ∧
      framework.binaryEndpointDerivativesRecoverRelativeMotionAt
        framework.binaryAction framework.binaryOrbit framework.binarySystem
          framework.binaryRegime ∧
      framework.binaryAreaAndPlaneLawsRecoveredAt
        framework.binaryAction framework.binaryOrbit framework.binaryRegime ∧
      framework.binaryOrbitAndTimeLawsRecoveredAt
        framework.binaryAction framework.binaryOrbit framework.elapsedTime
          framework.binaryRegime

def EstablishedBinaryReduction (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedRelativeReduction ∧
    framework.BinaryReductionSetup ∧
    framework.binaryCharacteristicQuadratureCalculatedAt
        framework.binaryAction framework.binaryPotential framework.binarySystem
          framework.binaryRegime ∧
      framework.binaryEndpointDerivativesRecoverCentreMotionAt
        framework.binaryAction framework.centreOfGravity framework.binarySystem
          framework.binaryRegime ∧
      framework.binaryEndpointDerivativesRecoverRelativeMotionAt
        framework.binaryAction framework.binaryOrbit framework.binarySystem
          framework.binaryRegime ∧
      framework.binaryAreaAndPlaneLawsRecoveredAt
        framework.binaryAction framework.binaryOrbit framework.binaryRegime ∧
      framework.binaryOrbitAndTimeLawsRecoveredAt
        framework.binaryAction framework.binaryOrbit framework.elapsedTime
          framework.binaryRegime

theorem binary_quadrature_recovers_centre_orbit_area_and_time_laws
    (framework : HamiltonFramework T)
    (relative : framework.EstablishedRelativeReduction)
    (setup : framework.BinaryReductionSetup)
    (calculation : framework.BinaryReductionCalculation) :
    framework.EstablishedBinaryReduction :=
  ⟨relative, setup, calculation relative setup⟩

def KeplerSpecializationSetup (framework : HamiltonFramework T) : Prop :=
  framework.validity.validAt framework.description framework.keplerRegime ∧
    framework.keplerSystemSpecializesBinarySystemAt
      framework.keplerSystem framework.binarySystem framework.keplerRegime ∧
      framework.newtonianAttractionAt
        framework.binaryPotential framework.keplerSystem framework.keplerRegime

def KeplerSpecializationCalculation
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedBinaryReduction ->
    framework.KeplerSpecializationSetup ->
    framework.conicBranchCalculationAt
        framework.keplerOrbit framework.keplerSystem framework.keplerRegime ∧
      framework.chordAndRadiusSumCharacteristicCalculatedAt
        framework.keplerAction framework.keplerOrbit framework.keplerRegime ∧
      framework.lambertTimeDependenceRecoveredAt
        framework.keplerAction framework.elapsedTime framework.keplerOrbit
          framework.keplerRegime ∧
      framework.parabolicAndHyperbolicLimitsRecoveredAt
        framework.keplerAction framework.keplerOrbit framework.keplerRegime

def EstablishedKeplerSpecialization
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedBinaryReduction ∧
    framework.KeplerSpecializationSetup ∧
    framework.conicBranchCalculationAt
        framework.keplerOrbit framework.keplerSystem framework.keplerRegime ∧
      framework.chordAndRadiusSumCharacteristicCalculatedAt
        framework.keplerAction framework.keplerOrbit framework.keplerRegime ∧
      framework.lambertTimeDependenceRecoveredAt
        framework.keplerAction framework.elapsedTime framework.keplerOrbit
          framework.keplerRegime ∧
      framework.parabolicAndHyperbolicLimitsRecoveredAt
        framework.keplerAction framework.keplerOrbit framework.keplerRegime

theorem newtonian_binary_action_recovers_conics_and_lambert_time
    (framework : HamiltonFramework T)
    (binary : framework.EstablishedBinaryReduction)
    (setup : framework.KeplerSpecializationSetup)
    (calculation : framework.KeplerSpecializationCalculation) :
    framework.EstablishedKeplerSpecialization :=
  ⟨binary, setup, calculation binary setup⟩

/--
Hamilton's sections 10, 13, and 15 form a physical specialization chain:
relative motion is obtained from the selected system, the binary system is a
special case of that relative problem, and the Kepler system is a Newtonian
binary specialization.
-/
theorem kepler_result_retains_relative_binary_and_newtonian_specialization_chain
    (framework : HamiltonFramework T)
    (kepler : framework.EstablishedKeplerSpecialization) :
    framework.relativeSystemObtainedFromCentreReductionAt
        framework.relativeSystem framework.selectedSystem
          framework.centreOfGravity framework.relativeRegime ∧
      framework.binarySystemSpecializesRelativeSystemAt
        framework.binarySystem framework.relativeSystem framework.binaryRegime ∧
      framework.keplerSystemSpecializesBinarySystemAt
        framework.keplerSystem framework.binarySystem framework.keplerRegime := by
  rcases kepler with
    ⟨binary, keplerSetup, _conic, _chord, _lambert, _limits⟩
  rcases binary with
    ⟨relative, binarySetup, _quadrature, _centre, _orbit, _area, _time⟩
  exact ⟨relative.2.1.2, binarySetup.2.1, keplerSetup.2.1⟩

/--
Hamilton's equations (O^5) and (P^5) are tied to the selected perturbative
system, elapsed time, unperturbed and correction actions, integral operator,
and first-order approximation handle. The printed formulas remain distinct
from the separately imported integral-linearity hypothesis.
-/
def RelativeCorrectionFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : HamiltonFramework T) : Prop :=
  let readout := framework.relativeCorrectionFormulaReadout
  framework.formulaElapsedTimeRepresentsAt
      readout.elapsedTimeValue framework.elapsedTime ∧
    framework.formulaRelativeLivingForceRepresentsSystemAt
      readout.relativeLivingForceValueAt framework.predominantMassSystem ∧
      framework.formulaFirstPartRelativeLivingForceRepresentsActionAt
        readout.firstPartRelativeLivingForceValueAt
          framework.unperturbedAction ∧
        framework.formulaSecondPartRelativeLivingForceRepresentsActionAt
          readout.secondPartRelativeLivingForceValueAt
            framework.correctionAction ∧
          framework.formulaRealIntervalIntegralRepresentsRegimeAt
            readout.realIntervalIntegralValue framework.perturbativeRegime ∧
            framework.formulaExactCorrectionRepresentsActionAt
              readout.exactCorrectionValue framework.correctionAction ∧
              framework.formulaFirstOrderCorrectionRepresentsActionAt
                readout.firstOrderCorrectionValue framework.correctionAction
                  framework.firstOrder

def RelativeCorrectionSourceFormulaAt
    (framework : HamiltonFramework T) : Prop :=
  framework.RelativeCorrectionFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.relativeCorrectionFormulaReadout.SourceFormulaAt

def PerturbationSetup (framework : HamiltonFramework T) : Prop :=
  framework.validity.validAt
    framework.description framework.perturbativeRegime ∧
  framework.actionSplitAt
    framework.characteristicAction framework.unperturbedAction
      framework.correctionAction framework.perturbativeRegime ∧
  framework.predominantMassRegimeAt
    framework.predominantMassSystem framework.perturbativeRegime

def ExactCorrectionCalculation (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ->
    framework.PerturbationSetup ->
    framework.RelativeCorrectionSourceFormulaAt ∧
      framework.relativeCorrectionFormulaReadout.IntegralLinearityAt ∧
        framework.exactCorrectionIdentityCalculatedAt
          framework.characteristicAction framework.unperturbedAction
            framework.correctionAction framework.perturbativeRegime

def FirstOrderPerturbationCalculation
    (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedMultipleSystemGeometryReduction ->
    framework.PerturbationSetup ->
    framework.higherOrderCorrectionNegligibleAt
        framework.correctionAction framework.firstOrder
          framework.perturbativeRegime ∧
      framework.firstOrderCorrectionCalculatedAt
        framework.unperturbedAction framework.correctionAction
          framework.firstOrder framework.perturbativeRegime ∧
      framework.perturbationsRecoveredFromCorrectedActionAt
        framework.correctionAction framework.predominantMassSystem
          framework.perturbativeRegime

def EstablishedPerturbationScheme (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ∧
    framework.EstablishedMultipleSystemGeometryReduction ∧
    framework.PerturbationSetup ∧
      framework.RelativeCorrectionSourceFormulaAt ∧
        framework.relativeCorrectionFormulaReadout.ExactCorrectionRemainderAt ∧
          framework.exactCorrectionIdentityCalculatedAt
              framework.characteristicAction framework.unperturbedAction
                framework.correctionAction framework.perturbativeRegime ∧
            framework.higherOrderCorrectionNegligibleAt
              framework.correctionAction framework.firstOrder
                framework.perturbativeRegime ∧
              framework.firstOrderCorrectionCalculatedAt
                framework.unperturbedAction framework.correctionAction
                  framework.firstOrder framework.perturbativeRegime ∧
                framework.perturbationsRecoveredFromCorrectedActionAt
                  framework.correctionAction framework.predominantMassSystem
                    framework.perturbativeRegime

theorem exact_action_split_and_order_control_yield_predominant_mass_perturbations
    (framework : HamiltonFramework T)
    (varying : framework.EstablishedVaryingAction)
    (multipleGeometry : framework.EstablishedMultipleSystemGeometryReduction)
    (setup : framework.PerturbationSetup)
    (sourceFormula : framework.RelativeCorrectionSourceFormulaAt)
    (exactCalculation : framework.ExactCorrectionCalculation)
    (approximation : framework.FirstOrderPerturbationCalculation) :
    framework.EstablishedPerturbationScheme := by
  have exactResult := exactCalculation varying setup
  have remainder :=
    RelativeCorrectionFormulaReadout.equations_O5_and_P5_retain_higher_order_remainder
      framework.relativeCorrectionFormulaReadout
        sourceFormula.2 exactResult.2.1
  exact
    ⟨varying, multipleGeometry, setup, sourceFormula, remainder,
      exactResult.2.2, approximation multipleGeometry setup⟩

/--
The perturbation branch retains Hamilton's rigorous equation (O^5) and
approximate equation (P^5) before it adds the separate order-control
calculation.
-/
theorem exact_correction_calculation_retains_equations_O5_and_P5
    (framework : HamiltonFramework T)
    (varying : framework.EstablishedVaryingAction)
    (setup : framework.PerturbationSetup)
    (calculation : framework.ExactCorrectionCalculation) :
    framework.RelativeCorrectionSourceFormulaAt :=
  (calculation varying setup).1

theorem exact_correction_calculation_retains_higher_order_remainder
    (framework : HamiltonFramework T)
    (varying : framework.EstablishedVaryingAction)
    (setup : framework.PerturbationSetup)
    (calculation : framework.ExactCorrectionCalculation) :
    framework.relativeCorrectionFormulaReadout.ExactCorrectionRemainderAt := by
  have exactResult := calculation varying setup
  exact
    RelativeCorrectionFormulaReadout.equations_O5_and_P5_retain_higher_order_remainder
      framework.relativeCorrectionFormulaReadout
        exactResult.1.2 exactResult.2.1

def PrincipalFunctionSetup (framework : HamiltonFramework T) : Prop :=
  framework.validity.validAt framework.description framework.principalRegime ∧
  framework.principalTransformationAt
    framework.characteristicAction framework.principalAction
      framework.totalEnergy framework.elapsedTime framework.principalRegime

def PrincipalFunctionCalculation (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ->
    framework.PrincipalFunctionSetup ->
    framework.principalVariationCalculatedAt
        framework.principalAction framework.initialConfiguration
          framework.finalConfiguration framework.initialMomentum
            framework.finalMomentum framework.totalEnergy framework.elapsedTime
              framework.principalRegime ∧
      framework.principalFirstOrderEquationAt
        framework.principalEquation framework.principalAction
          framework.selectedSystem framework.principalRegime ∧
      framework.principalDerivativesRecoverMotionAt
        framework.principalAction framework.actualMotion framework.selectedSystem
          framework.principalRegime ∧
      framework.principalApproximationRuleCalculatedAt
        framework.principalAction framework.firstOrder framework.principalRegime ∧
      framework.treatmentExplicitlyScopedAsSketchAt
        framework.description framework.principalRegime

def EstablishedPrincipalFunction (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ∧
    framework.PrincipalFunctionSetup ∧
    framework.principalVariationCalculatedAt
        framework.principalAction framework.initialConfiguration
          framework.finalConfiguration framework.initialMomentum
            framework.finalMomentum framework.totalEnergy framework.elapsedTime
              framework.principalRegime ∧
      framework.principalFirstOrderEquationAt
        framework.principalEquation framework.principalAction
          framework.selectedSystem framework.principalRegime ∧
      framework.principalDerivativesRecoverMotionAt
        framework.principalAction framework.actualMotion framework.selectedSystem
          framework.principalRegime ∧
      framework.principalApproximationRuleCalculatedAt
        framework.principalAction framework.firstOrder framework.principalRegime ∧
      framework.treatmentExplicitlyScopedAsSketchAt
        framework.description framework.principalRegime

theorem time_principal_function_retains_variation_dynamics_and_sketch_scope
    (framework : HamiltonFramework T)
    (varying : framework.EstablishedVaryingAction)
    (setup : framework.PrincipalFunctionSetup)
    (calculation : framework.PrincipalFunctionCalculation) :
    framework.EstablishedPrincipalFunction :=
  ⟨varying, setup, calculation varying setup⟩

def CompletePaperResult (framework : HamiltonFramework T) : Prop :=
  framework.EstablishedVaryingAction ∧
    framework.EstablishedEndpointDerivatives ∧
      framework.EstablishedCharacteristicRecovery ∧
      framework.EstablishedCharacteristicEquationVerification ∧
      framework.CharacteristicMethodApplicabilityScope ∧
      framework.EstablishedRelativeReduction ∧
      framework.EstablishedTernaryCharacteristicRecovery ∧
      framework.EstablishedMultipleSystemGeometryReduction ∧
      framework.EstablishedBinaryReduction ∧
      framework.EstablishedKeplerSpecialization ∧
      framework.EstablishedPerturbationScheme ∧
      framework.EstablishedPrincipalFunction

theorem paper_conclusions_from_distinct_routes
    (framework : HamiltonFramework T)
    (varying : framework.EstablishedVaryingAction)
    (endpoint : framework.EstablishedEndpointDerivatives)
    (recovery : framework.EstablishedCharacteristicRecovery)
    (equations : framework.EstablishedCharacteristicEquationVerification)
    (applicability : framework.CharacteristicMethodApplicabilityScope)
    (relative : framework.EstablishedRelativeReduction)
    (ternary : framework.EstablishedTernaryCharacteristicRecovery)
    (multipleGeometry : framework.EstablishedMultipleSystemGeometryReduction)
    (binary : framework.EstablishedBinaryReduction)
    (kepler : framework.EstablishedKeplerSpecialization)
    (perturbation : framework.EstablishedPerturbationScheme)
    (principal : framework.EstablishedPrincipalFunction) :
    framework.CompletePaperResult :=
  ⟨varying, endpoint, recovery, equations, applicability, relative, ternary,
    multipleGeometry, binary, kepler, perturbation, principal⟩

/-! ## Shared complete-integral dynamics adapter -/

def toSharedCompleteIntegralDynamicsContext
    (framework : HamiltonFramework T) :
    CompleteIntegralDynamicsContext
      T.Description T.System T.Configuration T.Motion T.Momentum T.Time
        T.Action T.Equation T.ParameterFamily T.ConstantFamily T.Regime where
  selectedDescription := framework.description
  selectedSystem := framework.selectedSystem
  selectedInitialConfiguration := framework.initialConfiguration
  selectedFinalConfiguration := framework.finalConfiguration
  selectedMotion := framework.actualMotion
  selectedMomentum := framework.finalMomentum
  selectedElapsedTime := framework.elapsedTime
  selectedCharacteristic := framework.characteristicAction
  selectedEquation := framework.finalCharacteristicEquation
  selectedParameters := framework.parameterFamily
  selectedConstants := framework.integrationConstants
  selectedRegime := framework.generalRegime
  validAt := framework.validity.validAt
  systemDescribedByAt := framework.systemDescribedByAt
  evolvesAt := framework.evolvesAt
  firstOrderEquationForAt := framework.finalCharacteristicEquationForAt
  parameterFamilyCompleteAt := framework.parameterFamilyCompleteAt
  configurationDerivativeRepresentsMomentumAt :=
    fun action configuration momentum regime =>
      framework.configurationDerivativeRepresentsSignedMomentumAt
        action .final configuration momentum 1 regime
  parameterDerivativesSelectMotionAt :=
    framework.parameterDerivativesSelectMotionAt
  selectedMotionSolvesDynamicsAt := framework.selectedMotionSolvesDynamicsAt
  completeMotionIntegralsAt :=
    framework.derivativeRelationsGiveCompleteMotionIntegralsAt

def selectedCompleteIntegralDynamicsModel
    (framework : HamiltonFramework T) :
    CompleteIntegralDynamicsModel
      T.Description T.System T.Configuration T.Motion T.Momentum T.Time
        T.Action T.Equation T.ParameterFamily T.ConstantFamily T.Regime :=
  framework.toSharedCompleteIntegralDynamicsContext.modelAt

/--
Raw paper-local contracts that realize Hamilton's source derivation. The
token retains the dynamically possible varying-action step, both signed
endpoint readouts, complete-parameter reconstruction, and the independent
characteristic-equation verification.
-/
def HamiltonCompleteIntegralDerivationObtains
    (framework : HamiltonFramework T) :
    HamiltonCompleteIntegralDerivation -> Prop
  | .varyingActionEndpointParameterAndEquationRoute =>
      framework.GeneralDynamicsSetup ∧
        framework.StationaryActionComparisonScope ∧
          framework.VaryingActionCalculation ∧
            framework.EndpointDerivativeCalculation ∧
              framework.CharacteristicRecoverySetup ∧
                framework.CharacteristicRecoveryCalculation ∧
                  framework.CharacteristicEquationSetup ∧
                    framework.CharacteristicEquationCalculation

theorem shared_complete_integral_model_retains_paper_semantics
    (framework : HamiltonFramework T) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.SelectedCompleteIntegralSemanticsAt
        framework.selectedCompleteIntegralDynamicsModel :=
  rfl

theorem paper_inputs_make_shared_complete_integral_route_applicable
    (framework : HamiltonFramework T)
    (recovery : framework.EstablishedCharacteristicRecovery)
    (equations : framework.EstablishedCharacteristicEquationVerification) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.CompleteIntegralDynamicsRouteApplicableAt
        framework.selectedCompleteIntegralDynamicsModel := by
  let context := framework.toSharedCompleteIntegralDynamicsContext
  let model := framework.selectedCompleteIntegralDynamicsModel
  rcases recovery with
    ⟨endpoint, completeIntegral, parameterSelection, _elapsedTime,
      solves, complete⟩
  rcases endpoint with ⟨varying, finalMomentum, _initialMomentum⟩
  rcases varying with
    ⟨generalSetup, _stationaryScope, _varyingAction⟩
  rcases generalSetup with
    ⟨valid, described, _motion, evolution, _force, _equationsOfMotion,
      _energy, _action, _neighboringMotion⟩
  have firstOrder := equations.2.1.1
  have selected : context.SelectedCompleteIntegralSemanticsAt model :=
    framework.shared_complete_integral_model_retains_paper_semantics
  have sharedSetup : context.CompleteIntegralSetupAt model :=
    ⟨selected, valid, described, evolution, firstOrder, completeIntegral⟩
  have momentumCalculation : context.MomentumReadoutCalculationAt model := by
    intro _
    exact finalMomentum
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
Source: Philosophical Transactions 124 (1834), printed pp. 251-257,
equations (A)-(N). The endpoint-defined action first yields the two signed
momentum readouts and parameter recovery; the characteristic equations are
then checked independently against the motion equations.
-/
theorem hamilton_source_inputs_make_shared_complete_integral_route_applicable
    (framework : HamiltonFramework T)
    (general : framework.GeneralDynamicsSetup)
    (stationary : framework.StationaryActionComparisonScope)
    (varyingCalculation : framework.VaryingActionCalculation)
    (endpointCalculation : framework.EndpointDerivativeCalculation)
    (recoverySetup : framework.CharacteristicRecoverySetup)
    (recoveryCalculation : framework.CharacteristicRecoveryCalculation)
    (equationSetup : framework.CharacteristicEquationSetup)
    (equationCalculation : framework.CharacteristicEquationCalculation) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.CompleteIntegralDynamicsRouteApplicableAt
        framework.selectedCompleteIntegralDynamicsModel := by
  have varying : framework.EstablishedVaryingAction :=
    framework.dynamically_possible_endpoint_variation_establishes_varying_action
      general stationary varyingCalculation
  have endpoint : framework.EstablishedEndpointDerivatives :=
    framework.varying_action_recovers_opposite_signed_endpoint_momenta
      varying endpointCalculation
  have recovery : framework.EstablishedCharacteristicRecovery :=
    framework.endpoint_and_parameter_derivatives_recover_complete_motion
      endpoint recoverySetup recoveryCalculation
  have equations : framework.EstablishedCharacteristicEquationVerification :=
    framework.endpoint_energy_equations_recover_motion_and_known_integrals
      endpoint equationSetup equationCalculation
  exact
    framework.paper_inputs_make_shared_complete_integral_route_applicable
      recovery equations

/--
Hamilton's varying-action, endpoint-derivative, parameter-derivative, and
characteristic-equation inputs realize the shared structural explanation
without assuming an established characteristic recovery or an output-led
shared result.

Primary-source anchors: printed pp. 251-257, equations (C)-(N).
-/
theorem
    paper_calculations_realize_shared_structural_complete_integral_reconstruction
    (framework : HamiltonFramework T)
    (general : framework.GeneralDynamicsSetup)
    (stationary : framework.StationaryActionComparisonScope)
    (varyingCalculation : framework.VaryingActionCalculation)
    (endpointCalculation : framework.EndpointDerivativeCalculation)
    (completeFamily :
      framework.parameterFamilyCompleteAt
        framework.characteristicAction framework.finalCharacteristicEquation
          framework.parameterFamily framework.generalRegime)
    (recoveryCalculation : framework.CharacteristicRecoveryCalculation)
    (finalFirstOrder :
      framework.finalCharacteristicEquationForAt
        framework.finalCharacteristicEquation framework.characteristicAction
          framework.selectedSystem framework.generalRegime) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.RouteStructuralCompleteIntegralReconstructionExplanationAt
        framework.selectedCompleteIntegralDynamicsModel := by
  let context := framework.toSharedCompleteIntegralDynamicsContext
  let model := framework.selectedCompleteIntegralDynamicsModel
  have varying : framework.EstablishedVaryingAction :=
    ⟨general, stationary, varyingCalculation general stationary⟩
  have endpoint : framework.EstablishedEndpointDerivatives :=
    ⟨varying, endpointCalculation varying⟩
  rcases recoveryCalculation endpoint completeFamily with
    ⟨parameterSelection, _elapsedTime, solves, complete⟩
  rcases general with
    ⟨valid, described, _motion, evolution, _force, _equationsOfMotion,
      _energy, _action, _neighboringMotion⟩
  have selected : context.SelectedCompleteIntegralSemanticsAt model :=
    framework.shared_complete_integral_model_retains_paper_semantics
  have sharedSetup : context.CompleteIntegralSetupAt model :=
    ⟨selected, valid, described, evolution, finalFirstOrder, completeFamily⟩
  have momentumCalculation : context.MomentumReadoutCalculationAt model := by
    intro _setup
    exact endpoint.2.1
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
Hamilton's raw varying-action and characteristic-equation route realizes a
source-sensitive explanation without consuming any completed shared endpoint.
-/
theorem
    hamilton_source_inputs_realize_source_structural_complete_integral_reconstruction
    (framework : HamiltonFramework T)
    (general : framework.GeneralDynamicsSetup)
    (stationary : framework.StationaryActionComparisonScope)
    (varyingCalculation : framework.VaryingActionCalculation)
    (endpointCalculation : framework.EndpointDerivativeCalculation)
    (recoverySetup : framework.CharacteristicRecoverySetup)
    (recoveryCalculation : framework.CharacteristicRecoveryCalculation)
    (equationSetup : framework.CharacteristicEquationSetup)
    (equationCalculation : framework.CharacteristicEquationCalculation) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.SourceStructuralCompleteIntegralReconstructionExplanationAt
        framework.selectedCompleteIntegralDynamicsModel
          .varyingActionEndpointParameterAndEquationRoute
            framework.HamiltonCompleteIntegralDerivationObtains := by
  have route :=
    framework
      |>.hamilton_source_inputs_make_shared_complete_integral_route_applicable
        general stationary varyingCalculation endpointCalculation recoverySetup
          recoveryCalculation equationSetup equationCalculation
  exact
    framework.toSharedCompleteIntegralDynamicsContext
      |>.source_derivation_and_applicable_route_realize_structural_complete_integral_reconstruction
        .varyingActionEndpointParameterAndEquationRoute
          framework.HamiltonCompleteIntegralDerivationObtains
            ⟨general, stationary, varyingCalculation, endpointCalculation,
              recoverySetup, recoveryCalculation, equationSetup,
              equationCalculation⟩ route

theorem paper_route_realizes_shared_complete_integral_dynamics
    (framework : HamiltonFramework T)
    (recovery : framework.EstablishedCharacteristicRecovery)
    (equations : framework.EstablishedCharacteristicEquationVerification) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.EstablishedCompleteIntegralDynamicsAt
        framework.selectedCompleteIntegralDynamicsModel :=
  framework.toSharedCompleteIntegralDynamicsContext
    |>.applicable_route_establishes_complete_integral_dynamics
      (framework.paper_inputs_make_shared_complete_integral_route_applicable
        recovery equations)

/--
Hamilton's endpoint and parameter derivatives exercise the shared route on
the selected characteristic action, configurations, motion, and complete
parameter family; the later characteristic-equation verification supplies
the first-order equation used by that same reconstruction.

Primary-source anchors: printed pp. 251-256, equations (C)-(E) and (H)-(N),
and pp. 253-257, equations (F)-(G).
-/
theorem paper_route_exhibits_nonvacuous_shared_complete_integral_dynamics
    (framework : HamiltonFramework T)
    (recovery : framework.EstablishedCharacteristicRecovery)
    (equations : framework.EstablishedCharacteristicEquationVerification) :
    framework.selectedCompleteIntegralDynamicsModel
      |>.NonvacuousCompleteIntegralDynamicsAt :=
  framework.toSharedCompleteIntegralDynamicsContext
    |>.established_complete_integral_dynamics_exhibits_nonvacuous_reconstruction
      (framework.paper_route_realizes_shared_complete_integral_dynamics
        recovery equations)

/--
Hamilton's reconstructed endpoint is an actual selected forward continuation.
This projection makes no global or selected-state uniqueness claim.
-/
theorem paper_route_realizes_shared_forward_evolution_existence
    (framework : HamiltonFramework T)
    (recovery : framework.EstablishedCharacteristicRecovery)
    (equations : framework.EstablishedCharacteristicEquationVerification) :
    (CompleteIntegralDynamicsContext.toParadigmDynamics
        framework.selectedCompleteIntegralDynamicsModel)
      |>.HasForwardEvolutionAt
        framework.selectedCompleteIntegralDynamicsModel.elapsedTime
          framework.selectedCompleteIntegralDynamicsModel.initialConfiguration :=
  framework.toSharedCompleteIntegralDynamicsContext
    |>.established_complete_integral_dynamics_realizes_forward_existence
      (framework.paper_route_realizes_shared_complete_integral_dynamics
        recovery equations)

def toCompleteIntegralDynamicsInterpretation
    (framework : HamiltonFramework T) :
    CompleteIntegralDynamicsInterpretation
      HamiltonTheory HamiltonWorld T.Description T.System T.Configuration
        T.Motion T.Momentum T.Time T.Action T.Equation T.ParameterFamily
          T.ConstantFamily T.Regime where
  theoryUsesCompleteIntegralModel := fun theory model =>
    theory = .characteristicActionDynamics ∧
      model = framework.selectedCompleteIntegralDynamicsModel
  completeIntegralModelRepresentsWorld := fun model world =>
    world = .selectedAttractingRepellingSystem ∧
      model = framework.selectedCompleteIntegralDynamicsModel
  theoryClaim := fun _ model claim =>
    framework.toSharedCompleteIntegralDynamicsContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedCompleteIntegralDynamicsContext.ClaimHoldsAt model claim

theorem complete_integral_model_inputs_establish_theory_model_grounding
    (framework : HamiltonFramework T)
    (generalSetup : framework.GeneralDynamicsSetup)
    (recoverySetup : framework.CharacteristicRecoverySetup)
    (equationSetup : framework.CharacteristicEquationSetup) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.TheoryModelGroundingAt
        framework.toCompleteIntegralDynamicsInterpretation
        .characteristicActionDynamics .selectedAttractingRepellingSystem
        framework.selectedCompleteIntegralDynamicsModel := by
  let context := framework.toSharedCompleteIntegralDynamicsContext
  let model := framework.selectedCompleteIntegralDynamicsModel
  rcases generalSetup with
    ⟨valid, described, _motion, evolution, _force, _equationsOfMotion,
      _energy, _action, _neighboringMotion⟩
  have selected : context.SelectedCompleteIntegralSemanticsAt model :=
    framework.shared_complete_integral_model_retains_paper_semantics
  have sharedSetup : context.CompleteIntegralSetupAt model :=
    ⟨selected, valid, described, evolution, equationSetup.1, recoverySetup⟩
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
    (framework : HamiltonFramework T)
    (recovery : framework.EstablishedCharacteristicRecovery)
    (equations : framework.EstablishedCharacteristicEquationVerification) :
    framework.toSharedCompleteIntegralDynamicsContext
      |>.TheoryModelGroundedCompleteIntegralDynamicsAt
        framework.toCompleteIntegralDynamicsInterpretation
        .characteristicActionDynamics .selectedAttractingRepellingSystem
        framework.selectedCompleteIntegralDynamicsModel :=
  framework.toSharedCompleteIntegralDynamicsContext
    |>.established_and_grounding_establish_grounded_result
      (framework.paper_route_realizes_shared_complete_integral_dynamics
        recovery equations)
      (framework.complete_integral_model_inputs_establish_theory_model_grounding
        recovery.1.1.1 recovery.2.1 equations.2.1)

theorem grounded_complete_integral_result_transfers_every_shared_claim
    (framework : HamiltonFramework T)
    (grounded :
      framework.toSharedCompleteIntegralDynamicsContext
        |>.TheoryModelGroundedCompleteIntegralDynamicsAt
          framework.toCompleteIntegralDynamicsInterpretation
          .characteristicActionDynamics .selectedAttractingRepellingSystem
          framework.selectedCompleteIntegralDynamicsModel) :
    forall claim,
      (framework.toSharedCompleteIntegralDynamicsContext
        |>.toTheoryModelContext
          framework.toCompleteIntegralDynamicsInterpretation
        |>.theoryEntails
          (CompleteIntegralDynamicsContext.completeIntegralTheoryAt
            HamiltonTheory.characteristicActionDynamics
            framework.selectedCompleteIntegralDynamicsModel)
          claim ()) ∧
      (framework.toSharedCompleteIntegralDynamicsContext
        |>.toTheoryModelContext
          framework.toCompleteIntegralDynamicsInterpretation
        |>.trueIn
          (CompleteIntegralDynamicsContext.completeIntegralWorldAt
            HamiltonWorld.selectedAttractingRepellingSystem
            framework.selectedCompleteIntegralDynamicsModel)
          claim ()) :=
  framework.toSharedCompleteIntegralDynamicsContext
    |>.grounded_complete_integral_dynamics_transfers_all_claims grounded

end HamiltonFramework

namespace Countermodels

noncomputable section

/-- A reduced, value-bearing readout of Hamilton's original action,
endpoint, recovery, and multiple-system distinctions. Residuals separate
the source calculations from mere labels and make every converse directional. -/
structure ReducedHamiltonMethodReadout where
  stationaryActionVariationValue : Real
  stationaryInitialDisplacementValue : Real
  stationaryFinalDisplacementValue : Real
  stationaryEnergyVariationValue : Real
  stationaryGeometricResidualValue : Real
  stationaryDynamicPossibilityResidualValue : Real
  varyingActionVariationValue : Real
  varyingFinalMomentumPairingValue : Real
  varyingInitialMomentumPairingValue : Real
  elapsedTimeValue : Real
  varyingEnergyVariationValue : Real
  varyingActionResidualValue : Real
  varyingDynamicPossibilityResidualValue : Real
  initialLivingForceValue : Real
  finalLivingForceValue : Real
  livingForceResidualValue : Real
  finalMomentumValue : Real
  initialMomentumValue : Real
  finalActionDerivativeValue : Real
  initialActionDerivativeValue : Real
  finalDerivativeResidualValue : Real
  initialDerivativeResidualValue : Real
  requiredParameterCountValue : Nat
  completeParameterCountValue : Nat
  energyActionDerivativeValue : Real
  energyDerivativeResidualValue : Real
  motionRecoveryResidualValue : Real
  characteristicEquationResidualValue : Real
  binaryBodyCountValue : Nat
  binaryQuadratureResidualValue : Real
  generalBodyCountValue : Nat
  generalSolvedBodyCountValue : Nat
  ternaryBodyCountValue : Nat
  fullIntermediateIntegralCountValue : Nat
  fullFinalIntegralCountValue : Nat
  relativeIntermediateIntegralCountValue : Nat
  relativeFinalIntegralCountValue : Nat
  ternaryIntegralResidualValue : Real
  translationConstraintResidualValue : Real
  rotationConstraintResidualValue : Real
  invariantGeometryResidualValue : Real
  pairwiseDistanceCountValue : Nat
  distanceConditionCountValue : Nat
  independentGeometryQuantityCountValue : Nat
  relativeBinarySpecializationResidualValue : Real

def ReducedHamiltonMethodReadout.HasStationaryActionAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.stationaryActionVariationValue = 0 ∧
    readout.stationaryInitialDisplacementValue = 0 ∧
      readout.stationaryFinalDisplacementValue = 0 ∧
        readout.stationaryEnergyVariationValue = 0 ∧
          readout.stationaryGeometricResidualValue = 0 ∧
            readout.stationaryDynamicPossibilityResidualValue ≠ 0

def ReducedHamiltonMethodReadout.HasVaryingActionAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.varyingActionVariationValue =
      readout.varyingFinalMomentumPairingValue -
          readout.varyingInitialMomentumPairingValue +
        readout.elapsedTimeValue * readout.varyingEnergyVariationValue +
          readout.varyingActionResidualValue ∧
    readout.varyingActionResidualValue = 0 ∧
      readout.varyingDynamicPossibilityResidualValue = 0 ∧
        (readout.varyingFinalMomentumPairingValue ≠ 0 ∨
          readout.varyingInitialMomentumPairingValue ≠ 0)

def ReducedHamiltonMethodReadout.HasDynamicallyPossibleEndpointVariationAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.varyingDynamicPossibilityResidualValue = 0 ∧
    (readout.varyingFinalMomentumPairingValue ≠ 0 ∨
      readout.varyingInitialMomentumPairingValue ≠ 0)

def ReducedHamiltonMethodReadout.HasLivingForceConservationAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.finalLivingForceValue =
      readout.initialLivingForceValue + readout.livingForceResidualValue ∧
    readout.livingForceResidualValue = 0

def ReducedHamiltonMethodReadout.HasMethodApplicabilityAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.HasVaryingActionAt ∧ readout.HasLivingForceConservationAt

def ReducedHamiltonMethodReadout.HasPositiveFinalDerivativeAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.finalActionDerivativeValue =
      readout.finalMomentumValue + readout.finalDerivativeResidualValue ∧
    readout.finalDerivativeResidualValue = 0

def ReducedHamiltonMethodReadout.HasNegativeInitialDerivativeAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.initialActionDerivativeValue =
      -readout.initialMomentumValue + readout.initialDerivativeResidualValue ∧
    readout.initialDerivativeResidualValue = 0

def ReducedHamiltonMethodReadout.HasSignedEndpointDerivativesAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.HasPositiveFinalDerivativeAt ∧
    readout.HasNegativeInitialDerivativeAt

def ReducedHamiltonMethodReadout.HasCompleteMotionRecoveryAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.HasSignedEndpointDerivativesAt ∧
    0 < readout.requiredParameterCountValue ∧
      readout.completeParameterCountValue =
          readout.requiredParameterCountValue ∧
        readout.energyActionDerivativeValue =
            readout.elapsedTimeValue +
              readout.energyDerivativeResidualValue ∧
          readout.energyDerivativeResidualValue = 0 ∧
            readout.motionRecoveryResidualValue = 0

def ReducedHamiltonMethodReadout.HasCharacteristicEquationAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.characteristicEquationResidualValue = 0

def ReducedHamiltonMethodReadout.HasCompleteIntegralAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.HasCharacteristicEquationAt ∧
    0 < readout.requiredParameterCountValue ∧
      readout.completeParameterCountValue =
        readout.requiredParameterCountValue

def ReducedHamiltonMethodReadout.HasBinaryQuadratureAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.binaryBodyCountValue = 2 ∧
    readout.binaryQuadratureResidualValue = 0

def ReducedHamiltonMethodReadout.HasGeneralManyBodyResultAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  2 < readout.generalBodyCountValue ∧
    readout.generalSolvedBodyCountValue = readout.generalBodyCountValue

def ReducedHamiltonMethodReadout.HasTernaryIntegralRecoveryAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.ternaryBodyCountValue = 3 ∧
    readout.fullIntermediateIntegralCountValue = 9 ∧
      readout.fullFinalIntegralCountValue = 9 ∧
        readout.relativeIntermediateIntegralCountValue = 6 ∧
          readout.relativeFinalIntegralCountValue = 6 ∧
            readout.ternaryIntegralResidualValue = 0

def ReducedHamiltonMethodReadout.HasInvariantRelativeGeometryAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.HasTernaryIntegralRecoveryAt ∧
    readout.translationConstraintResidualValue = 0 ∧
      readout.rotationConstraintResidualValue = 0 ∧
        readout.invariantGeometryResidualValue = 0

def ReducedHamiltonMethodReadout.HasTenPairwiseDistancesAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.pairwiseDistanceCountValue = 10

def ReducedHamiltonMethodReadout.HasNineIndependentGeometryQuantitiesAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.HasTenPairwiseDistancesAt ∧
    readout.distanceConditionCountValue = 1 ∧
      readout.independentGeometryQuantityCountValue +
          readout.distanceConditionCountValue =
        readout.pairwiseDistanceCountValue ∧
        readout.independentGeometryQuantityCountValue = 9

def ReducedHamiltonMethodReadout.HasRelativeBinarySpecializationAt
    (readout : ReducedHamiltonMethodReadout) : Prop :=
  readout.HasBinaryQuadratureAt ∧
    readout.relativeBinarySpecializationResidualValue = 0

def completeReducedHamiltonMethodReadout : ReducedHamiltonMethodReadout where
  stationaryActionVariationValue := 0
  stationaryInitialDisplacementValue := 0
  stationaryFinalDisplacementValue := 0
  stationaryEnergyVariationValue := 0
  stationaryGeometricResidualValue := 0
  stationaryDynamicPossibilityResidualValue := 1
  varyingActionVariationValue := 5
  varyingFinalMomentumPairingValue := 4
  varyingInitialMomentumPairingValue := 1
  elapsedTimeValue := 2
  varyingEnergyVariationValue := 1
  varyingActionResidualValue := 0
  varyingDynamicPossibilityResidualValue := 0
  initialLivingForceValue := 3
  finalLivingForceValue := 3
  livingForceResidualValue := 0
  finalMomentumValue := 2
  initialMomentumValue := 3
  finalActionDerivativeValue := 2
  initialActionDerivativeValue := -3
  finalDerivativeResidualValue := 0
  initialDerivativeResidualValue := 0
  requiredParameterCountValue := 6
  completeParameterCountValue := 6
  energyActionDerivativeValue := 2
  energyDerivativeResidualValue := 0
  motionRecoveryResidualValue := 0
  characteristicEquationResidualValue := 0
  binaryBodyCountValue := 2
  binaryQuadratureResidualValue := 0
  generalBodyCountValue := 3
  generalSolvedBodyCountValue := 2
  ternaryBodyCountValue := 3
  fullIntermediateIntegralCountValue := 9
  fullFinalIntegralCountValue := 9
  relativeIntermediateIntegralCountValue := 6
  relativeFinalIntegralCountValue := 6
  ternaryIntegralResidualValue := 0
  translationConstraintResidualValue := 0
  rotationConstraintResidualValue := 0
  invariantGeometryResidualValue := 0
  pairwiseDistanceCountValue := 10
  distanceConditionCountValue := 1
  independentGeometryQuantityCountValue := 9
  relativeBinarySpecializationResidualValue := 0

def stationaryActionWithoutVaryingAction : ReducedHamiltonMethodReadout :=
  { completeReducedHamiltonMethodReadout with
    varyingActionResidualValue := 1
    varyingDynamicPossibilityResidualValue := 1 }

def varyingActionWithoutLivingForce : ReducedHamiltonMethodReadout :=
  { completeReducedHamiltonMethodReadout with
    finalLivingForceValue := 4
    livingForceResidualValue := 1 }

def finalDerivativeWithoutInitialDerivative : ReducedHamiltonMethodReadout :=
  { completeReducedHamiltonMethodReadout with
    initialActionDerivativeValue := 0
    initialDerivativeResidualValue := 3 }

def endpointDerivativesWithoutMotionRecovery : ReducedHamiltonMethodReadout :=
  { completeReducedHamiltonMethodReadout with
    completeParameterCountValue := 0
    energyDerivativeResidualValue := 1
    motionRecoveryResidualValue := 1 }

def characteristicEquationWithoutCompleteIntegral :
    ReducedHamiltonMethodReadout :=
  { completeReducedHamiltonMethodReadout with
    completeParameterCountValue := 0 }

def ternaryRecoveryWithoutInvariantGeometry : ReducedHamiltonMethodReadout :=
  { completeReducedHamiltonMethodReadout with
    translationConstraintResidualValue := 1
    rotationConstraintResidualValue := 1
    invariantGeometryResidualValue := 1 }

def tenDistancesWithoutCondition : ReducedHamiltonMethodReadout :=
  { completeReducedHamiltonMethodReadout with
    distanceConditionCountValue := 0
    independentGeometryQuantityCountValue := 10 }

def binaryCalculationWithoutRelativeSpecialization :
    ReducedHamiltonMethodReadout :=
  { completeReducedHamiltonMethodReadout with
    relativeBinarySpecializationResidualValue := 1 }

theorem complete_reduced_hamilton_method_readout_realizes_source_boundaries :
    ReducedHamiltonMethodReadout.HasStationaryActionAt
        completeReducedHamiltonMethodReadout ∧
      ReducedHamiltonMethodReadout.HasVaryingActionAt
          completeReducedHamiltonMethodReadout ∧
        ReducedHamiltonMethodReadout.HasMethodApplicabilityAt
            completeReducedHamiltonMethodReadout ∧
          ReducedHamiltonMethodReadout.HasSignedEndpointDerivativesAt
              completeReducedHamiltonMethodReadout ∧
            ReducedHamiltonMethodReadout.HasCompleteMotionRecoveryAt
                completeReducedHamiltonMethodReadout ∧
              ReducedHamiltonMethodReadout.HasCompleteIntegralAt
                  completeReducedHamiltonMethodReadout ∧
                ReducedHamiltonMethodReadout.HasBinaryQuadratureAt
                    completeReducedHamiltonMethodReadout ∧
                  ReducedHamiltonMethodReadout.HasTernaryIntegralRecoveryAt
                      completeReducedHamiltonMethodReadout ∧
                    ReducedHamiltonMethodReadout.HasInvariantRelativeGeometryAt
                        completeReducedHamiltonMethodReadout ∧
                      ReducedHamiltonMethodReadout.HasNineIndependentGeometryQuantitiesAt
                          completeReducedHamiltonMethodReadout ∧
                        ReducedHamiltonMethodReadout.HasRelativeBinarySpecializationAt
                          completeReducedHamiltonMethodReadout := by
  norm_num [ReducedHamiltonMethodReadout.HasStationaryActionAt,
    ReducedHamiltonMethodReadout.HasVaryingActionAt,
    ReducedHamiltonMethodReadout.HasMethodApplicabilityAt,
    ReducedHamiltonMethodReadout.HasLivingForceConservationAt,
    ReducedHamiltonMethodReadout.HasSignedEndpointDerivativesAt,
    ReducedHamiltonMethodReadout.HasPositiveFinalDerivativeAt,
    ReducedHamiltonMethodReadout.HasNegativeInitialDerivativeAt,
    ReducedHamiltonMethodReadout.HasCompleteMotionRecoveryAt,
    ReducedHamiltonMethodReadout.HasCompleteIntegralAt,
    ReducedHamiltonMethodReadout.HasCharacteristicEquationAt,
    ReducedHamiltonMethodReadout.HasBinaryQuadratureAt,
    ReducedHamiltonMethodReadout.HasTernaryIntegralRecoveryAt,
    ReducedHamiltonMethodReadout.HasInvariantRelativeGeometryAt,
    ReducedHamiltonMethodReadout.HasNineIndependentGeometryQuantitiesAt,
    ReducedHamiltonMethodReadout.HasTenPairwiseDistancesAt,
    ReducedHamiltonMethodReadout.HasRelativeBinarySpecializationAt,
    completeReducedHamiltonMethodReadout]
  exact (by norm_num : (5 : Real) = 3 + 2)

theorem stationary_action_does_not_supply_varying_action :
    ReducedHamiltonMethodReadout.HasStationaryActionAt
        stationaryActionWithoutVaryingAction ∧
      ¬ReducedHamiltonMethodReadout.HasVaryingActionAt
        stationaryActionWithoutVaryingAction := by
  norm_num [ReducedHamiltonMethodReadout.HasStationaryActionAt,
    ReducedHamiltonMethodReadout.HasVaryingActionAt,
    stationaryActionWithoutVaryingAction,
    completeReducedHamiltonMethodReadout]

theorem
    fixed_endpoint_stationary_variation_does_not_supply_dynamically_possible_endpoint_variation :
    ReducedHamiltonMethodReadout.HasStationaryActionAt
        stationaryActionWithoutVaryingAction ∧
      ¬ReducedHamiltonMethodReadout.HasDynamicallyPossibleEndpointVariationAt
          stationaryActionWithoutVaryingAction ∧
        ReducedHamiltonMethodReadout.HasDynamicallyPossibleEndpointVariationAt
          completeReducedHamiltonMethodReadout := by
  norm_num [ReducedHamiltonMethodReadout.HasStationaryActionAt,
    ReducedHamiltonMethodReadout.HasDynamicallyPossibleEndpointVariationAt,
    stationaryActionWithoutVaryingAction,
    completeReducedHamiltonMethodReadout]

theorem varying_action_without_living_force_does_not_supply_method_applicability :
    ReducedHamiltonMethodReadout.HasVaryingActionAt
        varyingActionWithoutLivingForce ∧
      ¬ReducedHamiltonMethodReadout.HasLivingForceConservationAt
          varyingActionWithoutLivingForce ∧
        ¬ReducedHamiltonMethodReadout.HasMethodApplicabilityAt
          varyingActionWithoutLivingForce := by
  norm_num [ReducedHamiltonMethodReadout.HasVaryingActionAt,
    ReducedHamiltonMethodReadout.HasLivingForceConservationAt,
    ReducedHamiltonMethodReadout.HasMethodApplicabilityAt,
    varyingActionWithoutLivingForce,
    completeReducedHamiltonMethodReadout]
  exact (by norm_num : (5 : Real) = 3 + 2)

theorem signed_endpoint_derivatives_do_not_supply_complete_motion_recovery :
    ReducedHamiltonMethodReadout.HasSignedEndpointDerivativesAt
        endpointDerivativesWithoutMotionRecovery ∧
      ¬ReducedHamiltonMethodReadout.HasCompleteMotionRecoveryAt
        endpointDerivativesWithoutMotionRecovery := by
  norm_num [ReducedHamiltonMethodReadout.HasSignedEndpointDerivativesAt,
    ReducedHamiltonMethodReadout.HasPositiveFinalDerivativeAt,
    ReducedHamiltonMethodReadout.HasNegativeInitialDerivativeAt,
    ReducedHamiltonMethodReadout.HasCompleteMotionRecoveryAt,
    endpointDerivativesWithoutMotionRecovery,
    completeReducedHamiltonMethodReadout]

theorem positive_final_derivative_does_not_supply_negative_initial_derivative :
    ReducedHamiltonMethodReadout.HasPositiveFinalDerivativeAt
        finalDerivativeWithoutInitialDerivative ∧
      ¬ReducedHamiltonMethodReadout.HasNegativeInitialDerivativeAt
        finalDerivativeWithoutInitialDerivative := by
  norm_num [ReducedHamiltonMethodReadout.HasPositiveFinalDerivativeAt,
    ReducedHamiltonMethodReadout.HasNegativeInitialDerivativeAt,
    finalDerivativeWithoutInitialDerivative,
    completeReducedHamiltonMethodReadout]

/--
A reduced one-particle, one-coordinate readout for Hamilton's displayed
endpoint characteristic equations (F) and (G). The inverse-mass-weighted
action derivatives retain the physical content of the two energy identities.
-/
structure ReducedEquationsFAndGModel where
  massValue : Real
  finalActionDerivativeValue : Real
  initialActionDerivativeValue : Real
  finalPotentialValue : Real
  initialPotentialValue : Real
  energyValue : Real

def retainsEquationF (model : ReducedEquationsFAndGModel) : Prop :=
  (1 / 2 : Real) *
      (model.finalActionDerivativeValue ^ 2 / model.massValue) =
    model.finalPotentialValue + model.energyValue

def retainsEquationG (model : ReducedEquationsFAndGModel) : Prop :=
  (1 / 2 : Real) *
      (model.initialActionDerivativeValue ^ 2 / model.massValue) =
    model.initialPotentialValue + model.energyValue

def hasNamedCharacteristicEquations
    (model : ReducedEquationsFAndGModel) : Prop :=
  0 < model.massValue ∧ retainsEquationF model

def retainsEquationsFAndG
    (model : ReducedEquationsFAndGModel) : Prop :=
  retainsEquationF model ∧ retainsEquationG model

def wrongEquationsFAndGModel : ReducedEquationsFAndGModel :=
  { massValue := 1
    finalActionDerivativeValue := 2
    initialActionDerivativeValue := 0
    finalPotentialValue := 2
    initialPotentialValue := 1
    energyValue := 0 }

/-- The final equation (F) and positive mass do not supply the independent
initial equation (G). -/
theorem named_characteristic_equations_do_not_supply_equations_F_and_G :
    hasNamedCharacteristicEquations wrongEquationsFAndGModel ∧
      ¬retainsEquationsFAndG wrongEquationsFAndGModel := by
  constructor
  · norm_num [hasNamedCharacteristicEquations, retainsEquationF,
      wrongEquationsFAndGModel]
    rfl
  · intro retained
    have initialEquation := retained.2
    norm_num [retainsEquationG, wrongEquationsFAndGModel] at initialEquation

theorem satisfying_a_characteristic_equation_does_not_supply_a_complete_integral :
    ReducedHamiltonMethodReadout.HasCharacteristicEquationAt
        characteristicEquationWithoutCompleteIntegral ∧
      ¬ReducedHamiltonMethodReadout.HasCompleteIntegralAt
        characteristicEquationWithoutCompleteIntegral := by
  norm_num [ReducedHamiltonMethodReadout.HasCharacteristicEquationAt,
    ReducedHamiltonMethodReadout.HasCompleteIntegralAt,
    characteristicEquationWithoutCompleteIntegral,
    completeReducedHamiltonMethodReadout]

theorem exact_correction_identity_does_not_justify_first_order_truncation :
    RelativeCorrectionFormulaReadout.ExactCorrectionRemainderAt
        RelativeCorrectionFormulaReadout.Countermodels.nonzeroHigherOrderRemainder ∧
      ¬RelativeCorrectionFormulaReadout.FirstOrderIsExactAt
        RelativeCorrectionFormulaReadout.Countermodels.nonzeroHigherOrderRemainder := by
  have formulas :=
    RelativeCorrectionFormulaReadout.Countermodels.equations_O5_and_P5_do_not_make_first_order_exact_without_remainder_control
  exact ⟨formulas.2.2.1, formulas.2.2.2⟩

theorem a_binary_quadrature_does_not_solve_the_general_many_body_problem :
    ReducedHamiltonMethodReadout.HasBinaryQuadratureAt
        completeReducedHamiltonMethodReadout ∧
      ¬ReducedHamiltonMethodReadout.HasGeneralManyBodyResultAt
        completeReducedHamiltonMethodReadout := by
  norm_num [ReducedHamiltonMethodReadout.HasBinaryQuadratureAt,
    ReducedHamiltonMethodReadout.HasGeneralManyBodyResultAt,
    completeReducedHamiltonMethodReadout]

theorem
    ternary_integral_recovery_does_not_supply_translation_rotation_reduction :
    ReducedHamiltonMethodReadout.HasTernaryIntegralRecoveryAt
        ternaryRecoveryWithoutInvariantGeometry ∧
      ¬ReducedHamiltonMethodReadout.HasInvariantRelativeGeometryAt
        ternaryRecoveryWithoutInvariantGeometry := by
  norm_num [ReducedHamiltonMethodReadout.HasTernaryIntegralRecoveryAt,
    ReducedHamiltonMethodReadout.HasInvariantRelativeGeometryAt,
    ternaryRecoveryWithoutInvariantGeometry,
    completeReducedHamiltonMethodReadout]

theorem
    ten_pairwise_distances_without_the_condition_do_not_supply_nine_independent_quantities :
    ReducedHamiltonMethodReadout.HasTenPairwiseDistancesAt
        tenDistancesWithoutCondition ∧
      ¬ReducedHamiltonMethodReadout.HasNineIndependentGeometryQuantitiesAt
        tenDistancesWithoutCondition := by
  norm_num [ReducedHamiltonMethodReadout.HasTenPairwiseDistancesAt,
    ReducedHamiltonMethodReadout.HasNineIndependentGeometryQuantitiesAt,
    tenDistancesWithoutCondition,
    completeReducedHamiltonMethodReadout]

theorem
    a_binary_calculation_does_not_supply_relative_system_specialization :
    ReducedHamiltonMethodReadout.HasBinaryQuadratureAt
        binaryCalculationWithoutRelativeSpecialization ∧
      ¬ReducedHamiltonMethodReadout.HasRelativeBinarySpecializationAt
        binaryCalculationWithoutRelativeSpecialization := by
  norm_num [ReducedHamiltonMethodReadout.HasBinaryQuadratureAt,
    ReducedHamiltonMethodReadout.HasRelativeBinarySpecializationAt,
    binaryCalculationWithoutRelativeSpecialization,
    completeReducedHamiltonMethodReadout]

end

end Countermodels

end PhysicsLogic.Papers.HamiltonGeneralMethod1834
