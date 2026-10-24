import PhysicsLogic.Philosophy.Covariance
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Paradigm.SpacetimeAndBackground
import Mathlib.Tactic

/-!
# Schwarzschild Master-Equation Reduction

Regge-Wheeler 1957 and Zerilli 1970 independently realize this narrow shared
inference for odd and even parity respectively. A selected linear perturbation
of the Schwarzschild vacuum background is decomposed into an angular parity
mode and put in canonical gauge. Paper-local coupled radial equations are then
converted, through a calculated master-variable transformation and the
tortoise coordinate, into a homogeneous Schrodinger-type equation with an
effective potential.

The parity routes remain distinct through the selected parity, coupled
equations, master variable, effective potential, master equation, and regime.
This module supplies neither the paper-local equations or transformations nor
a boundary analysis, stability proof, sourced-radiation solution, nonlinear
theorem, or completeness result.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Covariance
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.SpacetimeAndBackground

universe
  uSystem uMetric uPerturbation uParity uAngularMode uGauge uCoupledEquation
  uMasterVariable uCoordinate uPotential uMasterEquation uFrequency uRegime
  uDerivation uTheory uWorld

/-- The parity-resolved coupled perturbation system before master reduction. -/
structure SchwarzschildPerturbationMicrodescription
    (System : Type uSystem)
    (Metric : Type uMetric)
    (Perturbation : Type uPerturbation)
    (Parity : Type uParity)
    (AngularMode : Type uAngularMode)
    (Gauge : Type uGauge)
    (CoupledEquation : Type uCoupledEquation)
    (Regime : Type uRegime) where
  system : System
  backgroundMetric : Metric
  perturbation : Perturbation
  parity : Parity
  angularMode : AngularMode
  canonicalGauge : Gauge
  coupledEquations : CoupledEquation
  regime : Regime

/-- The transformed master-variable description of the same linear mode. -/
structure SchwarzschildMasterMacrodescription
    (System : Type uSystem)
    (MasterVariable : Type uMasterVariable)
    (Coordinate : Type uCoordinate)
    (Regime : Type uRegime) where
  system : System
  masterVariable : MasterVariable
  tortoiseCoordinate : Coordinate
  regime : Regime

/-- The potential and homogeneous wave equation exhibited after reduction. -/
structure SchwarzschildReducedWaveBehavior
    (Potential : Type uPotential)
    (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency) where
  effectivePotential : Potential
  masterEquation : MasterEquation
  frequency : Frequency

/--
The proof-free parity-resolved construction used to explain one selected
Schwarzschild master equation. It retains every selected physical object of
the reduction, but no setup, calculation, or scope proof.
-/
structure SchwarzschildMasterReductionConstraint
    (System : Type uSystem)
    (Metric : Type uMetric)
    (Perturbation : Type uPerturbation)
    (Parity : Type uParity)
    (AngularMode : Type uAngularMode)
    (Gauge : Type uGauge)
    (CoupledEquation : Type uCoupledEquation)
    (MasterVariable : Type uMasterVariable)
    (Coordinate : Type uCoordinate)
    (Potential : Type uPotential)
    (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency)
    (Regime : Type uRegime) where
  system : System
  backgroundMetric : Metric
  perturbation : Perturbation
  parity : Parity
  angularMode : AngularMode
  canonicalGauge : Gauge
  coupledEquations : CoupledEquation
  masterVariable : MasterVariable
  tortoiseCoordinate : Coordinate
  effectivePotential : Potential
  masterEquation : MasterEquation
  frequency : Frequency
  regime : Regime

/--
The situated output explained by the reduction: one parity-resolved
homogeneous master equation with its selected potential, frequency, and
explicitly retained no-stability scope.
-/
structure ScopedHomogeneousMasterEquationPhenomenon
    (System : Type uSystem)
    (Perturbation : Type uPerturbation)
    (Parity : Type uParity)
    (AngularMode : Type uAngularMode)
    (MasterVariable : Type uMasterVariable)
    (Coordinate : Type uCoordinate)
    (Potential : Type uPotential)
    (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency)
    (Regime : Type uRegime) where
  system : System
  perturbation : Perturbation
  parity : Parity
  angularMode : AngularMode
  masterVariable : MasterVariable
  tortoiseCoordinate : Coordinate
  effectivePotential : Potential
  masterEquation : MasterEquation
  frequency : Frequency
  regime : Regime

structure SchwarzschildMasterEquationModel
    (System : Type uSystem)
    (Metric : Type uMetric)
    (Perturbation : Type uPerturbation)
    (Parity : Type uParity)
    (AngularMode : Type uAngularMode)
    (Gauge : Type uGauge)
    (CoupledEquation : Type uCoupledEquation)
    (MasterVariable : Type uMasterVariable)
    (Coordinate : Type uCoordinate)
    (Potential : Type uPotential)
    (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency)
    (Regime : Type uRegime) where
  system : System
  backgroundMetric : Metric
  perturbation : Perturbation
  parity : Parity
  angularMode : AngularMode
  canonicalGauge : Gauge
  coupledEquations : CoupledEquation
  masterVariable : MasterVariable
  tortoiseCoordinate : Coordinate
  effectivePotential : Potential
  masterEquation : MasterEquation
  frequency : Frequency
  regime : Regime
  validity : ValidityContext System Regime
  systemSelectedAt : System -> Regime -> Prop
  schwarzschildVacuumBackgroundSelectedAt :
    Metric -> System -> Regime -> Prop
  linearPerturbationSelectedAt :
    Perturbation -> Metric -> System -> Regime -> Prop
  parityAngularModeSelectedAt :
    Perturbation -> Parity -> AngularMode -> System -> Regime -> Prop
  canonicalGaugeSelectedAt :
    Gauge -> Perturbation -> System -> Regime -> Prop
  coupledEquationSystemObtainedAt :
    CoupledEquation -> Perturbation -> Gauge -> System -> Regime -> Prop
  masterVariableTransformationCalculatedAt :
    MasterVariable -> CoupledEquation -> Perturbation -> System -> Regime ->
      Prop
  tortoiseCoordinateIntroducedAt :
    Coordinate -> Metric -> System -> Regime -> Prop
  effectivePotentialCalculatedAt :
    Potential -> MasterVariable -> Metric -> AngularMode -> System -> Regime ->
      Prop
  schrodingerMasterEquationDerivedAt :
    MasterEquation -> MasterVariable -> Coordinate -> Potential -> Frequency ->
      System -> Regime -> Prop
  homogeneousLinearScopeRetainedAt :
    MasterEquation -> Perturbation -> System -> Regime -> Prop
  stabilityConclusionNotSuppliedAt :
    MasterEquation -> Metric -> System -> Regime -> Prop

/--
A reduced value readout for the boundary between a calculated Schwarzschild
master equation and a growing-mode stability argument. The selected objects,
potential value and formula residual, nonzero master amplitude, homogeneous
residual, boundary-calculation count, outer-decay and inner-regularity
residuals, and admissible growing-mode count remain separate.
-/
structure SchwarzschildMasterStabilityBoundaryReadout
    (System : Type uSystem)
    (Metric : Type uMetric)
    (Perturbation : Type uPerturbation)
    (Parity : Type uParity)
    (AngularMode : Type uAngularMode)
    (MasterVariable : Type uMasterVariable)
    (Coordinate : Type uCoordinate)
    (Potential : Type uPotential)
    (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency)
    (Regime : Type uRegime) where
  system : System
  backgroundMetric : Metric
  perturbation : Perturbation
  parity : Parity
  angularMode : AngularMode
  masterVariable : MasterVariable
  tortoiseCoordinate : Coordinate
  effectivePotential : Potential
  masterEquation : MasterEquation
  frequency : Frequency
  regime : Regime
  effectivePotentialValue : Real
  potentialFormulaResidualValue : Real
  masterAmplitudeValue : Real
  homogeneousResidualValue : Real
  boundaryCalculationCount : Nat
  outerDecayResidualValue : Real
  innerRegularityResidualValue : Real
  admissibleGrowingModeCount : Nat

namespace SchwarzschildMasterStabilityBoundaryReadout

variable
  {System : Type uSystem} {Metric : Type uMetric}
  {Perturbation : Type uPerturbation} {Parity : Type uParity}
  {AngularMode : Type uAngularMode} {MasterVariable : Type uMasterVariable}
  {Coordinate : Type uCoordinate} {Potential : Type uPotential}
  {MasterEquation : Type uMasterEquation} {Frequency : Type uFrequency}
  {Regime : Type uRegime}

def HasCalculatedEffectivePotentialAt
    (readout :
      SchwarzschildMasterStabilityBoundaryReadout System Metric Perturbation
        Parity AngularMode MasterVariable Coordinate Potential MasterEquation
          Frequency Regime) : Prop :=
  0 < readout.effectivePotentialValue ∧
    readout.potentialFormulaResidualValue = 0

def HasHomogeneousMasterEquationAt
    (readout :
      SchwarzschildMasterStabilityBoundaryReadout System Metric Perturbation
        Parity AngularMode MasterVariable Coordinate Potential MasterEquation
          Frequency Regime) : Prop :=
  readout.HasCalculatedEffectivePotentialAt ∧
    readout.masterAmplitudeValue ≠ 0 ∧
      readout.homogeneousResidualValue = 0

def HasGrowingModeBoundaryExclusionAt
    (readout :
      SchwarzschildMasterStabilityBoundaryReadout System Metric Perturbation
        Parity AngularMode MasterVariable Coordinate Potential MasterEquation
          Frequency Regime) : Prop :=
  readout.HasHomogeneousMasterEquationAt ∧
    0 < readout.boundaryCalculationCount ∧
      readout.outerDecayResidualValue = 0 ∧
        readout.innerRegularityResidualValue ≠ 0 ∧
          readout.admissibleGrowingModeCount = 0

end SchwarzschildMasterStabilityBoundaryReadout

/--
Proof-free provenance source for one paper-local Schwarzschild master-equation
derivation. It stores the exact selected model and a typed derivation token,
but no proof that the derivation obtains and no reduced-equation output.
-/
structure SchwarzschildMasterDerivationSourceDescription
    (System : Type uSystem)
    (Metric : Type uMetric)
    (Perturbation : Type uPerturbation)
    (Parity : Type uParity)
    (AngularMode : Type uAngularMode)
    (Gauge : Type uGauge)
    (CoupledEquation : Type uCoupledEquation)
    (MasterVariable : Type uMasterVariable)
    (Coordinate : Type uCoordinate)
    (Potential : Type uPotential)
    (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime
  sourceDerivation : Derivation

/--
Source-sensitive explanation constraint for one parity-resolved master
reduction. It keeps the proof-free construction, one typed paper derivation,
and its proposition-valued realization relation, but no derived equation.
-/
structure SchwarzschildMasterExplanationSourceConstraint
    (System : Type uSystem)
    (Metric : Type uMetric)
    (Perturbation : Type uPerturbation)
    (Parity : Type uParity)
    (AngularMode : Type uAngularMode)
    (Gauge : Type uGauge)
    (CoupledEquation : Type uCoupledEquation)
    (MasterVariable : Type uMasterVariable)
    (Coordinate : Type uCoordinate)
    (Potential : Type uPotential)
    (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  reductionConstruction :
    SchwarzschildMasterReductionConstraint System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace SchwarzschildMasterEquationModel

variable
  {System : Type uSystem} {Metric : Type uMetric}
  {Perturbation : Type uPerturbation} {Parity : Type uParity}
  {AngularMode : Type uAngularMode} {Gauge : Type uGauge}
  {CoupledEquation : Type uCoupledEquation}
  {MasterVariable : Type uMasterVariable} {Coordinate : Type uCoordinate}
  {Potential : Type uPotential} {MasterEquation : Type uMasterEquation}
  {Frequency : Type uFrequency} {Regime : Type uRegime}

/--
The boundary readout describes the exact selected master-equation model and
retains its calculated potential, derived homogeneous equation, and explicit
no-stability scope. The value-level potential and equation residuals are
checked before any separate boundary-exclusion claim can be made.
-/
def MatchesMasterEquationModelAt
    (readout :
      SchwarzschildMasterStabilityBoundaryReadout System Metric Perturbation
        Parity AngularMode MasterVariable Coordinate Potential MasterEquation
          Frequency Regime)
    (model :
      SchwarzschildMasterEquationModel System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime) : Prop :=
  readout.system = model.system ∧
    readout.backgroundMetric = model.backgroundMetric ∧
      readout.perturbation = model.perturbation ∧
        readout.parity = model.parity ∧
          readout.angularMode = model.angularMode ∧
            readout.masterVariable = model.masterVariable ∧
              readout.tortoiseCoordinate = model.tortoiseCoordinate ∧
                readout.effectivePotential = model.effectivePotential ∧
                  readout.masterEquation = model.masterEquation ∧
                    readout.frequency = model.frequency ∧
                      readout.regime = model.regime ∧
                        model.effectivePotentialCalculatedAt
                            model.effectivePotential model.masterVariable
                              model.backgroundMetric model.angularMode
                                model.system model.regime ∧
                          model.schrodingerMasterEquationDerivedAt
                              model.masterEquation model.masterVariable
                                model.tortoiseCoordinate
                                  model.effectivePotential model.frequency
                                    model.system model.regime ∧
                            model.homogeneousLinearScopeRetainedAt
                                model.masterEquation model.perturbation
                                  model.system model.regime ∧
                              model.stabilityConclusionNotSuppliedAt
                                  model.masterEquation model.backgroundMetric
                                    model.system model.regime ∧
                                readout.HasHomogeneousMasterEquationAt

variable
  (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
    AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
      MasterEquation Frequency Regime)

/--
The model-native linear Schwarzschild perturbation setup. It retains the
valid background, selected parity-angular sector, and canonical gauge without
requiring equality to a context-selected record.
-/
def LinearModeSetup : Prop :=
  model.validity.validAt model.system model.regime ∧
    model.systemSelectedAt model.system model.regime ∧
      model.schwarzschildVacuumBackgroundSelectedAt
            model.backgroundMetric model.system model.regime ∧
          model.linearPerturbationSelectedAt
              model.perturbation model.backgroundMetric model.system
                model.regime ∧
            model.parityAngularModeSelectedAt
                model.perturbation model.parity model.angularMode model.system
                  model.regime ∧
              model.canonicalGaugeSelectedAt
                model.canonicalGauge model.perturbation model.system
                  model.regime

/-- The model-native calculation of the coupled radial equation system. -/
def CoupledEquationCalculation : Prop :=
  model.LinearModeSetup ->
    model.coupledEquationSystemObtainedAt
      model.coupledEquations model.perturbation model.canonicalGauge
        model.system model.regime

/--
The model-native master-variable and tortoise-coordinate calculation. Both
outputs remain explicit because neither is supplied merely by the coupled
equations.
-/
def MasterTransformationCalculation : Prop :=
  model.LinearModeSetup ->
    model.coupledEquationSystemObtainedAt
        model.coupledEquations model.perturbation model.canonicalGauge
          model.system model.regime ->
      model.masterVariableTransformationCalculatedAt
          model.masterVariable model.coupledEquations model.perturbation
            model.system model.regime ∧
        model.tortoiseCoordinateIntroducedAt
          model.tortoiseCoordinate model.backgroundMetric model.system
            model.regime

/--
The model-native effective-potential calculation and homogeneous master
equation derivation.
-/
def EffectivePotentialCalculation : Prop :=
  model.LinearModeSetup ->
    model.masterVariableTransformationCalculatedAt
        model.masterVariable model.coupledEquations model.perturbation
          model.system model.regime ->
      model.tortoiseCoordinateIntroducedAt
          model.tortoiseCoordinate model.backgroundMetric model.system
            model.regime ->
        model.effectivePotentialCalculatedAt
            model.effectivePotential model.masterVariable
              model.backgroundMetric model.angularMode model.system
                model.regime ∧
          model.schrodingerMasterEquationDerivedAt
            model.masterEquation model.masterVariable model.tortoiseCoordinate
              model.effectivePotential model.frequency model.system
                model.regime

/--
The model-native scope assessment. The homogeneous linear equation is retained
without upgrading it to a stability theorem.
-/
def ScopeAssessment : Prop :=
  model.LinearModeSetup ->
    model.homogeneousLinearScopeRetainedAt
        model.masterEquation model.perturbation model.system model.regime ∧
      model.stabilityConclusionNotSuppliedAt
        model.masterEquation model.backgroundMetric model.system model.regime

/--
Direct physical content of one completed Schwarzschild master-equation
reduction. Unlike exact selected-record semantics, this endpoint drops model
equality while retaining the actual setup and every calculated or scoped
output at one model. The implication-valued calculation contracts are consumed
before this endpoint and are not stored as reusable proof payload.
-/
def NonvacuousSchwarzschildMasterEquationReductionAt : Prop :=
  model.LinearModeSetup ∧
    model.coupledEquationSystemObtainedAt
        model.coupledEquations model.perturbation model.canonicalGauge
          model.system model.regime ∧
      model.masterVariableTransformationCalculatedAt
          model.masterVariable model.coupledEquations
            model.perturbation model.system model.regime ∧
        model.tortoiseCoordinateIntroducedAt
            model.tortoiseCoordinate model.backgroundMetric
              model.system model.regime ∧
          model.effectivePotentialCalculatedAt
              model.effectivePotential model.masterVariable
                model.backgroundMetric model.angularMode model.system
                  model.regime ∧
            model.schrodingerMasterEquationDerivedAt
                model.masterEquation model.masterVariable
                  model.tortoiseCoordinate model.effectivePotential
                    model.frequency model.system model.regime ∧
              model.homogeneousLinearScopeRetainedAt
                  model.masterEquation model.perturbation model.system
                    model.regime ∧
                model.stabilityConclusionNotSuppliedAt
                  model.masterEquation model.backgroundMetric
                    model.system model.regime

/-- The selected coupled perturbation system before master transformation. -/
def selectedPerturbationMicrodescription :
    SchwarzschildPerturbationMicrodescription
      System Metric Perturbation Parity AngularMode Gauge CoupledEquation
        Regime where
  system := model.system
  backgroundMetric := model.backgroundMetric
  perturbation := model.perturbation
  parity := model.parity
  angularMode := model.angularMode
  canonicalGauge := model.canonicalGauge
  coupledEquations := model.coupledEquations
  regime := model.regime

/-- The selected master variable and tortoise-coordinate description. -/
def selectedMasterMacrodescription :
    SchwarzschildMasterMacrodescription
      System MasterVariable Coordinate Regime where
  system := model.system
  masterVariable := model.masterVariable
  tortoiseCoordinate := model.tortoiseCoordinate
  regime := model.regime

/-- The selected effective potential and homogeneous master dynamics. -/
def selectedReducedWaveBehavior :
    SchwarzschildReducedWaveBehavior Potential MasterEquation Frequency where
  effectivePotential := model.effectivePotential
  masterEquation := model.masterEquation
  frequency := model.frequency

/-- The selected proof-free perturbation-to-master construction. -/
def selectedSchwarzschildMasterReductionConstraint :
    SchwarzschildMasterReductionConstraint System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime where
  system := model.system
  backgroundMetric := model.backgroundMetric
  perturbation := model.perturbation
  parity := model.parity
  angularMode := model.angularMode
  canonicalGauge := model.canonicalGauge
  coupledEquations := model.coupledEquations
  masterVariable := model.masterVariable
  tortoiseCoordinate := model.tortoiseCoordinate
  effectivePotential := model.effectivePotential
  masterEquation := model.masterEquation
  frequency := model.frequency
  regime := model.regime

/-- The selected scoped homogeneous master-equation phenomenon. -/
def selectedScopedHomogeneousMasterEquationPhenomenon :
    ScopedHomogeneousMasterEquationPhenomenon System Perturbation Parity
      AngularMode MasterVariable Coordinate Potential MasterEquation Frequency
        Regime where
  system := model.system
  perturbation := model.perturbation
  parity := model.parity
  angularMode := model.angularMode
  masterVariable := model.masterVariable
  tortoiseCoordinate := model.tortoiseCoordinate
  effectivePotential := model.effectivePotential
  masterEquation := model.masterEquation
  frequency := model.frequency
  regime := model.regime

/--
The selected output phenomenon keeps the derived homogeneous equation and
explicit linear/no-stability scope, but omits the route that explains it.
-/
def ScopedHomogeneousMasterEquationPhenomenonAt : Prop :=
  model.schrodingerMasterEquationDerivedAt
      model.masterEquation model.masterVariable model.tortoiseCoordinate
        model.effectivePotential model.frequency model.system model.regime ∧
    model.homogeneousLinearScopeRetainedAt
      model.masterEquation model.perturbation model.system model.regime ∧
      model.stabilityConclusionNotSuppliedAt
        model.masterEquation model.backgroundMetric model.system model.regime

/-- The selected construction plus one typed paper derivation relation. -/
def selectedSchwarzschildMasterExplanationSourceConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    SchwarzschildMasterExplanationSourceConstraint System Metric Perturbation
      Parity AngularMode Gauge CoupledEquation MasterVariable Coordinate
        Potential MasterEquation Frequency Regime Derivation where
  reductionConstruction := model.selectedSchwarzschildMasterReductionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- Exact selected master-equation model and typed paper-local derivation. -/
def selectedSchwarzschildMasterDerivationSourceDescription
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation) :
    SchwarzschildMasterDerivationSourceDescription
      System Metric Perturbation Parity AngularMode Gauge CoupledEquation
        MasterVariable Coordinate Potential MasterEquation Frequency Regime
          Derivation where
  model := model
  sourceDerivation := sourceDerivation

/--
Derivational-reduction semantics for the exact linear master-equation stage.
The micro side carries the selected perturbation problem, micro support carries
the actual equation and transformation outputs, and macro exhibition carries
the homogeneous master equation. Stability is not part of the exhibited
behavior.
-/
def toDerivationalReductionContext :
    RealizationContext
      (SchwarzschildPerturbationMicrodescription
        System Metric Perturbation Parity AngularMode Gauge CoupledEquation
          Regime)
      (SchwarzschildMasterMacrodescription
        System MasterVariable Coordinate Regime)
      (SchwarzschildReducedWaveBehavior
        Potential MasterEquation Frequency) where
  realizes := fun micro macroDescription =>
    micro = model.selectedPerturbationMicrodescription ∧
      macroDescription = model.selectedMasterMacrodescription ∧
        model.LinearModeSetup
  microSupports := fun micro behavior =>
    micro = model.selectedPerturbationMicrodescription ∧
      behavior = model.selectedReducedWaveBehavior ∧
        model.coupledEquationSystemObtainedAt
            model.coupledEquations model.perturbation model.canonicalGauge
              model.system model.regime ∧
          model.masterVariableTransformationCalculatedAt
              model.masterVariable model.coupledEquations model.perturbation
                model.system model.regime ∧
            model.tortoiseCoordinateIntroducedAt
                model.tortoiseCoordinate model.backgroundMetric model.system
                  model.regime ∧
              model.effectivePotentialCalculatedAt
                model.effectivePotential model.masterVariable
                  model.backgroundMetric model.angularMode model.system
                    model.regime
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedMasterMacrodescription ∧
      behavior = model.selectedReducedWaveBehavior ∧
        model.schrodingerMasterEquationDerivedAt
            model.masterEquation model.masterVariable model.tortoiseCoordinate
              model.effectivePotential model.frequency model.system
                model.regime ∧
          model.homogeneousLinearScopeRetainedAt
            model.masterEquation model.perturbation model.system model.regime

/--
One actual exact master-equation reduction, together with its explicit
withholding of a stability conclusion.
-/
def DirectSchwarzschildMasterDerivationalReductionAt : Prop :=
  model.toDerivationalReductionContext.DerivationBridge ∧
    model.toDerivationalReductionContext.realizes
        model.selectedPerturbationMicrodescription
          model.selectedMasterMacrodescription ∧
      model.toDerivationalReductionContext.microSupports
          model.selectedPerturbationMicrodescription
            model.selectedReducedWaveBehavior ∧
        model.toDerivationalReductionContext.macroExhibits
            model.selectedMasterMacrodescription
              model.selectedReducedWaveBehavior ∧
          model.stabilityConclusionNotSuppliedAt
            model.masterEquation model.backgroundMetric model.system
              model.regime

/-!
The provenance-sensitive projection retains the same transformed master
description and reduced-wave behavior, but replaces the parity-resolved
microdescription by the exact selected model plus one typed paper derivation.
Source support requires that derivation to obtain as well as every ordinary
coupled-system, transformation, coordinate, and potential output. Equal
master-equation endpoints therefore do not identify odd and even derivations.
-/
def toSourceSensitiveDerivationalReductionContext
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (SchwarzschildMasterDerivationSourceDescription
        System Metric Perturbation Parity AngularMode Gauge CoupledEquation
          MasterVariable Coordinate Potential MasterEquation Frequency Regime
            Derivation)
      (SchwarzschildMasterMacrodescription
        System MasterVariable Coordinate Regime)
      (SchwarzschildReducedWaveBehavior
        Potential MasterEquation Frequency) where
  realizes := fun source macroDescription =>
    source =
        model.selectedSchwarzschildMasterDerivationSourceDescription
          sourceDerivation ∧
      macroDescription = model.selectedMasterMacrodescription ∧
        model.LinearModeSetup
  microSupports := fun source behavior =>
    source =
        model.selectedSchwarzschildMasterDerivationSourceDescription
          sourceDerivation ∧
      behavior = model.selectedReducedWaveBehavior ∧
        derivationObtains sourceDerivation ∧
          model.coupledEquationSystemObtainedAt
              model.coupledEquations model.perturbation model.canonicalGauge
                model.system model.regime ∧
            model.masterVariableTransformationCalculatedAt
                model.masterVariable model.coupledEquations model.perturbation
                  model.system model.regime ∧
              model.tortoiseCoordinateIntroducedAt
                  model.tortoiseCoordinate model.backgroundMetric model.system
                    model.regime ∧
                model.effectivePotentialCalculatedAt
                  model.effectivePotential model.masterVariable
                    model.backgroundMetric model.angularMode model.system
                      model.regime
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedMasterMacrodescription ∧
      behavior = model.selectedReducedWaveBehavior ∧
        model.schrodingerMasterEquationDerivedAt
            model.masterEquation model.masterVariable model.tortoiseCoordinate
              model.effectivePotential model.frequency model.system
                model.regime ∧
          model.homogeneousLinearScopeRetainedAt
            model.masterEquation model.perturbation model.system model.regime

/-- One source-sensitive Schwarzschild master-equation reduction. -/
def DirectSourceSchwarzschildMasterDerivationalReductionAt
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let sourceContext :=
    model.toSourceSensitiveDerivationalReductionContext
      sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedSchwarzschildMasterDerivationSourceDescription
          sourceDerivation)
        model.selectedMasterMacrodescription ∧
      sourceContext.microSupports
          (model.selectedSchwarzschildMasterDerivationSourceDescription
            sourceDerivation)
          model.selectedReducedWaveBehavior ∧
        sourceContext.macroExhibits
            model.selectedMasterMacrodescription
              model.selectedReducedWaveBehavior ∧
          model.stabilityConclusionNotSuppliedAt
            model.masterEquation model.backgroundMetric model.system
              model.regime

theorem nonvacuous_master_equation_reduction_realizes_derivational_reduction
    (result : model.NonvacuousSchwarzschildMasterEquationReductionAt) :
    model.DirectSchwarzschildMasterDerivationalReductionAt := by
  rcases result with
    ⟨setup, coupled, transformation, coordinate, potential, equation,
      linearScope, noStability⟩
  refine ⟨?_, ?_, ?_, ?_, noStability⟩
  · intro micro macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, equation, linearScope⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, coupled, transformation, coordinate, potential⟩
  · exact ⟨rfl, rfl, equation, linearScope⟩

end SchwarzschildMasterEquationModel

structure SchwarzschildMasterEquationTheory
    (Theory : Type uTheory)
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (AngularMode : Type uAngularMode) (Gauge : Type uGauge)
    (CoupledEquation : Type uCoupledEquation)
    (MasterVariable : Type uMasterVariable) (Coordinate : Type uCoordinate)
    (Potential : Type uPotential) (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency) (Regime : Type uRegime) where
  theory : Theory
  model :
    SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime

structure SchwarzschildMasterEquationWorld
    (World : Type uWorld)
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (AngularMode : Type uAngularMode) (Gauge : Type uGauge)
    (CoupledEquation : Type uCoupledEquation)
    (MasterVariable : Type uMasterVariable) (Coordinate : Type uCoordinate)
    (Potential : Type uPotential) (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency) (Regime : Type uRegime) where
  world : World
  model :
    SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime

inductive SchwarzschildMasterEquationClaim where
  | selectedMasterSemantics
  | selectedLinearModeSetup
  | validRegime
  | selectedSystem
  | selectedVacuumBackground
  | selectedLinearPerturbation
  | selectedParityMode
  | selectedCanonicalGauge
  | obtainedCoupledEquations
  | calculatedMasterTransformation
  | introducedTortoiseCoordinate
  | calculatedEffectivePotential
  | derivedMasterEquation
  | retainedHomogeneousLinearScope
  | retainedNoStabilityConclusion
  | routeApplicable
  | establishedMasterReduction
  | nonvacuousMasterReduction
deriving DecidableEq, Repr

structure SchwarzschildMasterEquationInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (AngularMode : Type uAngularMode) (Gauge : Type uGauge)
    (CoupledEquation : Type uCoupledEquation)
    (MasterVariable : Type uMasterVariable) (Coordinate : Type uCoordinate)
    (Potential : Type uPotential) (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency) (Regime : Type uRegime) where
  theoryUsesMasterEquationModel :
    Theory ->
      SchwarzschildMasterEquationModel System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime -> Prop
  masterEquationModelRepresentsWorld :
    SchwarzschildMasterEquationModel System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime -> World -> Prop
  theoryClaim :
    Theory ->
      SchwarzschildMasterEquationModel System Metric Perturbation Parity
          AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
            MasterEquation Frequency Regime ->
        SchwarzschildMasterEquationClaim -> Prop
  physicalClaim :
    World ->
      SchwarzschildMasterEquationModel System Metric Perturbation Parity
          AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
            MasterEquation Frequency Regime ->
        SchwarzschildMasterEquationClaim -> Prop

structure SchwarzschildMasterEquationContext
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (AngularMode : Type uAngularMode) (Gauge : Type uGauge)
    (CoupledEquation : Type uCoupledEquation)
    (MasterVariable : Type uMasterVariable) (Coordinate : Type uCoordinate)
    (Potential : Type uPotential) (MasterEquation : Type uMasterEquation)
    (Frequency : Type uFrequency) (Regime : Type uRegime) where
  selectedSystem : System
  selectedBackgroundMetric : Metric
  selectedPerturbation : Perturbation
  selectedParity : Parity
  selectedAngularMode : AngularMode
  selectedCanonicalGauge : Gauge
  selectedCoupledEquations : CoupledEquation
  selectedMasterVariable : MasterVariable
  selectedTortoiseCoordinate : Coordinate
  selectedEffectivePotential : Potential
  selectedMasterEquation : MasterEquation
  selectedFrequency : Frequency
  selectedRegime : Regime
  validity : ValidityContext System Regime
  systemSelectedAt : System -> Regime -> Prop
  schwarzschildVacuumBackgroundSelectedAt :
    Metric -> System -> Regime -> Prop
  linearPerturbationSelectedAt :
    Perturbation -> Metric -> System -> Regime -> Prop
  parityAngularModeSelectedAt :
    Perturbation -> Parity -> AngularMode -> System -> Regime -> Prop
  canonicalGaugeSelectedAt :
    Gauge -> Perturbation -> System -> Regime -> Prop
  coupledEquationSystemObtainedAt :
    CoupledEquation -> Perturbation -> Gauge -> System -> Regime -> Prop
  masterVariableTransformationCalculatedAt :
    MasterVariable -> CoupledEquation -> Perturbation -> System -> Regime ->
      Prop
  tortoiseCoordinateIntroducedAt :
    Coordinate -> Metric -> System -> Regime -> Prop
  effectivePotentialCalculatedAt :
    Potential -> MasterVariable -> Metric -> AngularMode -> System -> Regime ->
      Prop
  schrodingerMasterEquationDerivedAt :
    MasterEquation -> MasterVariable -> Coordinate -> Potential -> Frequency ->
      System -> Regime -> Prop
  homogeneousLinearScopeRetainedAt :
    MasterEquation -> Perturbation -> System -> Regime -> Prop
  stabilityConclusionNotSuppliedAt :
    MasterEquation -> Metric -> System -> Regime -> Prop

namespace SchwarzschildMasterEquationContext

variable
  {System : Type uSystem} {Metric : Type uMetric}
  {Perturbation : Type uPerturbation} {Parity : Type uParity}
  {AngularMode : Type uAngularMode} {Gauge : Type uGauge}
  {CoupledEquation : Type uCoupledEquation}
  {MasterVariable : Type uMasterVariable} {Coordinate : Type uCoordinate}
  {Potential : Type uPotential} {MasterEquation : Type uMasterEquation}
  {Frequency : Type uFrequency} {Regime : Type uRegime}
  (context : SchwarzschildMasterEquationContext System Metric Perturbation
    Parity AngularMode Gauge CoupledEquation MasterVariable Coordinate
      Potential MasterEquation Frequency Regime)

def modelAt
    (system : System) (backgroundMetric : Metric)
    (perturbation : Perturbation) (parity : Parity)
    (angularMode : AngularMode) (canonicalGauge : Gauge)
    (coupledEquations : CoupledEquation) (masterVariable : MasterVariable)
    (tortoiseCoordinate : Coordinate) (effectivePotential : Potential)
    (masterEquation : MasterEquation) (frequency : Frequency)
    (regime : Regime) :
    SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime where
  system := system
  backgroundMetric := backgroundMetric
  perturbation := perturbation
  parity := parity
  angularMode := angularMode
  canonicalGauge := canonicalGauge
  coupledEquations := coupledEquations
  masterVariable := masterVariable
  tortoiseCoordinate := tortoiseCoordinate
  effectivePotential := effectivePotential
  masterEquation := masterEquation
  frequency := frequency
  regime := regime
  validity := context.validity
  systemSelectedAt := context.systemSelectedAt
  schwarzschildVacuumBackgroundSelectedAt :=
    context.schwarzschildVacuumBackgroundSelectedAt
  linearPerturbationSelectedAt := context.linearPerturbationSelectedAt
  parityAngularModeSelectedAt := context.parityAngularModeSelectedAt
  canonicalGaugeSelectedAt := context.canonicalGaugeSelectedAt
  coupledEquationSystemObtainedAt := context.coupledEquationSystemObtainedAt
  masterVariableTransformationCalculatedAt :=
    context.masterVariableTransformationCalculatedAt
  tortoiseCoordinateIntroducedAt := context.tortoiseCoordinateIntroducedAt
  effectivePotentialCalculatedAt := context.effectivePotentialCalculatedAt
  schrodingerMasterEquationDerivedAt :=
    context.schrodingerMasterEquationDerivedAt
  homogeneousLinearScopeRetainedAt :=
    context.homogeneousLinearScopeRetainedAt
  stabilityConclusionNotSuppliedAt :=
    context.stabilityConclusionNotSuppliedAt

/--
The unique master-equation model fixed by the context's thirteen selected
physical values and thirteen route-defining relation families.
-/
def selectedModel :
    SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime :=
  context.modelAt context.selectedSystem context.selectedBackgroundMetric
    context.selectedPerturbation context.selectedParity
      context.selectedAngularMode context.selectedCanonicalGauge
        context.selectedCoupledEquations context.selectedMasterVariable
          context.selectedTortoiseCoordinate context.selectedEffectivePotential
            context.selectedMasterEquation context.selectedFrequency
              context.selectedRegime

/--
Exact shared semantics requires the supplied model to be the unique model
selected by the context, rather than one reconstructed from its own indices.
-/
def SelectedMasterEquationSemanticsAt
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  model = context.selectedModel

def LinearModeSetupAt
    (_context : SchwarzschildMasterEquationContext System Metric Perturbation
      Parity AngularMode Gauge CoupledEquation MasterVariable Coordinate
        Potential MasterEquation Frequency Regime)
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  model.LinearModeSetup

/--
The exact selected model together with its physical linear-mode setup. This is
the strongest premise admitted by the theory/world grounding bridge: it fixes
the Schwarzschild background, perturbative regime, parity mode, and gauge, but
does not assume any radial equation, master transformation, potential, or
master-equation output.
-/
def SelectedLinearModeSetupAt
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  context.SelectedMasterEquationSemanticsAt model ∧
    context.LinearModeSetupAt model

def CoupledEquationCalculationAt
    (_context : SchwarzschildMasterEquationContext System Metric Perturbation
      Parity AngularMode Gauge CoupledEquation MasterVariable Coordinate
        Potential MasterEquation Frequency Regime)
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  model.CoupledEquationCalculation

def MasterTransformationCalculationAt
    (_context : SchwarzschildMasterEquationContext System Metric Perturbation
      Parity AngularMode Gauge CoupledEquation MasterVariable Coordinate
        Potential MasterEquation Frequency Regime)
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  model.MasterTransformationCalculation

def EffectivePotentialCalculationAt
    (_context : SchwarzschildMasterEquationContext System Metric Perturbation
      Parity AngularMode Gauge CoupledEquation MasterVariable Coordinate
        Potential MasterEquation Frequency Regime)
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  model.EffectivePotentialCalculation

def ScopeAssessmentAt
    (_context : SchwarzschildMasterEquationContext System Metric Perturbation
      Parity AngularMode Gauge CoupledEquation MasterVariable Coordinate
        Potential MasterEquation Frequency Regime)
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  model.ScopeAssessment

def SchwarzschildMasterEquationRouteApplicableAt
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  context.SelectedMasterEquationSemanticsAt model ∧
    context.LinearModeSetupAt model ∧
      context.CoupledEquationCalculationAt model ∧
        context.MasterTransformationCalculationAt model ∧
          context.EffectivePotentialCalculationAt model ∧
            context.ScopeAssessmentAt model

def EstablishedSchwarzschildMasterEquationReductionAt
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  context.SelectedMasterEquationSemanticsAt model ∧
    model.NonvacuousSchwarzschildMasterEquationReductionAt

/--
Ordinary structural semantics for one selected parity-resolved master
reduction. Satisfaction requires the complete raw route; the explained
phenomenon retains only the derived homogeneous equation and its scope.
-/
def toStructuralExplanationContext
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) :
    StructuralExplanationContext
      (SchwarzschildMasterEquationModel System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
      (SchwarzschildMasterReductionConstraint System Metric Perturbation
        Parity AngularMode Gauge CoupledEquation MasterVariable Coordinate
          Potential MasterEquation Frequency Regime)
      (ScopedHomogeneousMasterEquationPhenomenon System Perturbation Parity
        AngularMode MasterVariable Coordinate Potential MasterEquation
          Frequency Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedSchwarzschildMasterReductionConstraint ∧
        regime = model.regime ∧
          context.SchwarzschildMasterEquationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedScopedHomogeneousMasterEquationPhenomenon ∧
        regime = model.regime ∧
          candidate.ScopedHomogeneousMasterEquationPhenomenonAt

/-- Ordinary structural explanation of one selected master reduction. -/
def DirectStructuralSchwarzschildMasterEquationExplanationAt
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedScopedHomogeneousMasterEquationPhenomenon model.regime

/--
Source-sensitive structural semantics for one selected parity-resolved master
reduction. The source constraint adds one typed paper derivation and its
realization relation without storing an established endpoint or reduction.
-/
def toSourceStructuralExplanationContext
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (SchwarzschildMasterEquationModel System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
      (SchwarzschildMasterExplanationSourceConstraint System Metric
        Perturbation Parity AngularMode Gauge CoupledEquation MasterVariable
          Coordinate Potential MasterEquation Frequency Regime Derivation)
      (ScopedHomogeneousMasterEquationPhenomenon System Perturbation Parity
        AngularMode MasterVariable Coordinate Potential MasterEquation
          Frequency Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedSchwarzschildMasterExplanationSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.SchwarzschildMasterEquationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedScopedHomogeneousMasterEquationPhenomenon ∧
        regime = model.regime ∧
          candidate.ScopedHomogeneousMasterEquationPhenomenonAt

/-- Source-sensitive structural explanation of one selected master reduction. -/
def DirectSourceStructuralSchwarzschildMasterEquationExplanationAt
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedScopedHomogeneousMasterEquationPhenomenon model.regime

def SharedClaimHoldsAt
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) :
    SchwarzschildMasterEquationClaim -> Prop
  | .selectedMasterSemantics =>
      context.SelectedMasterEquationSemanticsAt model
  | .selectedLinearModeSetup => context.LinearModeSetupAt model
  | .validRegime => model.validity.validAt model.system model.regime
  | .selectedSystem => model.systemSelectedAt model.system model.regime
  | .selectedVacuumBackground =>
      model.schwarzschildVacuumBackgroundSelectedAt
        model.backgroundMetric model.system model.regime
  | .selectedLinearPerturbation =>
      model.linearPerturbationSelectedAt
        model.perturbation model.backgroundMetric model.system model.regime
  | .selectedParityMode =>
      model.parityAngularModeSelectedAt
        model.perturbation model.parity model.angularMode model.system
          model.regime
  | .selectedCanonicalGauge =>
      model.canonicalGaugeSelectedAt
        model.canonicalGauge model.perturbation model.system model.regime
  | .obtainedCoupledEquations =>
      model.coupledEquationSystemObtainedAt
        model.coupledEquations model.perturbation model.canonicalGauge
          model.system model.regime
  | .calculatedMasterTransformation =>
      model.masterVariableTransformationCalculatedAt
        model.masterVariable model.coupledEquations model.perturbation
          model.system model.regime
  | .introducedTortoiseCoordinate =>
      model.tortoiseCoordinateIntroducedAt
        model.tortoiseCoordinate model.backgroundMetric model.system
          model.regime
  | .calculatedEffectivePotential =>
      model.effectivePotentialCalculatedAt
        model.effectivePotential model.masterVariable model.backgroundMetric
          model.angularMode model.system model.regime
  | .derivedMasterEquation =>
      model.schrodingerMasterEquationDerivedAt
        model.masterEquation model.masterVariable model.tortoiseCoordinate
          model.effectivePotential model.frequency model.system model.regime
  | .retainedHomogeneousLinearScope =>
      model.homogeneousLinearScopeRetainedAt
        model.masterEquation model.perturbation model.system model.regime
  | .retainedNoStabilityConclusion =>
      model.stabilityConclusionNotSuppliedAt
        model.masterEquation model.backgroundMetric model.system model.regime
  | .routeApplicable =>
      context.SchwarzschildMasterEquationRouteApplicableAt model
  | .establishedMasterReduction =>
      context.EstablishedSchwarzschildMasterEquationReductionAt model
  | .nonvacuousMasterReduction =>
      model.NonvacuousSchwarzschildMasterEquationReductionAt

def masterEquationTheoryAt
    {Theory : Type uTheory} (theory : Theory)
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) :
    SchwarzschildMasterEquationTheory Theory System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime :=
  ⟨theory, model⟩

def masterEquationWorldAt
    {World : Type uWorld} (world : World)
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) :
    SchwarzschildMasterEquationWorld World System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildMasterEquationInterpretation Theory World
      System Metric Perturbation Parity AngularMode Gauge CoupledEquation
        MasterVariable Coordinate Potential MasterEquation Frequency Regime) :
    TheoryModelContext
      (SchwarzschildMasterEquationWorld World System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
      (SchwarzschildMasterEquationTheory Theory System Metric Perturbation
        Parity AngularMode Gauge CoupledEquation MasterVariable Coordinate
          Potential MasterEquation Frequency Regime)
      (SchwarzschildMasterEquationModel System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
      SchwarzschildMasterEquationClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedLinearModeSetupAt model ∧
        interpretation.theoryUsesMasterEquationModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedLinearModeSetupAt model ∧
        interpretation.masterEquationModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesMasterEquationModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.masterEquationModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildMasterEquationInterpretation Theory World
      System Metric Perturbation Parity AngularMode Gauge CoupledEquation
        MasterVariable Coordinate Potential MasterEquation Frequency Regime)
    (theory : Theory) (world : World)
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  let theoryUse := masterEquationTheoryAt theory model
  let representedWorld := masterEquationWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedSchwarzschildMasterEquationReductionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildMasterEquationInterpretation Theory World
      System Metric Perturbation Parity AngularMode Gauge CoupledEquation
        MasterVariable Coordinate Potential MasterEquation Frequency Regime)
    (theory : Theory) (world : World)
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime) : Prop :=
  context.EstablishedSchwarzschildMasterEquationReductionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_master_equation_route_applicable
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (selected : context.SelectedMasterEquationSemanticsAt model)
    (setup : context.LinearModeSetupAt model)
    (coupled : context.CoupledEquationCalculationAt model)
    (transformation : context.MasterTransformationCalculationAt model)
    (potential : context.EffectivePotentialCalculationAt model)
    (scope : context.ScopeAssessmentAt model) :
    context.SchwarzschildMasterEquationRouteApplicableAt model :=
  ⟨selected, setup, coupled, transformation, potential, scope⟩

theorem applicable_route_establishes_schwarzschild_master_equation_reduction
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (applicable :
      context.SchwarzschildMasterEquationRouteApplicableAt model) :
    context.EstablishedSchwarzschildMasterEquationReductionAt model := by
  rcases applicable with
    ⟨selected, setup, coupledCalculation, transformationCalculation,
      potentialCalculation, scopeAssessment⟩
  have coupled := coupledCalculation setup
  rcases transformationCalculation setup coupled with
    ⟨transformation, coordinate⟩
  rcases potentialCalculation setup transformation coordinate with
    ⟨potential, masterEquation⟩
  rcases scopeAssessment setup with ⟨linearScope, noStability⟩
  exact
    ⟨selected, setup, coupled, transformation, coordinate, potential,
      masterEquation, linearScope, noStability⟩

/--
The complete raw route exhibits the scoped homogeneous master-equation
phenomenon without first packaging an established reduction endpoint.
-/
theorem applicable_route_exhibits_scoped_homogeneous_master_equation_phenomenon
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (applicable :
      context.SchwarzschildMasterEquationRouteApplicableAt model) :
    model.ScopedHomogeneousMasterEquationPhenomenonAt := by
  rcases applicable with
    ⟨_selected, setup, coupledCalculation, transformationCalculation,
      potentialCalculation, scopeAssessment⟩
  have coupled := coupledCalculation setup
  rcases transformationCalculation setup coupled with
    ⟨transformation, coordinate⟩
  rcases potentialCalculation setup transformation coordinate with
    ⟨_potential, masterEquation⟩
  rcases scopeAssessment setup with ⟨linearScope, noStability⟩
  exact ⟨masterEquation, linearScope, noStability⟩

/--
The raw applicable route structurally explains the selected scoped master
equation without consuming an established endpoint or derivational-reduction
wrapper.
-/
theorem
    applicable_route_realizes_structural_schwarzschild_master_equation_explanation
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (applicable :
      context.SchwarzschildMasterEquationRouteApplicableAt model) :
    context.DirectStructuralSchwarzschildMasterEquationExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
    model.selectedSchwarzschildMasterReductionConstraint
    model.selectedScopedHomogeneousMasterEquationPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_scoped_homogeneous_master_equation_phenomenon
            candidateRoute⟩

/--
A realized typed paper derivation and complete raw route source-sensitively
explain the selected scoped master equation without consuming an established
endpoint, ordinary explanation, or derivational reduction.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_schwarzschild_master_equation_explanation
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.SchwarzschildMasterEquationRouteApplicableAt model) :
    context.DirectSourceStructuralSchwarzschildMasterEquationExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedSchwarzschildMasterExplanationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedScopedHomogeneousMasterEquationPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, _sourceRealized,
        candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_scoped_homogeneous_master_equation_phenomenon
            candidateRoute⟩

/-- Source-sensitive structural explanation exposes its paper derivation. -/
theorem
    source_structural_schwarzschild_master_equation_explanation_exposes_derivation
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralSchwarzschildMasterEquationExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance retains the ordinary structural explanation. -/
theorem
    source_structural_schwarzschild_master_equation_explanation_entails_ordinary_explanation
    (model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralSchwarzschildMasterEquationExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralSchwarzschildMasterEquationExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_schwarzschild_master_equation_explanation
        satisfies.2.2.2.2

/-- Structural explanation exposes the scoped homogeneous master equation. -/
theorem
    structural_schwarzschild_master_equation_explanation_exposes_phenomenon
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (explanation :
      context.DirectStructuralSchwarzschildMasterEquationExplanationAt model) :
    model.ScopedHomogeneousMasterEquationPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedScopedHomogeneousMasterEquationPhenomenon model.regime
          explanation
  exact obtains.2.2.2

/--
An applicable route realizes the derivational reduction by executing its
coupled-equation, master-transformation, effective-potential, and scope
calculations. No already-established reduction endpoint is needed.
-/
theorem applicable_route_realizes_schwarzschild_master_derivational_reduction
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (applicable :
      context.SchwarzschildMasterEquationRouteApplicableAt model) :
    model.DirectSchwarzschildMasterDerivationalReductionAt := by
  rcases applicable with
    ⟨_selected, setup, coupledCalculation, transformationCalculation,
      potentialCalculation, scopeAssessment⟩
  have coupled := coupledCalculation setup
  rcases transformationCalculation setup coupled with
    ⟨transformation, coordinate⟩
  rcases potentialCalculation setup transformation coordinate with
    ⟨potential, masterEquation⟩
  rcases scopeAssessment setup with ⟨linearScope, noStability⟩
  refine ⟨?_, ?_, ?_, ?_, noStability⟩
  · intro micro macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, masterEquation, linearScope⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact
      ⟨rfl, rfl, coupled, transformation, coordinate, potential⟩
  · exact ⟨rfl, rfl, masterEquation, linearScope⟩

/--
A realized paper derivation and the raw applicable master-equation route
establish the source-sensitive reduction without consuming the ordinary
reduction or an established or nonvacuous shared endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_schwarzschild_master_derivational_reduction
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.SchwarzschildMasterEquationRouteApplicableAt model) :
    model.DirectSourceSchwarzschildMasterDerivationalReductionAt
      sourceDerivation derivationObtains := by
  rcases applicable with
    ⟨_selected, setup, coupledCalculation, transformationCalculation,
      potentialCalculation, scopeAssessment⟩
  have coupled := coupledCalculation setup
  rcases transformationCalculation setup coupled with
    ⟨transformation, coordinate⟩
  rcases potentialCalculation setup transformation coordinate with
    ⟨potential, masterEquation⟩
  rcases scopeAssessment setup with ⟨linearScope, noStability⟩
  refine ⟨?_, ?_, ?_, ?_, noStability⟩
  · intro source macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, masterEquation, linearScope⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact
      ⟨rfl, rfl, sourceRealized, coupled, transformation, coordinate,
        potential⟩
  · exact ⟨rfl, rfl, masterEquation, linearScope⟩

/-- A source-sensitive reduction exposes its paper-local derivation. -/
theorem
    source_schwarzschild_master_derivational_reduction_exposes_source_derivation
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      model.DirectSourceSchwarzschildMasterDerivationalReductionAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
Schwarzschild master-equation derivational reduction.
-/
theorem
    source_schwarzschild_master_derivational_reduction_entails_ordinary_reduction
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      model.DirectSourceSchwarzschildMasterDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.DirectSchwarzschildMasterDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits,
      noStability⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, setup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      coupled, transformation, coordinate, potential⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, coupled, transformation, coordinate, potential⟩,
      sourceExhibits, noStability⟩
  intro micro macroDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, candidateCoupled,
      candidateTransformation, candidateCoordinate, candidatePotential⟩
  exact
    sourceBridge
      (model.selectedSchwarzschildMasterDerivationSourceDescription
        sourceDerivation)
      macroDescription behavior
      ⟨rfl, targetEq, candidateSetup⟩
      ⟨rfl, behaviorEq, sourceRealized, candidateCoupled,
        candidateTransformation, candidateCoordinate, candidatePotential⟩

/-- A source-sensitive reduction exposes its master equation and scope. -/
theorem
    source_schwarzschild_master_derivational_reduction_exposes_equation_and_scope
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      model.DirectSourceSchwarzschildMasterDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.schrodingerMasterEquationDerivedAt
          model.masterEquation model.masterVariable model.tortoiseCoordinate
            model.effectivePotential model.frequency model.system
              model.regime ∧
      model.homogeneousLinearScopeRetainedAt
          model.masterEquation model.perturbation model.system model.regime ∧
        model.stabilityConclusionNotSuppliedAt
          model.masterEquation model.backgroundMetric model.system
            model.regime :=
  ⟨reduction.2.2.2.1.2.2.1, reduction.2.2.2.1.2.2.2,
    reduction.2.2.2.2⟩

theorem established_master_reduction_iff_selected_nonvacuous
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime} :
    context.EstablishedSchwarzschildMasterEquationReductionAt model ↔
      context.SelectedMasterEquationSemanticsAt model ∧
        model.NonvacuousSchwarzschildMasterEquationReductionAt :=
  Iff.rfl

theorem established_master_equation_reduction_realizes_derivational_reduction
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (established :
      context.EstablishedSchwarzschildMasterEquationReductionAt model) :
    model.DirectSchwarzschildMasterDerivationalReductionAt :=
  model.nonvacuous_master_equation_reduction_realizes_derivational_reduction
    established.2

/--
After the implication-valued calculations and scope assessment have been
consumed, an established reduction exposes the complete direct model-native
route.
-/
theorem
    established_master_reduction_exhibits_nonvacuous_master_equation_reduction
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (established :
      context.EstablishedSchwarzschildMasterEquationReductionAt model) :
    model.NonvacuousSchwarzschildMasterEquationReductionAt :=
  established.2

theorem established_master_reduction_exposes_complete_route
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (established :
      context.EstablishedSchwarzschildMasterEquationReductionAt model) :
    context.SchwarzschildMasterEquationRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, coupled, transformation, coordinate, potential,
      masterEquation, linearScope, noStability⟩
  exact
    ⟨selected, setup,
      (fun _setup => coupled),
      (fun _setup _coupled => ⟨transformation, coordinate⟩),
      (fun _setup _transformation _coordinate =>
        ⟨potential, masterEquation⟩),
      (fun _setup => ⟨linearScope, noStability⟩)⟩

theorem established_master_reduction_exposes_equation_and_scope_outputs
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (established :
      context.EstablishedSchwarzschildMasterEquationReductionAt model) :
      model.schrodingerMasterEquationDerivedAt
          model.masterEquation model.masterVariable model.tortoiseCoordinate
            model.effectivePotential model.frequency model.system
              model.regime ∧
      model.homogeneousLinearScopeRetainedAt
          model.masterEquation model.perturbation model.system model.regime ∧
        model.stabilityConclusionNotSuppliedAt
          model.masterEquation model.backgroundMetric model.system
            model.regime := by
  rcases established.2 with
    ⟨_setup, _coupled, _transformation, _coordinate, _potential,
      masterEquation, linearScope, noStability⟩
  exact ⟨masterEquation, linearScope, noStability⟩

theorem established_master_reduction_realizes_every_shared_claim
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (established :
      context.EstablishedSchwarzschildMasterEquationReductionAt model) :
    forall claim, context.SharedClaimHoldsAt model claim := by
  rcases established with
    ⟨selected, setup, coupled, transformation, coordinate, potential,
      masterEquation, linearScope, noStability⟩
  have coupledCalculation : model.CoupledEquationCalculation :=
    fun _setup => coupled
  have transformationCalculation : model.MasterTransformationCalculation :=
    fun _setup _coupled => ⟨transformation, coordinate⟩
  have potentialCalculation : model.EffectivePotentialCalculation :=
    fun _setup _transformation _coordinate => ⟨potential, masterEquation⟩
  have scopeAssessment : model.ScopeAssessment :=
    fun _setup => ⟨linearScope, noStability⟩
  rcases setup with
    ⟨valid, systemSelected, background, perturbation, parity, gauge⟩
  intro claim
  cases claim with
  | selectedMasterSemantics => exact selected
  | selectedLinearModeSetup =>
      exact
        ⟨valid, systemSelected, background, perturbation, parity, gauge⟩
  | validRegime => exact valid
  | selectedSystem => exact systemSelected
  | selectedVacuumBackground => exact background
  | selectedLinearPerturbation => exact perturbation
  | selectedParityMode => exact parity
  | selectedCanonicalGauge => exact gauge
  | obtainedCoupledEquations => exact coupled
  | calculatedMasterTransformation => exact transformation
  | introducedTortoiseCoordinate => exact coordinate
  | calculatedEffectivePotential => exact potential
  | derivedMasterEquation => exact masterEquation
  | retainedHomogeneousLinearScope => exact linearScope
  | retainedNoStabilityConclusion => exact noStability
  | routeApplicable =>
      exact
        ⟨selected,
          ⟨valid, systemSelected, background, perturbation, parity, gauge⟩,
          coupledCalculation, transformationCalculation,
          potentialCalculation, scopeAssessment⟩
  | establishedMasterReduction =>
      exact
        ⟨selected,
          ⟨valid, systemSelected, background, perturbation, parity, gauge⟩,
          coupled, transformation, coordinate, potential, masterEquation,
          linearScope, noStability⟩
  | nonvacuousMasterReduction =>
      exact
        ⟨⟨valid, systemSelected, background, perturbation, parity, gauge⟩,
          coupled, transformation, coordinate, potential, masterEquation,
          linearScope, noStability⟩

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildMasterEquationInterpretation Theory World
      System Metric Perturbation Parity AngularMode Gauge CoupledEquation
        MasterVariable Coordinate Potential MasterEquation Frequency Regime)
    {theory : Theory} {world : World}
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (selectedSetup : context.SelectedLinearModeSetupAt model)
    (theoryUse : interpretation.theoryUsesMasterEquationModel theory model)
    (worldRepresentation :
      interpretation.masterEquationModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (masterEquationTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (masterEquationWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem established_master_reduction_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildMasterEquationInterpretation Theory World
      System Metric Perturbation Parity AngularMode Gauge CoupledEquation
        MasterVariable Coordinate Potential MasterEquation Frequency Regime)
    {theory : Theory} {world : World}
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (established :
      context.EstablishedSchwarzschildMasterEquationReductionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedSchwarzschildMasterEquationReductionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_master_reduction_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildMasterEquationInterpretation Theory World
      System Metric Perturbation Parity AngularMode Gauge CoupledEquation
        MasterVariable Coordinate Potential MasterEquation Frequency Regime)
    {theory : Theory} {world : World}
    {model : SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime}
    (grounded :
      context.TheoryModelGroundedSchwarzschildMasterEquationReductionAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (masterEquationTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (masterEquationWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_master_reduction_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def coupledWithoutTransformationContext :
    SchwarzschildMasterEquationContext Unit Unit Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedBackgroundMetric := ()
  selectedPerturbation := ()
  selectedParity := ()
  selectedAngularMode := ()
  selectedCanonicalGauge := ()
  selectedCoupledEquations := ()
  selectedMasterVariable := ()
  selectedTortoiseCoordinate := ()
  selectedEffectivePotential := ()
  selectedMasterEquation := ()
  selectedFrequency := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  systemSelectedAt := fun _ _ => True
  schwarzschildVacuumBackgroundSelectedAt := fun _ _ _ => True
  linearPerturbationSelectedAt := fun _ _ _ _ => True
  parityAngularModeSelectedAt := fun _ _ _ _ _ => True
  canonicalGaugeSelectedAt := fun _ _ _ _ => True
  coupledEquationSystemObtainedAt := fun _ _ _ _ _ => True
  masterVariableTransformationCalculatedAt := fun _ _ _ _ _ => False
  tortoiseCoordinateIntroducedAt := fun _ _ _ _ => True
  effectivePotentialCalculatedAt := fun _ _ _ _ _ _ => True
  schrodingerMasterEquationDerivedAt := fun _ _ _ _ _ _ _ => True
  homogeneousLinearScopeRetainedAt := fun _ _ _ _ => True
  stabilityConclusionNotSuppliedAt := fun _ _ _ _ => True

def coupledWithoutTransformationModel :=
  coupledWithoutTransformationContext.selectedModel

theorem coupled_equations_do_not_supply_a_master_transformation :
    coupledWithoutTransformationContext.LinearModeSetupAt
        coupledWithoutTransformationModel ∧
      coupledWithoutTransformationModel.coupledEquationSystemObtainedAt
          () () () () () ∧
        ¬(coupledWithoutTransformationModel
          |>.masterVariableTransformationCalculatedAt () () () () ()) := by
  refine ⟨?_, trivial, id⟩
  repeat' apply And.intro trivial
  trivial

def vacuousCalculationsWithoutLinearSetupContext :
    SchwarzschildMasterEquationContext Unit Unit Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedBackgroundMetric := ()
  selectedPerturbation := ()
  selectedParity := ()
  selectedAngularMode := ()
  selectedCanonicalGauge := ()
  selectedCoupledEquations := ()
  selectedMasterVariable := ()
  selectedTortoiseCoordinate := ()
  selectedEffectivePotential := ()
  selectedMasterEquation := ()
  selectedFrequency := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  systemSelectedAt := fun _ _ => False
  schwarzschildVacuumBackgroundSelectedAt := fun _ _ _ => False
  linearPerturbationSelectedAt := fun _ _ _ _ => False
  parityAngularModeSelectedAt := fun _ _ _ _ _ => False
  canonicalGaugeSelectedAt := fun _ _ _ _ => False
  coupledEquationSystemObtainedAt := fun _ _ _ _ _ => False
  masterVariableTransformationCalculatedAt := fun _ _ _ _ _ => False
  tortoiseCoordinateIntroducedAt := fun _ _ _ _ => False
  effectivePotentialCalculatedAt := fun _ _ _ _ _ _ => False
  schrodingerMasterEquationDerivedAt := fun _ _ _ _ _ _ _ => False
  homogeneousLinearScopeRetainedAt := fun _ _ _ _ => False
  stabilityConclusionNotSuppliedAt := fun _ _ _ _ => False

def vacuousCalculationsWithoutLinearSetupModel :=
  vacuousCalculationsWithoutLinearSetupContext.selectedModel

theorem
    implication_valued_master_calculations_without_setup_are_not_directly_nonvacuous :
    vacuousCalculationsWithoutLinearSetupContext.CoupledEquationCalculationAt
        vacuousCalculationsWithoutLinearSetupModel ∧
      vacuousCalculationsWithoutLinearSetupContext.MasterTransformationCalculationAt
        vacuousCalculationsWithoutLinearSetupModel ∧
      vacuousCalculationsWithoutLinearSetupContext.EffectivePotentialCalculationAt
        vacuousCalculationsWithoutLinearSetupModel ∧
      vacuousCalculationsWithoutLinearSetupContext.ScopeAssessmentAt
        vacuousCalculationsWithoutLinearSetupModel ∧
      ¬vacuousCalculationsWithoutLinearSetupModel.NonvacuousSchwarzschildMasterEquationReductionAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro direct
    exact direct.1.1

def completedContext :
    SchwarzschildMasterEquationContext Unit Unit Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedBackgroundMetric := ()
  selectedPerturbation := ()
  selectedParity := ()
  selectedAngularMode := ()
  selectedCanonicalGauge := ()
  selectedCoupledEquations := ()
  selectedMasterVariable := ()
  selectedTortoiseCoordinate := ()
  selectedEffectivePotential := ()
  selectedMasterEquation := ()
  selectedFrequency := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  systemSelectedAt := fun _ _ => True
  schwarzschildVacuumBackgroundSelectedAt := fun _ _ _ => True
  linearPerturbationSelectedAt := fun _ _ _ _ => True
  parityAngularModeSelectedAt := fun _ _ _ _ _ => True
  canonicalGaugeSelectedAt := fun _ _ _ _ => True
  coupledEquationSystemObtainedAt := fun _ _ _ _ _ => True
  masterVariableTransformationCalculatedAt := fun _ _ _ _ _ => True
  tortoiseCoordinateIntroducedAt := fun _ _ _ _ => True
  effectivePotentialCalculatedAt := fun _ _ _ _ _ _ => True
  schrodingerMasterEquationDerivedAt := fun _ _ _ _ _ _ _ => True
  homogeneousLinearScopeRetainedAt := fun _ _ _ _ => True
  stabilityConclusionNotSuppliedAt := fun _ _ _ _ => True

def completedModel := completedContext.selectedModel

def completedResult :
    completedContext.EstablishedSchwarzschildMasterEquationReductionAt
      completedModel := by
  apply
    completedContext
      |>.applicable_route_establishes_schwarzschild_master_equation_reduction
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro trivial
    trivial
  · intro _
    trivial
  · intro _ _
    exact ⟨trivial, trivial⟩
  · intro _ _ _
    exact ⟨trivial, trivial⟩
  · intro _
    exact ⟨trivial, trivial⟩

noncomputable def masterEquationWithoutBoundaryStabilityReadout :
    SchwarzschildMasterStabilityBoundaryReadout Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Unit where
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
  effectivePotentialValue := 1
  potentialFormulaResidualValue := 0
  masterAmplitudeValue := 1
  homogeneousResidualValue := 0
  boundaryCalculationCount := 0
  outerDecayResidualValue := 1
  innerRegularityResidualValue := 0
  admissibleGrowingModeCount := 1

/--
A completed homogeneous master-equation reduction, including its calculated
effective potential, does not supply the separate boundary-stability
conclusion. The value readout matches the exact selected equation, potential,
background, and regime while retaining an unresolved outer-decay condition,
no boundary calculation, and one admissible growing mode.
-/
theorem an_effective_potential_does_not_by_itself_establish_stability :
    completedContext.EstablishedSchwarzschildMasterEquationReductionAt
        completedModel ∧
      completedContext.SchwarzschildMasterEquationRouteApplicableAt
          completedModel ∧
        completedModel.effectivePotentialCalculatedAt
            completedModel.effectivePotential completedModel.masterVariable
              completedModel.backgroundMetric completedModel.angularMode
                completedModel.system completedModel.regime ∧
          completedModel.schrodingerMasterEquationDerivedAt
              completedModel.masterEquation completedModel.masterVariable
                completedModel.tortoiseCoordinate
                  completedModel.effectivePotential completedModel.frequency
                    completedModel.system completedModel.regime ∧
            completedModel.homogeneousLinearScopeRetainedAt
                completedModel.masterEquation completedModel.perturbation
                  completedModel.system completedModel.regime ∧
              completedModel.stabilityConclusionNotSuppliedAt
                  completedModel.masterEquation
                    completedModel.backgroundMetric completedModel.system
                      completedModel.regime ∧
                SchwarzschildMasterEquationModel.MatchesMasterEquationModelAt
                    masterEquationWithoutBoundaryStabilityReadout
                      completedModel ∧
                  ¬masterEquationWithoutBoundaryStabilityReadout.HasGrowingModeBoundaryExclusionAt := by
  have route :
      completedContext.SchwarzschildMasterEquationRouteApplicableAt
        completedModel :=
    completedContext.established_master_reduction_exposes_complete_route
      completedResult
  refine ⟨completedResult, route, trivial, trivial, trivial, trivial, ?_, ?_⟩
  · norm_num [SchwarzschildMasterEquationModel.MatchesMasterEquationModelAt,
      SchwarzschildMasterStabilityBoundaryReadout.HasHomogeneousMasterEquationAt,
      SchwarzschildMasterStabilityBoundaryReadout.HasCalculatedEffectivePotentialAt,
      masterEquationWithoutBoundaryStabilityReadout, completedModel,
      completedContext, SchwarzschildMasterEquationContext.selectedModel,
      SchwarzschildMasterEquationContext.modelAt]
  · norm_num [SchwarzschildMasterStabilityBoundaryReadout.HasGrowingModeBoundaryExclusionAt,
      masterEquationWithoutBoundaryStabilityReadout]

noncomputable def masterEquationWithBoundaryExclusionReadout :
    SchwarzschildMasterStabilityBoundaryReadout Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Unit where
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
  effectivePotentialValue := 1
  potentialFormulaResidualValue := 0
  masterAmplitudeValue := 1
  homogeneousResidualValue := 0
  boundaryCalculationCount := 1
  outerDecayResidualValue := 0
  innerRegularityResidualValue := 1
  admissibleGrowingModeCount := 0

/-- A homogeneous master equation can support a separate boundary exclusion. -/
theorem a_master_equation_can_support_growing_mode_boundary_exclusion :
    completedContext.EstablishedSchwarzschildMasterEquationReductionAt
        completedModel ∧
      SchwarzschildMasterEquationModel.MatchesMasterEquationModelAt
          masterEquationWithBoundaryExclusionReadout completedModel ∧
        masterEquationWithBoundaryExclusionReadout.HasGrowingModeBoundaryExclusionAt := by
  refine ⟨completedResult, ?_, ?_⟩
  · norm_num [SchwarzschildMasterEquationModel.MatchesMasterEquationModelAt,
      SchwarzschildMasterStabilityBoundaryReadout.HasHomogeneousMasterEquationAt,
      SchwarzschildMasterStabilityBoundaryReadout.HasCalculatedEffectivePotentialAt,
      masterEquationWithBoundaryExclusionReadout, completedModel,
      completedContext, SchwarzschildMasterEquationContext.selectedModel,
      SchwarzschildMasterEquationContext.modelAt]
  · norm_num [SchwarzschildMasterStabilityBoundaryReadout.HasGrowingModeBoundaryExclusionAt,
      SchwarzschildMasterStabilityBoundaryReadout.HasHomogeneousMasterEquationAt,
      SchwarzschildMasterStabilityBoundaryReadout.HasCalculatedEffectivePotentialAt,
      masterEquationWithBoundaryExclusionReadout]

theorem completed_result_exhibits_nonvacuous_master_equation_reduction :
    completedModel.NonvacuousSchwarzschildMasterEquationReductionAt :=
  completedContext
    |>.established_master_reduction_exhibits_nonvacuous_master_equation_reduction
      completedResult

/--
A completed master-equation route does not manufacture an odd- or even-parity
paper derivation token.
-/
theorem
    completed_master_route_without_source_derivation_has_no_source_sensitive_reduction :
    completedContext.EstablishedSchwarzschildMasterEquationReductionAt
        completedModel ∧
      completedContext.SchwarzschildMasterEquationRouteApplicableAt
          completedModel ∧
        completedModel.DirectSchwarzschildMasterDerivationalReductionAt ∧
          ¬completedModel.DirectSourceSchwarzschildMasterDerivationalReductionAt
            () (fun _ : Unit => False) := by
  have route :=
    completedContext.established_master_reduction_exposes_complete_route
      completedResult
  have ordinary :=
    completedContext
      |>.applicable_route_realizes_schwarzschild_master_derivational_reduction
        route
  refine ⟨completedResult, route, ordinary, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

/--
Completed master output and ordinary structural explanation still do not
determine whether the odd- or even-parity paper derivation supplied the route.
-/
theorem
    completed_master_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedSchwarzschildMasterEquationReductionAt
        completedModel ∧
      completedContext.DirectStructuralSchwarzschildMasterEquationExplanationAt
        completedModel ∧
        ¬(completedContext
          |>.DirectSourceStructuralSchwarzschildMasterEquationExplanationAt
            completedModel () (fun _ : Unit => False)) := by
  have route :=
    completedContext.established_master_reduction_exposes_complete_route
      completedResult
  have ordinary :=
    completedContext
      |>.applicable_route_realizes_structural_schwarzschild_master_equation_explanation
        route
  refine ⟨completedResult, ordinary, ?_⟩
  intro sourceExplanation
  exact
    completedContext
      |>.source_structural_schwarzschild_master_equation_explanation_exposes_derivation
        completedModel sourceExplanation

def allClaimsDeclaredTrue :
    SchwarzschildMasterEquationInterpretation Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesMasterEquationModel := fun _ _ => True
  masterEquationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def rejectingInterpretation :
    SchwarzschildMasterEquationInterpretation Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesMasterEquationModel := fun _ _ => False
  masterEquationModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_grounding :
    completedContext.EstablishedSchwarzschildMasterEquationReductionAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  constructor
  · exact completedResult
  · intro grounding
    exact grounding.1.1.2.2

def groundingWithoutRouteContext :=
  { completedContext with
    masterVariableTransformationCalculatedAt := fun _ _ _ _ _ => False }

def groundingWithoutRouteModel :=
  groundingWithoutRouteContext.selectedModel

/--
The final homogeneous equation and scope labels can obtain while the selected
master-variable transformation is absent. The phenomenon does not explain
itself.
-/
theorem
    scoped_master_equation_phenomenon_without_transformation_has_no_structural_explanation :
    groundingWithoutRouteModel.ScopedHomogeneousMasterEquationPhenomenonAt ∧
      ¬(groundingWithoutRouteContext
        |>.DirectStructuralSchwarzschildMasterEquationExplanationAt
          groundingWithoutRouteModel) := by
  constructor
  · exact ⟨trivial, trivial, trivial⟩
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    have applicable := satisfies.2.2.2
    have coupled := applicable.2.2.1 applicable.2.1
    have transformed := applicable.2.2.2.1 applicable.2.1 coupled
    exact transformed.1

/--
A selected linear perturbation setup and coupled equation system do not supply
the calculated master-variable transformation.
-/
theorem
    linear_setup_without_master_transformation_does_not_realize_derivational_reduction :
    groundingWithoutRouteModel.toDerivationalReductionContext.realizes
        groundingWithoutRouteModel.selectedPerturbationMicrodescription
          groundingWithoutRouteModel.selectedMasterMacrodescription ∧
      groundingWithoutRouteModel.coupledEquationSystemObtainedAt
          groundingWithoutRouteModel.coupledEquations
            groundingWithoutRouteModel.perturbation
              groundingWithoutRouteModel.canonicalGauge
                groundingWithoutRouteModel.system
                  groundingWithoutRouteModel.regime ∧
        ¬groundingWithoutRouteModel.DirectSchwarzschildMasterDerivationalReductionAt := by
  refine ⟨⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    trivial, ?_⟩
  intro reduction
  rcases reduction with
    ⟨_bridge, _realizes, supports, _exhibits, _noStability⟩
  exact supports.2.2.2.1

def reductionSupportWithoutMasterEquationContext :=
  { completedContext with
    schrodingerMasterEquationDerivedAt := fun _ _ _ _ _ _ _ => False }

def reductionSupportWithoutMasterEquationModel :=
  reductionSupportWithoutMasterEquationContext.selectedModel

/--
The coupled equations, transformation, coordinate, and potential still need
the derived homogeneous master equation to exhibit the reduced behavior.
-/
theorem
    reduction_support_without_master_equation_does_not_realize_derivational_reduction :
    reductionSupportWithoutMasterEquationModel.toDerivationalReductionContext.realizes
        reductionSupportWithoutMasterEquationModel.selectedPerturbationMicrodescription
          reductionSupportWithoutMasterEquationModel.selectedMasterMacrodescription ∧
      reductionSupportWithoutMasterEquationModel.toDerivationalReductionContext.microSupports
          reductionSupportWithoutMasterEquationModel.selectedPerturbationMicrodescription
            reductionSupportWithoutMasterEquationModel.selectedReducedWaveBehavior ∧
        ¬(reductionSupportWithoutMasterEquationModel.toDerivationalReductionContext.macroExhibits
            reductionSupportWithoutMasterEquationModel.selectedMasterMacrodescription
              reductionSupportWithoutMasterEquationModel.selectedReducedWaveBehavior) ∧
          ¬reductionSupportWithoutMasterEquationModel.DirectSchwarzschildMasterDerivationalReductionAt := by
  have realizes :
      reductionSupportWithoutMasterEquationModel.toDerivationalReductionContext.realizes
        reductionSupportWithoutMasterEquationModel.selectedPerturbationMicrodescription
          reductionSupportWithoutMasterEquationModel.selectedMasterMacrodescription :=
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have supports :
      reductionSupportWithoutMasterEquationModel.toDerivationalReductionContext.microSupports
        reductionSupportWithoutMasterEquationModel.selectedPerturbationMicrodescription
          reductionSupportWithoutMasterEquationModel.selectedReducedWaveBehavior :=
    ⟨rfl, rfl, trivial, trivial, trivial, trivial⟩
  have noExhibition :
      ¬(reductionSupportWithoutMasterEquationModel.toDerivationalReductionContext.macroExhibits
        reductionSupportWithoutMasterEquationModel.selectedMasterMacrodescription
          reductionSupportWithoutMasterEquationModel.selectedReducedWaveBehavior) := by
    intro exhibited
    exact exhibited.2.2.1
  refine ⟨realizes, supports, noExhibition, ?_⟩
  intro reduction
  exact noExhibition reduction.2.2.2.1

def groundingWithoutTechnicalRoute :
    groundingWithoutRouteContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () groundingWithoutRouteModel := by
  apply groundingWithoutRouteContext.theory_model_inputs_establish_grounding
  · constructor
    · rfl
    · repeat' apply And.intro trivial
      trivial
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_does_not_supply_the_master_equation_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬(groundingWithoutRouteContext
        |>.SchwarzschildMasterEquationRouteApplicableAt
          groundingWithoutRouteModel) := by
  constructor
  · exact groundingWithoutTechnicalRoute
  · intro route
    exact (route.2.2.2.1 route.2.1 (route.2.2.1 route.2.1)).1

theorem theory_model_grounding_does_not_supply_direct_master_equation_reduction :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬(groundingWithoutRouteContext
        |>.EstablishedSchwarzschildMasterEquationReductionAt
          groundingWithoutRouteModel) := by
  constructor
  · exact groundingWithoutTechnicalRoute
  · intro established
    rcases established.2 with
      ⟨_setup, _coupled, transformation, _coordinate, _potential,
        _masterEquation, _linearScope, _noStability⟩
    exact transformation

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (forall claim,
      allClaimsDeclaredTrue.theoryClaim
          () groundingWithoutRouteModel claim ∧
        allClaimsDeclaredTrue.physicalClaim
          () groundingWithoutRouteModel claim) ∧
      ¬(groundingWithoutRouteContext
        |>.SchwarzschildMasterEquationRouteApplicableAt
          groundingWithoutRouteModel) := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · exact
      theory_model_grounding_does_not_supply_the_master_equation_route.2

namespace ModelSensitivity

def sensitivityContext :
    SchwarzschildMasterEquationContext Bool Bool Bool Bool Bool Bool Bool Bool
      Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedBackgroundMetric := false
  selectedPerturbation := false
  selectedParity := false
  selectedAngularMode := false
  selectedCanonicalGauge := false
  selectedCoupledEquations := false
  selectedMasterVariable := false
  selectedTortoiseCoordinate := false
  selectedEffectivePotential := false
  selectedMasterEquation := false
  selectedFrequency := false
  selectedRegime := false
  validity :=
    { validAt := fun system regime =>
        system = false ∧ regime = false }
  systemSelectedAt := fun system regime =>
    system = false ∧ regime = false
  schwarzschildVacuumBackgroundSelectedAt := fun metric system regime =>
    metric = false ∧ system = false ∧ regime = false
  linearPerturbationSelectedAt := fun perturbation metric system regime =>
    perturbation = false ∧ metric = false ∧ system = false ∧
      regime = false
  parityAngularModeSelectedAt := fun perturbation parity angular system regime =>
    perturbation = false ∧ parity = false ∧ angular = false ∧
      system = false ∧ regime = false
  canonicalGaugeSelectedAt := fun gauge perturbation system regime =>
    gauge = false ∧ perturbation = false ∧ system = false ∧
      regime = false
  coupledEquationSystemObtainedAt := fun equations perturbation gauge system regime =>
    equations = false ∧ perturbation = false ∧ gauge = false ∧
      system = false ∧ regime = false
  masterVariableTransformationCalculatedAt :=
    fun master equations perturbation system regime =>
      master = false ∧ equations = false ∧ perturbation = false ∧
        system = false ∧ regime = false
  tortoiseCoordinateIntroducedAt := fun coordinate metric system regime =>
    coordinate = false ∧ metric = false ∧ system = false ∧
      regime = false
  effectivePotentialCalculatedAt :=
    fun potential master metric angular system regime =>
      potential = false ∧ master = false ∧ metric = false ∧
        angular = false ∧ system = false ∧ regime = false
  schrodingerMasterEquationDerivedAt :=
    fun equation master coordinate potential frequency system regime =>
      equation = false ∧ master = false ∧ coordinate = false ∧
        potential = false ∧ frequency = false ∧ system = false ∧
          regime = false
  homogeneousLinearScopeRetainedAt :=
    fun equation perturbation system regime =>
      equation = false ∧ perturbation = false ∧ system = false ∧
        regime = false
  stabilityConclusionNotSuppliedAt := fun equation metric system regime =>
    equation = false ∧ metric = false ∧ system = false ∧ regime = false

def sensitivityModel := sensitivityContext.selectedModel

def changedSystemModel := { sensitivityModel with system := true }
def changedMetricModel := { sensitivityModel with backgroundMetric := true }
def changedPerturbationModel := { sensitivityModel with perturbation := true }
def changedParityModel := { sensitivityModel with parity := true }
def changedAngularModeModel := { sensitivityModel with angularMode := true }
def changedGaugeModel := { sensitivityModel with canonicalGauge := true }
def changedCoupledEquationModel :=
  { sensitivityModel with coupledEquations := true }
def changedMasterVariableModel :=
  { sensitivityModel with masterVariable := true }
def changedCoordinateModel :=
  { sensitivityModel with tortoiseCoordinate := true }
def changedPotentialModel :=
  { sensitivityModel with effectivePotential := true }
def changedMasterEquationModel :=
  { sensitivityModel with masterEquation := true }
def changedFrequencyModel := { sensitivityModel with frequency := true }
def changedRegimeModel := { sensitivityModel with regime := true }

theorem all_thirteen_selected_indices_are_observable :
    sensitivityContext.SelectedMasterEquationSemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedSystemModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedMetricModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedPerturbationModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedParityModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedAngularModeModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedGaugeModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedCoupledEquationModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedMasterVariableModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedCoordinateModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedPotentialModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedMasterEquationModel) ∧
      (¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedFrequencyModel) ∧
      ¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.backgroundMetric) selected
    simp [changedMetricModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.perturbation) selected
    simp [changedPerturbationModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.parity) selected
    simp [changedParityModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.angularMode) selected
    simp [changedAngularModeModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.canonicalGauge) selected
    simp [changedGaugeModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.coupledEquations) selected
    simp [changedCoupledEquationModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.masterVariable) selected
    simp [changedMasterVariableModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.tortoiseCoordinate) selected
    simp [changedCoordinateModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.effectivePotential) selected
    simp [changedPotentialModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.masterEquation) selected
    simp [changedMasterEquationModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.frequency) selected
    simp [changedFrequencyModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed

/--
Parity and the master-equation data carry the odd/even distinction directly;
they are not labels observed only through exact structure equality.
-/
theorem parity_and_master_data_are_semantically_active :
    sensitivityModel.parityAngularModeSelectedAt
        sensitivityModel.perturbation sensitivityModel.parity
          sensitivityModel.angularMode sensitivityModel.system
            sensitivityModel.regime ∧
      sensitivityModel.coupledEquationSystemObtainedAt
          sensitivityModel.coupledEquations sensitivityModel.perturbation
            sensitivityModel.canonicalGauge sensitivityModel.system
              sensitivityModel.regime ∧
        sensitivityModel.masterVariableTransformationCalculatedAt
            sensitivityModel.masterVariable sensitivityModel.coupledEquations
              sensitivityModel.perturbation sensitivityModel.system
                sensitivityModel.regime ∧
          sensitivityModel.effectivePotentialCalculatedAt
              sensitivityModel.effectivePotential sensitivityModel.masterVariable
                sensitivityModel.backgroundMetric sensitivityModel.angularMode
                  sensitivityModel.system sensitivityModel.regime ∧
            sensitivityModel.schrodingerMasterEquationDerivedAt
                sensitivityModel.masterEquation sensitivityModel.masterVariable
                  sensitivityModel.tortoiseCoordinate
                    sensitivityModel.effectivePotential sensitivityModel.frequency
                      sensitivityModel.system sensitivityModel.regime ∧
              ¬changedParityModel.parityAngularModeSelectedAt
                  changedParityModel.perturbation changedParityModel.parity
                    changedParityModel.angularMode changedParityModel.system
                      changedParityModel.regime ∧
                ¬changedCoupledEquationModel.coupledEquationSystemObtainedAt
                    changedCoupledEquationModel.coupledEquations
                      changedCoupledEquationModel.perturbation
                        changedCoupledEquationModel.canonicalGauge
                          changedCoupledEquationModel.system
                            changedCoupledEquationModel.regime ∧
                  ¬(changedMasterVariableModel
                    |>.masterVariableTransformationCalculatedAt
                      changedMasterVariableModel.masterVariable
                        changedMasterVariableModel.coupledEquations
                          changedMasterVariableModel.perturbation
                            changedMasterVariableModel.system
                              changedMasterVariableModel.regime) ∧
                    ¬changedPotentialModel.effectivePotentialCalculatedAt
                        changedPotentialModel.effectivePotential
                          changedPotentialModel.masterVariable
                            changedPotentialModel.backgroundMetric
                              changedPotentialModel.angularMode
                                changedPotentialModel.system
                                  changedPotentialModel.regime ∧
                      ¬(changedMasterEquationModel
                        |>.schrodingerMasterEquationDerivedAt
                          changedMasterEquationModel.masterEquation
                            changedMasterEquationModel.masterVariable
                              changedMasterEquationModel.tortoiseCoordinate
                                changedMasterEquationModel.effectivePotential
                                  changedMasterEquationModel.frequency
                                    changedMasterEquationModel.system
                                      changedMasterEquationModel.regime) := by
  simp [sensitivityModel, changedParityModel, changedCoupledEquationModel,
    changedMasterVariableModel, changedPotentialModel,
    changedMasterEquationModel, sensitivityContext, selectedModel, modelAt]

def changedValidityModel :=
  { sensitivityModel with validity := { validAt := fun _ _ => False } }
def changedSystemSelectionModel :=
  { sensitivityModel with systemSelectedAt := fun _ _ => False }
def changedBackgroundRelationModel :=
  { sensitivityModel with
      schwarzschildVacuumBackgroundSelectedAt := fun _ _ _ => False }
def changedLinearPerturbationRelationModel :=
  { sensitivityModel with
      linearPerturbationSelectedAt := fun _ _ _ _ => False }
def changedParityRelationModel :=
  { sensitivityModel with
      parityAngularModeSelectedAt := fun _ _ _ _ _ => False }
def changedGaugeRelationModel :=
  { sensitivityModel with canonicalGaugeSelectedAt := fun _ _ _ _ => False }
def changedCoupledRelationModel :=
  { sensitivityModel with
      coupledEquationSystemObtainedAt := fun _ _ _ _ _ => False }
def changedTransformationRelationModel :=
  { sensitivityModel with
      masterVariableTransformationCalculatedAt := fun _ _ _ _ _ => False }
def changedCoordinateRelationModel :=
  { sensitivityModel with
      tortoiseCoordinateIntroducedAt := fun _ _ _ _ => False }
def changedPotentialRelationModel :=
  { sensitivityModel with
      effectivePotentialCalculatedAt := fun _ _ _ _ _ _ => False }
def changedMasterEquationRelationModel :=
  { sensitivityModel with
      schrodingerMasterEquationDerivedAt := fun _ _ _ _ _ _ _ => False }
def changedLinearScopeRelationModel :=
  { sensitivityModel with
      homogeneousLinearScopeRetainedAt := fun _ _ _ _ => False }
def changedNoStabilityRelationModel :=
  { sensitivityModel with
      stabilityConclusionNotSuppliedAt := fun _ _ _ _ => False }

private theorem changed_relation_breaks_selected_semantics
    (changed : SchwarzschildMasterEquationModel Bool Bool Bool Bool Bool Bool
      Bool Bool Bool Bool Bool Bool Bool)
    (observe :
      SchwarzschildMasterEquationModel Bool Bool Bool Bool Bool Bool Bool Bool
        Bool Bool Bool Bool Bool -> Prop)
    (changedFalse : ¬observe changed)
    (selectedTrue : observe sensitivityContext.selectedModel) :
    ¬sensitivityContext.SelectedMasterEquationSemanticsAt changed := by
  intro selected
  exact changedFalse (selected ▸ selectedTrue)

theorem all_thirteen_relation_families_are_observable :
    ¬sensitivityContext.SelectedMasterEquationSemanticsAt
        changedValidityModel ∧
      ¬sensitivityContext.SelectedMasterEquationSemanticsAt
          changedSystemSelectionModel ∧
        ¬sensitivityContext.SelectedMasterEquationSemanticsAt
            changedBackgroundRelationModel ∧
            ¬sensitivityContext.SelectedMasterEquationSemanticsAt
                changedLinearPerturbationRelationModel ∧
              ¬sensitivityContext.SelectedMasterEquationSemanticsAt
                  changedParityRelationModel ∧
                ¬sensitivityContext.SelectedMasterEquationSemanticsAt
                    changedGaugeRelationModel ∧
                  ¬sensitivityContext.SelectedMasterEquationSemanticsAt
                      changedCoupledRelationModel ∧
                    ¬sensitivityContext.SelectedMasterEquationSemanticsAt
                        changedTransformationRelationModel ∧
                      ¬sensitivityContext.SelectedMasterEquationSemanticsAt
                          changedCoordinateRelationModel ∧
                        ¬sensitivityContext.SelectedMasterEquationSemanticsAt
                            changedPotentialRelationModel ∧
                          ¬sensitivityContext.SelectedMasterEquationSemanticsAt
                              changedMasterEquationRelationModel ∧
                            ¬sensitivityContext.SelectedMasterEquationSemanticsAt
                                changedLinearScopeRelationModel ∧
                              ¬sensitivityContext.SelectedMasterEquationSemanticsAt
                                changedNoStabilityRelationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply changed_relation_breaks_selected_semantics changedValidityModel
      (fun model => model.validity.validAt false false)
    · simp [changedValidityModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedSystemSelectionModel
        (fun model => model.systemSelectedAt false false)
    · simp [changedSystemSelectionModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedBackgroundRelationModel
        (fun model =>
          model.schwarzschildVacuumBackgroundSelectedAt false false false)
    · simp [changedBackgroundRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedLinearPerturbationRelationModel
        (fun model =>
          model.linearPerturbationSelectedAt false false false false)
    · simp [changedLinearPerturbationRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedParityRelationModel
      (fun model =>
        model.parityAngularModeSelectedAt false false false false false)
    · simp [changedParityRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedGaugeRelationModel
      (fun model => model.canonicalGaugeSelectedAt false false false false)
    · simp [changedGaugeRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedCoupledRelationModel
        (fun model =>
          model.coupledEquationSystemObtainedAt false false false false false)
    · simp [changedCoupledRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedTransformationRelationModel
        (fun model =>
          model.masterVariableTransformationCalculatedAt
            false false false false false)
    · simp [changedTransformationRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedCoordinateRelationModel
        (fun model =>
          model.tortoiseCoordinateIntroducedAt false false false false)
    · simp [changedCoordinateRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedPotentialRelationModel
        (fun model =>
          model.effectivePotentialCalculatedAt
            false false false false false false)
    · simp [changedPotentialRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedMasterEquationRelationModel
        (fun model =>
          model.schrodingerMasterEquationDerivedAt
            false false false false false false false)
    · simp [changedMasterEquationRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedLinearScopeRelationModel
        (fun model =>
          model.homogeneousLinearScopeRetainedAt false false false false)
    · simp [changedLinearScopeRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedNoStabilityRelationModel
        (fun model =>
          model.stabilityConclusionNotSuppliedAt false false false false)
    · simp [changedNoStabilityRelationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]

theorem
    all_thirteen_selected_indices_directly_change_nonvacuous_master_reduction :
    sensitivityModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedSystemModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedMetricModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedPerturbationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedParityModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedAngularModeModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedGaugeModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedCoupledEquationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedMasterVariableModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedCoordinateModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedPotentialModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedMasterEquationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedFrequencyModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedRegimeModel.NonvacuousSchwarzschildMasterEquationReductionAt := by
  simp [SchwarzschildMasterEquationModel.NonvacuousSchwarzschildMasterEquationReductionAt,
    SchwarzschildMasterEquationModel.LinearModeSetup,
    sensitivityModel, changedSystemModel, changedMetricModel,
    changedPerturbationModel,
    changedParityModel, changedAngularModeModel, changedGaugeModel,
    changedCoupledEquationModel, changedMasterVariableModel,
    changedCoordinateModel, changedPotentialModel,
    changedMasterEquationModel, changedFrequencyModel, changedRegimeModel,
    sensitivityContext, selectedModel, modelAt]

theorem
    all_thirteen_relation_families_directly_change_nonvacuous_master_reduction :
    sensitivityModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedValidityModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedSystemSelectionModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedBackgroundRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedLinearPerturbationRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedParityRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedGaugeRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedCoupledRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedTransformationRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedCoordinateRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedPotentialRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedMasterEquationRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedLinearScopeRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      ¬changedNoStabilityRelationModel.NonvacuousSchwarzschildMasterEquationReductionAt := by
  simp [SchwarzschildMasterEquationModel.NonvacuousSchwarzschildMasterEquationReductionAt,
    SchwarzschildMasterEquationModel.LinearModeSetup,
    sensitivityModel, changedValidityModel, changedSystemSelectionModel,
    changedBackgroundRelationModel, changedLinearPerturbationRelationModel,
    changedParityRelationModel, changedGaugeRelationModel,
    changedCoupledRelationModel, changedTransformationRelationModel,
    changedCoordinateRelationModel, changedPotentialRelationModel,
    changedMasterEquationRelationModel, changedLinearScopeRelationModel,
    changedNoStabilityRelationModel, sensitivityContext, selectedModel,
    modelAt]

end ModelSensitivity

inductive PhysicalSchwarzschildSystem where
  | reggeWheelerOddVacuumExterior
  | zerilliEvenVacuumExterior
  | vishveshwaraOddCollapsedExterior
  | vishveshwaraEvenCollapsedExterior
  | sourcedRadiativeExterior
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildBackground where
  | fixedVacuumSchwarzschildExterior
  | fixedCollapsedSchwarzschildExterior
  | stationaryRotatingExterior
  | sourcedNonvacuumExterior
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildPerturbation where
  | reggeWheelerOddTensorHarmonic
  | zerilliEvenTensorHarmonic
  | vishveshwaraOddHigherTensorHarmonic
  | vishveshwaraEvenTensorHarmonic
  | vishveshwaraOddDipoleGaugeMode
  | vishveshwaraStationaryRotationalDipole
  | nonlinearMetricPerturbation
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildParity where
  | oddAxial
  | evenPolar
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildAngularMode where
  | radiativeQuadrupole
  | rotationalDipole
  | monopoleMassShift
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildGauge where
  | reggeWheelerCanonicalOddGauge
  | zerilliCorrectedCanonicalEvenGauge
  | vishveshwaraCanonicalOddGauge
  | unfixedTensorGauge
  | oddDipoleRemovingGauge
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildCoupledEquation where
  | reggeWheelerOddRadialSystem
  | zerilliCorrectedEvenFirstOrderSystem
  | reggeWheelerUncorrectedEvenRadialSystem
  | vishveshwaraCorrectedOddRadialSystem
  | vishveshwaraEvenBoundarySystem
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildMasterVariable where
  | reggeWheelerOddQ
  | zerilliEvenTransformedK
  | vishveshwaraOddQ
  | unconstructedReggeWheelerEvenVariable
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildCoordinate where
  | exteriorTortoiseCoordinate
  | horizonRegularKruskalCoordinate
  | singularSchwarzschildHorizonCoordinate
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildPotential where
  | reggeWheelerOddAxialPotential
  | zerilliEvenPolarPotential
  | vishveshwaraOddAxialPotential
  | unavailableReggeWheelerEvenPotential
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildMasterEquation where
  | reggeWheelerOddHomogeneousMasterEquation
  | zerilliEvenHomogeneousMasterEquation
  | vishveshwaraOddHomogeneousMasterEquation
  | sourcedInhomogeneousRadiationEquation
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildFrequency where
  | realOscillatoryMode
  | imaginaryExponentiallyGrowingMode
  | zeroStationaryMode
  | complexDampedResonance
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildRegime where
  | reggeWheelerOddMasterReduction
  | zerilliEvenMasterReduction
  | vishveshwaraOddMasterReduction
  | reggeWheelerEvenPotentialUnavailable
  | vishveshwaraEvenBoundaryAnalysis
  | vishveshwaraStationaryDipoleAnalysis
  | vishveshwaraIncompleteEvenCompleteness
  | sourcedInhomogeneousRadiation
  | nonlinearMetricStability
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildSource where
  | reggeWheeler1957OddMasterAndWormholeBoundary
  | zerilli1970CorrectedEvenMasterPotential
  | vishveshwara1970KruskalBoundaryAndCompletenessGap
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildSourceBridge where
  | vacuumSchwarzschildExteriorBackground
  | firstOrderVacuumRicciVariation
  | tensorHarmonicParitySeparation
  | reggeWheelerCanonicalOddGaugeReduction
  | reggeWheelerOddRadialSystem
  | reggeWheelerOddMasterQDefinition
  | reggeWheelerTortoiseCoordinate
  | reggeWheelerOddPotentialFormula
  | reggeWheelerHomogeneousOddMasterEquation
  | reggeWheelerWormholeThroatMatching
  | reggeWheelerEvenConstraintWithoutEvenPotential
  | reggeWheelerEvenBoundaryAnalogyOnly
  | zerilliErrorsInOldEvenEquationsIdentified
  | zerilliCorrectedEvenRadialEquations
  | zerilliEvenAlgebraicConstraint
  | zerilliNonuniqueMasterTransformation
  | zerilliSolvedTransformationCoefficients
  | zerilliEvenTortoiseCoordinate
  | zerilliEvenPotentialFormula
  | zerilliHomogeneousEvenMasterEquation
  | zerilliRadiationApplicationAnticipatedOnly
  | vishveshwaraCollapsedExteriorInterpretation
  | vishveshwaraCorrectedOddRadialEquations
  | vishveshwaraOddMasterQDefinition
  | vishveshwaraOddPotentialFormula
  | vishveshwaraKruskalHorizonRegularity
  | vishveshwaraOddGrowingModeHorizonDivergence
  | vishveshwaraEvenGrowingModeHorizonDivergence
  | vishveshwaraOddDipoleNonstationaryGaugeRemoval
  | vishveshwaraStationaryOddDipoleRotation
  | vishveshwaraOddSturmLiouvilleCompleteness
  | vishveshwaraEvenCompletenessExplicitlyUnproved
  | masterEquationDoesNotSupplyStabilityBoundaryProof
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildBoundary where
  | wormholeThroatMatching
  | kruskalHorizonRegularity
  | spatialInfinityDecay
  | purelyIngoingHorizon
  | purelyOutgoingInfinity
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildDipoleStatus where
  | removableNonstationaryGaugeMode
  | physicalStationaryRotation
  | outsideSelectedSourceScope
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildInterpretiveClaim where
  | oddParityHomogeneousMasterPotential
  | evenParityHomogeneousMasterPotential
  | modeByModeKruskalGrowingModeExclusion
  | completeEvenParityArbitraryInitialDataExpansion
  | fullyNonlinearSchwarzschildStability
  | calculatedSourcedGravitationalRadiation
  | stationaryOddDipoleRepresentsRotation
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildScopeObligation where
  | oddParityMasterPotential
  | evenParityMasterPotential
  | horizonBoundaryCriterion
  | evenSectorCompleteness
  | arbitraryInitialDataStability
  | nonlinearMetricStability
  | sourcedRadiationSolution
  | stationaryOddDipole
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildScopeStatus where
  | derivedOddMasterPotential
  | derivedCorrectedEvenMasterPotential
  | explicitlyUnavailableInSource
  | wormholeMatchingAssumption
  | kruskalRegularityRequired
  | oddCompletenessEstablishedOnly
  | evenCompletenessExplicitlyUnproved
  | modeByModeArgumentNotArbitraryDataProof
  | nonlinearStabilityOutsideLinearScope
  | radiationApplicationAnticipatedNotCalculated
  | stationaryDipoleIsPhysicalRotation
  | outsideSelectedSourceScope
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildCoordinateDescription where
  | singularHorizonSchwarzschildComponents
  | regularHorizonKruskalComponents
  | uncorrectedEvenCanonicalComponents
  | correctedEvenCanonicalComponents
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildCoordinateTransformation where
  | horizonRegularKruskalChartChange
  | correctedEvenCanonicalGaugeChange
  | inadmissibleSingularHorizonGauge
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildPerturbationLaw where
  | firstOrderVacuumRicciEquation
deriving DecidableEq, Repr

def physicalSchwarzschildSourceBridgeAt :
    PhysicalSchwarzschildSource → PhysicalSchwarzschildSourceBridge → Prop
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .vacuumSchwarzschildExteriorBackground => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .firstOrderVacuumRicciVariation => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .tensorHarmonicParitySeparation => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .reggeWheelerCanonicalOddGaugeReduction => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .reggeWheelerOddRadialSystem => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .reggeWheelerOddMasterQDefinition => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .reggeWheelerTortoiseCoordinate => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .reggeWheelerOddPotentialFormula => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .reggeWheelerHomogeneousOddMasterEquation => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .reggeWheelerWormholeThroatMatching => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .reggeWheelerEvenConstraintWithoutEvenPotential => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .reggeWheelerEvenBoundaryAnalogyOnly => True
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .masterEquationDoesNotSupplyStabilityBoundaryProof => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .vacuumSchwarzschildExteriorBackground => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .firstOrderVacuumRicciVariation => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .tensorHarmonicParitySeparation => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .zerilliErrorsInOldEvenEquationsIdentified => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .zerilliCorrectedEvenRadialEquations => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .zerilliEvenAlgebraicConstraint => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .zerilliNonuniqueMasterTransformation => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .zerilliSolvedTransformationCoefficients => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .zerilliEvenTortoiseCoordinate => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .zerilliEvenPotentialFormula => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .zerilliHomogeneousEvenMasterEquation => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .zerilliRadiationApplicationAnticipatedOnly => True
  | .zerilli1970CorrectedEvenMasterPotential,
      .masterEquationDoesNotSupplyStabilityBoundaryProof => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vacuumSchwarzschildExteriorBackground => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .firstOrderVacuumRicciVariation => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .tensorHarmonicParitySeparation => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraCollapsedExteriorInterpretation => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraCorrectedOddRadialEquations => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraOddMasterQDefinition => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraOddPotentialFormula => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraKruskalHorizonRegularity => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraOddGrowingModeHorizonDivergence => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraEvenGrowingModeHorizonDivergence => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraOddDipoleNonstationaryGaugeRemoval => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraStationaryOddDipoleRotation => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraOddSturmLiouvilleCompleteness => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .vishveshwaraEvenCompletenessExplicitlyUnproved => True
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .masterEquationDoesNotSupplyStabilityBoundaryProof => True
  | _, _ => False

def physicalSchwarzschildWithheldSourceBridgeAt
    (source : PhysicalSchwarzschildSource)
    (withheld bridge : PhysicalSchwarzschildSourceBridge) : Prop :=
  physicalSchwarzschildSourceBridgeAt source bridge ∧ bridge ≠ withheld

def physicalSchwarzschildMassValueAt :
    PhysicalSchwarzschildBackground → ℚ
  | .fixedVacuumSchwarzschildExterior => 1
  | .fixedCollapsedSchwarzschildExterior => 1
  | .stationaryRotatingExterior => 1
  | .sourcedNonvacuumExterior => 2

def physicalSchwarzschildAngularMomentumValueAt :
    PhysicalSchwarzschildAngularMode → Nat
  | .radiativeQuadrupole => 2
  | .rotationalDipole => 1
  | .monopoleMassShift => 0

def physicalSchwarzschildSeparationParameterAt
    (angular : PhysicalSchwarzschildAngularMode) : ℚ :=
  let ell : ℚ := physicalSchwarzschildAngularMomentumValueAt angular
  (ell - 1) * (ell + 2) / 2

def physicalSchwarzschildOddPotentialValueAt
    (mass radius : ℚ) (angular : PhysicalSchwarzschildAngularMode) : ℚ :=
  let ell : ℚ := physicalSchwarzschildAngularMomentumValueAt angular
  (1 - 2 * mass / radius) *
    (ell * (ell + 1) / radius ^ 2 - 6 * mass / radius ^ 3)

def physicalSchwarzschildEvenPotentialValueAt
    (mass radius : ℚ) (angular : PhysicalSchwarzschildAngularMode) : ℚ :=
  let separation := physicalSchwarzschildSeparationParameterAt angular
  (1 - 2 * mass / radius) *
    ((2 * separation ^ 2 * (separation + 1) * radius ^ 3 +
          6 * separation ^ 2 * mass * radius ^ 2 +
          18 * separation * mass ^ 2 * radius + 18 * mass ^ 3) /
      (radius ^ 3 * (separation * radius + 3 * mass) ^ 2))

def physicalSchwarzschildPotentialValueAt
    (potential : PhysicalSchwarzschildPotential)
    (mass radius : ℚ) (angular : PhysicalSchwarzschildAngularMode) : ℚ :=
  match potential with
  | .reggeWheelerOddAxialPotential =>
      physicalSchwarzschildOddPotentialValueAt mass radius angular
  | .vishveshwaraOddAxialPotential =>
      physicalSchwarzschildOddPotentialValueAt mass radius angular
  | .zerilliEvenPolarPotential =>
      physicalSchwarzschildEvenPotentialValueAt mass radius angular
  | .unavailableReggeWheelerEvenPotential => 0

def physicalSchwarzschildScopeStatusAt :
    PhysicalSchwarzschildSource → PhysicalSchwarzschildScopeObligation →
      PhysicalSchwarzschildScopeStatus
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .oddParityMasterPotential => .derivedOddMasterPotential
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .evenParityMasterPotential => .explicitlyUnavailableInSource
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .horizonBoundaryCriterion => .wormholeMatchingAssumption
  | .zerilli1970CorrectedEvenMasterPotential,
      .evenParityMasterPotential => .derivedCorrectedEvenMasterPotential
  | .zerilli1970CorrectedEvenMasterPotential,
      .sourcedRadiationSolution => .radiationApplicationAnticipatedNotCalculated
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .oddParityMasterPotential => .derivedOddMasterPotential
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .horizonBoundaryCriterion => .kruskalRegularityRequired
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .evenSectorCompleteness => .evenCompletenessExplicitlyUnproved
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .arbitraryInitialDataStability => .modeByModeArgumentNotArbitraryDataProof
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .stationaryOddDipole => .stationaryDipoleIsPhysicalRotation
  | _, .nonlinearMetricStability => .nonlinearStabilityOutsideLinearScope
  | _, _ => .outsideSelectedSourceScope

def physicalSchwarzschildInterpretationPossibility :
    PossibilityStatusContext
      PhysicalSchwarzschildInterpretiveClaim PhysicalSchwarzschildSource where
  consideredPossibleAt
    | .oddParityHomogeneousMasterPotential,
        .reggeWheeler1957OddMasterAndWormholeBoundary => True
    | .oddParityHomogeneousMasterPotential,
        .vishveshwara1970KruskalBoundaryAndCompletenessGap => True
    | .evenParityHomogeneousMasterPotential, _ => True
    | .modeByModeKruskalGrowingModeExclusion,
        .vishveshwara1970KruskalBoundaryAndCompletenessGap => True
    | .completeEvenParityArbitraryInitialDataExpansion,
        .vishveshwara1970KruskalBoundaryAndCompletenessGap => True
    | .fullyNonlinearSchwarzschildStability, _ => True
    | .calculatedSourcedGravitationalRadiation,
        .zerilli1970CorrectedEvenMasterPotential => True
    | .stationaryOddDipoleRepresentsRotation,
        .vishveshwara1970KruskalBoundaryAndCompletenessGap => True
    | _, _ => False

def physicalSchwarzschildInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalSchwarzschildInterpretiveClaim PhysicalSchwarzschildSource where
  establishedAt
    | .oddParityHomogeneousMasterPotential,
        .reggeWheeler1957OddMasterAndWormholeBoundary => True
    | .oddParityHomogeneousMasterPotential,
        .vishveshwara1970KruskalBoundaryAndCompletenessGap => True
    | .evenParityHomogeneousMasterPotential,
        .zerilli1970CorrectedEvenMasterPotential => True
    | .modeByModeKruskalGrowingModeExclusion,
        .vishveshwara1970KruskalBoundaryAndCompletenessGap => True
    | .stationaryOddDipoleRepresentsRotation,
        .vishveshwara1970KruskalBoundaryAndCompletenessGap => True
    | _, _ => False

def physicalSchwarzschildBackgroundParadigm :
    BackgroundStructureContext PhysicalSchwarzschildBackground
      PhysicalSchwarzschildSystem where
  physicalStructure
    | .fixedVacuumSchwarzschildExterior => True
    | .fixedCollapsedSchwarzschildExterior => True
    | .stationaryRotatingExterior => True
    | .sourcedNonvacuumExterior => True
  dynamicallyRelevant
    | .fixedVacuumSchwarzschildExterior => True
    | .fixedCollapsedSchwarzschildExterior => True
    | .stationaryRotatingExterior => True
    | .sourcedNonvacuumExterior => True
  fixedIndependentlyOfSource
    | .fixedVacuumSchwarzschildExterior => True
    | .fixedCollapsedSchwarzschildExterior => True
    | _ => False
  governedByFieldEquation
    | .fixedVacuumSchwarzschildExterior,
        .reggeWheelerOddVacuumExterior => True
    | .fixedVacuumSchwarzschildExterior,
        .zerilliEvenVacuumExterior => True
    | .fixedCollapsedSchwarzschildExterior,
        .vishveshwaraOddCollapsedExterior => True
    | .fixedCollapsedSchwarzschildExterior,
        .vishveshwaraEvenCollapsedExterior => True
    | .sourcedNonvacuumExterior, .sourcedRadiativeExterior => True
    | _, _ => False

def physicalSchwarzschildCoordinateCovariance :
    LawCovarianceContext
      PhysicalSchwarzschildCoordinateDescription
        PhysicalSchwarzschildCoordinateTransformation
          PhysicalSchwarzschildPerturbationLaw where
  admissibleReexpression
    | .horizonRegularKruskalChartChange => True
    | .correctedEvenCanonicalGaugeChange => True
    | .inadmissibleSingularHorizonGauge => False
  reexpresses
    | .horizonRegularKruskalChartChange,
        .singularHorizonSchwarzschildComponents,
          .regularHorizonKruskalComponents => True
    | .correctedEvenCanonicalGaugeChange,
        .uncorrectedEvenCanonicalComponents,
          .correctedEvenCanonicalComponents => True
    | _, _, _ => False
  lawSatisfied
    | .firstOrderVacuumRicciEquation, _ => True

def physicalSchwarzschildGrowingModeExcludedAt :
    PhysicalSchwarzschildSource → PhysicalSchwarzschildBoundary →
      PhysicalSchwarzschildParity → PhysicalSchwarzschildFrequency → Prop
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .wormholeThroatMatching, .oddAxial,
        .imaginaryExponentiallyGrowingMode =>
          physicalSchwarzschildSourceBridgeAt
              .reggeWheeler1957OddMasterAndWormholeBoundary
                .reggeWheelerWormholeThroatMatching ∧
            physicalSchwarzschildSourceBridgeAt
              .reggeWheeler1957OddMasterAndWormholeBoundary
                .reggeWheelerOddPotentialFormula
  | .reggeWheeler1957OddMasterAndWormholeBoundary,
      .wormholeThroatMatching, .evenPolar,
        .imaginaryExponentiallyGrowingMode =>
          physicalSchwarzschildSourceBridgeAt
            .reggeWheeler1957OddMasterAndWormholeBoundary
              .reggeWheelerEvenBoundaryAnalogyOnly
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .kruskalHorizonRegularity, .oddAxial,
        .imaginaryExponentiallyGrowingMode =>
          physicalSchwarzschildSourceBridgeAt
              .vishveshwara1970KruskalBoundaryAndCompletenessGap
                .vishveshwaraKruskalHorizonRegularity ∧
            physicalSchwarzschildSourceBridgeAt
              .vishveshwara1970KruskalBoundaryAndCompletenessGap
                .vishveshwaraOddGrowingModeHorizonDivergence
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .kruskalHorizonRegularity, .evenPolar,
        .imaginaryExponentiallyGrowingMode =>
          physicalSchwarzschildSourceBridgeAt
              .vishveshwara1970KruskalBoundaryAndCompletenessGap
                .vishveshwaraKruskalHorizonRegularity ∧
            physicalSchwarzschildSourceBridgeAt
              .vishveshwara1970KruskalBoundaryAndCompletenessGap
                .vishveshwaraEvenGrowingModeHorizonDivergence
  | _, _, _, _ => False

def physicalSchwarzschildGrowingModeExcludedWithWithheldBridgeAt
    (source : PhysicalSchwarzschildSource)
    (withheld : PhysicalSchwarzschildSourceBridge)
    (boundary : PhysicalSchwarzschildBoundary)
    (parity : PhysicalSchwarzschildParity)
    (frequency : PhysicalSchwarzschildFrequency) : Prop :=
  physicalSchwarzschildGrowingModeExcludedAt
      source boundary parity frequency ∧
    physicalSchwarzschildWithheldSourceBridgeAt
      source withheld withheld

def physicalSchwarzschildModeCompletenessAt :
    PhysicalSchwarzschildSource → PhysicalSchwarzschildParity → Prop
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap, .oddAxial =>
      physicalSchwarzschildSourceBridgeAt
        .vishveshwara1970KruskalBoundaryAndCompletenessGap
          .vishveshwaraOddSturmLiouvilleCompleteness
  | _, _ => False

def physicalSchwarzschildDipoleStatusAt :
    PhysicalSchwarzschildSource → PhysicalSchwarzschildParity →
      PhysicalSchwarzschildAngularMode → PhysicalSchwarzschildFrequency →
        PhysicalSchwarzschildDipoleStatus
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .oddAxial, .rotationalDipole,
        .imaginaryExponentiallyGrowingMode =>
          .removableNonstationaryGaugeMode
  | .vishveshwara1970KruskalBoundaryAndCompletenessGap,
      .oddAxial, .rotationalDipole, .zeroStationaryMode =>
        .physicalStationaryRotation
  | _, _, _, _ => .outsideSelectedSourceScope

def physicalSchwarzschildValidAt :
    PhysicalSchwarzschildSystem → PhysicalSchwarzschildRegime → Prop
  | .reggeWheelerOddVacuumExterior,
      .reggeWheelerOddMasterReduction => True
  | .zerilliEvenVacuumExterior,
      .zerilliEvenMasterReduction => True
  | .vishveshwaraOddCollapsedExterior,
      .vishveshwaraOddMasterReduction => True
  | _, _ => False

def physicalSchwarzschildBackgroundSelectedAt :
    PhysicalSchwarzschildBackground → PhysicalSchwarzschildSystem →
      PhysicalSchwarzschildRegime → Prop
  | .fixedVacuumSchwarzschildExterior,
      .reggeWheelerOddVacuumExterior, regime =>
        physicalSchwarzschildValidAt .reggeWheelerOddVacuumExterior regime
  | .fixedVacuumSchwarzschildExterior,
      .zerilliEvenVacuumExterior, regime =>
        physicalSchwarzschildValidAt .zerilliEvenVacuumExterior regime
  | .fixedCollapsedSchwarzschildExterior,
      .vishveshwaraOddCollapsedExterior, regime =>
        physicalSchwarzschildValidAt .vishveshwaraOddCollapsedExterior regime
  | _, _, _ => False

def physicalSchwarzschildPerturbationSelectedAt :
    PhysicalSchwarzschildPerturbation → PhysicalSchwarzschildBackground →
      PhysicalSchwarzschildSystem → PhysicalSchwarzschildRegime → Prop
  | .reggeWheelerOddTensorHarmonic,
      .fixedVacuumSchwarzschildExterior,
        .reggeWheelerOddVacuumExterior, regime =>
          physicalSchwarzschildValidAt .reggeWheelerOddVacuumExterior regime
  | .zerilliEvenTensorHarmonic,
      .fixedVacuumSchwarzschildExterior,
        .zerilliEvenVacuumExterior, regime =>
          physicalSchwarzschildValidAt .zerilliEvenVacuumExterior regime
  | .vishveshwaraOddHigherTensorHarmonic,
      .fixedCollapsedSchwarzschildExterior,
        .vishveshwaraOddCollapsedExterior, regime =>
          physicalSchwarzschildValidAt .vishveshwaraOddCollapsedExterior regime
  | _, _, _, _ => False

def physicalSchwarzschildParityModeSelectedAt :
    PhysicalSchwarzschildPerturbation → PhysicalSchwarzschildParity →
      PhysicalSchwarzschildAngularMode → PhysicalSchwarzschildSystem →
        PhysicalSchwarzschildRegime → Prop
  | .reggeWheelerOddTensorHarmonic, .oddAxial, .radiativeQuadrupole,
      .reggeWheelerOddVacuumExterior, regime =>
        physicalSchwarzschildValidAt .reggeWheelerOddVacuumExterior regime
  | .zerilliEvenTensorHarmonic, .evenPolar, .radiativeQuadrupole,
      .zerilliEvenVacuumExterior, regime =>
        physicalSchwarzschildValidAt .zerilliEvenVacuumExterior regime
  | .vishveshwaraOddHigherTensorHarmonic, .oddAxial, .radiativeQuadrupole,
      .vishveshwaraOddCollapsedExterior, regime =>
        physicalSchwarzschildValidAt .vishveshwaraOddCollapsedExterior regime
  | _, _, _, _, _ => False

def physicalSchwarzschildCanonicalGaugeSelectedAt :
    PhysicalSchwarzschildGauge → PhysicalSchwarzschildPerturbation →
      PhysicalSchwarzschildSystem → PhysicalSchwarzschildRegime → Prop
  | .reggeWheelerCanonicalOddGauge, .reggeWheelerOddTensorHarmonic,
      .reggeWheelerOddVacuumExterior, regime =>
        physicalSchwarzschildValidAt
            .reggeWheelerOddVacuumExterior regime ∧
          physicalSchwarzschildSourceBridgeAt
            .reggeWheeler1957OddMasterAndWormholeBoundary
              .reggeWheelerCanonicalOddGaugeReduction
  | .zerilliCorrectedCanonicalEvenGauge, .zerilliEvenTensorHarmonic,
      .zerilliEvenVacuumExterior, regime =>
        physicalSchwarzschildValidAt
            .zerilliEvenVacuumExterior regime ∧
          physicalSchwarzschildSourceBridgeAt
            .zerilli1970CorrectedEvenMasterPotential
              .zerilliErrorsInOldEvenEquationsIdentified
  | .vishveshwaraCanonicalOddGauge,
      .vishveshwaraOddHigherTensorHarmonic,
        .vishveshwaraOddCollapsedExterior, regime =>
          physicalSchwarzschildValidAt
            .vishveshwaraOddCollapsedExterior regime
  | _, _, _, _ => False

def physicalSchwarzschildCoupledEquationsObtainedAt :
    PhysicalSchwarzschildCoupledEquation → PhysicalSchwarzschildPerturbation →
      PhysicalSchwarzschildGauge → PhysicalSchwarzschildSystem →
        PhysicalSchwarzschildRegime → Prop
  | .reggeWheelerOddRadialSystem,
      .reggeWheelerOddTensorHarmonic,
        .reggeWheelerCanonicalOddGauge,
          .reggeWheelerOddVacuumExterior, regime =>
            physicalSchwarzschildValidAt
                .reggeWheelerOddVacuumExterior regime ∧
              physicalSchwarzschildSourceBridgeAt
                .reggeWheeler1957OddMasterAndWormholeBoundary
                  .reggeWheelerOddRadialSystem
  | .zerilliCorrectedEvenFirstOrderSystem,
      .zerilliEvenTensorHarmonic,
        .zerilliCorrectedCanonicalEvenGauge,
          .zerilliEvenVacuumExterior, regime =>
            physicalSchwarzschildValidAt
                .zerilliEvenVacuumExterior regime ∧
              physicalSchwarzschildSourceBridgeAt
                  .zerilli1970CorrectedEvenMasterPotential
                    .zerilliCorrectedEvenRadialEquations ∧
                physicalSchwarzschildSourceBridgeAt
                  .zerilli1970CorrectedEvenMasterPotential
                    .zerilliEvenAlgebraicConstraint
  | .vishveshwaraCorrectedOddRadialSystem,
      .vishveshwaraOddHigherTensorHarmonic,
        .vishveshwaraCanonicalOddGauge,
          .vishveshwaraOddCollapsedExterior, regime =>
            physicalSchwarzschildValidAt
                .vishveshwaraOddCollapsedExterior regime ∧
              physicalSchwarzschildSourceBridgeAt
                .vishveshwara1970KruskalBoundaryAndCompletenessGap
                  .vishveshwaraCorrectedOddRadialEquations
  | _, _, _, _, _ => False

def physicalSchwarzschildMasterTransformationAt :
    PhysicalSchwarzschildMasterVariable →
      PhysicalSchwarzschildCoupledEquation → PhysicalSchwarzschildPerturbation →
        PhysicalSchwarzschildSystem → PhysicalSchwarzschildRegime → Prop
  | .reggeWheelerOddQ,
      .reggeWheelerOddRadialSystem,
        .reggeWheelerOddTensorHarmonic,
          .reggeWheelerOddVacuumExterior, regime =>
            physicalSchwarzschildValidAt
                .reggeWheelerOddVacuumExterior regime ∧
              physicalSchwarzschildSourceBridgeAt
                .reggeWheeler1957OddMasterAndWormholeBoundary
                  .reggeWheelerOddMasterQDefinition
  | .zerilliEvenTransformedK,
      .zerilliCorrectedEvenFirstOrderSystem,
        .zerilliEvenTensorHarmonic,
          .zerilliEvenVacuumExterior, regime =>
            physicalSchwarzschildValidAt
                .zerilliEvenVacuumExterior regime ∧
              physicalSchwarzschildSourceBridgeAt
                  .zerilli1970CorrectedEvenMasterPotential
                    .zerilliNonuniqueMasterTransformation ∧
                physicalSchwarzschildSourceBridgeAt
                  .zerilli1970CorrectedEvenMasterPotential
                    .zerilliSolvedTransformationCoefficients
  | .vishveshwaraOddQ,
      .vishveshwaraCorrectedOddRadialSystem,
        .vishveshwaraOddHigherTensorHarmonic,
          .vishveshwaraOddCollapsedExterior, regime =>
            physicalSchwarzschildValidAt
                .vishveshwaraOddCollapsedExterior regime ∧
              physicalSchwarzschildSourceBridgeAt
                .vishveshwara1970KruskalBoundaryAndCompletenessGap
                  .vishveshwaraOddMasterQDefinition
  | _, _, _, _, _ => False

def physicalSchwarzschildTortoiseCoordinateIntroducedAt :
    PhysicalSchwarzschildCoordinate → PhysicalSchwarzschildBackground →
      PhysicalSchwarzschildSystem → PhysicalSchwarzschildRegime → Prop
  | .exteriorTortoiseCoordinate, .fixedVacuumSchwarzschildExterior,
      .reggeWheelerOddVacuumExterior, regime =>
        physicalSchwarzschildValidAt
            .reggeWheelerOddVacuumExterior regime ∧
          physicalSchwarzschildSourceBridgeAt
            .reggeWheeler1957OddMasterAndWormholeBoundary
              .reggeWheelerTortoiseCoordinate
  | .exteriorTortoiseCoordinate, .fixedVacuumSchwarzschildExterior,
      .zerilliEvenVacuumExterior, regime =>
        physicalSchwarzschildValidAt
            .zerilliEvenVacuumExterior regime ∧
          physicalSchwarzschildSourceBridgeAt
            .zerilli1970CorrectedEvenMasterPotential
              .zerilliEvenTortoiseCoordinate
  | .exteriorTortoiseCoordinate, .fixedCollapsedSchwarzschildExterior,
      .vishveshwaraOddCollapsedExterior, regime =>
        physicalSchwarzschildValidAt
          .vishveshwaraOddCollapsedExterior regime
  | _, _, _, _ => False

def physicalSchwarzschildEffectivePotentialCalculatedAt :
    PhysicalSchwarzschildPotential → PhysicalSchwarzschildMasterVariable →
      PhysicalSchwarzschildBackground → PhysicalSchwarzschildAngularMode →
        PhysicalSchwarzschildSystem → PhysicalSchwarzschildRegime → Prop
  | .reggeWheelerOddAxialPotential, .reggeWheelerOddQ,
      .fixedVacuumSchwarzschildExterior, .radiativeQuadrupole,
        .reggeWheelerOddVacuumExterior, regime =>
          physicalSchwarzschildValidAt
              .reggeWheelerOddVacuumExterior regime ∧
            physicalSchwarzschildSourceBridgeAt
              .reggeWheeler1957OddMasterAndWormholeBoundary
                .reggeWheelerOddPotentialFormula
  | .zerilliEvenPolarPotential, .zerilliEvenTransformedK,
      .fixedVacuumSchwarzschildExterior, .radiativeQuadrupole,
        .zerilliEvenVacuumExterior, regime =>
          physicalSchwarzschildValidAt
              .zerilliEvenVacuumExterior regime ∧
            physicalSchwarzschildSourceBridgeAt
              .zerilli1970CorrectedEvenMasterPotential
                .zerilliEvenPotentialFormula
  | .vishveshwaraOddAxialPotential, .vishveshwaraOddQ,
      .fixedCollapsedSchwarzschildExterior, .radiativeQuadrupole,
        .vishveshwaraOddCollapsedExterior, regime =>
          physicalSchwarzschildValidAt
              .vishveshwaraOddCollapsedExterior regime ∧
            physicalSchwarzschildSourceBridgeAt
              .vishveshwara1970KruskalBoundaryAndCompletenessGap
                .vishveshwaraOddPotentialFormula
  | _, _, _, _, _, _ => False

def physicalSchwarzschildMasterEquationDerivedAt :
    PhysicalSchwarzschildMasterEquation → PhysicalSchwarzschildMasterVariable →
      PhysicalSchwarzschildCoordinate → PhysicalSchwarzschildPotential →
        PhysicalSchwarzschildFrequency → PhysicalSchwarzschildSystem →
          PhysicalSchwarzschildRegime → Prop
  | .reggeWheelerOddHomogeneousMasterEquation,
      .reggeWheelerOddQ, .exteriorTortoiseCoordinate,
        .reggeWheelerOddAxialPotential, .realOscillatoryMode,
          .reggeWheelerOddVacuumExterior, regime =>
            physicalSchwarzschildValidAt
                .reggeWheelerOddVacuumExterior regime ∧
              physicalSchwarzschildSourceBridgeAt
                .reggeWheeler1957OddMasterAndWormholeBoundary
                  .reggeWheelerHomogeneousOddMasterEquation
  | .zerilliEvenHomogeneousMasterEquation,
      .zerilliEvenTransformedK, .exteriorTortoiseCoordinate,
        .zerilliEvenPolarPotential, .realOscillatoryMode,
          .zerilliEvenVacuumExterior, regime =>
            physicalSchwarzschildValidAt
                .zerilliEvenVacuumExterior regime ∧
              physicalSchwarzschildSourceBridgeAt
                .zerilli1970CorrectedEvenMasterPotential
                  .zerilliHomogeneousEvenMasterEquation
  | .vishveshwaraOddHomogeneousMasterEquation,
      .vishveshwaraOddQ, .exteriorTortoiseCoordinate,
        .vishveshwaraOddAxialPotential, .imaginaryExponentiallyGrowingMode,
          .vishveshwaraOddCollapsedExterior, regime =>
            physicalSchwarzschildValidAt
              .vishveshwaraOddCollapsedExterior regime
  | _, _, _, _, _, _, _ => False

def physicalSchwarzschildHomogeneousScopeRetainedAt :
    PhysicalSchwarzschildMasterEquation → PhysicalSchwarzschildPerturbation →
      PhysicalSchwarzschildSystem → PhysicalSchwarzschildRegime → Prop
  | .reggeWheelerOddHomogeneousMasterEquation,
      .reggeWheelerOddTensorHarmonic,
        .reggeWheelerOddVacuumExterior, regime =>
          physicalSchwarzschildValidAt .reggeWheelerOddVacuumExterior regime
  | .zerilliEvenHomogeneousMasterEquation,
      .zerilliEvenTensorHarmonic,
        .zerilliEvenVacuumExterior, regime =>
          physicalSchwarzschildValidAt .zerilliEvenVacuumExterior regime
  | .vishveshwaraOddHomogeneousMasterEquation,
      .vishveshwaraOddHigherTensorHarmonic,
        .vishveshwaraOddCollapsedExterior, regime =>
          physicalSchwarzschildValidAt .vishveshwaraOddCollapsedExterior regime
  | _, _, _, _ => False

def physicalSchwarzschildStabilityNotSuppliedAt :
    PhysicalSchwarzschildMasterEquation → PhysicalSchwarzschildBackground →
      PhysicalSchwarzschildSystem → PhysicalSchwarzschildRegime → Prop
  | .reggeWheelerOddHomogeneousMasterEquation,
      .fixedVacuumSchwarzschildExterior,
        .reggeWheelerOddVacuumExterior, regime =>
          physicalSchwarzschildValidAt
              .reggeWheelerOddVacuumExterior regime ∧
            physicalSchwarzschildSourceBridgeAt
              .reggeWheeler1957OddMasterAndWormholeBoundary
                .masterEquationDoesNotSupplyStabilityBoundaryProof
  | .zerilliEvenHomogeneousMasterEquation,
      .fixedVacuumSchwarzschildExterior,
        .zerilliEvenVacuumExterior, regime =>
          physicalSchwarzschildValidAt
              .zerilliEvenVacuumExterior regime ∧
            physicalSchwarzschildSourceBridgeAt
              .zerilli1970CorrectedEvenMasterPotential
                .masterEquationDoesNotSupplyStabilityBoundaryProof
  | .vishveshwaraOddHomogeneousMasterEquation,
      .fixedCollapsedSchwarzschildExterior,
        .vishveshwaraOddCollapsedExterior, regime =>
          physicalSchwarzschildValidAt
              .vishveshwaraOddCollapsedExterior regime ∧
            physicalSchwarzschildSourceBridgeAt
              .vishveshwara1970KruskalBoundaryAndCompletenessGap
                .masterEquationDoesNotSupplyStabilityBoundaryProof
  | _, _, _, _ => False

def physicalReggeWheelerOddMasterContext :
    SchwarzschildMasterEquationContext
      PhysicalSchwarzschildSystem PhysicalSchwarzschildBackground
        PhysicalSchwarzschildPerturbation PhysicalSchwarzschildParity
          PhysicalSchwarzschildAngularMode PhysicalSchwarzschildGauge
            PhysicalSchwarzschildCoupledEquation
              PhysicalSchwarzschildMasterVariable PhysicalSchwarzschildCoordinate
                PhysicalSchwarzschildPotential PhysicalSchwarzschildMasterEquation
                  PhysicalSchwarzschildFrequency PhysicalSchwarzschildRegime where
  selectedSystem := .reggeWheelerOddVacuumExterior
  selectedBackgroundMetric := .fixedVacuumSchwarzschildExterior
  selectedPerturbation := .reggeWheelerOddTensorHarmonic
  selectedParity := .oddAxial
  selectedAngularMode := .radiativeQuadrupole
  selectedCanonicalGauge := .reggeWheelerCanonicalOddGauge
  selectedCoupledEquations := .reggeWheelerOddRadialSystem
  selectedMasterVariable := .reggeWheelerOddQ
  selectedTortoiseCoordinate := .exteriorTortoiseCoordinate
  selectedEffectivePotential := .reggeWheelerOddAxialPotential
  selectedMasterEquation := .reggeWheelerOddHomogeneousMasterEquation
  selectedFrequency := .realOscillatoryMode
  selectedRegime := .reggeWheelerOddMasterReduction
  validity := ⟨physicalSchwarzschildValidAt⟩
  systemSelectedAt := physicalSchwarzschildValidAt
  schwarzschildVacuumBackgroundSelectedAt :=
    physicalSchwarzschildBackgroundSelectedAt
  linearPerturbationSelectedAt := physicalSchwarzschildPerturbationSelectedAt
  parityAngularModeSelectedAt := physicalSchwarzschildParityModeSelectedAt
  canonicalGaugeSelectedAt := physicalSchwarzschildCanonicalGaugeSelectedAt
  coupledEquationSystemObtainedAt :=
    physicalSchwarzschildCoupledEquationsObtainedAt
  masterVariableTransformationCalculatedAt :=
    physicalSchwarzschildMasterTransformationAt
  tortoiseCoordinateIntroducedAt :=
    physicalSchwarzschildTortoiseCoordinateIntroducedAt
  effectivePotentialCalculatedAt :=
    physicalSchwarzschildEffectivePotentialCalculatedAt
  schrodingerMasterEquationDerivedAt :=
    physicalSchwarzschildMasterEquationDerivedAt
  homogeneousLinearScopeRetainedAt :=
    physicalSchwarzschildHomogeneousScopeRetainedAt
  stabilityConclusionNotSuppliedAt :=
    physicalSchwarzschildStabilityNotSuppliedAt

def physicalReggeWheelerOddMasterModel :=
  physicalReggeWheelerOddMasterContext.selectedModel

def physicalZerilliEvenMasterContext :
    SchwarzschildMasterEquationContext
      PhysicalSchwarzschildSystem PhysicalSchwarzschildBackground
        PhysicalSchwarzschildPerturbation PhysicalSchwarzschildParity
          PhysicalSchwarzschildAngularMode PhysicalSchwarzschildGauge
            PhysicalSchwarzschildCoupledEquation
              PhysicalSchwarzschildMasterVariable PhysicalSchwarzschildCoordinate
                PhysicalSchwarzschildPotential PhysicalSchwarzschildMasterEquation
                  PhysicalSchwarzschildFrequency PhysicalSchwarzschildRegime :=
  { physicalReggeWheelerOddMasterContext with
    selectedSystem := .zerilliEvenVacuumExterior
    selectedPerturbation := .zerilliEvenTensorHarmonic
    selectedParity := .evenPolar
    selectedCanonicalGauge := .zerilliCorrectedCanonicalEvenGauge
    selectedCoupledEquations := .zerilliCorrectedEvenFirstOrderSystem
    selectedMasterVariable := .zerilliEvenTransformedK
    selectedEffectivePotential := .zerilliEvenPolarPotential
    selectedMasterEquation := .zerilliEvenHomogeneousMasterEquation
    selectedRegime := .zerilliEvenMasterReduction }

def physicalZerilliEvenMasterModel :=
  physicalZerilliEvenMasterContext.selectedModel

def physicalVishveshwaraOddMasterContext :
    SchwarzschildMasterEquationContext
      PhysicalSchwarzschildSystem PhysicalSchwarzschildBackground
        PhysicalSchwarzschildPerturbation PhysicalSchwarzschildParity
          PhysicalSchwarzschildAngularMode PhysicalSchwarzschildGauge
            PhysicalSchwarzschildCoupledEquation
              PhysicalSchwarzschildMasterVariable PhysicalSchwarzschildCoordinate
                PhysicalSchwarzschildPotential PhysicalSchwarzschildMasterEquation
                  PhysicalSchwarzschildFrequency PhysicalSchwarzschildRegime :=
  { physicalReggeWheelerOddMasterContext with
    selectedSystem := .vishveshwaraOddCollapsedExterior
    selectedBackgroundMetric := .fixedCollapsedSchwarzschildExterior
    selectedPerturbation := .vishveshwaraOddHigherTensorHarmonic
    selectedCanonicalGauge := .vishveshwaraCanonicalOddGauge
    selectedCoupledEquations := .vishveshwaraCorrectedOddRadialSystem
    selectedMasterVariable := .vishveshwaraOddQ
    selectedEffectivePotential := .vishveshwaraOddAxialPotential
    selectedMasterEquation := .vishveshwaraOddHomogeneousMasterEquation
    selectedFrequency := .imaginaryExponentiallyGrowingMode
    selectedRegime := .vishveshwaraOddMasterReduction }

def physicalVishveshwaraOddMasterModel :=
  physicalVishveshwaraOddMasterContext.selectedModel

def physicalReggeWheelerWithoutOddGaugeContext :=
  { physicalReggeWheelerOddMasterContext with
    selectedCanonicalGauge := PhysicalSchwarzschildGauge.unfixedTensorGauge }

def physicalReggeWheelerWithoutOddGaugeModel :=
  physicalReggeWheelerWithoutOddGaugeContext.selectedModel

def physicalReggeWheelerWithoutMasterTransformationContext :=
  { physicalReggeWheelerOddMasterContext with
    masterVariableTransformationCalculatedAt :=
      fun masterVariable equations perturbation system regime =>
        physicalSchwarzschildMasterTransformationAt
            masterVariable equations perturbation system regime ∧
          physicalSchwarzschildWithheldSourceBridgeAt
            .reggeWheeler1957OddMasterAndWormholeBoundary
              .reggeWheelerOddMasterQDefinition
                .reggeWheelerOddMasterQDefinition }

def physicalReggeWheelerWithoutMasterTransformationModel :=
  physicalReggeWheelerWithoutMasterTransformationContext.selectedModel

def physicalReggeWheelerWithZerilliEvenPotentialContext :=
  { physicalReggeWheelerOddMasterContext with
    selectedEffectivePotential :=
      PhysicalSchwarzschildPotential.zerilliEvenPolarPotential }

def physicalReggeWheelerWithZerilliEvenPotentialModel :=
  physicalReggeWheelerWithZerilliEvenPotentialContext.selectedModel

def physicalReggeWheelerWithUnconstructedEvenMasterContext :=
  { physicalReggeWheelerOddMasterContext with
    selectedParity := PhysicalSchwarzschildParity.evenPolar
    selectedCoupledEquations :=
      PhysicalSchwarzschildCoupledEquation.reggeWheelerUncorrectedEvenRadialSystem
    selectedMasterVariable :=
      PhysicalSchwarzschildMasterVariable.unconstructedReggeWheelerEvenVariable
    selectedEffectivePotential :=
      PhysicalSchwarzschildPotential.unavailableReggeWheelerEvenPotential }

def physicalReggeWheelerWithUnconstructedEvenMasterModel :=
  physicalReggeWheelerWithUnconstructedEvenMasterContext.selectedModel

def physicalZerilliWithoutCorrectedEvenEquationsContext :=
  { physicalZerilliEvenMasterContext with
    coupledEquationSystemObtainedAt :=
      fun equations perturbation gauge system regime =>
        physicalSchwarzschildCoupledEquationsObtainedAt
            equations perturbation gauge system regime ∧
          physicalSchwarzschildWithheldSourceBridgeAt
            .zerilli1970CorrectedEvenMasterPotential
              .zerilliCorrectedEvenRadialEquations
                .zerilliCorrectedEvenRadialEquations }

def physicalZerilliWithoutCorrectedEvenEquationsModel :=
  physicalZerilliWithoutCorrectedEvenEquationsContext.selectedModel

def physicalZerilliWithoutAlgebraicConstraintContext :=
  { physicalZerilliEvenMasterContext with
    coupledEquationSystemObtainedAt :=
      fun equations perturbation gauge system regime =>
        physicalSchwarzschildCoupledEquationsObtainedAt
            equations perturbation gauge system regime ∧
          physicalSchwarzschildWithheldSourceBridgeAt
            .zerilli1970CorrectedEvenMasterPotential
              .zerilliEvenAlgebraicConstraint
                .zerilliEvenAlgebraicConstraint }

def physicalZerilliWithoutAlgebraicConstraintModel :=
  physicalZerilliWithoutAlgebraicConstraintContext.selectedModel

def physicalZerilliWithoutSolvedTransformationContext :=
  { physicalZerilliEvenMasterContext with
    masterVariableTransformationCalculatedAt :=
      fun masterVariable equations perturbation system regime =>
        physicalSchwarzschildMasterTransformationAt
            masterVariable equations perturbation system regime ∧
          physicalSchwarzschildWithheldSourceBridgeAt
            .zerilli1970CorrectedEvenMasterPotential
              .zerilliSolvedTransformationCoefficients
                .zerilliSolvedTransformationCoefficients }

def physicalZerilliWithoutSolvedTransformationModel :=
  physicalZerilliWithoutSolvedTransformationContext.selectedModel

def physicalZerilliWithReggeWheelerOddPotentialContext :=
  { physicalZerilliEvenMasterContext with
    selectedEffectivePotential :=
      PhysicalSchwarzschildPotential.reggeWheelerOddAxialPotential }

def physicalZerilliWithReggeWheelerOddPotentialModel :=
  physicalZerilliWithReggeWheelerOddPotentialContext.selectedModel

def physicalZerilliWithoutTortoiseCoordinateContext :=
  { physicalZerilliEvenMasterContext with
    selectedTortoiseCoordinate :=
      PhysicalSchwarzschildCoordinate.singularSchwarzschildHorizonCoordinate }

def physicalZerilliWithoutTortoiseCoordinateModel :=
  physicalZerilliWithoutTortoiseCoordinateContext.selectedModel

def physicalZerilliWithSourcedRadiationContext :=
  { physicalZerilliEvenMasterContext with
    selectedMasterEquation :=
      PhysicalSchwarzschildMasterEquation.sourcedInhomogeneousRadiationEquation }

def physicalZerilliWithSourcedRadiationModel :=
  physicalZerilliWithSourcedRadiationContext.selectedModel

def physicalZerilliWithUnprovedStabilityClaimContext :=
  { physicalZerilliEvenMasterContext with
    stabilityConclusionNotSuppliedAt := fun _ _ _ _ => False }

def physicalZerilliWithUnprovedStabilityClaimModel :=
  physicalZerilliWithUnprovedStabilityClaimContext.selectedModel

def physicalVishveshwaraWithoutCorrectedOddEquationsContext :=
  { physicalVishveshwaraOddMasterContext with
    coupledEquationSystemObtainedAt :=
      fun equations perturbation gauge system regime =>
        physicalSchwarzschildCoupledEquationsObtainedAt
            equations perturbation gauge system regime ∧
          physicalSchwarzschildWithheldSourceBridgeAt
            .vishveshwara1970KruskalBoundaryAndCompletenessGap
              .vishveshwaraCorrectedOddRadialEquations
                .vishveshwaraCorrectedOddRadialEquations }

def physicalVishveshwaraWithoutCorrectedOddEquationsModel :=
  physicalVishveshwaraWithoutCorrectedOddEquationsContext.selectedModel

def physicalVishveshwaraWithEvenMasterSubstitutionContext :=
  { physicalVishveshwaraOddMasterContext with
    selectedParity := PhysicalSchwarzschildParity.evenPolar
    selectedMasterVariable :=
      PhysicalSchwarzschildMasterVariable.zerilliEvenTransformedK
    selectedEffectivePotential :=
      PhysicalSchwarzschildPotential.zerilliEvenPolarPotential }

def physicalVishveshwaraWithEvenMasterSubstitutionModel :=
  physicalVishveshwaraWithEvenMasterSubstitutionContext.selectedModel

def physicalVishveshwaraWithRotationalDipoleSubstitutionContext :=
  { physicalVishveshwaraOddMasterContext with
    selectedPerturbation :=
      PhysicalSchwarzschildPerturbation.vishveshwaraStationaryRotationalDipole
    selectedAngularMode :=
      PhysicalSchwarzschildAngularMode.rotationalDipole
    selectedFrequency := PhysicalSchwarzschildFrequency.zeroStationaryMode }

def physicalVishveshwaraWithRotationalDipoleSubstitutionModel :=
  physicalVishveshwaraWithRotationalDipoleSubstitutionContext.selectedModel

theorem physical_regge_wheeler_odd_master_reduction_is_nonvacuous :
    physicalReggeWheelerOddMasterModel
      |>.NonvacuousSchwarzschildMasterEquationReductionAt := by
  simp [SchwarzschildMasterEquationModel.NonvacuousSchwarzschildMasterEquationReductionAt,
    SchwarzschildMasterEquationModel.LinearModeSetup,
    physicalReggeWheelerOddMasterModel, physicalReggeWheelerOddMasterContext,
    physicalSchwarzschildValidAt, physicalSchwarzschildBackgroundSelectedAt,
    physicalSchwarzschildPerturbationSelectedAt,
    physicalSchwarzschildParityModeSelectedAt,
    physicalSchwarzschildCanonicalGaugeSelectedAt,
    physicalSchwarzschildCoupledEquationsObtainedAt,
    physicalSchwarzschildMasterTransformationAt,
    physicalSchwarzschildTortoiseCoordinateIntroducedAt,
    physicalSchwarzschildEffectivePotentialCalculatedAt,
    physicalSchwarzschildMasterEquationDerivedAt,
    physicalSchwarzschildHomogeneousScopeRetainedAt,
    physicalSchwarzschildStabilityNotSuppliedAt,
    physicalSchwarzschildSourceBridgeAt, selectedModel, modelAt]

theorem physical_zerilli_even_master_reduction_is_nonvacuous :
    physicalZerilliEvenMasterModel
      |>.NonvacuousSchwarzschildMasterEquationReductionAt := by
  simp [SchwarzschildMasterEquationModel.NonvacuousSchwarzschildMasterEquationReductionAt,
    SchwarzschildMasterEquationModel.LinearModeSetup,
    physicalZerilliEvenMasterModel, physicalZerilliEvenMasterContext,
    physicalReggeWheelerOddMasterContext,
    physicalSchwarzschildValidAt, physicalSchwarzschildBackgroundSelectedAt,
    physicalSchwarzschildPerturbationSelectedAt,
    physicalSchwarzschildParityModeSelectedAt,
    physicalSchwarzschildCanonicalGaugeSelectedAt,
    physicalSchwarzschildCoupledEquationsObtainedAt,
    physicalSchwarzschildMasterTransformationAt,
    physicalSchwarzschildTortoiseCoordinateIntroducedAt,
    physicalSchwarzschildEffectivePotentialCalculatedAt,
    physicalSchwarzschildMasterEquationDerivedAt,
    physicalSchwarzschildHomogeneousScopeRetainedAt,
    physicalSchwarzschildStabilityNotSuppliedAt,
    physicalSchwarzschildSourceBridgeAt, selectedModel, modelAt]

theorem physical_vishveshwara_odd_master_reduction_is_nonvacuous :
    physicalVishveshwaraOddMasterModel
      |>.NonvacuousSchwarzschildMasterEquationReductionAt := by
  simp [SchwarzschildMasterEquationModel.NonvacuousSchwarzschildMasterEquationReductionAt,
    SchwarzschildMasterEquationModel.LinearModeSetup,
    physicalVishveshwaraOddMasterModel, physicalVishveshwaraOddMasterContext,
    physicalReggeWheelerOddMasterContext,
    physicalSchwarzschildValidAt, physicalSchwarzschildBackgroundSelectedAt,
    physicalSchwarzschildPerturbationSelectedAt,
    physicalSchwarzschildParityModeSelectedAt,
    physicalSchwarzschildCanonicalGaugeSelectedAt,
    physicalSchwarzschildCoupledEquationsObtainedAt,
    physicalSchwarzschildMasterTransformationAt,
    physicalSchwarzschildTortoiseCoordinateIntroducedAt,
    physicalSchwarzschildEffectivePotentialCalculatedAt,
    physicalSchwarzschildMasterEquationDerivedAt,
    physicalSchwarzschildHomogeneousScopeRetainedAt,
    physicalSchwarzschildStabilityNotSuppliedAt,
    physicalSchwarzschildSourceBridgeAt, selectedModel, modelAt]

theorem odd_and_even_schwarzschild_potentials_are_physically_distinct :
    physicalSchwarzschildSeparationParameterAt .radiativeQuadrupole = 2 ∧
      physicalSchwarzschildPotentialValueAt
          .reggeWheelerOddAxialPotential 1 4 .radiativeQuadrupole = 9 / 64 ∧
        physicalSchwarzschildPotentialValueAt
            .vishveshwaraOddAxialPotential 1 4 .radiativeQuadrupole = 9 / 64 ∧
          physicalSchwarzschildPotentialValueAt
              .zerilliEvenPolarPotential 1 4 .radiativeQuadrupole = 1041 / 7744 ∧
            physicalSchwarzschildPotentialValueAt
                .reggeWheelerOddAxialPotential 1 4 .radiativeQuadrupole ≠
              physicalSchwarzschildPotentialValueAt
                .zerilliEvenPolarPotential 1 4 .radiativeQuadrupole := by
  norm_num [physicalSchwarzschildSeparationParameterAt,
    physicalSchwarzschildAngularMomentumValueAt,
    physicalSchwarzschildPotentialValueAt,
    physicalSchwarzschildOddPotentialValueAt,
    physicalSchwarzschildEvenPotentialValueAt]

theorem fixed_schwarzschild_background_is_not_full_background_independence :
    physicalSchwarzschildBackgroundParadigm.FixedPhysicalBackground
        .fixedVacuumSchwarzschildExterior ∧
      ¬physicalSchwarzschildBackgroundParadigm.BackgroundIndependent := by
  have fixed :
      physicalSchwarzschildBackgroundParadigm.FixedPhysicalBackground
        .fixedVacuumSchwarzschildExterior := by
    simp [BackgroundStructureContext.FixedPhysicalBackground,
      physicalSchwarzschildBackgroundParadigm]
  refine ⟨fixed, ?_⟩
  intro independent
  exact
    background_independence_excludes_fixed_physical_background
      physicalSchwarzschildBackgroundParadigm independent
        .fixedVacuumSchwarzschildExterior fixed

theorem kruskal_redescription_preserves_linearized_vacuum_equation :
    physicalSchwarzschildCoordinateCovariance.NonvacuousLawCovariant
        .firstOrderVacuumRicciEquation ∧
      physicalSchwarzschildCoordinateCovariance.admissibleReexpression
          .horizonRegularKruskalChartChange ∧
        physicalSchwarzschildCoordinateCovariance.reexpresses
            .horizonRegularKruskalChartChange
              .singularHorizonSchwarzschildComponents
                .regularHorizonKruskalComponents ∧
          ¬physicalSchwarzschildCoordinateCovariance.admissibleReexpression
              .inadmissibleSingularHorizonGauge := by
  refine ⟨⟨?_, ?_⟩, trivial, trivial, id⟩
  · intro transformation first second admissible reexpression
    simp [physicalSchwarzschildCoordinateCovariance]
  · exact
      ⟨.horizonRegularKruskalChartChange,
        .singularHorizonSchwarzschildComponents,
        .regularHorizonKruskalComponents, trivial, trivial⟩

theorem schwarzschild_even_completeness_and_nonlinear_stability_remain_unestablished :
    physicalSchwarzschildInterpretationPossibility.TentativeAt
        physicalSchwarzschildInterpretationEstablishment
          .evenParityHomogeneousMasterPotential
            .reggeWheeler1957OddMasterAndWormholeBoundary ∧
      physicalSchwarzschildInterpretationPossibility.TentativeAt
          physicalSchwarzschildInterpretationEstablishment
            .completeEvenParityArbitraryInitialDataExpansion
              .vishveshwara1970KruskalBoundaryAndCompletenessGap ∧
        physicalSchwarzschildInterpretationPossibility.TentativeAt
            physicalSchwarzschildInterpretationEstablishment
              .fullyNonlinearSchwarzschildStability
                .vishveshwara1970KruskalBoundaryAndCompletenessGap ∧
          physicalSchwarzschildInterpretationPossibility.TentativeAt
              physicalSchwarzschildInterpretationEstablishment
                .calculatedSourcedGravitationalRadiation
                  .zerilli1970CorrectedEvenMasterPotential := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalSchwarzschildInterpretationPossibility,
    physicalSchwarzschildInterpretationEstablishment]

theorem
    schwarzschild_master_reduction_distinguishes_axial_polar_kruskal_gauge_potentials_and_scope :
    physicalReggeWheelerOddMasterModel.parity ≠
        physicalZerilliEvenMasterModel.parity ∧
      physicalReggeWheelerOddMasterModel.perturbation ≠
          physicalZerilliEvenMasterModel.perturbation ∧
        physicalReggeWheelerOddMasterModel.canonicalGauge ≠
            physicalZerilliEvenMasterModel.canonicalGauge ∧
          physicalReggeWheelerOddMasterModel.coupledEquations ≠
              physicalZerilliEvenMasterModel.coupledEquations ∧
            physicalReggeWheelerOddMasterModel.masterVariable ≠
                physicalZerilliEvenMasterModel.masterVariable ∧
              physicalReggeWheelerOddMasterModel.effectivePotential ≠
                  physicalZerilliEvenMasterModel.effectivePotential ∧
                physicalReggeWheelerOddMasterModel.masterEquation ≠
                    physicalZerilliEvenMasterModel.masterEquation ∧
                  physicalReggeWheelerOddMasterModel.regime ≠
                      physicalZerilliEvenMasterModel.regime ∧
                    physicalReggeWheelerOddMasterModel.backgroundMetric ≠
                        physicalVishveshwaraOddMasterModel.backgroundMetric ∧
                      physicalReggeWheelerOddMasterModel.frequency ≠
                          physicalVishveshwaraOddMasterModel.frequency ∧
                        physicalSchwarzschildAngularMomentumValueAt
                            .radiativeQuadrupole = 2 ∧
                          physicalSchwarzschildAngularMomentumValueAt
                              .rotationalDipole = 1 ∧
                            physicalSchwarzschildSeparationParameterAt
                                .radiativeQuadrupole = 2 ∧
                              physicalSchwarzschildPotentialValueAt
                                  .reggeWheelerOddAxialPotential 1 4
                                    .radiativeQuadrupole = 9 / 64 ∧
                                physicalSchwarzschildPotentialValueAt
                                    .vishveshwaraOddAxialPotential 1 4
                                      .radiativeQuadrupole = 9 / 64 ∧
                                  physicalSchwarzschildPotentialValueAt
                                      .zerilliEvenPolarPotential 1 4
                                        .radiativeQuadrupole = 1041 / 7744 ∧
                                    physicalSchwarzschildPotentialValueAt
                                        .reggeWheelerOddAxialPotential 1 4
                                          .radiativeQuadrupole ≠
                                      physicalSchwarzschildPotentialValueAt
                                        .zerilliEvenPolarPotential 1 4
                                          .radiativeQuadrupole ∧
                                      physicalSchwarzschildSourceBridgeAt
                                          .reggeWheeler1957OddMasterAndWormholeBoundary
                                            .reggeWheelerOddMasterQDefinition ∧
                                        physicalSchwarzschildSourceBridgeAt
                                            .reggeWheeler1957OddMasterAndWormholeBoundary
                                              .reggeWheelerEvenConstraintWithoutEvenPotential ∧
                                          ¬physicalSchwarzschildSourceBridgeAt
                                              .reggeWheeler1957OddMasterAndWormholeBoundary
                                                .zerilliEvenPotentialFormula ∧
                                            physicalSchwarzschildSourceBridgeAt
                                                .zerilli1970CorrectedEvenMasterPotential
                                                  .zerilliErrorsInOldEvenEquationsIdentified ∧
                                              physicalSchwarzschildSourceBridgeAt
                                                  .zerilli1970CorrectedEvenMasterPotential
                                                    .zerilliCorrectedEvenRadialEquations ∧
                                                physicalSchwarzschildSourceBridgeAt
                                                    .zerilli1970CorrectedEvenMasterPotential
                                                      .zerilliEvenAlgebraicConstraint ∧
                                                  physicalSchwarzschildSourceBridgeAt
                                                      .zerilli1970CorrectedEvenMasterPotential
                                                        .zerilliNonuniqueMasterTransformation ∧
                                                    physicalSchwarzschildSourceBridgeAt
                                                        .zerilli1970CorrectedEvenMasterPotential
                                                          .zerilliSolvedTransformationCoefficients ∧
                                                      physicalSchwarzschildSourceBridgeAt
                                                          .zerilli1970CorrectedEvenMasterPotential
                                                            .zerilliEvenPotentialFormula ∧
                                                        ¬physicalSchwarzschildSourceBridgeAt
                                                            .zerilli1970CorrectedEvenMasterPotential
                                                              .vishveshwaraKruskalHorizonRegularity ∧
                                                          physicalSchwarzschildSourceBridgeAt
                                                              .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                .vishveshwaraKruskalHorizonRegularity ∧
                                                            physicalSchwarzschildSourceBridgeAt
                                                                .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                  .vishveshwaraOddGrowingModeHorizonDivergence ∧
                                                              physicalSchwarzschildSourceBridgeAt
                                                                  .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                    .vishveshwaraEvenGrowingModeHorizonDivergence ∧
                                                                physicalSchwarzschildSourceBridgeAt
                                                                    .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                      .vishveshwaraOddDipoleNonstationaryGaugeRemoval ∧
                                                                  physicalSchwarzschildSourceBridgeAt
                                                                      .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                        .vishveshwaraStationaryOddDipoleRotation ∧
                                                                    physicalSchwarzschildSourceBridgeAt
                                                                        .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                          .vishveshwaraEvenCompletenessExplicitlyUnproved ∧
                                                                      physicalSchwarzschildGrowingModeExcludedAt
                                                                          .reggeWheeler1957OddMasterAndWormholeBoundary
                                                                            .wormholeThroatMatching .oddAxial
                                                                              .imaginaryExponentiallyGrowingMode ∧
                                                                        physicalSchwarzschildGrowingModeExcludedAt
                                                                            .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                              .kruskalHorizonRegularity .oddAxial
                                                                                .imaginaryExponentiallyGrowingMode ∧
                                                                          physicalSchwarzschildGrowingModeExcludedAt
                                                                              .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                                .kruskalHorizonRegularity .evenPolar
                                                                                  .imaginaryExponentiallyGrowingMode ∧
                                                                            ¬physicalSchwarzschildGrowingModeExcludedAt
                                                                                .zerilli1970CorrectedEvenMasterPotential
                                                                                  .kruskalHorizonRegularity .evenPolar
                                                                                    .imaginaryExponentiallyGrowingMode ∧
                                                                              ¬physicalSchwarzschildGrowingModeExcludedWithWithheldBridgeAt
                                                                                  .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                                    .vishveshwaraKruskalHorizonRegularity
                                                                                      .kruskalHorizonRegularity .oddAxial
                                                                                        .imaginaryExponentiallyGrowingMode ∧
                                                                                physicalSchwarzschildModeCompletenessAt
                                                                                    .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                                      .oddAxial ∧
                                                                                  ¬physicalSchwarzschildModeCompletenessAt
                                                                                      .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                                        .evenPolar ∧
                                                                                    physicalSchwarzschildDipoleStatusAt
                                                                                        .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                                          .oddAxial .rotationalDipole
                                                                                            .imaginaryExponentiallyGrowingMode =
                                                                                              .removableNonstationaryGaugeMode ∧
                                                                                      physicalSchwarzschildDipoleStatusAt
                                                                                          .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                                            .oddAxial .rotationalDipole
                                                                                              .zeroStationaryMode =
                                                                                                .physicalStationaryRotation ∧
                                                                                        physicalSchwarzschildScopeStatusAt
                                                                                            .reggeWheeler1957OddMasterAndWormholeBoundary
                                                                                              .evenParityMasterPotential =
                                                                                                .explicitlyUnavailableInSource ∧
                                                                                          physicalSchwarzschildScopeStatusAt
                                                                                              .zerilli1970CorrectedEvenMasterPotential
                                                                                                .evenParityMasterPotential =
                                                                                                  .derivedCorrectedEvenMasterPotential ∧
                                                                                            physicalSchwarzschildScopeStatusAt
                                                                                                .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                                                  .horizonBoundaryCriterion =
                                                                                                    .kruskalRegularityRequired ∧
                                                                                              physicalSchwarzschildScopeStatusAt
                                                                                                  .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                                                    .evenSectorCompleteness =
                                                                                                      .evenCompletenessExplicitlyUnproved ∧
                                                                                                physicalSchwarzschildScopeStatusAt
                                                                                                    .vishveshwara1970KruskalBoundaryAndCompletenessGap
                                                                                                      .arbitraryInitialDataStability =
                                                                                                        .modeByModeArgumentNotArbitraryDataProof ∧
                                                                                                  physicalSchwarzschildScopeStatusAt
                                                                                                      .zerilli1970CorrectedEvenMasterPotential
                                                                                                        .sourcedRadiationSolution =
                                                                                                          .radiationApplicationAnticipatedNotCalculated ∧
                                                                                                    physicalSchwarzschildInterpretationPossibility.TentativeAt
                                                                                                        physicalSchwarzschildInterpretationEstablishment
                                                                                                          .completeEvenParityArbitraryInitialDataExpansion
                                                                                                            .vishveshwara1970KruskalBoundaryAndCompletenessGap ∧
                                                                                                      physicalSchwarzschildInterpretationPossibility.TentativeAt
                                                                                                          physicalSchwarzschildInterpretationEstablishment
                                                                                                            .fullyNonlinearSchwarzschildStability
                                                                                                              .vishveshwara1970KruskalBoundaryAndCompletenessGap ∧
                                                                                                        physicalSchwarzschildBackgroundParadigm.FixedPhysicalBackground
                                                                                                            .fixedVacuumSchwarzschildExterior ∧
                                                                                                          physicalSchwarzschildCoordinateCovariance.NonvacuousLawCovariant
                                                                                                              .firstOrderVacuumRicciEquation ∧
                                                                                                            ¬physicalReggeWheelerWithoutOddGaugeModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                              ¬physicalReggeWheelerWithoutMasterTransformationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                ¬physicalReggeWheelerWithZerilliEvenPotentialModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                  ¬physicalReggeWheelerWithUnconstructedEvenMasterModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                    ¬physicalZerilliWithoutCorrectedEvenEquationsModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                      ¬physicalZerilliWithoutAlgebraicConstraintModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                        ¬physicalZerilliWithoutSolvedTransformationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                          ¬physicalZerilliWithReggeWheelerOddPotentialModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                            ¬physicalZerilliWithoutTortoiseCoordinateModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                              ¬physicalZerilliWithSourcedRadiationModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                                ¬physicalZerilliWithUnprovedStabilityClaimModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                                  ¬physicalVishveshwaraWithoutCorrectedOddEquationsModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                                    ¬physicalVishveshwaraWithEvenMasterSubstitutionModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                                      ¬physicalVishveshwaraWithRotationalDipoleSubstitutionModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
                                                                                                                                        physicalReggeWheelerOddMasterContext.EstablishedSchwarzschildMasterEquationReductionAt
                                                                                                                                            physicalReggeWheelerOddMasterModel ∧
                                                                                                                                          physicalZerilliEvenMasterContext.EstablishedSchwarzschildMasterEquationReductionAt
                                                                                                                                              physicalZerilliEvenMasterModel ∧
                                                                                                                                            physicalVishveshwaraOddMasterContext.EstablishedSchwarzschildMasterEquationReductionAt
                                                                                                                                                physicalVishveshwaraOddMasterModel := by
  have potentials := odd_and_even_schwarzschild_potentials_are_physically_distinct
  have openClaims :=
    schwarzschild_even_completeness_and_nonlinear_stability_remain_unestablished
  have background :=
    fixed_schwarzschild_background_is_not_full_background_independence
  have covariance :=
    kruskal_redescription_preserves_linearized_vacuum_equation
  have reggeWheelerEstablished :
      physicalReggeWheelerOddMasterContext.EstablishedSchwarzschildMasterEquationReductionAt
        physicalReggeWheelerOddMasterModel :=
    ⟨rfl, physical_regge_wheeler_odd_master_reduction_is_nonvacuous⟩
  have zerilliEstablished :
      physicalZerilliEvenMasterContext.EstablishedSchwarzschildMasterEquationReductionAt
        physicalZerilliEvenMasterModel :=
    ⟨rfl, physical_zerilli_even_master_reduction_is_nonvacuous⟩
  have vishveshwaraEstablished :
      physicalVishveshwaraOddMasterContext.EstablishedSchwarzschildMasterEquationReductionAt
        physicalVishveshwaraOddMasterModel :=
    ⟨rfl, physical_vishveshwara_odd_master_reduction_is_nonvacuous⟩
  simp only [potentials.1, potentials.2.1, potentials.2.2.1,
    potentials.2.2.2.1,
    openClaims.2.1, openClaims.2.2.1,
    background.1, covariance.1,
    reggeWheelerEstablished, zerilliEstablished, vishveshwaraEstablished,
    and_self, and_true, true_and]
  norm_num [
    SchwarzschildMasterEquationModel.NonvacuousSchwarzschildMasterEquationReductionAt,
    SchwarzschildMasterEquationModel.LinearModeSetup,
    physicalReggeWheelerOddMasterModel, physicalReggeWheelerOddMasterContext,
    physicalZerilliEvenMasterModel, physicalZerilliEvenMasterContext,
    physicalVishveshwaraOddMasterModel, physicalVishveshwaraOddMasterContext,
    physicalReggeWheelerWithoutOddGaugeModel,
    physicalReggeWheelerWithoutOddGaugeContext,
    physicalReggeWheelerWithoutMasterTransformationModel,
    physicalReggeWheelerWithoutMasterTransformationContext,
    physicalReggeWheelerWithZerilliEvenPotentialModel,
    physicalReggeWheelerWithZerilliEvenPotentialContext,
    physicalReggeWheelerWithUnconstructedEvenMasterModel,
    physicalReggeWheelerWithUnconstructedEvenMasterContext,
    physicalZerilliWithoutCorrectedEvenEquationsModel,
    physicalZerilliWithoutCorrectedEvenEquationsContext,
    physicalZerilliWithoutAlgebraicConstraintModel,
    physicalZerilliWithoutAlgebraicConstraintContext,
    physicalZerilliWithoutSolvedTransformationModel,
    physicalZerilliWithoutSolvedTransformationContext,
    physicalZerilliWithReggeWheelerOddPotentialModel,
    physicalZerilliWithReggeWheelerOddPotentialContext,
    physicalZerilliWithoutTortoiseCoordinateModel,
    physicalZerilliWithoutTortoiseCoordinateContext,
    physicalZerilliWithSourcedRadiationModel,
    physicalZerilliWithSourcedRadiationContext,
    physicalZerilliWithUnprovedStabilityClaimModel,
    physicalZerilliWithUnprovedStabilityClaimContext,
    physicalVishveshwaraWithoutCorrectedOddEquationsModel,
    physicalVishveshwaraWithoutCorrectedOddEquationsContext,
    physicalVishveshwaraWithEvenMasterSubstitutionModel,
    physicalVishveshwaraWithEvenMasterSubstitutionContext,
    physicalVishveshwaraWithRotationalDipoleSubstitutionModel,
    physicalVishveshwaraWithRotationalDipoleSubstitutionContext,
    physicalSchwarzschildValidAt, physicalSchwarzschildBackgroundSelectedAt,
    physicalSchwarzschildPerturbationSelectedAt,
    physicalSchwarzschildParityModeSelectedAt,
    physicalSchwarzschildCanonicalGaugeSelectedAt,
    physicalSchwarzschildCoupledEquationsObtainedAt,
    physicalSchwarzschildMasterTransformationAt,
    physicalSchwarzschildTortoiseCoordinateIntroducedAt,
    physicalSchwarzschildEffectivePotentialCalculatedAt,
    physicalSchwarzschildMasterEquationDerivedAt,
    physicalSchwarzschildHomogeneousScopeRetainedAt,
    physicalSchwarzschildStabilityNotSuppliedAt,
    physicalSchwarzschildSourceBridgeAt,
    physicalSchwarzschildWithheldSourceBridgeAt,
    physicalSchwarzschildAngularMomentumValueAt,
    physicalSchwarzschildGrowingModeExcludedAt,
    physicalSchwarzschildGrowingModeExcludedWithWithheldBridgeAt,
    physicalSchwarzschildModeCompletenessAt,
    physicalSchwarzschildDipoleStatusAt,
    physicalSchwarzschildScopeStatusAt, selectedModel, modelAt]
  all_goals decide

end Countermodels

end SchwarzschildMasterEquationContext

end PhysicsLogic.Framework
