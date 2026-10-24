import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.SchwarzschildMasterEquationReduction
import Mathlib.Tactic

/-!
# Scoped Schwarzschild Linear Mode Stability

Regge-Wheeler 1957 and Vishveshwara 1970 independently realize this narrow
shared inference with different inner-boundary criteria. A small linear
perturbation of the Schwarzschild vacuum background is decomposed into odd and
even mode families. A paper-local boundary calculation excludes admissible
exponentially growing modes in both sectors, retains real-frequency behavior,
records the paper's completeness status, and draws only its qualified linear
mode-stability conclusion.

The wormhole-matching and Kruskal-regularity criteria remain distinct through
the selected inner-boundary objects and the paper-local predicates that consume
them. The established endpoint is output-led: exact selected semantics plus
the direct, nonvacuous scoped linear-stability result. Theory/model/world
grounding stops at the exact selected perturbation and boundary setup and does
not consume boundary calculations, mode exclusions, completeness assessments,
or stability conclusions. This component supplies neither paper's radial
calculation nor an arbitrary initial-data completeness theorem, nonlinear
stability, decay estimates, or modern global Schwarzschild stability.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uMetric uPerturbation uParity uFrequency uBoundary uModeFamily
  uRegime uTheory uWorld uDerivation uAngularMode uGauge uCoupledEquation
  uMasterVariable uCoordinate uPotential uMasterEquation

/--
The proof-free boundary structure selected by one growing-mode exclusion
route. It retains the two parity sectors and both physical boundaries, but no
boundary calculation or exclusion proof.
-/
structure SchwarzschildGrowingModeBoundaryConstraint
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (Frequency : Type uFrequency) (Boundary : Type uBoundary)
    (ModeFamily : Type uModeFamily) (Regime : Type uRegime) where
  system : System
  backgroundMetric : Metric
  perturbationFamily : Perturbation
  oddParity : Parity
  evenParity : Parity
  growingFrequency : Frequency
  innerBoundary : Boundary
  outerBoundary : Boundary
  analyzedModeFamily : ModeFamily
  regime : Regime

/-!
The source-sensitive boundary constraint pairs the ordinary selected boundary
problem with one typed paper-local derivation and an independent proposition
saying whether that derivation obtains. It stores no boundary calculation or
mode-exclusion proof.
-/
structure SchwarzschildGrowingModeBoundaryDerivationConstraint
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (Frequency : Type uFrequency) (Boundary : Type uBoundary)
    (ModeFamily : Type uModeFamily) (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  boundaryConstraint :
    SchwarzschildGrowingModeBoundaryConstraint System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected scoped absence of admissible exponentially growing modes in both
parity sectors, distinct from the boundary constraint that produces it.
-/
structure SchwarzschildGrowingModeExclusionPhenomenon
    (System : Type uSystem) (Perturbation : Type uPerturbation)
    (Parity : Type uParity) (Frequency : Type uFrequency)
    (Regime : Type uRegime) where
  system : System
  perturbationFamily : Perturbation
  oddParity : Parity
  evenParity : Parity
  growingFrequency : Frequency
  regime : Regime

structure SchwarzschildLinearModeStabilityModel
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (Frequency : Type uFrequency) (Boundary : Type uBoundary)
    (ModeFamily : Type uModeFamily) (Regime : Type uRegime) where
  system : System
  backgroundMetric : Metric
  perturbationFamily : Perturbation
  oddParity : Parity
  evenParity : Parity
  growingFrequency : Frequency
  realFrequency : Frequency
  innerBoundary : Boundary
  outerBoundary : Boundary
  analyzedModeFamily : ModeFamily
  regime : Regime
  validity : ValidityContext System Regime
  systemSelectedAt : System -> Regime -> Prop
  schwarzschildVacuumBackgroundSelectedAt :
    Metric -> System -> Regime -> Prop
  smallLinearPerturbationSelectedAt :
    Perturbation -> Metric -> System -> Regime -> Prop
  oddAndEvenModeFamiliesSelectedAt :
    ModeFamily -> Perturbation -> Parity -> Parity -> System -> Regime -> Prop
  growingFrequencyCriterionSelectedAt :
    Frequency -> Perturbation -> System -> Regime -> Prop
  outerBoundaryConditionSelectedAt :
    Boundary -> Perturbation -> System -> Regime -> Prop
  innerBoundaryCriterionSelectedAt :
    Boundary -> Metric -> System -> Regime -> Prop
  growingModeBoundaryBehaviorCalculatedAt :
    ModeFamily -> Frequency -> Boundary -> Boundary -> System -> Regime -> Prop
  noAdmissibleGrowingOddModeAt :
    Perturbation -> Parity -> Frequency -> System -> Regime -> Prop
  noAdmissibleGrowingEvenModeAt :
    Perturbation -> Parity -> Frequency -> System -> Regime -> Prop
  realFrequencyModesRetainedAt :
    Perturbation -> Frequency -> System -> Regime -> Prop
  arbitraryPerturbationCompletenessScopeRecordedAt :
    ModeFamily -> System -> Regime -> Prop
  linearModeStabilityConcludedAt :
    Metric -> Perturbation -> System -> Regime -> Prop
  nonlinearStabilityNotSuppliedAt : Metric -> System -> Regime -> Prop

/--
A reduced value readout for the boundary between mode-by-mode Schwarzschild
stability, completeness for arbitrary initial data, regular linear packets,
and nonlinear stability. Odd and even analyzed/total counts, growing-mode
counts, packet amplitude and bound, and nonlinear deviation and bound remain
separate data.
-/
structure SchwarzschildStabilityScopeBoundaryReadout
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (Frequency : Type uFrequency) (Boundary : Type uBoundary)
    (ModeFamily : Type uModeFamily) (Regime : Type uRegime) where
  system : System
  backgroundMetric : Metric
  perturbationFamily : Perturbation
  oddParity : Parity
  evenParity : Parity
  growingFrequency : Frequency
  realFrequency : Frequency
  innerBoundary : Boundary
  outerBoundary : Boundary
  analyzedModeFamily : ModeFamily
  regime : Regime
  analyzedOddModeCount : Nat
  oddGrowingModeCount : Nat
  totalOddModeCount : Nat
  analyzedEvenModeCount : Nat
  evenGrowingModeCount : Nat
  totalEvenModeCount : Nat
  regularPacketCount : Nat
  packetAmplitudeValue : Real
  allowedPacketAmplitudeValue : Real
  nonlinearDeviationValue : Real
  allowedNonlinearDeviationValue : Real

namespace SchwarzschildStabilityScopeBoundaryReadout

variable
  {System : Type uSystem} {Metric : Type uMetric}
  {Perturbation : Type uPerturbation} {Parity : Type uParity}
  {Frequency : Type uFrequency} {Boundary : Type uBoundary}
  {ModeFamily : Type uModeFamily} {Regime : Type uRegime}

def HasOddAndEvenModeExclusionAt
    (readout :
      SchwarzschildStabilityScopeBoundaryReadout System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime) : Prop :=
  0 < readout.analyzedOddModeCount ∧
    readout.oddGrowingModeCount = 0 ∧
      0 < readout.analyzedEvenModeCount ∧
        readout.evenGrowingModeCount = 0

def HasArbitraryInitialDataExpansionAt
    (readout :
      SchwarzschildStabilityScopeBoundaryReadout System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime) : Prop :=
  readout.HasOddAndEvenModeExclusionAt ∧
    readout.analyzedOddModeCount = readout.totalOddModeCount ∧
      readout.analyzedEvenModeCount = readout.totalEvenModeCount

def HasRegularLinearPacketsAt
    (readout :
      SchwarzschildStabilityScopeBoundaryReadout System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime) : Prop :=
  0 < readout.regularPacketCount ∧
    0 ≤ readout.allowedPacketAmplitudeValue ∧
      |readout.packetAmplitudeValue| ≤ readout.allowedPacketAmplitudeValue

def HasNonlinearStabilityAt
    (readout :
      SchwarzschildStabilityScopeBoundaryReadout System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime) : Prop :=
  0 ≤ readout.allowedNonlinearDeviationValue ∧
    |readout.nonlinearDeviationValue| ≤
      readout.allowedNonlinearDeviationValue

end SchwarzschildStabilityScopeBoundaryReadout

namespace SchwarzschildLinearModeStabilityModel

variable
  {System : Type uSystem} {Metric : Type uMetric}
  {Perturbation : Type uPerturbation} {Parity : Type uParity}
  {Frequency : Type uFrequency} {Boundary : Type uBoundary}
  {ModeFamily : Type uModeFamily} {Regime : Type uRegime}

/--
The scope readout describes the exact selected stability model. Its odd/even
growing-mode counts and regular-packet count are equivalent to the model's
selected exclusion and real-frequency predicates, while completeness and
nonlinear bounds remain independent of the scoped linear conclusion.
-/
def MatchesLinearModeStabilityModelAt
    (readout :
      SchwarzschildStabilityScopeBoundaryReadout System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
    (model :
      SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
        Frequency Boundary ModeFamily Regime) : Prop :=
  readout.system = model.system ∧
    readout.backgroundMetric = model.backgroundMetric ∧
      readout.perturbationFamily = model.perturbationFamily ∧
        readout.oddParity = model.oddParity ∧
          readout.evenParity = model.evenParity ∧
            readout.growingFrequency = model.growingFrequency ∧
              readout.realFrequency = model.realFrequency ∧
                readout.innerBoundary = model.innerBoundary ∧
                  readout.outerBoundary = model.outerBoundary ∧
                    readout.analyzedModeFamily = model.analyzedModeFamily ∧
                      readout.regime = model.regime ∧
                        (model.noAdmissibleGrowingOddModeAt
                            model.perturbationFamily model.oddParity
                              model.growingFrequency model.system
                                model.regime ↔
                          readout.oddGrowingModeCount = 0) ∧
                          (model.noAdmissibleGrowingEvenModeAt
                              model.perturbationFamily model.evenParity
                                model.growingFrequency model.system
                                  model.regime ↔
                            readout.evenGrowingModeCount = 0) ∧
                            (model.realFrequencyModesRetainedAt
                                model.perturbationFamily model.realFrequency
                                  model.system model.regime ↔
                              0 < readout.regularPacketCount) ∧
                              model.arbitraryPerturbationCompletenessScopeRecordedAt
                                  model.analyzedModeFamily model.system
                                    model.regime ∧
                                model.linearModeStabilityConcludedAt
                                    model.backgroundMetric
                                      model.perturbationFamily model.system
                                        model.regime ∧
                                  model.nonlinearStabilityNotSuppliedAt
                                      model.backgroundMetric model.system
                                        model.regime

/--
The complete inhabited scoped linear-mode-stability route at one selected
model.

The proposition keeps the small Schwarzschild perturbation setup, both parity
sectors, growing-frequency and boundary criteria, paper-local boundary
calculation, odd/even exclusions, retained real-frequency behavior,
completeness scope, linear conclusion, and explicit nonlinear exclusion
together. It is stronger than the implication-valued calculation contracts:
an absent setup cannot make it true. The final two conjuncts preserve the
historical papers' scope rather than promoting their route to arbitrary-data
or nonlinear Schwarzschild stability.
-/
def NonvacuousScopedSchwarzschildLinearModeStabilityAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  model.validity.validAt model.system model.regime ∧
    model.systemSelectedAt model.system model.regime ∧
      model.schwarzschildVacuumBackgroundSelectedAt
          model.backgroundMetric model.system model.regime ∧
        model.smallLinearPerturbationSelectedAt
            model.perturbationFamily model.backgroundMetric model.system
              model.regime ∧
          model.oddAndEvenModeFamiliesSelectedAt
              model.analyzedModeFamily model.perturbationFamily
                model.oddParity model.evenParity model.system model.regime ∧
            model.growingFrequencyCriterionSelectedAt
                model.growingFrequency model.perturbationFamily model.system
                  model.regime ∧
              model.outerBoundaryConditionSelectedAt
                  model.outerBoundary model.perturbationFamily model.system
                    model.regime ∧
                model.innerBoundaryCriterionSelectedAt
                    model.innerBoundary model.backgroundMetric model.system
                      model.regime ∧
                  model.growingModeBoundaryBehaviorCalculatedAt
                      model.analyzedModeFamily model.growingFrequency
                        model.innerBoundary model.outerBoundary model.system
                          model.regime ∧
                    model.noAdmissibleGrowingOddModeAt
                        model.perturbationFamily model.oddParity
                          model.growingFrequency model.system model.regime ∧
                      model.noAdmissibleGrowingEvenModeAt
                          model.perturbationFamily model.evenParity
                            model.growingFrequency model.system model.regime ∧
                        model.realFrequencyModesRetainedAt
                            model.perturbationFamily model.realFrequency
                              model.system model.regime ∧
                          model.arbitraryPerturbationCompletenessScopeRecordedAt
                              model.analyzedModeFamily model.system
                                model.regime ∧
                            model.linearModeStabilityConcludedAt
                                model.backgroundMetric model.perturbationFamily
                                  model.system model.regime ∧
                              model.nonlinearStabilityNotSuppliedAt
                                model.backgroundMetric model.system
                                  model.regime

/-- The exact boundary constraint selected by this calculation model. -/
def selectedGrowingModeBoundaryConstraint
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) :
    SchwarzschildGrowingModeBoundaryConstraint System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime where
  system := model.system
  backgroundMetric := model.backgroundMetric
  perturbationFamily := model.perturbationFamily
  oddParity := model.oddParity
  evenParity := model.evenParity
  growingFrequency := model.growingFrequency
  innerBoundary := model.innerBoundary
  outerBoundary := model.outerBoundary
  analyzedModeFamily := model.analyzedModeFamily
  regime := model.regime

/-- The exact selected boundary constraint with one paper-local derivation. -/
def selectedGrowingModeBoundaryDerivationConstraint
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    SchwarzschildGrowingModeBoundaryDerivationConstraint System Metric
      Perturbation Parity Frequency Boundary ModeFamily Regime Derivation where
  boundaryConstraint := model.selectedGrowingModeBoundaryConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact two-sector growing-mode exclusion selected by this model. -/
def selectedGrowingModeExclusionPhenomenon
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) :
    SchwarzschildGrowingModeExclusionPhenomenon System Perturbation Parity
      Frequency Regime where
  system := model.system
  perturbationFamily := model.perturbationFamily
  oddParity := model.oddParity
  evenParity := model.evenParity
  growingFrequency := model.growingFrequency
  regime := model.regime

end SchwarzschildLinearModeStabilityModel

/--
The proof-free handoff from one odd Schwarzschild master equation to the
boundary calculation of a scoped linear-stability argument.

The upstream perturbation need not equal the full downstream perturbation
family. Its angular mode need not have the same type as the analyzed family,
and neither the selected regime nor the upstream frequency is identified with
the downstream growing-frequency test. Paper-local relations establish the
sector membership and the actual use of the master equation in the boundary
calculation.
-/
structure SchwarzschildOddMasterBoundaryHandoff
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (AngularMode : Type uAngularMode) (Gauge : Type uGauge)
    (CoupledEquation : Type uCoupledEquation)
    (MasterVariable : Type uMasterVariable)
    (Coordinate : Type uCoordinate) (Potential : Type uPotential)
    (MasterEquation : Type uMasterEquation) (Frequency : Type uFrequency)
    (Boundary : Type uBoundary) (ModeFamily : Type uModeFamily)
    (Regime : Type uRegime) where
  masterModel :
    SchwarzschildMasterEquationModel System Metric Perturbation Parity
      AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
        MasterEquation Frequency Regime
  stabilityModel :
    SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
      Frequency Boundary ModeFamily Regime
  oddMasterBelongsToAnalyzedFamilyAt :
    Perturbation -> Perturbation -> Parity -> AngularMode -> ModeFamily ->
      System -> Regime -> Regime -> Prop
  masterEquationDrivesOddBoundaryCalculationAt :
    MasterEquation -> MasterVariable -> Coordinate -> Potential -> Frequency ->
      Frequency -> Boundary -> Boundary -> Perturbation -> System -> Regime ->
        Regime -> Prop

namespace SchwarzschildOddMasterBoundaryHandoff

variable
  {System : Type uSystem} {Metric : Type uMetric}
  {Perturbation : Type uPerturbation} {Parity : Type uParity}
  {AngularMode : Type uAngularMode} {Gauge : Type uGauge}
  {CoupledEquation : Type uCoupledEquation}
  {MasterVariable : Type uMasterVariable}
  {Coordinate : Type uCoordinate} {Potential : Type uPotential}
  {MasterEquation : Type uMasterEquation} {Frequency : Type uFrequency}
  {Boundary : Type uBoundary} {ModeFamily : Type uModeFamily}
  {Regime : Type uRegime}

/-- The upstream and downstream descriptions refer to the same odd sector. -/
def OddMasterSectorAlignedAt
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime) : Prop :=
  handoff.masterModel.system = handoff.stabilityModel.system ∧
    handoff.masterModel.backgroundMetric =
        handoff.stabilityModel.backgroundMetric ∧
      handoff.masterModel.parity = handoff.stabilityModel.oddParity ∧
        handoff.oddMasterBelongsToAnalyzedFamilyAt
          handoff.masterModel.perturbation
          handoff.stabilityModel.perturbationFamily handoff.masterModel.parity
          handoff.masterModel.angularMode
          handoff.stabilityModel.analyzedModeFamily handoff.masterModel.system
          handoff.masterModel.regime handoff.stabilityModel.regime

/--
Actual use of the selected master equation in the downstream odd-boundary
calculation. The two selected frequencies and regimes remain separate data.
-/
def OddMasterBoundaryCalculationHandoffAt
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime) : Prop :=
  handoff.OddMasterSectorAlignedAt ∧
    handoff.masterEquationDrivesOddBoundaryCalculationAt
      handoff.masterModel.masterEquation handoff.masterModel.masterVariable
      handoff.masterModel.tortoiseCoordinate
      handoff.masterModel.effectivePotential handoff.masterModel.frequency
      handoff.stabilityModel.growingFrequency
      handoff.stabilityModel.innerBoundary
      handoff.stabilityModel.outerBoundary handoff.masterModel.perturbation
      handoff.masterModel.system handoff.masterModel.regime
      handoff.stabilityModel.regime

/--
The genuinely composed result retains the actual upstream master reduction,
the independent physical handoff, and the downstream scoped stability route.
Neither completed endpoint implies the handoff by itself.
-/
def NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime) : Prop :=
  handoff.masterModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
    handoff.OddMasterBoundaryCalculationHandoffAt ∧
      handoff.stabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt

theorem master_reduction_handoff_and_scoped_stability_realize_composition
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (master :
      handoff.masterModel.NonvacuousSchwarzschildMasterEquationReductionAt)
    (boundaryHandoff : handoff.OddMasterBoundaryCalculationHandoffAt)
    (stability :
      handoff.stabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt) :
    handoff.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt :=
  ⟨master, boundaryHandoff, stability⟩

theorem composed_stability_retains_master_equation_and_boundary_handoff
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (composed :
      handoff.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt) :
    handoff.masterModel.NonvacuousSchwarzschildMasterEquationReductionAt ∧
      handoff.OddMasterBoundaryCalculationHandoffAt :=
  ⟨composed.1, composed.2.1⟩

theorem composed_stability_retains_scoped_linear_result
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (composed :
      handoff.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt) :
    handoff.stabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt :=
  composed.2.2

namespace Countermodels

def distinctStageMasterModel :
    SchwarzschildMasterEquationModel Unit Unit Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Bool Bool where
  system := ()
  backgroundMetric := ()
  perturbation := ()
  parity := ()
  angularMode := ()
  canonicalGauge := ()
  coupledEquations := ()
  masterVariable := ()
  tortoiseCoordinate := ()
  effectivePotential := ()
  masterEquation := ()
  frequency := false
  regime := false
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

def distinctStageStabilityModel :
    SchwarzschildLinearModeStabilityModel Unit Unit Unit Unit Bool Unit Unit
      Bool where
  system := ()
  backgroundMetric := ()
  perturbationFamily := ()
  oddParity := ()
  evenParity := ()
  growingFrequency := true
  realFrequency := false
  innerBoundary := ()
  outerBoundary := ()
  analyzedModeFamily := ()
  regime := true
  validity := { validAt := fun _ _ => True }
  systemSelectedAt := fun _ _ => True
  schwarzschildVacuumBackgroundSelectedAt := fun _ _ _ => True
  smallLinearPerturbationSelectedAt := fun _ _ _ _ => True
  oddAndEvenModeFamiliesSelectedAt := fun _ _ _ _ _ _ => True
  growingFrequencyCriterionSelectedAt := fun _ _ _ _ => True
  outerBoundaryConditionSelectedAt := fun _ _ _ _ => True
  innerBoundaryCriterionSelectedAt := fun _ _ _ _ => True
  growingModeBoundaryBehaviorCalculatedAt := fun _ _ _ _ _ _ => True
  noAdmissibleGrowingOddModeAt := fun _ _ _ _ _ => True
  noAdmissibleGrowingEvenModeAt := fun _ _ _ _ _ => True
  realFrequencyModesRetainedAt := fun _ _ _ _ => True
  arbitraryPerturbationCompletenessScopeRecordedAt := fun _ _ _ => True
  linearModeStabilityConcludedAt := fun _ _ _ _ => True
  nonlinearStabilityNotSuppliedAt := fun _ _ _ => True

def distinctStageHandoff :
    SchwarzschildOddMasterBoundaryHandoff Unit Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Bool Unit Unit Bool where
  masterModel := distinctStageMasterModel
  stabilityModel := distinctStageStabilityModel
  oddMasterBelongsToAnalyzedFamilyAt :=
    fun _ _ _ _ _ _ masterRegime stabilityRegime =>
      masterRegime = false ∧ stabilityRegime = true
  masterEquationDrivesOddBoundaryCalculationAt :=
    fun _ _ _ _ masterFrequency growingFrequency _ _ _ _ masterRegime
        stabilityRegime =>
      masterFrequency = false ∧ growingFrequency = true ∧
        masterRegime = false ∧ stabilityRegime = true

/-- A real upstream mode and a growing-mode test may occupy different scopes. -/
theorem composed_master_and_stability_need_not_identify_frequencies_or_regimes :
    (distinctStageHandoff
        |>.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt) ∧
      distinctStageHandoff.masterModel.frequency ≠
          distinctStageHandoff.stabilityModel.growingFrequency ∧
        distinctStageHandoff.masterModel.regime ≠
          distinctStageHandoff.stabilityModel.regime := by
  simp [NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt,
    OddMasterBoundaryCalculationHandoffAt, OddMasterSectorAlignedAt,
    SchwarzschildMasterEquationModel.NonvacuousSchwarzschildMasterEquationReductionAt,
    SchwarzschildMasterEquationModel.LinearModeSetup,
    SchwarzschildLinearModeStabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt,
    distinctStageHandoff, distinctStageMasterModel,
    distinctStageStabilityModel]

def frequencyIdentifyingHandoff :
    SchwarzschildOddMasterBoundaryHandoff Unit Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Bool Unit Unit Bool :=
  { distinctStageHandoff with
      masterEquationDrivesOddBoundaryCalculationAt :=
        fun _ _ _ _ masterFrequency growingFrequency _ _ _ _ _ _ =>
          masterFrequency = growingFrequency }

/--
Completed upstream and downstream routes do not manufacture a paper-local
handoff. Incorrectly identifying the upstream and growing frequencies makes
the proposed handoff false even though both physical endpoints remain true.
-/
theorem completed_master_and_stability_do_not_supply_boundary_handoff :
    (frequencyIdentifyingHandoff.masterModel
        |>.NonvacuousSchwarzschildMasterEquationReductionAt) ∧
      (frequencyIdentifyingHandoff.stabilityModel
          |>.NonvacuousScopedSchwarzschildLinearModeStabilityAt) ∧
        frequencyIdentifyingHandoff.OddMasterSectorAlignedAt ∧
          ¬(frequencyIdentifyingHandoff
            |>.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt) := by
  simp [NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt,
    OddMasterBoundaryCalculationHandoffAt, OddMasterSectorAlignedAt,
    SchwarzschildMasterEquationModel.NonvacuousSchwarzschildMasterEquationReductionAt,
    SchwarzschildMasterEquationModel.LinearModeSetup,
    SchwarzschildLinearModeStabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt,
    frequencyIdentifyingHandoff, distinctStageHandoff,
    distinctStageMasterModel, distinctStageStabilityModel]

end Countermodels

end SchwarzschildOddMasterBoundaryHandoff

structure SchwarzschildLinearModeStabilityTheory
    (Theory : Type uTheory) (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (Frequency : Type uFrequency) (Boundary : Type uBoundary)
    (ModeFamily : Type uModeFamily) (Regime : Type uRegime) where
  theory : Theory
  model :
    SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
      Frequency Boundary ModeFamily Regime

structure SchwarzschildLinearModeStabilityWorld
    (World : Type uWorld) (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (Frequency : Type uFrequency) (Boundary : Type uBoundary)
    (ModeFamily : Type uModeFamily) (Regime : Type uRegime) where
  world : World
  model :
    SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
      Frequency Boundary ModeFamily Regime

inductive SchwarzschildLinearModeStabilityClaim where
  | selectedStabilitySemantics
  | selectedLinearStabilitySetup
  | validRegime
  | selectedSystem
  | selectedVacuumBackground
  | selectedSmallPerturbation
  | selectedOddAndEvenModes
  | selectedGrowingFrequency
  | selectedOuterBoundary
  | selectedInnerBoundaryCriterion
  | calculatedGrowingModeBoundaryBehavior
  | excludedGrowingOddModes
  | excludedGrowingEvenModes
  | retainedRealFrequencyModes
  | recordedCompletenessScope
  | concludedLinearModeStability
  | retainedNoNonlinearConclusion
  | nonvacuousScopedModeStability
  | routeApplicable
  | establishedScopedModeStability
deriving DecidableEq, Repr

structure SchwarzschildLinearModeStabilityInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (Frequency : Type uFrequency) (Boundary : Type uBoundary)
    (ModeFamily : Type uModeFamily) (Regime : Type uRegime) where
  theoryUsesLinearModeStabilityModel :
    Theory ->
      SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
        Frequency Boundary ModeFamily Regime -> Prop
  linearModeStabilityModelRepresentsWorld :
    SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
        Frequency Boundary ModeFamily Regime -> World -> Prop
  theoryClaim :
    Theory ->
      SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
          Frequency Boundary ModeFamily Regime ->
        SchwarzschildLinearModeStabilityClaim -> Prop
  physicalClaim :
    World ->
      SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
          Frequency Boundary ModeFamily Regime ->
        SchwarzschildLinearModeStabilityClaim -> Prop

structure SchwarzschildLinearModeStabilityContext
    (System : Type uSystem) (Metric : Type uMetric)
    (Perturbation : Type uPerturbation) (Parity : Type uParity)
    (Frequency : Type uFrequency) (Boundary : Type uBoundary)
    (ModeFamily : Type uModeFamily) (Regime : Type uRegime) where
  selectedSystem : System
  selectedBackgroundMetric : Metric
  selectedPerturbationFamily : Perturbation
  selectedOddParity : Parity
  selectedEvenParity : Parity
  selectedGrowingFrequency : Frequency
  selectedRealFrequency : Frequency
  selectedInnerBoundary : Boundary
  selectedOuterBoundary : Boundary
  selectedAnalyzedModeFamily : ModeFamily
  selectedRegime : Regime
  validity : ValidityContext System Regime
  systemSelectedAt : System -> Regime -> Prop
  schwarzschildVacuumBackgroundSelectedAt :
    Metric -> System -> Regime -> Prop
  smallLinearPerturbationSelectedAt :
    Perturbation -> Metric -> System -> Regime -> Prop
  oddAndEvenModeFamiliesSelectedAt :
    ModeFamily -> Perturbation -> Parity -> Parity -> System -> Regime -> Prop
  growingFrequencyCriterionSelectedAt :
    Frequency -> Perturbation -> System -> Regime -> Prop
  outerBoundaryConditionSelectedAt :
    Boundary -> Perturbation -> System -> Regime -> Prop
  innerBoundaryCriterionSelectedAt :
    Boundary -> Metric -> System -> Regime -> Prop
  growingModeBoundaryBehaviorCalculatedAt :
    ModeFamily -> Frequency -> Boundary -> Boundary -> System -> Regime -> Prop
  noAdmissibleGrowingOddModeAt :
    Perturbation -> Parity -> Frequency -> System -> Regime -> Prop
  noAdmissibleGrowingEvenModeAt :
    Perturbation -> Parity -> Frequency -> System -> Regime -> Prop
  realFrequencyModesRetainedAt :
    Perturbation -> Frequency -> System -> Regime -> Prop
  arbitraryPerturbationCompletenessScopeRecordedAt :
    ModeFamily -> System -> Regime -> Prop
  linearModeStabilityConcludedAt :
    Metric -> Perturbation -> System -> Regime -> Prop
  nonlinearStabilityNotSuppliedAt : Metric -> System -> Regime -> Prop

namespace SchwarzschildLinearModeStabilityContext

variable
  {System : Type uSystem} {Metric : Type uMetric}
  {Perturbation : Type uPerturbation} {Parity : Type uParity}
  {Frequency : Type uFrequency} {Boundary : Type uBoundary}
  {ModeFamily : Type uModeFamily} {Regime : Type uRegime}
  (context : SchwarzschildLinearModeStabilityContext System Metric
    Perturbation Parity Frequency Boundary ModeFamily Regime)

def modelAt
    (system : System) (backgroundMetric : Metric)
    (perturbationFamily : Perturbation) (oddParity evenParity : Parity)
    (growingFrequency realFrequency : Frequency)
    (innerBoundary outerBoundary : Boundary)
    (analyzedModeFamily : ModeFamily) (regime : Regime) :
    SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
      Frequency Boundary ModeFamily Regime where
  system := system
  backgroundMetric := backgroundMetric
  perturbationFamily := perturbationFamily
  oddParity := oddParity
  evenParity := evenParity
  growingFrequency := growingFrequency
  realFrequency := realFrequency
  innerBoundary := innerBoundary
  outerBoundary := outerBoundary
  analyzedModeFamily := analyzedModeFamily
  regime := regime
  validity := context.validity
  systemSelectedAt := context.systemSelectedAt
  schwarzschildVacuumBackgroundSelectedAt :=
    context.schwarzschildVacuumBackgroundSelectedAt
  smallLinearPerturbationSelectedAt :=
    context.smallLinearPerturbationSelectedAt
  oddAndEvenModeFamiliesSelectedAt :=
    context.oddAndEvenModeFamiliesSelectedAt
  growingFrequencyCriterionSelectedAt :=
    context.growingFrequencyCriterionSelectedAt
  outerBoundaryConditionSelectedAt :=
    context.outerBoundaryConditionSelectedAt
  innerBoundaryCriterionSelectedAt :=
    context.innerBoundaryCriterionSelectedAt
  growingModeBoundaryBehaviorCalculatedAt :=
    context.growingModeBoundaryBehaviorCalculatedAt
  noAdmissibleGrowingOddModeAt := context.noAdmissibleGrowingOddModeAt
  noAdmissibleGrowingEvenModeAt := context.noAdmissibleGrowingEvenModeAt
  realFrequencyModesRetainedAt := context.realFrequencyModesRetainedAt
  arbitraryPerturbationCompletenessScopeRecordedAt :=
    context.arbitraryPerturbationCompletenessScopeRecordedAt
  linearModeStabilityConcludedAt := context.linearModeStabilityConcludedAt
  nonlinearStabilityNotSuppliedAt := context.nonlinearStabilityNotSuppliedAt

/--
The unique linear-stability model fixed by the context's eleven selected
physical values and fifteen route-defining relation families.
-/
def selectedModel :
    SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
      Frequency Boundary ModeFamily Regime :=
  context.modelAt context.selectedSystem context.selectedBackgroundMetric
    context.selectedPerturbationFamily context.selectedOddParity
      context.selectedEvenParity context.selectedGrowingFrequency
        context.selectedRealFrequency context.selectedInnerBoundary
          context.selectedOuterBoundary context.selectedAnalyzedModeFamily
            context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from the candidate's own indices.
-/
def SelectedLinearModeStabilitySemanticsAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  model = context.selectedModel

def LinearStabilitySetupAt
    (_context : SchwarzschildLinearModeStabilityContext System Metric
      Perturbation Parity Frequency Boundary ModeFamily Regime)
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  model.validity.validAt model.system model.regime ∧
    model.systemSelectedAt model.system model.regime ∧
      model.schwarzschildVacuumBackgroundSelectedAt
          model.backgroundMetric model.system model.regime ∧
        model.smallLinearPerturbationSelectedAt
            model.perturbationFamily model.backgroundMetric model.system
              model.regime ∧
          model.oddAndEvenModeFamiliesSelectedAt
              model.analyzedModeFamily model.perturbationFamily
                model.oddParity model.evenParity model.system model.regime ∧
            model.growingFrequencyCriterionSelectedAt
                model.growingFrequency model.perturbationFamily model.system
                  model.regime ∧
              model.outerBoundaryConditionSelectedAt
                  model.outerBoundary model.perturbationFamily model.system
                    model.regime ∧
                model.innerBoundaryCriterionSelectedAt
                  model.innerBoundary model.backgroundMetric model.system
                    model.regime

/--
The exact pre-output boundary for physical grounding. It fixes the complete
context-selected calculation model and requires the small-perturbation,
parity, frequency, and inner/outer boundary setup, but no boundary
calculation, mode exclusion, completeness assessment, or stability output.
-/
def SelectedLinearModeStabilitySetupAt
    (context : SchwarzschildLinearModeStabilityContext System Metric
      Perturbation Parity Frequency Boundary ModeFamily Regime)
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  context.SelectedLinearModeStabilitySemanticsAt model ∧
    context.LinearStabilitySetupAt model

def GrowingModeBoundaryCalculationAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  context.LinearStabilitySetupAt model ->
    model.growingModeBoundaryBehaviorCalculatedAt
      model.analyzedModeFamily model.growingFrequency model.innerBoundary
        model.outerBoundary model.system model.regime

def OddEvenModeExclusionCalculationAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  context.LinearStabilitySetupAt model ->
    model.growingModeBoundaryBehaviorCalculatedAt
        model.analyzedModeFamily model.growingFrequency model.innerBoundary
          model.outerBoundary model.system model.regime ->
      model.noAdmissibleGrowingOddModeAt
          model.perturbationFamily model.oddParity model.growingFrequency
            model.system model.regime ∧
        model.noAdmissibleGrowingEvenModeAt
          model.perturbationFamily model.evenParity model.growingFrequency
            model.system model.regime

/--
The narrow source-ordered route from the selected boundary problem to
odd/even growing-mode exclusion. Real-frequency behavior, completeness,
linear-stability interpretation, and nonlinear scope remain outside it.
-/
def GrowingModeExclusionRouteApplicableAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  context.SelectedLinearModeStabilitySetupAt model ∧
    context.GrowingModeBoundaryCalculationAt model ∧
      context.OddEvenModeExclusionCalculationAt model

/-!
The structural projection is bounded by the narrow exclusion route. A model
satisfies the selected boundary constraint only when its exact small-
perturbation, parity, imaginary-frequency, and inner/outer-boundary setup is
inhabited and both paper-local calculations are supplied. The explained
phenomenon is only two-sector growing-mode exclusion.
-/
def toStructuralExplanationContext
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) :
    StructuralExplanationContext
      (SchwarzschildLinearModeStabilityModel System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
      (SchwarzschildGrowingModeBoundaryConstraint System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
      (SchwarzschildGrowingModeExclusionPhenomenon System Perturbation Parity
        Frequency Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedGrowingModeBoundaryConstraint ∧
        regime = model.regime ∧
          context.GrowingModeExclusionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedGrowingModeExclusionPhenomenon ∧
        regime = model.regime ∧
          candidate.noAdmissibleGrowingOddModeAt
              candidate.perturbationFamily candidate.oddParity
                candidate.growingFrequency candidate.system candidate.regime ∧
            candidate.noAdmissibleGrowingEvenModeAt
              candidate.perturbationFamily candidate.evenParity
                candidate.growingFrequency candidate.system candidate.regime

/--
The selected boundary calculation structurally explains the scoped exclusion
of growing modes in both parity sectors.
-/
def RouteStructuralGrowingModeExclusionExplanationAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedGrowingModeExclusionPhenomenon model.regime

/-!
Source-sensitive structural semantics for growing-mode exclusion. The
selected model, common boundary route, and explained two-sector exclusion
agree with the ordinary projection, while constraint satisfaction additionally
requires one independently realized paper-local boundary derivation.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (SchwarzschildLinearModeStabilityModel System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
      (SchwarzschildGrowingModeBoundaryDerivationConstraint System Metric
        Perturbation Parity Frequency Boundary ModeFamily Regime Derivation)
      (SchwarzschildGrowingModeExclusionPhenomenon System Perturbation Parity
        Frequency Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedGrowingModeBoundaryDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.GrowingModeExclusionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedGrowingModeExclusionPhenomenon ∧
        regime = model.regime ∧
          candidate.noAdmissibleGrowingOddModeAt
              candidate.perturbationFamily candidate.oddParity
                candidate.growingFrequency candidate.system candidate.regime ∧
            candidate.noAdmissibleGrowingEvenModeAt
              candidate.perturbationFamily candidate.evenParity
                candidate.growingFrequency candidate.system candidate.regime

/-- Source-sensitive explanation of the selected growing-mode exclusions. -/
def RouteSourceStructuralGrowingModeExclusionExplanationAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains model
    model.selectedGrowingModeExclusionPhenomenon model.regime

def ScopeAssessmentAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  context.LinearStabilitySetupAt model ->
    model.realFrequencyModesRetainedAt
        model.perturbationFamily model.realFrequency model.system
          model.regime ∧
      model.arbitraryPerturbationCompletenessScopeRecordedAt
          model.analyzedModeFamily model.system model.regime ∧
        model.linearModeStabilityConcludedAt
            model.backgroundMetric model.perturbationFamily model.system
              model.regime ∧
          model.nonlinearStabilityNotSuppliedAt
            model.backgroundMetric model.system model.regime

def SchwarzschildLinearModeStabilityRouteApplicableAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  context.SelectedLinearModeStabilitySemanticsAt model ∧
    context.LinearStabilitySetupAt model ∧
      context.GrowingModeBoundaryCalculationAt model ∧
        context.OddEvenModeExclusionCalculationAt model ∧
          context.ScopeAssessmentAt model

def EstablishedScopedSchwarzschildLinearModeStabilityAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  context.SelectedLinearModeStabilitySemanticsAt model ∧
    model.NonvacuousScopedSchwarzschildLinearModeStabilityAt

theorem established_scoped_stability_iff_selected_nonvacuous
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime} :
    context.EstablishedScopedSchwarzschildLinearModeStabilityAt model ↔
      context.SelectedLinearModeStabilitySemanticsAt model ∧
        model.NonvacuousScopedSchwarzschildLinearModeStabilityAt := by
  rfl

def SharedClaimHoldsAt
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) :
    SchwarzschildLinearModeStabilityClaim -> Prop
  | .selectedStabilitySemantics =>
      context.SelectedLinearModeStabilitySemanticsAt model
  | .selectedLinearStabilitySetup =>
      context.SelectedLinearModeStabilitySetupAt model
  | .validRegime => model.validity.validAt model.system model.regime
  | .selectedSystem => model.systemSelectedAt model.system model.regime
  | .selectedVacuumBackground =>
      model.schwarzschildVacuumBackgroundSelectedAt
        model.backgroundMetric model.system model.regime
  | .selectedSmallPerturbation =>
      model.smallLinearPerturbationSelectedAt
        model.perturbationFamily model.backgroundMetric model.system
          model.regime
  | .selectedOddAndEvenModes =>
      model.oddAndEvenModeFamiliesSelectedAt
        model.analyzedModeFamily model.perturbationFamily model.oddParity
          model.evenParity model.system model.regime
  | .selectedGrowingFrequency =>
      model.growingFrequencyCriterionSelectedAt
        model.growingFrequency model.perturbationFamily model.system
          model.regime
  | .selectedOuterBoundary =>
      model.outerBoundaryConditionSelectedAt
        model.outerBoundary model.perturbationFamily model.system model.regime
  | .selectedInnerBoundaryCriterion =>
      model.innerBoundaryCriterionSelectedAt
        model.innerBoundary model.backgroundMetric model.system model.regime
  | .calculatedGrowingModeBoundaryBehavior =>
      model.growingModeBoundaryBehaviorCalculatedAt
        model.analyzedModeFamily model.growingFrequency model.innerBoundary
          model.outerBoundary model.system model.regime
  | .excludedGrowingOddModes =>
      model.noAdmissibleGrowingOddModeAt
        model.perturbationFamily model.oddParity model.growingFrequency
          model.system model.regime
  | .excludedGrowingEvenModes =>
      model.noAdmissibleGrowingEvenModeAt
        model.perturbationFamily model.evenParity model.growingFrequency
          model.system model.regime
  | .retainedRealFrequencyModes =>
      model.realFrequencyModesRetainedAt
        model.perturbationFamily model.realFrequency model.system model.regime
  | .recordedCompletenessScope =>
      model.arbitraryPerturbationCompletenessScopeRecordedAt
        model.analyzedModeFamily model.system model.regime
  | .concludedLinearModeStability =>
      model.linearModeStabilityConcludedAt
        model.backgroundMetric model.perturbationFamily model.system
          model.regime
  | .retainedNoNonlinearConclusion =>
      model.nonlinearStabilityNotSuppliedAt
        model.backgroundMetric model.system model.regime
  | .nonvacuousScopedModeStability =>
      model.NonvacuousScopedSchwarzschildLinearModeStabilityAt
  | .routeApplicable =>
      context.SchwarzschildLinearModeStabilityRouteApplicableAt model
  | .establishedScopedModeStability =>
      context.EstablishedScopedSchwarzschildLinearModeStabilityAt model

def linearModeStabilityTheoryAt
    {Theory : Type uTheory} (theory : Theory)
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) :
    SchwarzschildLinearModeStabilityTheory Theory System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime :=
  ⟨theory, model⟩

def linearModeStabilityWorldAt
    {World : Type uWorld} (world : World)
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) :
    SchwarzschildLinearModeStabilityWorld World System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildLinearModeStabilityInterpretation
      Theory World System Metric Perturbation Parity Frequency Boundary
        ModeFamily Regime) :
    TheoryModelContext
      (SchwarzschildLinearModeStabilityWorld World System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
      (SchwarzschildLinearModeStabilityTheory Theory System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
      (SchwarzschildLinearModeStabilityModel System Metric Perturbation Parity
        Frequency Boundary ModeFamily Regime)
      SchwarzschildLinearModeStabilityClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedLinearModeStabilitySetupAt model ∧
        interpretation.theoryUsesLinearModeStabilityModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedLinearModeStabilitySetupAt model ∧
        interpretation.linearModeStabilityModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesLinearModeStabilityModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.linearModeStabilityModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildLinearModeStabilityInterpretation
      Theory World System Metric Perturbation Parity Frequency Boundary
        ModeFamily Regime)
    (theory : Theory) (world : World)
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  let theoryUse := linearModeStabilityTheoryAt theory model
  let representedWorld := linearModeStabilityWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedSchwarzschildLinearModeStabilityAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildLinearModeStabilityInterpretation
      Theory World System Metric Perturbation Parity Frequency Boundary
        ModeFamily Regime)
    (theory : Theory) (world : World)
    (model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime) : Prop :=
  context.EstablishedScopedSchwarzschildLinearModeStabilityAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_linear_mode_stability_route_applicable
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (selectedSetup : context.SelectedLinearModeStabilitySetupAt model)
    (boundary : context.GrowingModeBoundaryCalculationAt model)
    (exclusion : context.OddEvenModeExclusionCalculationAt model)
    (scope : context.ScopeAssessmentAt model) :
    context.SchwarzschildLinearModeStabilityRouteApplicableAt model :=
  ⟨selectedSetup.1, selectedSetup.2, boundary, exclusion, scope⟩

/-- Assemble the exact selected setup and the two exclusion calculations. -/
theorem setup_and_calculations_make_growing_mode_exclusion_route_applicable
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (selectedSetup : context.SelectedLinearModeStabilitySetupAt model)
    (boundary : context.GrowingModeBoundaryCalculationAt model)
    (exclusion : context.OddEvenModeExclusionCalculationAt model) :
    context.GrowingModeExclusionRouteApplicableAt model :=
  ⟨selectedSetup, boundary, exclusion⟩

/-- The complete stability route contains the narrower exclusion route. -/
theorem linear_mode_stability_route_exposes_growing_mode_exclusion_route
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (route : context.SchwarzschildLinearModeStabilityRouteApplicableAt model) :
    context.GrowingModeExclusionRouteApplicableAt model :=
  ⟨⟨route.1, route.2.1⟩, route.2.2.1, route.2.2.2.1⟩

/--
The inhabited boundary problem and source-ordered calculations directly
realize a structural explanation of growing-mode exclusion. No established
or nonvacuous stability endpoint is consumed.
-/
theorem applicable_growing_mode_exclusion_route_realizes_structural_explanation
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (route : context.GrowingModeExclusionRouteApplicableAt model) :
    context.RouteStructuralGrowingModeExclusionExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedGrowingModeBoundaryConstraint
        model.selectedGrowingModeExclusionPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    rcases candidateRoute with
      ⟨selectedSetup, boundaryCalculation, exclusionCalculation⟩
    have boundaryResult := boundaryCalculation selectedSetup.2
    have exclusions := exclusionCalculation selectedSetup.2 boundaryResult
    exact ⟨rfl, rfl, rfl, exclusions⟩

/-!
A realized paper-local boundary derivation and complete applicable exclusion
route yield the source-sensitive explanation directly. Neither the scoped
stability endpoint nor the ordinary explanation is consumed.
-/
theorem
    source_derivation_and_applicable_growing_mode_exclusion_route_realize_source_structural_explanation
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.GrowingModeExclusionRouteApplicableAt model) :
    context.RouteSourceStructuralGrowingModeExclusionExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedGrowingModeBoundaryDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedGrowingModeExclusionPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, _source, candidateRoute⟩
    rcases candidateRoute with
      ⟨selectedSetup, boundaryCalculation, exclusionCalculation⟩
    have boundaryResult := boundaryCalculation selectedSetup.2
    have exclusions := exclusionCalculation selectedSetup.2 boundaryResult
    exact ⟨rfl, rfl, rfl, exclusions⟩

/-- A source-sensitive exclusion explanation exposes its derivation. -/
theorem source_structural_growing_mode_explanation_exposes_derivation
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralGrowingModeExclusionExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/-- Source-sensitive exclusion explanation entails the ordinary one. -/
theorem
    source_structural_growing_mode_explanation_entails_ordinary_explanation
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralGrowingModeExclusionExplanationAt model
        sourceDerivation derivationObtains) :
    context.RouteStructuralGrowingModeExclusionExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_growing_mode_exclusion_route_realizes_structural_explanation
        satisfied.2.2.2.2

/-- Structural explanation entails both selected growing-mode exclusions. -/
theorem structural_growing_mode_explanation_entails_odd_and_even_exclusion
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (explanation :
      context.RouteStructuralGrowingModeExclusionExplanationAt model) :
    model.noAdmissibleGrowingOddModeAt
        model.perturbationFamily model.oddParity model.growingFrequency
          model.system model.regime ∧
      model.noAdmissibleGrowingEvenModeAt
        model.perturbationFamily model.evenParity model.growingFrequency
          model.system model.regime := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedGrowingModeExclusionPhenomenon model.regime explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_scoped_schwarzschild_linear_mode_stability
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (applicable :
      context.SchwarzschildLinearModeStabilityRouteApplicableAt model) :
    context.EstablishedScopedSchwarzschildLinearModeStabilityAt model := by
  rcases applicable with
    ⟨selected, setup, boundaryCalculation, exclusionCalculation,
      scopeAssessment⟩
  have boundary := boundaryCalculation setup
  rcases exclusionCalculation setup boundary with ⟨odd, even⟩
  rcases scopeAssessment setup with
    ⟨realModes, completeness, linear, nonlinearAbsent⟩
  rcases setup with
    ⟨valid, systemSelected, background, perturbation, modes, growing, outer,
      inner⟩
  exact
    ⟨selected, valid, systemSelected, background, perturbation, modes, growing,
      outer, inner, boundary, odd, even, realModes, completeness, linear,
      nonlinearAbsent⟩

theorem established_linear_mode_stability_exposes_complete_route
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (established :
      context.EstablishedScopedSchwarzschildLinearModeStabilityAt model) :
    context.SchwarzschildLinearModeStabilityRouteApplicableAt model := by
  rcases established with
    ⟨selected, valid, systemSelected, background, perturbation, modes, growing,
      outer, inner, boundary, odd, even, realModes, completeness, linear,
      nonlinearAbsent⟩
  exact
    ⟨selected,
      ⟨valid, systemSelected, background, perturbation, modes, growing, outer,
        inner⟩,
      (fun _setup => boundary),
      (fun _setup _boundary => ⟨odd, even⟩),
      (fun _setup => ⟨realModes, completeness, linear, nonlinearAbsent⟩)⟩

theorem established_linear_mode_stability_exposes_selected_setup
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (established :
      context.EstablishedScopedSchwarzschildLinearModeStabilityAt model) :
    context.SelectedLinearModeStabilitySetupAt model := by
  rcases established with
    ⟨selected, valid, systemSelected, background, perturbation, modes, growing,
      outer, inner, _boundary, _odd, _even, _realModes, _completeness, _linear,
      _nonlinearAbsent⟩
  exact
    ⟨selected,
      ⟨valid, systemSelected, background, perturbation, modes, growing, outer,
        inner⟩⟩

theorem established_linear_mode_stability_exposes_scoped_outputs
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (established :
      context.EstablishedScopedSchwarzschildLinearModeStabilityAt model) :
    model.noAdmissibleGrowingOddModeAt
          model.perturbationFamily model.oddParity model.growingFrequency
            model.system model.regime ∧
      model.noAdmissibleGrowingEvenModeAt
          model.perturbationFamily model.evenParity model.growingFrequency
            model.system model.regime ∧
        model.arbitraryPerturbationCompletenessScopeRecordedAt
            model.analyzedModeFamily model.system model.regime ∧
          model.linearModeStabilityConcludedAt
              model.backgroundMetric model.perturbationFamily model.system
                model.regime ∧
            model.nonlinearStabilityNotSuppliedAt
              model.backgroundMetric model.system model.regime := by
  rcases established.2 with
    ⟨_valid, _systemSelected, _background, _perturbation, _modes, _growing,
      _outer, _inner, _boundary, odd, even, _realModes, completeness, linear,
      nonlinearAbsent⟩
  exact ⟨odd, even, completeness, linear, nonlinearAbsent⟩

theorem
    established_linear_mode_stability_exhibits_nonvacuous_scoped_schwarzschild_linear_mode_stability
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (established :
      context.EstablishedScopedSchwarzschildLinearModeStabilityAt model) :
    model.NonvacuousScopedSchwarzschildLinearModeStabilityAt :=
  established.2

theorem established_linear_mode_stability_realizes_every_shared_claim
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (established :
      context.EstablishedScopedSchwarzschildLinearModeStabilityAt model) :
    forall claim, context.SharedClaimHoldsAt model claim := by
  rcases established with
    ⟨selected, valid, systemSelected, background, perturbation, modes, growing,
      outer, inner, boundary, odd, even, realModes, completeness, linear,
      nonlinearAbsent⟩
  let setup : context.LinearStabilitySetupAt model :=
    ⟨valid, systemSelected, background, perturbation, modes, growing, outer,
      inner⟩
  let direct : model.NonvacuousScopedSchwarzschildLinearModeStabilityAt :=
    ⟨valid, systemSelected, background, perturbation, modes, growing, outer,
      inner, boundary, odd, even, realModes, completeness, linear,
      nonlinearAbsent⟩
  let route : context.SchwarzschildLinearModeStabilityRouteApplicableAt model :=
    ⟨selected, setup, (fun _ => boundary), (fun _ _ => ⟨odd, even⟩),
      (fun _ => ⟨realModes, completeness, linear, nonlinearAbsent⟩)⟩
  intro claim
  cases claim with
  | selectedStabilitySemantics => exact selected
  | selectedLinearStabilitySetup => exact ⟨selected, setup⟩
  | validRegime => exact valid
  | selectedSystem => exact systemSelected
  | selectedVacuumBackground => exact background
  | selectedSmallPerturbation => exact perturbation
  | selectedOddAndEvenModes => exact modes
  | selectedGrowingFrequency => exact growing
  | selectedOuterBoundary => exact outer
  | selectedInnerBoundaryCriterion => exact inner
  | calculatedGrowingModeBoundaryBehavior => exact boundary
  | excludedGrowingOddModes => exact odd
  | excludedGrowingEvenModes => exact even
  | retainedRealFrequencyModes => exact realModes
  | recordedCompletenessScope => exact completeness
  | concludedLinearModeStability => exact linear
  | retainedNoNonlinearConclusion => exact nonlinearAbsent
  | nonvacuousScopedModeStability => exact direct
  | routeApplicable => exact route
  | establishedScopedModeStability => exact ⟨selected, direct⟩

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildLinearModeStabilityInterpretation
      Theory World System Metric Perturbation Parity Frequency Boundary
        ModeFamily Regime)
    {theory : Theory} {world : World}
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (selectedSetup : context.SelectedLinearModeStabilitySetupAt model)
    (theoryUse :
      interpretation.theoryUsesLinearModeStabilityModel theory model)
    (worldRepresentation :
      interpretation.linearModeStabilityModelRepresentsWorld model world)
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
        model (linearModeStabilityTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (linearModeStabilityWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_linear_stability_setup
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildLinearModeStabilityInterpretation
      Theory World System Metric Perturbation Parity Frequency Boundary
        ModeFamily Regime)
    {theory : Theory} {world : World}
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedLinearModeStabilitySetupAt model :=
  grounding.1.1.2.1

theorem established_linear_mode_stability_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildLinearModeStabilityInterpretation
      Theory World System Metric Perturbation Parity Frequency Boundary
        ModeFamily Regime)
    {theory : Theory} {world : World}
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (established :
      context.EstablishedScopedSchwarzschildLinearModeStabilityAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedSchwarzschildLinearModeStabilityAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_linear_mode_stability_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SchwarzschildLinearModeStabilityInterpretation
      Theory World System Metric Perturbation Parity Frequency Boundary
        ModeFamily Regime)
    {theory : Theory} {world : World}
    {model : SchwarzschildLinearModeStabilityModel System Metric Perturbation
      Parity Frequency Boundary ModeFamily Regime}
    (grounded :
      context.TheoryModelGroundedSchwarzschildLinearModeStabilityAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (linearModeStabilityTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (linearModeStabilityWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_linear_mode_stability_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def completedContext :
    SchwarzschildLinearModeStabilityContext Unit Unit Unit Unit Unit Unit Unit
      Unit where
  selectedSystem := ()
  selectedBackgroundMetric := ()
  selectedPerturbationFamily := ()
  selectedOddParity := ()
  selectedEvenParity := ()
  selectedGrowingFrequency := ()
  selectedRealFrequency := ()
  selectedInnerBoundary := ()
  selectedOuterBoundary := ()
  selectedAnalyzedModeFamily := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  systemSelectedAt := fun _ _ => True
  schwarzschildVacuumBackgroundSelectedAt := fun _ _ _ => True
  smallLinearPerturbationSelectedAt := fun _ _ _ _ => True
  oddAndEvenModeFamiliesSelectedAt := fun _ _ _ _ _ _ => True
  growingFrequencyCriterionSelectedAt := fun _ _ _ _ => True
  outerBoundaryConditionSelectedAt := fun _ _ _ _ => True
  innerBoundaryCriterionSelectedAt := fun _ _ _ _ => True
  growingModeBoundaryBehaviorCalculatedAt := fun _ _ _ _ _ _ => True
  noAdmissibleGrowingOddModeAt := fun _ _ _ _ _ => True
  noAdmissibleGrowingEvenModeAt := fun _ _ _ _ _ => True
  realFrequencyModesRetainedAt := fun _ _ _ _ => True
  arbitraryPerturbationCompletenessScopeRecordedAt := fun _ _ _ => True
  linearModeStabilityConcludedAt := fun _ _ _ _ => True
  nonlinearStabilityNotSuppliedAt := fun _ _ _ => True

def completedModel := completedContext.selectedModel

def outerWithoutInnerContext :
    SchwarzschildLinearModeStabilityContext Unit Unit Unit Unit Unit Unit Unit
      Unit :=
  { completedContext with
      innerBoundaryCriterionSelectedAt := fun _ _ _ _ => False }

def outerWithoutInnerModel := outerWithoutInnerContext.selectedModel

/--
A selected outer-boundary condition does not supply the independent inner
boundary criterion. This finite model retains the outer condition while
refuting the complete setup, growing-mode route, and scoped stability result.
-/
theorem an_outer_boundary_does_not_supply_the_inner_boundary_criterion :
    outerWithoutInnerModel.outerBoundaryConditionSelectedAt
        outerWithoutInnerModel.outerBoundary
          outerWithoutInnerModel.perturbationFamily
            outerWithoutInnerModel.system outerWithoutInnerModel.regime ∧
      ¬outerWithoutInnerModel.innerBoundaryCriterionSelectedAt
          outerWithoutInnerModel.innerBoundary
            outerWithoutInnerModel.backgroundMetric
              outerWithoutInnerModel.system outerWithoutInnerModel.regime ∧
        ¬outerWithoutInnerContext.SelectedLinearModeStabilitySetupAt
            outerWithoutInnerModel ∧
          ¬outerWithoutInnerContext.GrowingModeExclusionRouteApplicableAt
              outerWithoutInnerModel ∧
            ¬outerWithoutInnerContext.SchwarzschildLinearModeStabilityRouteApplicableAt
                outerWithoutInnerModel ∧
              ¬outerWithoutInnerContext.EstablishedScopedSchwarzschildLinearModeStabilityAt
                outerWithoutInnerModel := by
  have outer :
      outerWithoutInnerModel.outerBoundaryConditionSelectedAt
        outerWithoutInnerModel.outerBoundary
          outerWithoutInnerModel.perturbationFamily
            outerWithoutInnerModel.system outerWithoutInnerModel.regime := by
    trivial
  have noInner :
      ¬outerWithoutInnerModel.innerBoundaryCriterionSelectedAt
        outerWithoutInnerModel.innerBoundary
          outerWithoutInnerModel.backgroundMetric
            outerWithoutInnerModel.system outerWithoutInnerModel.regime := by
    intro inner
    exact inner
  have noSelectedSetup :
      ¬outerWithoutInnerContext.SelectedLinearModeStabilitySetupAt
        outerWithoutInnerModel := by
    intro selectedSetup
    rcases selectedSetup.2 with
      ⟨_valid, _system, _background, _perturbation, _modes, _frequency,
        _outer, inner⟩
    exact noInner inner
  have noExclusionRoute :
      ¬outerWithoutInnerContext.GrowingModeExclusionRouteApplicableAt
        outerWithoutInnerModel := by
    intro route
    exact noSelectedSetup route.1
  have noFullRoute :
      ¬outerWithoutInnerContext.SchwarzschildLinearModeStabilityRouteApplicableAt
        outerWithoutInnerModel := by
    intro route
    exact noSelectedSetup ⟨route.1, route.2.1⟩
  refine ⟨outer, noInner, noSelectedSetup, noExclusionRoute, noFullRoute, ?_⟩
  intro established
  exact noFullRoute
    (outerWithoutInnerContext
      |>.established_linear_mode_stability_exposes_complete_route
        established)

def oddOnlyContext :
    SchwarzschildLinearModeStabilityContext Unit Unit Unit Unit Unit Unit Unit
      Unit :=
  { completedContext with
      noAdmissibleGrowingEvenModeAt := fun _ _ _ _ _ => False }

def oddOnlyModel := oddOnlyContext.selectedModel

/--
A valid selected boundary problem and an odd-sector exclusion do not supply
the independent even-sector exclusion. This finite model keeps the setup and
boundary calculation while making only the even conclusion false.
-/
theorem odd_mode_exclusion_does_not_supply_even_mode_exclusion :
    oddOnlyContext.SelectedLinearModeStabilitySetupAt oddOnlyModel ∧
      oddOnlyContext.GrowingModeBoundaryCalculationAt oddOnlyModel ∧
        oddOnlyModel.noAdmissibleGrowingOddModeAt
            oddOnlyModel.perturbationFamily oddOnlyModel.oddParity
              oddOnlyModel.growingFrequency oddOnlyModel.system
                oddOnlyModel.regime ∧
          ¬oddOnlyModel.noAdmissibleGrowingEvenModeAt
            oddOnlyModel.perturbationFamily oddOnlyModel.evenParity
              oddOnlyModel.growingFrequency oddOnlyModel.system
                oddOnlyModel.regime ∧
            ¬oddOnlyContext.GrowingModeExclusionRouteApplicableAt
              oddOnlyModel ∧
              ¬oddOnlyContext.EstablishedScopedSchwarzschildLinearModeStabilityAt
                oddOnlyModel := by
  have setup :
      oddOnlyContext.SelectedLinearModeStabilitySetupAt oddOnlyModel := by
    simp [SelectedLinearModeStabilitySetupAt,
      SelectedLinearModeStabilitySemanticsAt, LinearStabilitySetupAt,
      oddOnlyModel, oddOnlyContext, completedContext, selectedModel, modelAt]
  have boundary :
      oddOnlyContext.GrowingModeBoundaryCalculationAt oddOnlyModel := by
    intro _setup
    trivial
  have odd :
      oddOnlyModel.noAdmissibleGrowingOddModeAt
        oddOnlyModel.perturbationFamily oddOnlyModel.oddParity
          oddOnlyModel.growingFrequency oddOnlyModel.system
            oddOnlyModel.regime := by
    trivial
  have noEven :
      ¬oddOnlyModel.noAdmissibleGrowingEvenModeAt
        oddOnlyModel.perturbationFamily oddOnlyModel.evenParity
          oddOnlyModel.growingFrequency oddOnlyModel.system
            oddOnlyModel.regime := by
    intro even
    exact even
  have noRoute :
      ¬oddOnlyContext.GrowingModeExclusionRouteApplicableAt
        oddOnlyModel := by
    intro route
    exact noEven (route.2.2 route.1.2 (route.2.1 route.1.2)).2
  refine ⟨setup, boundary, odd, noEven, noRoute, ?_⟩
  intro established
  exact noRoute
    (oddOnlyContext
      |>.linear_mode_stability_route_exposes_growing_mode_exclusion_route
        (oddOnlyContext
          |>.established_linear_mode_stability_exposes_complete_route
            established))

def completedResult :
    completedContext.EstablishedScopedSchwarzschildLinearModeStabilityAt
      completedModel := by
  apply
    completedContext
      |>.applicable_route_establishes_scoped_schwarzschild_linear_mode_stability
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro trivial
    trivial
  · intro _
    trivial
  · intro _ _
    exact ⟨trivial, trivial⟩
  · intro _
    exact ⟨trivial, trivial, trivial, trivial⟩

noncomputable def modeExclusionWithoutCompletenessOrNonlinearStability :
    SchwarzschildStabilityScopeBoundaryReadout Unit Unit Unit Unit Unit Unit
      Unit Unit where
  system := ()
  backgroundMetric := ()
  perturbationFamily := ()
  oddParity := ()
  evenParity := ()
  growingFrequency := ()
  realFrequency := ()
  innerBoundary := ()
  outerBoundary := ()
  analyzedModeFamily := ()
  regime := ()
  analyzedOddModeCount := 1
  oddGrowingModeCount := 0
  totalOddModeCount := 1
  analyzedEvenModeCount := 1
  evenGrowingModeCount := 0
  totalEvenModeCount := 2
  regularPacketCount := 1
  packetAmplitudeValue := 1
  allowedPacketAmplitudeValue := 1
  nonlinearDeviationValue := 2
  allowedNonlinearDeviationValue := 1

/--
Complete odd/even growing-mode exclusion and a recorded completeness scope do
not establish an arbitrary-initial-data expansion. The matched readout
retains one analyzed non-growing even mode out of two total even modes.
-/
theorem mode_by_mode_exclusion_does_not_supply_completeness :
    completedContext.EstablishedScopedSchwarzschildLinearModeStabilityAt
        completedModel ∧
      completedContext.GrowingModeExclusionRouteApplicableAt
          completedModel ∧
        completedModel.noAdmissibleGrowingOddModeAt
            completedModel.perturbationFamily completedModel.oddParity
              completedModel.growingFrequency completedModel.system
                completedModel.regime ∧
          completedModel.noAdmissibleGrowingEvenModeAt
              completedModel.perturbationFamily completedModel.evenParity
                completedModel.growingFrequency completedModel.system
                  completedModel.regime ∧
            completedModel.arbitraryPerturbationCompletenessScopeRecordedAt
                completedModel.analyzedModeFamily completedModel.system
                  completedModel.regime ∧
              SchwarzschildLinearModeStabilityModel.MatchesLinearModeStabilityModelAt
                  modeExclusionWithoutCompletenessOrNonlinearStability
                    completedModel ∧
                modeExclusionWithoutCompletenessOrNonlinearStability.HasOddAndEvenModeExclusionAt ∧
                  ¬modeExclusionWithoutCompletenessOrNonlinearStability.HasArbitraryInitialDataExpansionAt := by
  have fullRoute :=
    completedContext.established_linear_mode_stability_exposes_complete_route
      completedResult
  have exclusionRoute :=
    completedContext
      |>.linear_mode_stability_route_exposes_growing_mode_exclusion_route
        fullRoute
  refine ⟨completedResult, exclusionRoute, trivial, trivial, trivial, ?_, ?_, ?_⟩
  · norm_num [SchwarzschildLinearModeStabilityModel.MatchesLinearModeStabilityModelAt,
      modeExclusionWithoutCompletenessOrNonlinearStability, completedModel,
      completedContext, SchwarzschildLinearModeStabilityContext.selectedModel,
      SchwarzschildLinearModeStabilityContext.modelAt]
  · norm_num [SchwarzschildStabilityScopeBoundaryReadout.HasOddAndEvenModeExclusionAt,
      modeExclusionWithoutCompletenessOrNonlinearStability]
  · norm_num [SchwarzschildStabilityScopeBoundaryReadout.HasArbitraryInitialDataExpansionAt,
      modeExclusionWithoutCompletenessOrNonlinearStability]

/--
A completed scoped linear-mode-stability conclusion does not establish
nonlinear Schwarzschild stability. The matched readout retains a regular
linear packet while its nonlinear deviation exceeds the allowed bound.
-/
theorem linear_mode_stability_does_not_supply_nonlinear_stability :
    completedContext.EstablishedScopedSchwarzschildLinearModeStabilityAt
        completedModel ∧
      completedContext.SchwarzschildLinearModeStabilityRouteApplicableAt
          completedModel ∧
        completedModel.linearModeStabilityConcludedAt
            completedModel.backgroundMetric completedModel.perturbationFamily
              completedModel.system completedModel.regime ∧
          completedModel.nonlinearStabilityNotSuppliedAt
              completedModel.backgroundMetric completedModel.system
                completedModel.regime ∧
            SchwarzschildLinearModeStabilityModel.MatchesLinearModeStabilityModelAt
                modeExclusionWithoutCompletenessOrNonlinearStability
                  completedModel ∧
              modeExclusionWithoutCompletenessOrNonlinearStability.HasRegularLinearPacketsAt ∧
                ¬modeExclusionWithoutCompletenessOrNonlinearStability.HasNonlinearStabilityAt := by
  have fullRoute :=
    completedContext.established_linear_mode_stability_exposes_complete_route
      completedResult
  refine ⟨completedResult, fullRoute, trivial, trivial, ?_, ?_, ?_⟩
  · norm_num [SchwarzschildLinearModeStabilityModel.MatchesLinearModeStabilityModelAt,
      modeExclusionWithoutCompletenessOrNonlinearStability, completedModel,
      completedContext, SchwarzschildLinearModeStabilityContext.selectedModel,
      SchwarzschildLinearModeStabilityContext.modelAt]
  · norm_num [SchwarzschildStabilityScopeBoundaryReadout.HasRegularLinearPacketsAt,
      modeExclusionWithoutCompletenessOrNonlinearStability]
  · norm_num [SchwarzschildStabilityScopeBoundaryReadout.HasNonlinearStabilityAt,
      modeExclusionWithoutCompletenessOrNonlinearStability]

noncomputable def completeLinearAndNonlinearStabilityReadout :
    SchwarzschildStabilityScopeBoundaryReadout Unit Unit Unit Unit Unit Unit
      Unit Unit where
  system := ()
  backgroundMetric := ()
  perturbationFamily := ()
  oddParity := ()
  evenParity := ()
  growingFrequency := ()
  realFrequency := ()
  innerBoundary := ()
  outerBoundary := ()
  analyzedModeFamily := ()
  regime := ()
  analyzedOddModeCount := 1
  oddGrowingModeCount := 0
  totalOddModeCount := 1
  analyzedEvenModeCount := 1
  evenGrowingModeCount := 0
  totalEvenModeCount := 1
  regularPacketCount := 1
  packetAmplitudeValue := 1
  allowedPacketAmplitudeValue := 1
  nonlinearDeviationValue := 1
  allowedNonlinearDeviationValue := 1

/-- Scoped linear stability is compatible with completeness and a nonlinear bound. -/
theorem scoped_linear_stability_can_support_complete_and_nonlinear_control :
    completedContext.EstablishedScopedSchwarzschildLinearModeStabilityAt
        completedModel ∧
      SchwarzschildLinearModeStabilityModel.MatchesLinearModeStabilityModelAt
          completeLinearAndNonlinearStabilityReadout completedModel ∧
        completeLinearAndNonlinearStabilityReadout.HasArbitraryInitialDataExpansionAt ∧
          completeLinearAndNonlinearStabilityReadout.HasRegularLinearPacketsAt ∧
            completeLinearAndNonlinearStabilityReadout.HasNonlinearStabilityAt := by
  refine ⟨completedResult, ?_, ?_, ?_, ?_⟩
  · norm_num [SchwarzschildLinearModeStabilityModel.MatchesLinearModeStabilityModelAt,
      completeLinearAndNonlinearStabilityReadout, completedModel,
      completedContext, SchwarzschildLinearModeStabilityContext.selectedModel,
      SchwarzschildLinearModeStabilityContext.modelAt]
  · norm_num [SchwarzschildStabilityScopeBoundaryReadout.HasArbitraryInitialDataExpansionAt,
      SchwarzschildStabilityScopeBoundaryReadout.HasOddAndEvenModeExclusionAt,
      completeLinearAndNonlinearStabilityReadout]
  · norm_num [SchwarzschildStabilityScopeBoundaryReadout.HasRegularLinearPacketsAt,
      completeLinearAndNonlinearStabilityReadout]
  · norm_num [SchwarzschildStabilityScopeBoundaryReadout.HasNonlinearStabilityAt,
      completeLinearAndNonlinearStabilityReadout]

/-!
The complete scoped stability endpoint, its reconstructed growing-mode route,
ordinary structural explanation, and both exclusions do not determine which
paper-local boundary derivation obtained.
-/
theorem
    completed_growing_mode_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedContext.GrowingModeExclusionRouteApplicableAt completedModel ∧
      completedContext.EstablishedScopedSchwarzschildLinearModeStabilityAt
          completedModel ∧
        completedContext.RouteStructuralGrowingModeExclusionExplanationAt
            completedModel ∧
          (completedModel.noAdmissibleGrowingOddModeAt
              completedModel.perturbationFamily completedModel.oddParity
                completedModel.growingFrequency completedModel.system
                  completedModel.regime ∧
            completedModel.noAdmissibleGrowingEvenModeAt
              completedModel.perturbationFamily completedModel.evenParity
                completedModel.growingFrequency completedModel.system
                  completedModel.regime) ∧
            ¬completedContext.RouteSourceStructuralGrowingModeExclusionExplanationAt
              completedModel () (fun _ : Unit => False) := by
  have fullRoute :=
    completedContext.established_linear_mode_stability_exposes_complete_route
      completedResult
  have exclusionRoute :=
    completedContext
      |>.linear_mode_stability_route_exposes_growing_mode_exclusion_route
        fullRoute
  have ordinary :=
    completedContext
      |>.applicable_growing_mode_exclusion_route_realizes_structural_explanation
        exclusionRoute
  have exclusions :=
    completedContext
      |>.structural_growing_mode_explanation_entails_odd_and_even_exclusion
        ordinary
  refine ⟨exclusionRoute, completedResult, ordinary, exclusions, ?_⟩
  intro sourced
  exact
    completedContext
      |>.source_structural_growing_mode_explanation_exposes_derivation sourced

def allClaimsDeclaredTrue :
    SchwarzschildLinearModeStabilityInterpretation Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Unit where
  theoryUsesLinearModeStabilityModel := fun _ _ => True
  linearModeStabilityModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def rejectingInterpretation :
    SchwarzschildLinearModeStabilityInterpretation Unit Unit Unit Unit Unit
      Unit Unit Unit Unit Unit where
  theoryUsesLinearModeStabilityModel := fun _ _ => False
  linearModeStabilityModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_grounding :
    completedContext.EstablishedScopedSchwarzschildLinearModeStabilityAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  constructor
  · exact completedResult
  · intro grounding
    exact grounding.1.1.2.2

def groundingWithoutRouteContext :=
  { completedContext with
    growingModeBoundaryBehaviorCalculatedAt := fun _ _ _ _ _ _ => False }

def groundingWithoutRouteModel := groundingWithoutRouteContext.selectedModel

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

theorem theory_model_grounding_does_not_supply_the_linear_stability_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬(groundingWithoutRouteContext
        |>.SchwarzschildLinearModeStabilityRouteApplicableAt
          groundingWithoutRouteModel) := by
  constructor
  · exact groundingWithoutTechnicalRoute
  · intro route
    exact route.2.2.1 route.2.1

/--
Both growing-mode exclusions can be declared at an exact inhabited boundary
setup while the boundary-behavior calculation is absent. The phenomenon then
obtains, but it does not structurally explain itself.
-/
theorem growing_mode_exclusions_without_boundary_calculation_do_not_explain_themselves :
    (groundingWithoutRouteContext.toStructuralExplanationContext
      groundingWithoutRouteModel).phenomenonObtains
        groundingWithoutRouteModel
          groundingWithoutRouteModel.selectedGrowingModeExclusionPhenomenon
            groundingWithoutRouteModel.regime ∧
      ¬groundingWithoutRouteContext.GrowingModeExclusionRouteApplicableAt
          groundingWithoutRouteModel ∧
        ¬(groundingWithoutRouteContext
          |>.RouteStructuralGrowingModeExclusionExplanationAt
            groundingWithoutRouteModel) := by
  have phenomenon :
      (groundingWithoutRouteContext.toStructuralExplanationContext
        groundingWithoutRouteModel).phenomenonObtains
          groundingWithoutRouteModel
            groundingWithoutRouteModel.selectedGrowingModeExclusionPhenomenon
              groundingWithoutRouteModel.regime :=
    ⟨rfl, rfl, rfl, trivial, trivial⟩
  have noRoute :
      ¬groundingWithoutRouteContext.GrowingModeExclusionRouteApplicableAt
        groundingWithoutRouteModel := by
    intro route
    exact route.2.1 route.1.2
  have noExplanation :
      ¬(groundingWithoutRouteContext
        |>.RouteStructuralGrowingModeExclusionExplanationAt
          groundingWithoutRouteModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

/--
An exact, inhabited Schwarzschild perturbation and boundary setup can be
grounded while the later boundary calculation and scoped stability output are
false.
-/
theorem selected_linear_stability_setup_can_ground_without_stability_output :
    groundingWithoutRouteContext.SelectedLinearModeStabilitySetupAt
        groundingWithoutRouteModel ∧
      groundingWithoutRouteContext.TheoryModelGroundingAt
          allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
        ¬(groundingWithoutRouteModel
          |>.NonvacuousScopedSchwarzschildLinearModeStabilityAt) ∧
          ¬(groundingWithoutRouteContext
            |>.EstablishedScopedSchwarzschildLinearModeStabilityAt
              groundingWithoutRouteModel) := by
  refine
    ⟨groundingWithoutRouteContext
        |>.theory_model_grounding_exposes_selected_linear_stability_setup
          allClaimsDeclaredTrue groundingWithoutTechnicalRoute,
      groundingWithoutTechnicalRoute, ?_, ?_⟩
  · simp [SchwarzschildLinearModeStabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt,
      groundingWithoutRouteModel, groundingWithoutRouteContext,
      completedContext, selectedModel, modelAt]
  · simp [EstablishedScopedSchwarzschildLinearModeStabilityAt,
      SchwarzschildLinearModeStabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt,
      groundingWithoutRouteModel, groundingWithoutRouteContext,
      completedContext, selectedModel, modelAt]

def emptySetupContext :=
  { completedContext with validity := { validAt := fun _ _ => False } }

def emptySetupModel := emptySetupContext.selectedModel

/--
Implication-shaped boundary, exclusion, and scope contracts can all hold when
the selected linear perturbation setup is false. The direct route proposition
blocks that vacuity.
-/
theorem
    implication_valued_calculations_without_setup_do_not_exhibit_nonvacuous_scoped_linear_mode_stability :
    emptySetupContext.GrowingModeBoundaryCalculationAt emptySetupModel ∧
      emptySetupContext.OddEvenModeExclusionCalculationAt emptySetupModel ∧
        emptySetupContext.ScopeAssessmentAt emptySetupModel ∧
          ¬(emptySetupModel
            |>.NonvacuousScopedSchwarzschildLinearModeStabilityAt) := by
  simp [GrowingModeBoundaryCalculationAt, OddEvenModeExclusionCalculationAt,
    ScopeAssessmentAt, LinearStabilitySetupAt,
    SchwarzschildLinearModeStabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt,
    emptySetupModel, emptySetupContext, completedContext, selectedModel,
    modelAt]

/--
Declaring every post-calculation stability output does not ground a model when
the selected perturbation setup itself is false.
-/
theorem stability_outputs_without_selected_setup_cannot_ground :
    emptySetupModel.growingModeBoundaryBehaviorCalculatedAt
        emptySetupModel.analyzedModeFamily emptySetupModel.growingFrequency
          emptySetupModel.innerBoundary emptySetupModel.outerBoundary
            emptySetupModel.system emptySetupModel.regime ∧
      emptySetupModel.noAdmissibleGrowingOddModeAt
          emptySetupModel.perturbationFamily emptySetupModel.oddParity
            emptySetupModel.growingFrequency emptySetupModel.system
              emptySetupModel.regime ∧
        emptySetupModel.noAdmissibleGrowingEvenModeAt
            emptySetupModel.perturbationFamily emptySetupModel.evenParity
              emptySetupModel.growingFrequency emptySetupModel.system
                emptySetupModel.regime ∧
          emptySetupModel.realFrequencyModesRetainedAt
              emptySetupModel.perturbationFamily emptySetupModel.realFrequency
                emptySetupModel.system emptySetupModel.regime ∧
            emptySetupModel.arbitraryPerturbationCompletenessScopeRecordedAt
                emptySetupModel.analyzedModeFamily emptySetupModel.system
                  emptySetupModel.regime ∧
              emptySetupModel.linearModeStabilityConcludedAt
                  emptySetupModel.backgroundMetric
                    emptySetupModel.perturbationFamily emptySetupModel.system
                      emptySetupModel.regime ∧
                emptySetupModel.nonlinearStabilityNotSuppliedAt
                    emptySetupModel.backgroundMetric emptySetupModel.system
                      emptySetupModel.regime ∧
                  ¬emptySetupContext.TheoryModelGroundingAt
                    allClaimsDeclaredTrue () () emptySetupModel := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  intro grounding
  have selectedSetup :
      emptySetupContext.SelectedLinearModeStabilitySetupAt emptySetupModel :=
    emptySetupContext
      |>.theory_model_grounding_exposes_selected_linear_stability_setup
        allClaimsDeclaredTrue grounding
  exact selectedSetup.2.1

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (forall claim,
      allClaimsDeclaredTrue.theoryClaim
          () groundingWithoutRouteModel claim ∧
        allClaimsDeclaredTrue.physicalClaim
          () groundingWithoutRouteModel claim) ∧
      ¬(groundingWithoutRouteContext
        |>.SchwarzschildLinearModeStabilityRouteApplicableAt
          groundingWithoutRouteModel) := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · exact
      theory_model_grounding_does_not_supply_the_linear_stability_route.2

def boundarySensitiveContext :
    SchwarzschildLinearModeStabilityContext Unit Unit Unit Unit Unit Bool Unit
      Unit where
  selectedSystem := ()
  selectedBackgroundMetric := ()
  selectedPerturbationFamily := ()
  selectedOddParity := ()
  selectedEvenParity := ()
  selectedGrowingFrequency := ()
  selectedRealFrequency := ()
  selectedInnerBoundary := false
  selectedOuterBoundary := true
  selectedAnalyzedModeFamily := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  systemSelectedAt := fun _ _ => True
  schwarzschildVacuumBackgroundSelectedAt := fun _ _ _ => True
  smallLinearPerturbationSelectedAt := fun _ _ _ _ => True
  oddAndEvenModeFamiliesSelectedAt := fun _ _ _ _ _ _ => True
  growingFrequencyCriterionSelectedAt := fun _ _ _ _ => True
  outerBoundaryConditionSelectedAt := fun boundary _ _ _ => boundary = true
  innerBoundaryCriterionSelectedAt := fun boundary _ _ _ => boundary = false
  growingModeBoundaryBehaviorCalculatedAt :=
    fun _ _ innerBoundary outerBoundary _ _ =>
      innerBoundary = false ∧ outerBoundary = true
  noAdmissibleGrowingOddModeAt := fun _ _ _ _ _ => True
  noAdmissibleGrowingEvenModeAt := fun _ _ _ _ _ => True
  realFrequencyModesRetainedAt := fun _ _ _ _ => True
  arbitraryPerturbationCompletenessScopeRecordedAt := fun _ _ _ => True
  linearModeStabilityConcludedAt := fun _ _ _ _ => True
  nonlinearStabilityNotSuppliedAt := fun _ _ _ => True

def boundarySensitiveModel := boundarySensitiveContext.selectedModel

def changedSelectedInnerBoundaryModel :=
  { boundarySensitiveModel with innerBoundary := true }

theorem selected_inner_boundary_is_semantically_active :
    boundarySensitiveContext.LinearStabilitySetupAt boundarySensitiveModel ∧
      boundarySensitiveModel.innerBoundaryCriterionSelectedAt
        boundarySensitiveModel.innerBoundary
          boundarySensitiveModel.backgroundMetric
            boundarySensitiveModel.system boundarySensitiveModel.regime ∧
        boundarySensitiveModel.growingModeBoundaryBehaviorCalculatedAt
            boundarySensitiveModel.analyzedModeFamily
              boundarySensitiveModel.growingFrequency
                boundarySensitiveModel.innerBoundary
                  boundarySensitiveModel.outerBoundary
                    boundarySensitiveModel.system boundarySensitiveModel.regime ∧
          ¬boundarySensitiveContext.LinearStabilitySetupAt
              changedSelectedInnerBoundaryModel ∧
            ¬(changedSelectedInnerBoundaryModel
                |>.growingModeBoundaryBehaviorCalculatedAt
                  changedSelectedInnerBoundaryModel.analyzedModeFamily
                    changedSelectedInnerBoundaryModel.growingFrequency
                      changedSelectedInnerBoundaryModel.innerBoundary
                        changedSelectedInnerBoundaryModel.outerBoundary
                          changedSelectedInnerBoundaryModel.system
                            changedSelectedInnerBoundaryModel.regime) := by
  simp [LinearStabilitySetupAt, boundarySensitiveModel,
    boundarySensitiveContext, selectedModel, modelAt,
    changedSelectedInnerBoundaryModel]

namespace ModelSensitivity

def sensitivityContext :
    SchwarzschildLinearModeStabilityContext Bool Bool Bool Bool Bool Bool Bool
      Bool where
  selectedSystem := false
  selectedBackgroundMetric := false
  selectedPerturbationFamily := false
  selectedOddParity := false
  selectedEvenParity := false
  selectedGrowingFrequency := false
  selectedRealFrequency := false
  selectedInnerBoundary := false
  selectedOuterBoundary := false
  selectedAnalyzedModeFamily := false
  selectedRegime := false
  validity := { validAt := fun system regime =>
    system = false ∧ regime = false }
  systemSelectedAt := fun system regime => system = false ∧ regime = false
  schwarzschildVacuumBackgroundSelectedAt := fun metric system regime =>
    metric = false ∧ system = false ∧ regime = false
  smallLinearPerturbationSelectedAt :=
    fun perturbation metric system regime =>
      perturbation = false ∧ metric = false ∧
        system = false ∧ regime = false
  oddAndEvenModeFamiliesSelectedAt :=
    fun modeFamily perturbation oddParity evenParity system regime =>
      modeFamily = false ∧ perturbation = false ∧ oddParity = false ∧
        evenParity = false ∧ system = false ∧ regime = false
  growingFrequencyCriterionSelectedAt :=
    fun frequency perturbation system regime =>
      frequency = false ∧ perturbation = false ∧
        system = false ∧ regime = false
  outerBoundaryConditionSelectedAt :=
    fun boundary perturbation system regime =>
      boundary = false ∧ perturbation = false ∧
        system = false ∧ regime = false
  innerBoundaryCriterionSelectedAt := fun boundary metric system regime =>
    boundary = false ∧ metric = false ∧ system = false ∧ regime = false
  growingModeBoundaryBehaviorCalculatedAt :=
    fun modeFamily frequency innerBoundary outerBoundary system regime =>
      modeFamily = false ∧ frequency = false ∧ innerBoundary = false ∧
        outerBoundary = false ∧ system = false ∧ regime = false
  noAdmissibleGrowingOddModeAt :=
    fun perturbation parity frequency system regime =>
      perturbation = false ∧ parity = false ∧ frequency = false ∧
        system = false ∧ regime = false
  noAdmissibleGrowingEvenModeAt :=
    fun perturbation parity frequency system regime =>
      perturbation = false ∧ parity = false ∧ frequency = false ∧
        system = false ∧ regime = false
  realFrequencyModesRetainedAt :=
    fun perturbation frequency system regime =>
      perturbation = false ∧ frequency = false ∧
        system = false ∧ regime = false
  arbitraryPerturbationCompletenessScopeRecordedAt :=
    fun modeFamily system regime =>
      modeFamily = false ∧ system = false ∧ regime = false
  linearModeStabilityConcludedAt := fun metric perturbation system regime =>
    metric = false ∧ perturbation = false ∧
      system = false ∧ regime = false
  nonlinearStabilityNotSuppliedAt := fun metric system regime =>
    metric = false ∧ system = false ∧ regime = false

def sensitivityModel := sensitivityContext.selectedModel

def changedSystemModel := { sensitivityModel with system := true }
def changedMetricModel := { sensitivityModel with backgroundMetric := true }
def changedPerturbationModel :=
  { sensitivityModel with perturbationFamily := true }
def changedOddParityModel := { sensitivityModel with oddParity := true }
def changedEvenParityModel := { sensitivityModel with evenParity := true }
def changedGrowingFrequencyModel :=
  { sensitivityModel with growingFrequency := true }
def changedRealFrequencyModel :=
  { sensitivityModel with realFrequency := true }
def changedInnerBoundaryModel :=
  { sensitivityModel with innerBoundary := true }
def changedOuterBoundaryModel :=
  { sensitivityModel with outerBoundary := true }
def changedModeFamilyModel :=
  { sensitivityModel with analyzedModeFamily := true }
def changedRegimeModel := { sensitivityModel with regime := true }

theorem all_eleven_selected_indices_are_observable :
    sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        sensitivityModel ∧
      (¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedSystemModel) ∧
      (¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedMetricModel) ∧
      (¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedPerturbationModel) ∧
      (¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedOddParityModel) ∧
      (¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedEvenParityModel) ∧
      (¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedGrowingFrequencyModel) ∧
      (¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedRealFrequencyModel) ∧
      (¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedInnerBoundaryModel) ∧
      (¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedOuterBoundaryModel) ∧
      (¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedModeFamilyModel) ∧
      ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.backgroundMetric) selected
    simp [changedMetricModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.perturbationFamily) selected
    simp [changedPerturbationModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.oddParity) selected
    simp [changedOddParityModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.evenParity) selected
    simp [changedEvenParityModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.growingFrequency) selected
    simp [changedGrowingFrequencyModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.realFrequency) selected
    simp [changedRealFrequencyModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.innerBoundary) selected
    simp [changedInnerBoundaryModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.outerBoundary) selected
    simp [changedOuterBoundaryModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.analyzedModeFamily) selected
    simp [changedModeFamilyModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed

def changedValidityModel :=
  { sensitivityModel with validity := { validAt := fun _ _ => False } }
def changedSystemSelectionModel :=
  { sensitivityModel with systemSelectedAt := fun _ _ => False }
def changedBackgroundRelationModel :=
  { sensitivityModel with
      schwarzschildVacuumBackgroundSelectedAt := fun _ _ _ => False }
def changedPerturbationRelationModel :=
  { sensitivityModel with
      smallLinearPerturbationSelectedAt := fun _ _ _ _ => False }
def changedModesRelationModel :=
  { sensitivityModel with
      oddAndEvenModeFamiliesSelectedAt := fun _ _ _ _ _ _ => False }
def changedGrowingCriterionRelationModel :=
  { sensitivityModel with
      growingFrequencyCriterionSelectedAt := fun _ _ _ _ => False }
def changedOuterBoundaryRelationModel :=
  { sensitivityModel with
      outerBoundaryConditionSelectedAt := fun _ _ _ _ => False }
def changedInnerBoundaryRelationModel :=
  { sensitivityModel with
      innerBoundaryCriterionSelectedAt := fun _ _ _ _ => False }
def changedBoundaryCalculationRelationModel :=
  { sensitivityModel with
      growingModeBoundaryBehaviorCalculatedAt := fun _ _ _ _ _ _ => False }
def changedOddExclusionRelationModel :=
  { sensitivityModel with
      noAdmissibleGrowingOddModeAt := fun _ _ _ _ _ => False }
def changedEvenExclusionRelationModel :=
  { sensitivityModel with
      noAdmissibleGrowingEvenModeAt := fun _ _ _ _ _ => False }
def changedRealModesRelationModel :=
  { sensitivityModel with
      realFrequencyModesRetainedAt := fun _ _ _ _ => False }
def changedCompletenessRelationModel :=
  { sensitivityModel with
      arbitraryPerturbationCompletenessScopeRecordedAt :=
        fun _ _ _ => False }
def changedLinearConclusionRelationModel :=
  { sensitivityModel with
      linearModeStabilityConcludedAt := fun _ _ _ _ => False }
def changedNonlinearScopeRelationModel :=
  { sensitivityModel with
      nonlinearStabilityNotSuppliedAt := fun _ _ _ => False }

private theorem changed_relation_breaks_selected_semantics
    (changed : SchwarzschildLinearModeStabilityModel
      Bool Bool Bool Bool Bool Bool Bool Bool)
    (observe :
      SchwarzschildLinearModeStabilityModel
        Bool Bool Bool Bool Bool Bool Bool Bool -> Prop)
    (changedFalse : ¬observe changed)
    (selectedTrue : observe sensitivityContext.selectedModel) :
    ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt changed := by
  intro selected
  exact changedFalse (selected ▸ selectedTrue)

theorem all_fifteen_relation_families_are_observable :
    ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
        changedValidityModel ∧
      ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
          changedSystemSelectionModel ∧
        ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
            changedBackgroundRelationModel ∧
          ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
              changedPerturbationRelationModel ∧
            ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                changedModesRelationModel ∧
              ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                  changedGrowingCriterionRelationModel ∧
                ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                    changedOuterBoundaryRelationModel ∧
                  ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                      changedInnerBoundaryRelationModel ∧
                    ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                        changedBoundaryCalculationRelationModel ∧
                      ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                          changedOddExclusionRelationModel ∧
                        ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                            changedEvenExclusionRelationModel ∧
                          ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                              changedRealModesRelationModel ∧
                            ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                                changedCompletenessRelationModel ∧
                              ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                                  changedLinearConclusionRelationModel ∧
                                ¬sensitivityContext.SelectedLinearModeStabilitySemanticsAt
                                  changedNonlinearScopeRelationModel := by
  refine
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply changed_relation_breaks_selected_semantics changedValidityModel
      (fun model => model.validity.validAt false false)
    · simp [changedValidityModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedSystemSelectionModel
        (fun model => model.systemSelectedAt false false)
    · simp [changedSystemSelectionModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedBackgroundRelationModel
        (fun model =>
          model.schwarzschildVacuumBackgroundSelectedAt false false false)
    · simp [changedBackgroundRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedPerturbationRelationModel
        (fun model =>
          model.smallLinearPerturbationSelectedAt false false false false)
    · simp [changedPerturbationRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedModesRelationModel
      (fun model =>
        model.oddAndEvenModeFamiliesSelectedAt
          false false false false false false)
    · simp [changedModesRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedGrowingCriterionRelationModel
        (fun model =>
          model.growingFrequencyCriterionSelectedAt false false false false)
    · simp [changedGrowingCriterionRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedOuterBoundaryRelationModel
        (fun model =>
          model.outerBoundaryConditionSelectedAt false false false false)
    · simp [changedOuterBoundaryRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedInnerBoundaryRelationModel
        (fun model =>
          model.innerBoundaryCriterionSelectedAt false false false false)
    · simp [changedInnerBoundaryRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedBoundaryCalculationRelationModel
        (fun model => model.growingModeBoundaryBehaviorCalculatedAt
          false false false false false false)
    · simp [changedBoundaryCalculationRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedOddExclusionRelationModel
        (fun model =>
          model.noAdmissibleGrowingOddModeAt false false false false false)
    · simp [changedOddExclusionRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedEvenExclusionRelationModel
        (fun model =>
          model.noAdmissibleGrowingEvenModeAt false false false false false)
    · simp [changedEvenExclusionRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedRealModesRelationModel
        (fun model =>
          model.realFrequencyModesRetainedAt false false false false)
    · simp [changedRealModesRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedCompletenessRelationModel
        (fun model =>
          model.arbitraryPerturbationCompletenessScopeRecordedAt
            false false false)
    · simp [changedCompletenessRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedLinearConclusionRelationModel
        (fun model =>
          model.linearModeStabilityConcludedAt false false false false)
    · simp [changedLinearConclusionRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedNonlinearScopeRelationModel
        (fun model =>
          model.nonlinearStabilityNotSuppliedAt false false false)
    · simp [changedNonlinearScopeRelationModel, sensitivityModel]
    · simp [selectedModel, sensitivityContext, modelAt]

inductive SelectedSchwarzschildLinearModeStabilityIndex where
  | system
  | backgroundMetric
  | perturbationFamily
  | oddParity
  | evenParity
  | growingFrequency
  | realFrequency
  | innerBoundary
  | outerBoundary
  | analyzedModeFamily
  | regime
deriving DecidableEq, Repr

def mutateSelectedSchwarzschildLinearModeStabilityIndex :
    SelectedSchwarzschildLinearModeStabilityIndex →
      SchwarzschildLinearModeStabilityModel
        Bool Bool Bool Bool Bool Bool Bool Bool
  | .system => changedSystemModel
  | .backgroundMetric => changedMetricModel
  | .perturbationFamily => changedPerturbationModel
  | .oddParity => changedOddParityModel
  | .evenParity => changedEvenParityModel
  | .growingFrequency => changedGrowingFrequencyModel
  | .realFrequency => changedRealFrequencyModel
  | .innerBoundary => changedInnerBoundaryModel
  | .outerBoundary => changedOuterBoundaryModel
  | .analyzedModeFamily => changedModeFamilyModel
  | .regime => changedRegimeModel

inductive SchwarzschildLinearModeStabilityRetainedFamily where
  | validity
  | systemSelection
  | vacuumBackground
  | smallPerturbation
  | modeFamilies
  | growingFrequencyCriterion
  | outerBoundary
  | innerBoundary
  | boundaryCalculation
  | oddExclusion
  | evenExclusion
  | realModes
  | completenessScope
  | linearConclusion
  | nonlinearScope
deriving DecidableEq, Repr

def mutateSchwarzschildLinearModeStabilityRetainedFamily :
    SchwarzschildLinearModeStabilityRetainedFamily →
      SchwarzschildLinearModeStabilityModel
        Bool Bool Bool Bool Bool Bool Bool Bool
  | .validity => changedValidityModel
  | .systemSelection => changedSystemSelectionModel
  | .vacuumBackground => changedBackgroundRelationModel
  | .smallPerturbation => changedPerturbationRelationModel
  | .modeFamilies => changedModesRelationModel
  | .growingFrequencyCriterion => changedGrowingCriterionRelationModel
  | .outerBoundary => changedOuterBoundaryRelationModel
  | .innerBoundary => changedInnerBoundaryRelationModel
  | .boundaryCalculation => changedBoundaryCalculationRelationModel
  | .oddExclusion => changedOddExclusionRelationModel
  | .evenExclusion => changedEvenExclusionRelationModel
  | .realModes => changedRealModesRelationModel
  | .completenessScope => changedCompletenessRelationModel
  | .linearConclusion => changedLinearConclusionRelationModel
  | .nonlinearScope => changedNonlinearScopeRelationModel

theorem
    selected_semantics_model_has_nonvacuous_scoped_schwarzschild_linear_mode_stability :
    sensitivityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt := by
  simp [SchwarzschildLinearModeStabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt,
    sensitivityModel, sensitivityContext, selectedModel, modelAt]

theorem
    all_eleven_selected_indices_directly_change_nonvacuous_scoped_schwarzschild_linear_mode_stability :
    ∀ index : SelectedSchwarzschildLinearModeStabilityIndex,
      sensitivityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt ∧
        ¬((mutateSelectedSchwarzschildLinearModeStabilityIndex index)
          |>.NonvacuousScopedSchwarzschildLinearModeStabilityAt) := by
  intro index
  cases index <;>
    simp [SchwarzschildLinearModeStabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt,
      mutateSelectedSchwarzschildLinearModeStabilityIndex, sensitivityModel,
      changedSystemModel, changedMetricModel, changedPerturbationModel,
      changedOddParityModel, changedEvenParityModel,
      changedGrowingFrequencyModel, changedRealFrequencyModel,
      changedInnerBoundaryModel, changedOuterBoundaryModel,
      changedModeFamilyModel, changedRegimeModel, sensitivityContext,
      selectedModel, modelAt]

theorem
    all_fifteen_relation_families_directly_change_nonvacuous_scoped_schwarzschild_linear_mode_stability :
    ∀ family : SchwarzschildLinearModeStabilityRetainedFamily,
      sensitivityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt ∧
        ¬((mutateSchwarzschildLinearModeStabilityRetainedFamily family)
          |>.NonvacuousScopedSchwarzschildLinearModeStabilityAt) := by
  intro family
  cases family <;>
    simp [SchwarzschildLinearModeStabilityModel.NonvacuousScopedSchwarzschildLinearModeStabilityAt,
      mutateSchwarzschildLinearModeStabilityRetainedFamily, sensitivityModel,
      changedValidityModel, changedSystemSelectionModel,
      changedBackgroundRelationModel, changedPerturbationRelationModel,
      changedModesRelationModel, changedGrowingCriterionRelationModel,
      changedOuterBoundaryRelationModel, changedInnerBoundaryRelationModel,
      changedBoundaryCalculationRelationModel, changedOddExclusionRelationModel,
      changedEvenExclusionRelationModel, changedRealModesRelationModel,
      changedCompletenessRelationModel, changedLinearConclusionRelationModel,
      changedNonlinearScopeRelationModel, sensitivityContext, selectedModel,
      modelAt]

end ModelSensitivity

open PhysicsLogic.Framework.SchwarzschildMasterEquationContext.Countermodels

inductive PhysicalSchwarzschildStabilitySource where
  | reggeWheeler1957HistoricalWormholeArgument
  | vishveshwara1970CorrectedKruskalArgument
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildStabilityDescription where
  | historicalTwoEndedSchwarzschildWormhole
  | collapsedOneEndedSchwarzschildExterior
  | anachronisticKruskalWormholeSubstitution
  | exteriorWithoutRegularHorizonDescription
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildStabilitySourceBridge where
  | firstOrderVacuumSchwarzschildPerturbation
  | oddAndEvenTensorHarmonicSeparation
  | positiveOddReggeWheelerExteriorPotential
  | imaginaryFrequencyModeDecaysAtSpatialInfinity
  | historicalTwoEndedWormholeThroatMatching
  | historicalNearThroatDecayIsClaimedNotVerified
  | historicalOddGrowingModeRejectedByThroatMismatch
  | historicalEvenConstraintTwentyEightIsEssential
  | historicalEvenEffectivePotentialIsUnavailable
  | historicalStaticExternalDeformationsAreSeparate
  | historicalFullModeCompletenessIsAssertedNotProved
  | historicalArgumentHasNoKruskalHorizonChart
  | correctedCollapsedExteriorHasOnePhysicalAsymptoticEnd
  | correctedKruskalChartRemovesCoordinateHorizonSingularity
  | correctedInfinityDecayingOddBranchDivergesAtHorizon
  | correctedOddPositivePotentialGivesConvexRadialBranch
  | correctedEvenGrowingBranchNeedsIndependentSignAnalysis
  | correctedEvenGrowingPerturbationDivergesInKruskalChart
  | correctedNonstationaryOddDipoleIsPureGauge
  | correctedStationaryOddDipoleIsPhysicalRotation
  | correctedStationaryEvenMonopoleIsMassVariation
  | correctedStationaryEvenDipoleIsCenterDisplacement
  | correctedRealFrequencyWavePacketsRemainRegular
  | correctedOddCompletenessUsesSturmLiouvilleTheory
  | correctedEvenCompletenessIsExplicitlyUnproved
  | correctedComplexModesUseSeparateRadiationConditions
  | linearModeExclusionDoesNotEstablishNonlinearStability
deriving DecidableEq, Repr

inductive PhysicalSchwarzschildStabilityInterpretiveClaim where
  | historicalConditionalWormholeModeExclusion
  | historicalNearThroatFalloffIsActuallyVerified
  | historicalArgumentAlreadyUsesKruskalHorizonRegularity
  | correctedKruskalOddAndEvenModeExclusion
  | oddPotentialAloneAlreadyExcludesEvenGrowingModes
  | nonstationaryOddDipoleIsPhysicalGrowingRadiation
  | stationaryOddDipoleIsPhysicalRotation
  | regularRealFrequencyPacketsExist
  | oddSturmLiouvilleCompletenessIsEstablished
  | evenArbitraryInitialDataCompletenessIsEstablished
  | arbitraryInitialDataLinearStabilityIsFullyProved
  | fullyNonlinearGlobalSchwarzschildStabilityIsProved
  | modeExclusionAlreadyEstablishesGlobalDecay
  | separatedComplexFrequencyBoundaryConditionsProveDecay
deriving DecidableEq, Repr

structure PhysicalSchwarzschildStabilityReadout where
  source : PhysicalSchwarzschildStabilitySource
  masterSource : PhysicalSchwarzschildSource
  description : PhysicalSchwarzschildStabilityDescription
  innerBoundary : PhysicalSchwarzschildBoundary
  outerBoundary : PhysicalSchwarzschildBoundary
  mass : Real
  horizonRadius : Real
  exteriorRadius : Real
  exteriorLapse : Real
  angularMomentum : Nat
  oddExteriorPotential : Real
  tortoiseRadius : Real
  growthRate : Real
  frequencyRealPart : Real
  frequencyImaginaryPart : Real
  infinityBranchExponent : Int
  historicalThroatBranchExponent : Int
  selectedNearHorizonBranchExponent : Int
  historicalNearThroatDecayClaimRecorded : Bool
  historicalNearThroatDecayClaimAccepted : Bool
  historicalNearThroatDecayVerified : Bool
  historicalNearThroatClaimCorrected : Bool
  wormholeExteriorCount : Nat
  kruskalChartUsed : Bool
  backgroundRegularityAtHorizonExhibited : Bool
  oddRadialConvexityValue : Real
  oddInfinityDecayChosen : Bool
  oddThroatMatchingRequired : Bool
  oddHorizonDivergenceCalculated : Bool
  evenIndependentBoundaryArgument : Bool
  evenConstraintTwentyEightUsed : Bool
  evenEffectivePotentialDerived : Bool
  evenStationaryPointSignTestUsed : Bool
  evenHorizonDivergenceCalculated : Bool
  analyzedOddRadiativeModeCount : Nat
  admissibleOddGrowingModeCount : Nat
  analyzedEvenRadiativeModeCount : Nat
  admissibleEvenGrowingModeCount : Nat
  oddDipoleAngularMomentum : Nat
  oddNonstationaryDipoleGaugeRemoved : Bool
  oddStationaryDipolePhysicalRotation : Bool
  evenMonopoleMassVariation : Bool
  evenDipoleCenterDisplacement : Bool
  stationaryHigherMultipolesExcluded : Bool
  initialKruskalCoordinate : Real
  closerKruskalCoordinate : Real
  oddKruskalDivergenceExponent : Nat
  evenKruskalDivergenceExponent : Nat
  oddInitialHorizonAmplitude : Real
  oddCloserHorizonAmplitude : Real
  evenInitialHorizonAmplitude : Real
  evenCloserHorizonAmplitude : Real
  realWavePacketConstructed : Bool
  packetSupportedAwayFromHorizonGenerator : Bool
  realWavePacketAmplitude : Real
  realWavePacketBound : Real
  oddCompletenessEstablished : Bool
  evenCompletenessEstablished : Bool
  historicalFullCompletenessAsserted : Bool
  arbitraryInitialDataExpansionEstablished : Bool
  complexOutgoingInfinityCondition : Bool
  complexIngoingHorizonCondition : Bool
  complexFrequencyImaginaryPart : Real
  quasinormalDecayProofEstablished : Bool
  linearModeStabilityConcluded : Bool
  nonlinearStabilityEstablished : Bool
  globalDecayEstablished : Bool

noncomputable def physicalReggeWheelerHistoricalWormholeReadout :
    PhysicalSchwarzschildStabilityReadout where
  source := .reggeWheeler1957HistoricalWormholeArgument
  masterSource := .reggeWheeler1957OddMasterAndWormholeBoundary
  description := .historicalTwoEndedSchwarzschildWormhole
  innerBoundary := .wormholeThroatMatching
  outerBoundary := .spatialInfinityDecay
  mass := 1
  horizonRadius := 2
  exteriorRadius := 3
  exteriorLapse := 1 / 3
  angularMomentum := 2
  oddExteriorPotential := 4 / 27
  tortoiseRadius := 3 + 2 * Real.log (1 / 2)
  growthRate := 1
  frequencyRealPart := 0
  frequencyImaginaryPart := 1
  infinityBranchExponent := -1
  historicalThroatBranchExponent := 1
  selectedNearHorizonBranchExponent := 1
  historicalNearThroatDecayClaimRecorded := true
  historicalNearThroatDecayClaimAccepted := true
  historicalNearThroatDecayVerified := false
  historicalNearThroatClaimCorrected := false
  wormholeExteriorCount := 2
  kruskalChartUsed := false
  backgroundRegularityAtHorizonExhibited := false
  oddRadialConvexityValue := 31 / 27
  oddInfinityDecayChosen := true
  oddThroatMatchingRequired := true
  oddHorizonDivergenceCalculated := false
  evenIndependentBoundaryArgument := true
  evenConstraintTwentyEightUsed := true
  evenEffectivePotentialDerived := false
  evenStationaryPointSignTestUsed := false
  evenHorizonDivergenceCalculated := false
  analyzedOddRadiativeModeCount := 1
  admissibleOddGrowingModeCount := 0
  analyzedEvenRadiativeModeCount := 1
  admissibleEvenGrowingModeCount := 0
  oddDipoleAngularMomentum := 1
  oddNonstationaryDipoleGaugeRemoved := false
  oddStationaryDipolePhysicalRotation := false
  evenMonopoleMassVariation := false
  evenDipoleCenterDisplacement := false
  stationaryHigherMultipolesExcluded := false
  initialKruskalCoordinate := 1 / 2
  closerKruskalCoordinate := 1 / 4
  oddKruskalDivergenceExponent := 0
  evenKruskalDivergenceExponent := 0
  oddInitialHorizonAmplitude := 0
  oddCloserHorizonAmplitude := 0
  evenInitialHorizonAmplitude := 0
  evenCloserHorizonAmplitude := 0
  realWavePacketConstructed := false
  packetSupportedAwayFromHorizonGenerator := false
  realWavePacketAmplitude := 0
  realWavePacketBound := 1
  oddCompletenessEstablished := false
  evenCompletenessEstablished := false
  historicalFullCompletenessAsserted := true
  arbitraryInitialDataExpansionEstablished := false
  complexOutgoingInfinityCondition := false
  complexIngoingHorizonCondition := false
  complexFrequencyImaginaryPart := 0
  quasinormalDecayProofEstablished := false
  linearModeStabilityConcluded := true
  nonlinearStabilityEstablished := false
  globalDecayEstablished := false

noncomputable def physicalVishveshwaraCorrectedKruskalReadout :
    PhysicalSchwarzschildStabilityReadout where
  source := .vishveshwara1970CorrectedKruskalArgument
  masterSource := .vishveshwara1970KruskalBoundaryAndCompletenessGap
  description := .collapsedOneEndedSchwarzschildExterior
  innerBoundary := .kruskalHorizonRegularity
  outerBoundary := .spatialInfinityDecay
  mass := 1
  horizonRadius := 2
  exteriorRadius := 3
  exteriorLapse := 1 / 3
  angularMomentum := 2
  oddExteriorPotential := 4 / 27
  tortoiseRadius := 3 + 2 * Real.log (1 / 2)
  growthRate := 1
  frequencyRealPart := 0
  frequencyImaginaryPart := 1
  infinityBranchExponent := -1
  historicalThroatBranchExponent := 1
  selectedNearHorizonBranchExponent := -1
  historicalNearThroatDecayClaimRecorded := true
  historicalNearThroatDecayClaimAccepted := false
  historicalNearThroatDecayVerified := false
  historicalNearThroatClaimCorrected := true
  wormholeExteriorCount := 1
  kruskalChartUsed := true
  backgroundRegularityAtHorizonExhibited := true
  oddRadialConvexityValue := 31 / 27
  oddInfinityDecayChosen := true
  oddThroatMatchingRequired := false
  oddHorizonDivergenceCalculated := true
  evenIndependentBoundaryArgument := true
  evenConstraintTwentyEightUsed := false
  evenEffectivePotentialDerived := false
  evenStationaryPointSignTestUsed := true
  evenHorizonDivergenceCalculated := true
  analyzedOddRadiativeModeCount := 1
  admissibleOddGrowingModeCount := 0
  analyzedEvenRadiativeModeCount := 1
  admissibleEvenGrowingModeCount := 0
  oddDipoleAngularMomentum := 1
  oddNonstationaryDipoleGaugeRemoved := true
  oddStationaryDipolePhysicalRotation := true
  evenMonopoleMassVariation := true
  evenDipoleCenterDisplacement := true
  stationaryHigherMultipolesExcluded := true
  initialKruskalCoordinate := 1 / 2
  closerKruskalCoordinate := 1 / 4
  oddKruskalDivergenceExponent := 5
  evenKruskalDivergenceExponent := 6
  oddInitialHorizonAmplitude := 32
  oddCloserHorizonAmplitude := 1024
  evenInitialHorizonAmplitude := 64
  evenCloserHorizonAmplitude := 4096
  realWavePacketConstructed := true
  packetSupportedAwayFromHorizonGenerator := true
  realWavePacketAmplitude := 1 / 2
  realWavePacketBound := 1
  oddCompletenessEstablished := true
  evenCompletenessEstablished := false
  historicalFullCompletenessAsserted := false
  arbitraryInitialDataExpansionEstablished := false
  complexOutgoingInfinityCondition := true
  complexIngoingHorizonCondition := true
  complexFrequencyImaginaryPart := -1
  quasinormalDecayProofEstablished := false
  linearModeStabilityConcluded := true
  nonlinearStabilityEstablished := false
  globalDecayEstablished := false

def physicalSchwarzschildStabilitySourceBridges :
    PhysicalSchwarzschildStabilitySource →
      List PhysicalSchwarzschildStabilitySourceBridge
  | .reggeWheeler1957HistoricalWormholeArgument =>
      [.firstOrderVacuumSchwarzschildPerturbation,
        .oddAndEvenTensorHarmonicSeparation,
        .positiveOddReggeWheelerExteriorPotential,
        .imaginaryFrequencyModeDecaysAtSpatialInfinity,
        .historicalTwoEndedWormholeThroatMatching,
        .historicalNearThroatDecayIsClaimedNotVerified,
        .historicalOddGrowingModeRejectedByThroatMismatch,
        .historicalEvenConstraintTwentyEightIsEssential,
        .historicalEvenEffectivePotentialIsUnavailable,
        .historicalStaticExternalDeformationsAreSeparate,
        .historicalFullModeCompletenessIsAssertedNotProved,
        .historicalArgumentHasNoKruskalHorizonChart,
        .linearModeExclusionDoesNotEstablishNonlinearStability]
  | .vishveshwara1970CorrectedKruskalArgument =>
      [.firstOrderVacuumSchwarzschildPerturbation,
        .oddAndEvenTensorHarmonicSeparation,
        .positiveOddReggeWheelerExteriorPotential,
        .imaginaryFrequencyModeDecaysAtSpatialInfinity,
        .correctedCollapsedExteriorHasOnePhysicalAsymptoticEnd,
        .correctedKruskalChartRemovesCoordinateHorizonSingularity,
        .correctedInfinityDecayingOddBranchDivergesAtHorizon,
        .correctedOddPositivePotentialGivesConvexRadialBranch,
        .correctedEvenGrowingBranchNeedsIndependentSignAnalysis,
        .correctedEvenGrowingPerturbationDivergesInKruskalChart,
        .correctedNonstationaryOddDipoleIsPureGauge,
        .correctedStationaryOddDipoleIsPhysicalRotation,
        .correctedStationaryEvenMonopoleIsMassVariation,
        .correctedStationaryEvenDipoleIsCenterDisplacement,
        .correctedRealFrequencyWavePacketsRemainRegular,
        .correctedOddCompletenessUsesSturmLiouvilleTheory,
        .correctedEvenCompletenessIsExplicitlyUnproved,
        .correctedComplexModesUseSeparateRadiationConditions,
        .linearModeExclusionDoesNotEstablishNonlinearStability]

def physicalSchwarzschildStabilitySourceBridgeAt
    (source : PhysicalSchwarzschildStabilitySource)
    (bridge : PhysicalSchwarzschildStabilitySourceBridge) : Prop :=
  bridge ∈ physicalSchwarzschildStabilitySourceBridges source

def physicalSchwarzschildStabilityMasterSourceAt :
    PhysicalSchwarzschildStabilitySource → PhysicalSchwarzschildSource
  | .reggeWheeler1957HistoricalWormholeArgument =>
      .reggeWheeler1957OddMasterAndWormholeBoundary
  | .vishveshwara1970CorrectedKruskalArgument =>
      .vishveshwara1970KruskalBoundaryAndCompletenessGap

def PhysicalSchwarzschildExteriorAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  0 < readout.mass ∧
    readout.horizonRadius = 2 * readout.mass ∧
      readout.horizonRadius < readout.exteriorRadius ∧
        readout.exteriorLapse =
          1 - 2 * readout.mass / readout.exteriorRadius ∧
          readout.angularMomentum = 2 ∧
            readout.oddExteriorPotential =
              (1 - 2 * readout.mass / readout.exteriorRadius) *
                (((readout.angularMomentum : Real) *
                    ((readout.angularMomentum : Real) + 1)) /
                    readout.exteriorRadius ^ 2 -
                  6 * readout.mass / readout.exteriorRadius ^ 3) ∧
              0 < readout.oddExteriorPotential ∧
                readout.tortoiseRadius =
                  readout.exteriorRadius + 2 * readout.mass *
                    Real.log
                      (readout.exteriorRadius / (2 * readout.mass) - 1)

def PhysicalImaginaryGrowingModeAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  0 < readout.growthRate ∧
    readout.frequencyRealPart = 0 ∧
      readout.frequencyImaginaryPart = readout.growthRate ∧
        readout.infinityBranchExponent = -1 ∧
          readout.oddInfinityDecayChosen = true ∧
            readout.oddRadialConvexityValue =
              readout.growthRate ^ 2 + readout.oddExteriorPotential ∧
              0 < readout.oddRadialConvexityValue

def PhysicalHistoricalWormholeBoundaryAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  readout.source = .reggeWheeler1957HistoricalWormholeArgument ∧
    readout.masterSource =
        .reggeWheeler1957OddMasterAndWormholeBoundary ∧
      readout.description = .historicalTwoEndedSchwarzschildWormhole ∧
        readout.innerBoundary = .wormholeThroatMatching ∧
          readout.outerBoundary = .spatialInfinityDecay ∧
            readout.wormholeExteriorCount = 2 ∧
              readout.oddThroatMatchingRequired = true ∧
                readout.historicalThroatBranchExponent = 1 ∧
                  readout.selectedNearHorizonBranchExponent = 1 ∧
                    readout.historicalNearThroatDecayClaimRecorded = true ∧
                      readout.historicalNearThroatDecayClaimAccepted = true ∧
                        readout.historicalNearThroatDecayVerified = false ∧
                          readout.historicalNearThroatClaimCorrected = false ∧
                            readout.kruskalChartUsed = false ∧
                              readout.oddHorizonDivergenceCalculated = false ∧
                                physicalSchwarzschildStabilitySourceBridgeAt
                                  readout.source
                                    .historicalNearThroatDecayIsClaimedNotVerified

def PhysicalCorrectedKruskalBoundaryAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  readout.source = .vishveshwara1970CorrectedKruskalArgument ∧
    readout.masterSource =
        .vishveshwara1970KruskalBoundaryAndCompletenessGap ∧
      readout.description = .collapsedOneEndedSchwarzschildExterior ∧
        readout.innerBoundary = .kruskalHorizonRegularity ∧
          readout.outerBoundary = .spatialInfinityDecay ∧
            readout.wormholeExteriorCount = 1 ∧
              readout.oddThroatMatchingRequired = false ∧
                readout.historicalThroatBranchExponent = 1 ∧
                  readout.selectedNearHorizonBranchExponent = -1 ∧
                    readout.historicalNearThroatDecayClaimRecorded = true ∧
                      readout.historicalNearThroatDecayClaimAccepted = false ∧
                        readout.historicalNearThroatDecayVerified = false ∧
                          readout.historicalNearThroatClaimCorrected = true ∧
                            readout.kruskalChartUsed = true ∧
                              readout.backgroundRegularityAtHorizonExhibited = true ∧
                                readout.oddHorizonDivergenceCalculated = true ∧
                                  readout.evenHorizonDivergenceCalculated = true ∧
                                    physicalSchwarzschildStabilitySourceBridgeAt
                                      readout.source
                                        .correctedInfinityDecayingOddBranchDivergesAtHorizon

def PhysicalKruskalGrowingDivergenceAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  PhysicalCorrectedKruskalBoundaryAt readout ∧
    0 < readout.closerKruskalCoordinate ∧
      readout.closerKruskalCoordinate < readout.initialKruskalCoordinate ∧
        readout.oddKruskalDivergenceExponent = 5 ∧
          readout.evenKruskalDivergenceExponent = 6 ∧
            readout.oddInitialHorizonAmplitude =
                1 / readout.initialKruskalCoordinate ^
                  readout.oddKruskalDivergenceExponent ∧
              readout.oddCloserHorizonAmplitude =
                  1 / readout.closerKruskalCoordinate ^
                    readout.oddKruskalDivergenceExponent ∧
                readout.evenInitialHorizonAmplitude =
                    1 / readout.initialKruskalCoordinate ^
                      readout.evenKruskalDivergenceExponent ∧
                  readout.evenCloserHorizonAmplitude =
                      1 / readout.closerKruskalCoordinate ^
                        readout.evenKruskalDivergenceExponent ∧
                    readout.oddInitialHorizonAmplitude <
                        readout.oddCloserHorizonAmplitude ∧
                      readout.evenInitialHorizonAmplitude <
                        readout.evenCloserHorizonAmplitude

def PhysicalOddGrowingModeExclusionAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  PhysicalSchwarzschildExteriorAt readout ∧
    PhysicalImaginaryGrowingModeAt readout ∧
      0 < readout.analyzedOddRadiativeModeCount ∧
        readout.admissibleOddGrowingModeCount = 0 ∧
          ((PhysicalHistoricalWormholeBoundaryAt readout ∧
              physicalSchwarzschildStabilitySourceBridgeAt readout.source
                .historicalOddGrowingModeRejectedByThroatMismatch) ∨
            (PhysicalKruskalGrowingDivergenceAt readout ∧
              physicalSchwarzschildStabilitySourceBridgeAt readout.source
                .correctedOddPositivePotentialGivesConvexRadialBranch))

def PhysicalEvenGrowingModeExclusionAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  PhysicalSchwarzschildExteriorAt readout ∧
    PhysicalImaginaryGrowingModeAt readout ∧
      0 < readout.analyzedEvenRadiativeModeCount ∧
        readout.admissibleEvenGrowingModeCount = 0 ∧
          readout.evenIndependentBoundaryArgument = true ∧
            readout.evenEffectivePotentialDerived = false ∧
              ((PhysicalHistoricalWormholeBoundaryAt readout ∧
                  readout.evenConstraintTwentyEightUsed = true ∧
                    physicalSchwarzschildStabilitySourceBridgeAt readout.source
                      .historicalEvenConstraintTwentyEightIsEssential) ∨
                (PhysicalKruskalGrowingDivergenceAt readout ∧
                  readout.evenStationaryPointSignTestUsed = true ∧
                    physicalSchwarzschildStabilitySourceBridgeAt readout.source
                      .correctedEvenGrowingBranchNeedsIndependentSignAnalysis))

def PhysicalVishveshwaraDipoleClassificationAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  readout.source = .vishveshwara1970CorrectedKruskalArgument ∧
    readout.oddDipoleAngularMomentum = 1 ∧
      readout.oddNonstationaryDipoleGaugeRemoved = true ∧
        readout.oddStationaryDipolePhysicalRotation = true ∧
          readout.evenMonopoleMassVariation = true ∧
            readout.evenDipoleCenterDisplacement = true ∧
              readout.stationaryHigherMultipolesExcluded = true ∧
                physicalSchwarzschildStabilitySourceBridgeAt readout.source
                  .correctedNonstationaryOddDipoleIsPureGauge ∧
                  physicalSchwarzschildStabilitySourceBridgeAt readout.source
                    .correctedStationaryOddDipoleIsPhysicalRotation

def PhysicalRegularRealFrequencyPacketAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  readout.realWavePacketConstructed = true ∧
    readout.packetSupportedAwayFromHorizonGenerator = true ∧
      0 < readout.realWavePacketBound ∧
        |readout.realWavePacketAmplitude| ≤ readout.realWavePacketBound ∧
          physicalSchwarzschildStabilitySourceBridgeAt readout.source
            .correctedRealFrequencyWavePacketsRemainRegular

def PhysicalOddSturmLiouvilleCompletenessAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  readout.source = .vishveshwara1970CorrectedKruskalArgument ∧
    readout.oddCompletenessEstablished = true ∧
      physicalSchwarzschildStabilitySourceBridgeAt readout.source
        .correctedOddCompletenessUsesSturmLiouvilleTheory

def PhysicalEvenArbitraryDataCompletenessAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  readout.oddCompletenessEstablished = true ∧
    readout.evenCompletenessEstablished = true ∧
      readout.arbitraryInitialDataExpansionEstablished = true

def PhysicalComplexRadiationBoundaryAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  readout.source = .vishveshwara1970CorrectedKruskalArgument ∧
    readout.complexOutgoingInfinityCondition = true ∧
      readout.complexIngoingHorizonCondition = true ∧
        readout.complexFrequencyImaginaryPart < 0 ∧
          readout.quasinormalDecayProofEstablished = false ∧
            physicalSchwarzschildStabilitySourceBridgeAt readout.source
              .correctedComplexModesUseSeparateRadiationConditions

def PhysicalSchwarzschildStabilitySourceScopeAt
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  readout.linearModeStabilityConcluded = true ∧
    readout.evenCompletenessEstablished = false ∧
      readout.arbitraryInitialDataExpansionEstablished = false ∧
        readout.nonlinearStabilityEstablished = false ∧
          readout.globalDecayEstablished = false ∧
            readout.quasinormalDecayProofEstablished = false ∧
              ((readout.source =
                  .reggeWheeler1957HistoricalWormholeArgument ∧
                readout.historicalFullCompletenessAsserted = true ∧
                  readout.oddCompletenessEstablished = false) ∨
                (readout.source =
                    .vishveshwara1970CorrectedKruskalArgument ∧
                  readout.historicalFullCompletenessAsserted = false ∧
                    readout.oddCompletenessEstablished = true))

def PhysicalSourceSchwarzschildLinearModeStabilityAt
    (source : PhysicalSchwarzschildStabilitySource)
    (readout : PhysicalSchwarzschildStabilityReadout) : Prop :=
  readout.source = source ∧
    readout.masterSource =
        physicalSchwarzschildStabilityMasterSourceAt source ∧
      PhysicalOddGrowingModeExclusionAt readout ∧
        PhysicalEvenGrowingModeExclusionAt readout ∧
          PhysicalSchwarzschildStabilitySourceScopeAt readout

def physicalSchwarzschildStabilityInterpretationPossibility :
    PossibilityStatusContext
      PhysicalSchwarzschildStabilityInterpretiveClaim
        PhysicalSchwarzschildStabilitySource where
  consideredPossibleAt
    | .historicalNearThroatFalloffIsActuallyVerified,
        .reggeWheeler1957HistoricalWormholeArgument => True
    | .historicalArgumentAlreadyUsesKruskalHorizonRegularity,
        .reggeWheeler1957HistoricalWormholeArgument => True
    | .oddPotentialAloneAlreadyExcludesEvenGrowingModes, _ => True
    | .nonstationaryOddDipoleIsPhysicalGrowingRadiation,
        .vishveshwara1970CorrectedKruskalArgument => True
    | .evenArbitraryInitialDataCompletenessIsEstablished, _ => True
    | .arbitraryInitialDataLinearStabilityIsFullyProved, _ => True
    | .fullyNonlinearGlobalSchwarzschildStabilityIsProved, _ => True
    | .modeExclusionAlreadyEstablishesGlobalDecay, _ => True
    | .separatedComplexFrequencyBoundaryConditionsProveDecay,
        .vishveshwara1970CorrectedKruskalArgument => True
    | _, _ => False

def physicalSchwarzschildStabilityInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalSchwarzschildStabilityInterpretiveClaim
        PhysicalSchwarzschildStabilitySource where
  establishedAt
    | .historicalConditionalWormholeModeExclusion,
        .reggeWheeler1957HistoricalWormholeArgument => True
    | .correctedKruskalOddAndEvenModeExclusion,
        .vishveshwara1970CorrectedKruskalArgument => True
    | .stationaryOddDipoleIsPhysicalRotation,
        .vishveshwara1970CorrectedKruskalArgument => True
    | .regularRealFrequencyPacketsExist,
        .vishveshwara1970CorrectedKruskalArgument => True
    | .oddSturmLiouvilleCompletenessIsEstablished,
        .vishveshwara1970CorrectedKruskalArgument => True
    | _, _ => False

noncomputable def physicalReggeWheelerAnachronisticKruskalControl :=
  { physicalReggeWheelerHistoricalWormholeReadout with
    description := .anachronisticKruskalWormholeSubstitution
    innerBoundary := .kruskalHorizonRegularity
    kruskalChartUsed := true }

noncomputable def physicalReggeWheelerFalselyVerifiedThroatControl :=
  { physicalReggeWheelerHistoricalWormholeReadout with
    historicalNearThroatDecayVerified := true }

noncomputable def physicalVishveshwaraWormholeSubstitutionControl :=
  { physicalVishveshwaraCorrectedKruskalReadout with
    description := .historicalTwoEndedSchwarzschildWormhole
    innerBoundary := .wormholeThroatMatching
    wormholeExteriorCount := 2
    oddThroatMatchingRequired := true }

noncomputable def physicalVishveshwaraIncorrectHorizonBranchControl :=
  { physicalVishveshwaraCorrectedKruskalReadout with
    selectedNearHorizonBranchExponent := 1
    historicalNearThroatDecayClaimAccepted := true
    historicalNearThroatClaimCorrected := false }

noncomputable def physicalVishveshwaraOddOnlyBoundaryControl :=
  { physicalVishveshwaraCorrectedKruskalReadout with
    evenIndependentBoundaryArgument := false
    evenStationaryPointSignTestUsed := false }

noncomputable def physicalReggeWheelerWithoutEvenConstraintControl :=
  { physicalReggeWheelerHistoricalWormholeReadout with
    evenConstraintTwentyEightUsed := false }

noncomputable def physicalVishveshwaraPhysicalGrowingDipoleControl :=
  { physicalVishveshwaraCorrectedKruskalReadout with
    oddNonstationaryDipoleGaugeRemoved := false }

noncomputable def physicalVishveshwaraUnboundedPacketControl :=
  { physicalVishveshwaraCorrectedKruskalReadout with
    realWavePacketAmplitude := 2 }

noncomputable def physicalVishveshwaraClaimedEvenCompletenessControl :=
  { physicalVishveshwaraCorrectedKruskalReadout with
    evenCompletenessEstablished := true
    arbitraryInitialDataExpansionEstablished := true }

noncomputable def physicalVishveshwaraClaimedNonlinearStabilityControl :=
  { physicalVishveshwaraCorrectedKruskalReadout with
    nonlinearStabilityEstablished := true }

noncomputable def physicalVishveshwaraClaimedGlobalDecayControl :=
  { physicalVishveshwaraCorrectedKruskalReadout with
    globalDecayEstablished := true
    quasinormalDecayProofEstablished := true }

theorem physical_regge_wheeler_historical_wormhole_stability_is_nonvacuous :
    PhysicalSourceSchwarzschildLinearModeStabilityAt
        .reggeWheeler1957HistoricalWormholeArgument
          physicalReggeWheelerHistoricalWormholeReadout ∧
      PhysicalHistoricalWormholeBoundaryAt
          physicalReggeWheelerHistoricalWormholeReadout ∧
        physicalReggeWheelerHistoricalWormholeReadout.historicalNearThroatDecayClaimAccepted =
            true ∧
          physicalReggeWheelerHistoricalWormholeReadout.historicalNearThroatDecayVerified =
            false := by
  norm_num [PhysicalSourceSchwarzschildLinearModeStabilityAt,
    PhysicalOddGrowingModeExclusionAt, PhysicalEvenGrowingModeExclusionAt,
    PhysicalSchwarzschildStabilitySourceScopeAt,
    PhysicalSchwarzschildExteriorAt, PhysicalImaginaryGrowingModeAt,
    PhysicalHistoricalWormholeBoundaryAt,
    physicalSchwarzschildStabilitySourceBridgeAt,
    physicalSchwarzschildStabilitySourceBridges,
    physicalSchwarzschildStabilityMasterSourceAt,
    physicalReggeWheelerHistoricalWormholeReadout]

theorem physical_vishveshwara_corrected_kruskal_stability_is_nonvacuous :
    PhysicalSourceSchwarzschildLinearModeStabilityAt
        .vishveshwara1970CorrectedKruskalArgument
          physicalVishveshwaraCorrectedKruskalReadout ∧
      PhysicalKruskalGrowingDivergenceAt
          physicalVishveshwaraCorrectedKruskalReadout ∧
        PhysicalVishveshwaraDipoleClassificationAt
            physicalVishveshwaraCorrectedKruskalReadout ∧
          PhysicalRegularRealFrequencyPacketAt
            physicalVishveshwaraCorrectedKruskalReadout := by
  norm_num [PhysicalSourceSchwarzschildLinearModeStabilityAt,
    PhysicalOddGrowingModeExclusionAt, PhysicalEvenGrowingModeExclusionAt,
    PhysicalSchwarzschildStabilitySourceScopeAt,
    PhysicalSchwarzschildExteriorAt, PhysicalImaginaryGrowingModeAt,
    PhysicalCorrectedKruskalBoundaryAt, PhysicalKruskalGrowingDivergenceAt,
    PhysicalVishveshwaraDipoleClassificationAt,
    PhysicalRegularRealFrequencyPacketAt,
    physicalSchwarzschildStabilitySourceBridgeAt,
    physicalSchwarzschildStabilitySourceBridges,
    physicalSchwarzschildStabilityMasterSourceAt,
    physicalVishveshwaraCorrectedKruskalReadout]

theorem historical_throat_falloff_and_corrected_kruskal_horizon_branch_are_incompatible :
    physicalReggeWheelerHistoricalWormholeReadout.selectedNearHorizonBranchExponent =
        1 ∧
      physicalVishveshwaraCorrectedKruskalReadout.selectedNearHorizonBranchExponent =
          -1 ∧
        physicalReggeWheelerHistoricalWormholeReadout.historicalNearThroatDecayVerified =
            false ∧
          physicalVishveshwaraCorrectedKruskalReadout.historicalNearThroatClaimCorrected =
              true ∧
            ¬PhysicalHistoricalWormholeBoundaryAt
              physicalReggeWheelerFalselyVerifiedThroatControl ∧
              ¬PhysicalCorrectedKruskalBoundaryAt
                physicalVishveshwaraIncorrectHorizonBranchControl := by
  norm_num [PhysicalHistoricalWormholeBoundaryAt,
    PhysicalCorrectedKruskalBoundaryAt,
    physicalReggeWheelerHistoricalWormholeReadout,
    physicalVishveshwaraCorrectedKruskalReadout,
    physicalReggeWheelerFalselyVerifiedThroatControl,
    physicalVishveshwaraIncorrectHorizonBranchControl]

theorem wormhole_matching_and_kruskal_horizon_regularity_are_physically_distinct :
    PhysicalHistoricalWormholeBoundaryAt
        physicalReggeWheelerHistoricalWormholeReadout ∧
      PhysicalCorrectedKruskalBoundaryAt
          physicalVishveshwaraCorrectedKruskalReadout ∧
        physicalReggeWheelerHistoricalWormholeReadout.innerBoundary ≠
            physicalVishveshwaraCorrectedKruskalReadout.innerBoundary ∧
          physicalReggeWheelerHistoricalWormholeReadout.wormholeExteriorCount =
              2 ∧
            physicalVishveshwaraCorrectedKruskalReadout.wormholeExteriorCount =
                1 ∧
              ¬PhysicalHistoricalWormholeBoundaryAt
                  physicalReggeWheelerAnachronisticKruskalControl ∧
                ¬PhysicalCorrectedKruskalBoundaryAt
                  physicalVishveshwaraWormholeSubstitutionControl := by
  obtain ⟨_, historical, _⟩ :=
    physical_regge_wheeler_historical_wormhole_stability_is_nonvacuous
  obtain ⟨_, corrected, _⟩ :=
    physical_vishveshwara_corrected_kruskal_stability_is_nonvacuous
  refine ⟨historical, corrected.1, ?_⟩
  norm_num [PhysicalHistoricalWormholeBoundaryAt,
    PhysicalCorrectedKruskalBoundaryAt,
    physicalReggeWheelerHistoricalWormholeReadout,
    physicalVishveshwaraCorrectedKruskalReadout,
    physicalReggeWheelerAnachronisticKruskalControl,
    physicalVishveshwaraWormholeSubstitutionControl]
  all_goals simp

theorem odd_radial_positivity_does_not_supply_even_boundary_exclusion :
    PhysicalOddGrowingModeExclusionAt
        physicalVishveshwaraOddOnlyBoundaryControl ∧
      ¬PhysicalEvenGrowingModeExclusionAt
          physicalVishveshwaraOddOnlyBoundaryControl ∧
        PhysicalOddGrowingModeExclusionAt
            physicalReggeWheelerWithoutEvenConstraintControl ∧
          ¬PhysicalEvenGrowingModeExclusionAt
            physicalReggeWheelerWithoutEvenConstraintControl := by
  norm_num [PhysicalOddGrowingModeExclusionAt,
    PhysicalEvenGrowingModeExclusionAt,
    PhysicalSchwarzschildExteriorAt, PhysicalImaginaryGrowingModeAt,
    PhysicalHistoricalWormholeBoundaryAt,
    PhysicalCorrectedKruskalBoundaryAt, PhysicalKruskalGrowingDivergenceAt,
    physicalSchwarzschildStabilitySourceBridgeAt,
    physicalSchwarzschildStabilitySourceBridges,
    physicalReggeWheelerHistoricalWormholeReadout,
    physicalVishveshwaraCorrectedKruskalReadout,
    physicalVishveshwaraOddOnlyBoundaryControl,
    physicalReggeWheelerWithoutEvenConstraintControl]

theorem nonstationary_odd_dipole_is_gauge_but_stationary_dipole_is_rotation :
    PhysicalVishveshwaraDipoleClassificationAt
        physicalVishveshwaraCorrectedKruskalReadout ∧
      physicalVishveshwaraCorrectedKruskalReadout.angularMomentum = 2 ∧
        physicalVishveshwaraCorrectedKruskalReadout.oddDipoleAngularMomentum =
            1 ∧
          physicalSchwarzschildDipoleStatusAt
              .vishveshwara1970KruskalBoundaryAndCompletenessGap
                .oddAxial .rotationalDipole
                  .imaginaryExponentiallyGrowingMode =
                    .removableNonstationaryGaugeMode ∧
            physicalSchwarzschildDipoleStatusAt
                .vishveshwara1970KruskalBoundaryAndCompletenessGap
                  .oddAxial .rotationalDipole .zeroStationaryMode =
                    .physicalStationaryRotation ∧
              ¬PhysicalVishveshwaraDipoleClassificationAt
                physicalVishveshwaraPhysicalGrowingDipoleControl := by
  obtain ⟨_, _, dipole, _⟩ :=
    physical_vishveshwara_corrected_kruskal_stability_is_nonvacuous
  refine ⟨dipole, ?_⟩
  norm_num [PhysicalVishveshwaraDipoleClassificationAt,
    physicalSchwarzschildDipoleStatusAt,
    physicalVishveshwaraCorrectedKruskalReadout,
    physicalVishveshwaraPhysicalGrowingDipoleControl]

theorem regular_real_frequency_packets_do_not_supply_even_mode_completeness :
    PhysicalRegularRealFrequencyPacketAt
        physicalVishveshwaraCorrectedKruskalReadout ∧
      PhysicalOddSturmLiouvilleCompletenessAt
          physicalVishveshwaraCorrectedKruskalReadout ∧
        ¬PhysicalEvenArbitraryDataCompletenessAt
            physicalVishveshwaraCorrectedKruskalReadout ∧
          ¬PhysicalRegularRealFrequencyPacketAt
              physicalVishveshwaraUnboundedPacketControl ∧
            PhysicalEvenArbitraryDataCompletenessAt
                physicalVishveshwaraClaimedEvenCompletenessControl ∧
              ¬PhysicalSchwarzschildStabilitySourceScopeAt
                physicalVishveshwaraClaimedEvenCompletenessControl := by
  obtain ⟨_, _, _, packet⟩ :=
    physical_vishveshwara_corrected_kruskal_stability_is_nonvacuous
  refine ⟨packet, ?_⟩
  norm_num [PhysicalOddSturmLiouvilleCompletenessAt,
    PhysicalEvenArbitraryDataCompletenessAt,
    PhysicalRegularRealFrequencyPacketAt,
    PhysicalSchwarzschildStabilitySourceScopeAt,
    physicalSchwarzschildStabilitySourceBridgeAt,
    physicalSchwarzschildStabilitySourceBridges,
    physicalVishveshwaraCorrectedKruskalReadout,
    physicalVishveshwaraUnboundedPacketControl,
    physicalVishveshwaraClaimedEvenCompletenessControl]

theorem source_qualified_linear_mode_exclusion_does_not_supply_nonlinear_stability_or_global_decay :
    PhysicalSourceSchwarzschildLinearModeStabilityAt
        .vishveshwara1970CorrectedKruskalArgument
          physicalVishveshwaraCorrectedKruskalReadout ∧
      PhysicalComplexRadiationBoundaryAt
          physicalVishveshwaraCorrectedKruskalReadout ∧
        physicalVishveshwaraCorrectedKruskalReadout.nonlinearStabilityEstablished =
            false ∧
          physicalVishveshwaraCorrectedKruskalReadout.globalDecayEstablished =
              false ∧
            physicalVishveshwaraCorrectedKruskalReadout.quasinormalDecayProofEstablished =
                false ∧
              ¬PhysicalSchwarzschildStabilitySourceScopeAt
                  physicalVishveshwaraClaimedNonlinearStabilityControl ∧
                ¬PhysicalSchwarzschildStabilitySourceScopeAt
                  physicalVishveshwaraClaimedGlobalDecayControl := by
  obtain ⟨source, _⟩ :=
    physical_vishveshwara_corrected_kruskal_stability_is_nonvacuous
  refine ⟨source, ?_⟩
  norm_num [PhysicalComplexRadiationBoundaryAt,
    PhysicalSchwarzschildStabilitySourceScopeAt,
    physicalSchwarzschildStabilitySourceBridgeAt,
    physicalSchwarzschildStabilitySourceBridges,
    physicalVishveshwaraCorrectedKruskalReadout,
    physicalVishveshwaraClaimedNonlinearStabilityControl,
    physicalVishveshwaraClaimedGlobalDecayControl]

theorem schwarzschild_linear_stability_source_overclaims_remain_epistemically_open :
    physicalSchwarzschildStabilityInterpretationPossibility.TentativeAt
        physicalSchwarzschildStabilityInterpretationEstablishment
          .historicalNearThroatFalloffIsActuallyVerified
            .reggeWheeler1957HistoricalWormholeArgument ∧
      physicalSchwarzschildStabilityInterpretationPossibility.TentativeAt
          physicalSchwarzschildStabilityInterpretationEstablishment
            .oddPotentialAloneAlreadyExcludesEvenGrowingModes
              .vishveshwara1970CorrectedKruskalArgument ∧
        physicalSchwarzschildStabilityInterpretationPossibility.TentativeAt
            physicalSchwarzschildStabilityInterpretationEstablishment
              .evenArbitraryInitialDataCompletenessIsEstablished
                .vishveshwara1970CorrectedKruskalArgument ∧
          physicalSchwarzschildStabilityInterpretationPossibility.TentativeAt
              physicalSchwarzschildStabilityInterpretationEstablishment
                .fullyNonlinearGlobalSchwarzschildStabilityIsProved
                  .vishveshwara1970CorrectedKruskalArgument ∧
            physicalSchwarzschildStabilityInterpretationPossibility.TentativeAt
                physicalSchwarzschildStabilityInterpretationEstablishment
                  .modeExclusionAlreadyEstablishesGlobalDecay
                    .vishveshwara1970CorrectedKruskalArgument := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalSchwarzschildStabilityInterpretationPossibility,
    physicalSchwarzschildStabilityInterpretationEstablishment]

theorem
    schwarzschild_stability_distinguishes_wormhole_kruskal_parity_dipole_packets_completeness_and_source_scope :
    PhysicalSourceSchwarzschildLinearModeStabilityAt
        .reggeWheeler1957HistoricalWormholeArgument
          physicalReggeWheelerHistoricalWormholeReadout ∧
      PhysicalSourceSchwarzschildLinearModeStabilityAt
          .vishveshwara1970CorrectedKruskalArgument
            physicalVishveshwaraCorrectedKruskalReadout ∧
        physicalReggeWheelerHistoricalWormholeReadout.selectedNearHorizonBranchExponent =
            1 ∧
          physicalVishveshwaraCorrectedKruskalReadout.selectedNearHorizonBranchExponent =
              -1 ∧
            physicalReggeWheelerHistoricalWormholeReadout.innerBoundary ≠
                physicalVishveshwaraCorrectedKruskalReadout.innerBoundary ∧
              PhysicalOddGrowingModeExclusionAt
                  physicalVishveshwaraOddOnlyBoundaryControl ∧
                ¬PhysicalEvenGrowingModeExclusionAt
                    physicalVishveshwaraOddOnlyBoundaryControl ∧
                  PhysicalVishveshwaraDipoleClassificationAt
                      physicalVishveshwaraCorrectedKruskalReadout ∧
                    PhysicalRegularRealFrequencyPacketAt
                        physicalVishveshwaraCorrectedKruskalReadout ∧
                      PhysicalOddSturmLiouvilleCompletenessAt
                          physicalVishveshwaraCorrectedKruskalReadout ∧
                        ¬PhysicalEvenArbitraryDataCompletenessAt
                            physicalVishveshwaraCorrectedKruskalReadout ∧
                          PhysicalComplexRadiationBoundaryAt
                              physicalVishveshwaraCorrectedKruskalReadout ∧
                            physicalVishveshwaraCorrectedKruskalReadout.nonlinearStabilityEstablished =
                                false ∧
                              physicalVishveshwaraCorrectedKruskalReadout.globalDecayEstablished =
                                  false := by
  obtain ⟨historical, _, _⟩ :=
    physical_regge_wheeler_historical_wormhole_stability_is_nonvacuous
  obtain ⟨corrected, _, dipole, packet⟩ :=
    physical_vishveshwara_corrected_kruskal_stability_is_nonvacuous
  obtain ⟨historicalExponent, correctedExponent, _⟩ :=
    historical_throat_falloff_and_corrected_kruskal_horizon_branch_are_incompatible
  obtain ⟨_, _, differentBoundary, _⟩ :=
    wormhole_matching_and_kruskal_horizon_regularity_are_physically_distinct
  obtain ⟨oddOnly, evenMissing, _⟩ :=
    odd_radial_positivity_does_not_supply_even_boundary_exclusion
  obtain ⟨_, oddComplete, evenIncomplete, _⟩ :=
    regular_real_frequency_packets_do_not_supply_even_mode_completeness
  obtain ⟨_, complexBoundary, nonlinearMissing, decayMissing, _⟩ :=
    source_qualified_linear_mode_exclusion_does_not_supply_nonlinear_stability_or_global_decay
  exact ⟨historical, corrected, historicalExponent, correctedExponent,
    differentBoundary, oddOnly, evenMissing, dipole, packet,
    oddComplete, evenIncomplete, complexBoundary,
    nonlinearMissing, decayMissing⟩

end Countermodels

end SchwarzschildLinearModeStabilityContext

/--
An original paper may derive its odd master equation, or a later paper may
explicitly adopt an earlier reduction before supplying a new boundary
argument. These histories must not become interchangeable.
-/
inductive SchwarzschildOddMasterSourceOrigin where
  | independentlyDerived
  | adoptedPriorResult
deriving DecidableEq, Repr

namespace SchwarzschildOddMasterBoundaryHandoff

variable
  {System : Type uSystem} {Metric : Type uMetric}
  {Perturbation : Type uPerturbation} {Parity : Type uParity}
  {AngularMode : Type uAngularMode} {Gauge : Type uGauge}
  {CoupledEquation : Type uCoupledEquation}
  {MasterVariable : Type uMasterVariable}
  {Coordinate : Type uCoordinate} {Potential : Type uPotential}
  {MasterEquation : Type uMasterEquation} {Frequency : Type uFrequency}
  {Boundary : Type uBoundary} {ModeFamily : Type uModeFamily}
  {Regime : Type uRegime}

/--
Exact selection and realized source evidence are common to both historical
orders. An independently derived equation additionally requires its own
source-sensitive structural explanation and independent calculation; an
adopted equation explicitly lacks such a paper-local independent derivation.
-/
def SelectedOddMasterSourceEvidenceAt
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    (origin : SchwarzschildOddMasterSourceOrigin)
    {MasterDerivation : Type uDerivation}
    (masterSourceDerivation : MasterDerivation)
    (masterDerivationObtains : MasterDerivation -> Prop)
    (independentMasterDerivationObtains : MasterDerivation -> Prop) : Prop :=
  masterContext.SelectedMasterEquationSemanticsAt handoff.masterModel ∧
    masterDerivationObtains masterSourceDerivation ∧
      match origin with
      | .independentlyDerived =>
          independentMasterDerivationObtains masterSourceDerivation ∧
            (masterContext
              |>.DirectSourceStructuralSchwarzschildMasterEquationExplanationAt
                handoff.masterModel masterSourceDerivation
                  masterDerivationObtains)
      | .adoptedPriorResult =>
          ¬independentMasterDerivationObtains masterSourceDerivation

/--
The exact upstream and downstream contexts, historical master-equation
provenance, independently sourced boundary explanation, and third joining
derivation remain visible in the composed stability argument.
-/
def SourceSensitiveOddMasterBoundaryHandoffAt
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    (stabilityContext :
      SchwarzschildLinearModeStabilityContext System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
    (origin : SchwarzschildOddMasterSourceOrigin)
    {MasterDerivation StabilityDerivation HandoffDerivation : Type uDerivation}
    (masterSourceDerivation : MasterDerivation)
    (masterDerivationObtains : MasterDerivation -> Prop)
    (independentMasterDerivationObtains : MasterDerivation -> Prop)
    (stabilitySourceDerivation : StabilityDerivation)
    (stabilityDerivationObtains : StabilityDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.SelectedOddMasterSourceEvidenceAt masterContext origin
      masterSourceDerivation masterDerivationObtains
        independentMasterDerivationObtains ∧
    stabilityContext.SelectedLinearModeStabilitySemanticsAt
        handoff.stabilityModel ∧
      handoff.OddMasterBoundaryCalculationHandoffAt ∧
        (stabilityContext
          |>.RouteSourceStructuralGrowingModeExclusionExplanationAt
            handoff.stabilityModel stabilitySourceDerivation
              stabilityDerivationObtains) ∧
          handoffDerivationObtains handoffSourceDerivation

/--
The physical master reduction and qualified stability result coexist with
their distinct historical source evidence and the paper-local joining route.
-/
def SourceSensitiveMasterGroundedScopedSchwarzschildLinearModeStabilityAt
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    (stabilityContext :
      SchwarzschildLinearModeStabilityContext System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
    (origin : SchwarzschildOddMasterSourceOrigin)
    {MasterDerivation StabilityDerivation HandoffDerivation : Type uDerivation}
    (masterSourceDerivation : MasterDerivation)
    (masterDerivationObtains : MasterDerivation -> Prop)
    (independentMasterDerivationObtains : MasterDerivation -> Prop)
    (stabilitySourceDerivation : StabilityDerivation)
    (stabilityDerivationObtains : StabilityDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt ∧
    handoff.SourceSensitiveOddMasterBoundaryHandoffAt masterContext
      stabilityContext origin masterSourceDerivation masterDerivationObtains
        independentMasterDerivationObtains stabilitySourceDerivation
          stabilityDerivationObtains handoffSourceDerivation
            handoffDerivationObtains

/-- Historical master evidence and boundary provenance do not replace the join. -/
theorem
    master_source_and_boundary_explanation_realize_source_sensitive_stability_handoff
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    (stabilityContext :
      SchwarzschildLinearModeStabilityContext System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
    (origin : SchwarzschildOddMasterSourceOrigin)
    {MasterDerivation StabilityDerivation HandoffDerivation : Type uDerivation}
    (masterSourceDerivation : MasterDerivation)
    (masterDerivationObtains : MasterDerivation -> Prop)
    (independentMasterDerivationObtains : MasterDerivation -> Prop)
    (stabilitySourceDerivation : StabilityDerivation)
    (stabilityDerivationObtains : StabilityDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (masterEvidence :
      handoff.SelectedOddMasterSourceEvidenceAt masterContext origin
        masterSourceDerivation masterDerivationObtains
          independentMasterDerivationObtains)
    (stabilitySelected :
      stabilityContext.SelectedLinearModeStabilitySemanticsAt
        handoff.stabilityModel)
    (boundaryHandoff : handoff.OddMasterBoundaryCalculationHandoffAt)
    (stabilityExplanation :
      stabilityContext.RouteSourceStructuralGrowingModeExclusionExplanationAt
        handoff.stabilityModel stabilitySourceDerivation
          stabilityDerivationObtains)
    (handoffRealized : handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveOddMasterBoundaryHandoffAt masterContext
      stabilityContext origin masterSourceDerivation masterDerivationObtains
        independentMasterDerivationObtains stabilitySourceDerivation
          stabilityDerivationObtains handoffSourceDerivation
            handoffDerivationObtains :=
  ⟨masterEvidence, stabilitySelected, boundaryHandoff,
    stabilityExplanation, handoffRealized⟩

/-- Distinct historical source evidence conservatively strengthens stability. -/
theorem
    master_source_and_boundary_explanation_realize_source_sensitive_stability_composition
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    (stabilityContext :
      SchwarzschildLinearModeStabilityContext System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
    (origin : SchwarzschildOddMasterSourceOrigin)
    {MasterDerivation StabilityDerivation HandoffDerivation : Type uDerivation}
    (masterSourceDerivation : MasterDerivation)
    (masterDerivationObtains : MasterDerivation -> Prop)
    (independentMasterDerivationObtains : MasterDerivation -> Prop)
    (stabilitySourceDerivation : StabilityDerivation)
    (stabilityDerivationObtains : StabilityDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (ordinary :
      handoff.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt)
    (masterEvidence :
      handoff.SelectedOddMasterSourceEvidenceAt masterContext origin
        masterSourceDerivation masterDerivationObtains
          independentMasterDerivationObtains)
    (stabilitySelected :
      stabilityContext.SelectedLinearModeStabilitySemanticsAt
        handoff.stabilityModel)
    (stabilityExplanation :
      stabilityContext.RouteSourceStructuralGrowingModeExclusionExplanationAt
        handoff.stabilityModel stabilitySourceDerivation
          stabilityDerivationObtains)
    (handoffRealized : handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveMasterGroundedScopedSchwarzschildLinearModeStabilityAt
      masterContext stabilityContext origin masterSourceDerivation
        masterDerivationObtains independentMasterDerivationObtains
          stabilitySourceDerivation stabilityDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨ordinary,
    handoff
      |>.master_source_and_boundary_explanation_realize_source_sensitive_stability_handoff
        masterContext stabilityContext origin masterSourceDerivation
          masterDerivationObtains independentMasterDerivationObtains
            stabilitySourceDerivation stabilityDerivationObtains
              handoffSourceDerivation handoffDerivationObtains
                masterEvidence stabilitySelected ordinary.2.1
                  stabilityExplanation handoffRealized⟩

/-- Source-sensitive composition never strengthens the physical stability claim. -/
theorem source_sensitive_master_stability_entails_ordinary_composition
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    (stabilityContext :
      SchwarzschildLinearModeStabilityContext System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
    {origin : SchwarzschildOddMasterSourceOrigin}
    {MasterDerivation StabilityDerivation HandoffDerivation : Type uDerivation}
    {masterSourceDerivation : MasterDerivation}
    {masterDerivationObtains independentMasterDerivationObtains :
      MasterDerivation -> Prop}
    {stabilitySourceDerivation : StabilityDerivation}
    {stabilityDerivationObtains : StabilityDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourced :
      handoff.SourceSensitiveMasterGroundedScopedSchwarzschildLinearModeStabilityAt
        masterContext stabilityContext origin masterSourceDerivation
          masterDerivationObtains independentMasterDerivationObtains
            stabilitySourceDerivation stabilityDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoff.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt :=
  sourced.1

/-- Either historical order retains an actual paper-local master source. -/
theorem source_sensitive_master_boundary_exposes_master_source
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    (stabilityContext :
      SchwarzschildLinearModeStabilityContext System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
    {origin : SchwarzschildOddMasterSourceOrigin}
    {MasterDerivation StabilityDerivation HandoffDerivation : Type uDerivation}
    {masterSourceDerivation : MasterDerivation}
    {masterDerivationObtains independentMasterDerivationObtains :
      MasterDerivation -> Prop}
    {stabilitySourceDerivation : StabilityDerivation}
    {stabilityDerivationObtains : StabilityDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourced :
      handoff.SourceSensitiveOddMasterBoundaryHandoffAt masterContext
        stabilityContext origin masterSourceDerivation masterDerivationObtains
          independentMasterDerivationObtains stabilitySourceDerivation
            stabilityDerivationObtains handoffSourceDerivation
              handoffDerivationObtains) :
    masterDerivationObtains masterSourceDerivation :=
  sourced.1.2.1

/-- Original-source provenance requires an independently performed reduction. -/
theorem independently_derived_master_source_requires_independent_calculation
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    {MasterDerivation : Type uDerivation}
    {masterSourceDerivation : MasterDerivation}
    {masterDerivationObtains independentMasterDerivationObtains :
      MasterDerivation -> Prop}
    (evidence :
      handoff.SelectedOddMasterSourceEvidenceAt masterContext
        .independentlyDerived masterSourceDerivation masterDerivationObtains
          independentMasterDerivationObtains) :
    independentMasterDerivationObtains masterSourceDerivation :=
  evidence.2.2.1

/-- Adoption does not supply an independent master-equation derivation. -/
theorem adopted_master_source_excludes_independent_calculation
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    {MasterDerivation : Type uDerivation}
    {masterSourceDerivation : MasterDerivation}
    {masterDerivationObtains independentMasterDerivationObtains :
      MasterDerivation -> Prop}
    (evidence :
      handoff.SelectedOddMasterSourceEvidenceAt masterContext
        .adoptedPriorResult masterSourceDerivation masterDerivationObtains
          independentMasterDerivationObtains) :
    ¬independentMasterDerivationObtains masterSourceDerivation :=
  evidence.2.2

/-- The independently sourced odd/even boundary argument stays recoverable. -/
theorem source_sensitive_master_boundary_exposes_stability_derivation
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    (stabilityContext :
      SchwarzschildLinearModeStabilityContext System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
    {origin : SchwarzschildOddMasterSourceOrigin}
    {MasterDerivation StabilityDerivation HandoffDerivation : Type uDerivation}
    {masterSourceDerivation : MasterDerivation}
    {masterDerivationObtains independentMasterDerivationObtains :
      MasterDerivation -> Prop}
    {stabilitySourceDerivation : StabilityDerivation}
    {stabilityDerivationObtains : StabilityDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourced :
      handoff.SourceSensitiveOddMasterBoundaryHandoffAt masterContext
        stabilityContext origin masterSourceDerivation masterDerivationObtains
          independentMasterDerivationObtains stabilitySourceDerivation
            stabilityDerivationObtains handoffSourceDerivation
              handoffDerivationObtains) :
    stabilityDerivationObtains stabilitySourceDerivation :=
  stabilityContext
    |>.source_structural_growing_mode_explanation_exposes_derivation
      sourced.2.2.2.1

/-- Neither completed calculation produces the paper-local joining argument. -/
theorem source_sensitive_master_boundary_exposes_handoff_derivation
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    (stabilityContext :
      SchwarzschildLinearModeStabilityContext System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
    {origin : SchwarzschildOddMasterSourceOrigin}
    {MasterDerivation StabilityDerivation HandoffDerivation : Type uDerivation}
    {masterSourceDerivation : MasterDerivation}
    {masterDerivationObtains independentMasterDerivationObtains :
      MasterDerivation -> Prop}
    {stabilitySourceDerivation : StabilityDerivation}
    {stabilityDerivationObtains : StabilityDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourced :
      handoff.SourceSensitiveOddMasterBoundaryHandoffAt masterContext
        stabilityContext origin masterSourceDerivation masterDerivationObtains
          independentMasterDerivationObtains stabilitySourceDerivation
            stabilityDerivationObtains handoffSourceDerivation
              handoffDerivationObtains) :
    handoffDerivationObtains handoffSourceDerivation :=
  sourced.2.2.2.2

/-- Neither historical argument is promoted to nonlinear stability. -/
theorem source_sensitive_master_stability_retains_exclusions_and_nonlinear_limit
    (handoff :
      SchwarzschildOddMasterBoundaryHandoff System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Boundary ModeFamily Regime)
    (masterContext :
      SchwarzschildMasterEquationContext System Metric Perturbation Parity
        AngularMode Gauge CoupledEquation MasterVariable Coordinate Potential
          MasterEquation Frequency Regime)
    (stabilityContext :
      SchwarzschildLinearModeStabilityContext System Metric Perturbation
        Parity Frequency Boundary ModeFamily Regime)
    {origin : SchwarzschildOddMasterSourceOrigin}
    {MasterDerivation StabilityDerivation HandoffDerivation : Type uDerivation}
    {masterSourceDerivation : MasterDerivation}
    {masterDerivationObtains independentMasterDerivationObtains :
      MasterDerivation -> Prop}
    {stabilitySourceDerivation : StabilityDerivation}
    {stabilityDerivationObtains : StabilityDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourced :
      handoff.SourceSensitiveMasterGroundedScopedSchwarzschildLinearModeStabilityAt
        masterContext stabilityContext origin masterSourceDerivation
          masterDerivationObtains independentMasterDerivationObtains
            stabilitySourceDerivation stabilityDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoff.stabilityModel.noAdmissibleGrowingOddModeAt
          handoff.stabilityModel.perturbationFamily
            handoff.stabilityModel.oddParity
              handoff.stabilityModel.growingFrequency
                handoff.stabilityModel.system handoff.stabilityModel.regime ∧
      handoff.stabilityModel.noAdmissibleGrowingEvenModeAt
          handoff.stabilityModel.perturbationFamily
            handoff.stabilityModel.evenParity
              handoff.stabilityModel.growingFrequency
                handoff.stabilityModel.system handoff.stabilityModel.regime ∧
        handoff.stabilityModel.nonlinearStabilityNotSuppliedAt
          handoff.stabilityModel.backgroundMetric
            handoff.stabilityModel.system handoff.stabilityModel.regime := by
  rcases sourced.1.2.2 with
    ⟨_validity, _system, _background, _perturbation, _families, _growth,
      _outer, _inner, _boundary, odd, even, _real, _completeness,
      _linear, nonlinear⟩
  exact ⟨odd, even, nonlinear⟩

end SchwarzschildOddMasterBoundaryHandoff

namespace SchwarzschildOddMasterBoundaryHandoff.Countermodels

/-- Exact selected context for the existing nonvacuous odd master model. -/
def distinctStageMasterContext :
    SchwarzschildMasterEquationContext Unit Unit Unit Unit Unit Unit Unit Unit
      Unit Unit Unit Bool Bool where
  selectedSystem := distinctStageMasterModel.system
  selectedBackgroundMetric := distinctStageMasterModel.backgroundMetric
  selectedPerturbation := distinctStageMasterModel.perturbation
  selectedParity := distinctStageMasterModel.parity
  selectedAngularMode := distinctStageMasterModel.angularMode
  selectedCanonicalGauge := distinctStageMasterModel.canonicalGauge
  selectedCoupledEquations := distinctStageMasterModel.coupledEquations
  selectedMasterVariable := distinctStageMasterModel.masterVariable
  selectedTortoiseCoordinate := distinctStageMasterModel.tortoiseCoordinate
  selectedEffectivePotential := distinctStageMasterModel.effectivePotential
  selectedMasterEquation := distinctStageMasterModel.masterEquation
  selectedFrequency := distinctStageMasterModel.frequency
  selectedRegime := distinctStageMasterModel.regime
  validity := distinctStageMasterModel.validity
  systemSelectedAt := distinctStageMasterModel.systemSelectedAt
  schwarzschildVacuumBackgroundSelectedAt :=
    distinctStageMasterModel.schwarzschildVacuumBackgroundSelectedAt
  linearPerturbationSelectedAt :=
    distinctStageMasterModel.linearPerturbationSelectedAt
  parityAngularModeSelectedAt :=
    distinctStageMasterModel.parityAngularModeSelectedAt
  canonicalGaugeSelectedAt := distinctStageMasterModel.canonicalGaugeSelectedAt
  coupledEquationSystemObtainedAt :=
    distinctStageMasterModel.coupledEquationSystemObtainedAt
  masterVariableTransformationCalculatedAt :=
    distinctStageMasterModel.masterVariableTransformationCalculatedAt
  tortoiseCoordinateIntroducedAt :=
    distinctStageMasterModel.tortoiseCoordinateIntroducedAt
  effectivePotentialCalculatedAt :=
    distinctStageMasterModel.effectivePotentialCalculatedAt
  schrodingerMasterEquationDerivedAt :=
    distinctStageMasterModel.schrodingerMasterEquationDerivedAt
  homogeneousLinearScopeRetainedAt :=
    distinctStageMasterModel.homogeneousLinearScopeRetainedAt
  stabilityConclusionNotSuppliedAt :=
    distinctStageMasterModel.stabilityConclusionNotSuppliedAt

/-- Exact selected context for the existing nonvacuous stability model. -/
def distinctStageStabilityContext :
    SchwarzschildLinearModeStabilityContext Unit Unit Unit Unit Bool Unit Unit
      Bool where
  selectedSystem := distinctStageStabilityModel.system
  selectedBackgroundMetric := distinctStageStabilityModel.backgroundMetric
  selectedPerturbationFamily := distinctStageStabilityModel.perturbationFamily
  selectedOddParity := distinctStageStabilityModel.oddParity
  selectedEvenParity := distinctStageStabilityModel.evenParity
  selectedGrowingFrequency := distinctStageStabilityModel.growingFrequency
  selectedRealFrequency := distinctStageStabilityModel.realFrequency
  selectedInnerBoundary := distinctStageStabilityModel.innerBoundary
  selectedOuterBoundary := distinctStageStabilityModel.outerBoundary
  selectedAnalyzedModeFamily := distinctStageStabilityModel.analyzedModeFamily
  selectedRegime := distinctStageStabilityModel.regime
  validity := distinctStageStabilityModel.validity
  systemSelectedAt := distinctStageStabilityModel.systemSelectedAt
  schwarzschildVacuumBackgroundSelectedAt :=
    distinctStageStabilityModel.schwarzschildVacuumBackgroundSelectedAt
  smallLinearPerturbationSelectedAt :=
    distinctStageStabilityModel.smallLinearPerturbationSelectedAt
  oddAndEvenModeFamiliesSelectedAt :=
    distinctStageStabilityModel.oddAndEvenModeFamiliesSelectedAt
  growingFrequencyCriterionSelectedAt :=
    distinctStageStabilityModel.growingFrequencyCriterionSelectedAt
  outerBoundaryConditionSelectedAt :=
    distinctStageStabilityModel.outerBoundaryConditionSelectedAt
  innerBoundaryCriterionSelectedAt :=
    distinctStageStabilityModel.innerBoundaryCriterionSelectedAt
  growingModeBoundaryBehaviorCalculatedAt :=
    distinctStageStabilityModel.growingModeBoundaryBehaviorCalculatedAt
  noAdmissibleGrowingOddModeAt :=
    distinctStageStabilityModel.noAdmissibleGrowingOddModeAt
  noAdmissibleGrowingEvenModeAt :=
    distinctStageStabilityModel.noAdmissibleGrowingEvenModeAt
  realFrequencyModesRetainedAt :=
    distinctStageStabilityModel.realFrequencyModesRetainedAt
  arbitraryPerturbationCompletenessScopeRecordedAt :=
    distinctStageStabilityModel.arbitraryPerturbationCompletenessScopeRecordedAt
  linearModeStabilityConcludedAt :=
    distinctStageStabilityModel.linearModeStabilityConcludedAt
  nonlinearStabilityNotSuppliedAt :=
    distinctStageStabilityModel.nonlinearStabilityNotSuppliedAt

def availableMasterBoundaryChildDerivationObtains : Unit -> Prop :=
  fun _ => True

def absentIndependentMasterDerivationObtains : Unit -> Prop :=
  fun _ => False

inductive MissingMasterBoundaryHandoffDerivation where
  | absent

def missingMasterBoundaryHandoffDerivationObtains :
    MissingMasterBoundaryHandoffDerivation -> Prop :=
  fun _ => False

/--
The same inhabited physical master equation can have an original derivation
or an explicitly adopted source, but adoption cannot be reclassified as an
independent calculation when the independent-derivation relation is false.
-/
theorem original_and_adopted_master_sources_cannot_be_identified :
    (distinctStageHandoff
      |>.SelectedOddMasterSourceEvidenceAt distinctStageMasterContext
        .independentlyDerived () availableMasterBoundaryChildDerivationObtains
          availableMasterBoundaryChildDerivationObtains) ∧
      (distinctStageHandoff
        |>.SelectedOddMasterSourceEvidenceAt distinctStageMasterContext
          .adoptedPriorResult () availableMasterBoundaryChildDerivationObtains
            absentIndependentMasterDerivationObtains) ∧
        ¬(distinctStageHandoff
          |>.SelectedOddMasterSourceEvidenceAt distinctStageMasterContext
            .independentlyDerived ()
              availableMasterBoundaryChildDerivationObtains
                absentIndependentMasterDerivationObtains) := by
  have ordinary :=
    composed_master_and_stability_need_not_identify_frequencies_or_regimes
  have established :
      distinctStageMasterContext.EstablishedSchwarzschildMasterEquationReductionAt
        distinctStageMasterModel :=
    ⟨rfl, ordinary.1.1⟩
  have route :=
    distinctStageMasterContext
      |>.established_master_reduction_exposes_complete_route established
  have explanation :=
    distinctStageMasterContext
      |>.source_derivation_and_applicable_route_realize_source_structural_schwarzschild_master_equation_explanation
        distinctStageMasterModel ()
          availableMasterBoundaryChildDerivationObtains trivial route
  refine ⟨⟨rfl, trivial, trivial, explanation⟩, ?_, ?_⟩
  · exact ⟨rfl, trivial, fun independent => independent⟩
  · intro incorrectlyDerived
    exact incorrectlyDerived.2.2.1

/--
An actual master reduction, scoped stability result, distinct frequencies and
regimes, independent master source, and independently sourced boundary
explanation do not manufacture the missing paper-local joining derivation.
-/
theorem
    completed_master_stability_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    (distinctStageHandoff
      |>.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt) ∧
      distinctStageHandoff.masterModel.frequency ≠
          distinctStageHandoff.stabilityModel.growingFrequency ∧
        distinctStageHandoff.masterModel.regime ≠
            distinctStageHandoff.stabilityModel.regime ∧
          (distinctStageHandoff
            |>.SelectedOddMasterSourceEvidenceAt distinctStageMasterContext
              .independentlyDerived ()
                availableMasterBoundaryChildDerivationObtains
                  availableMasterBoundaryChildDerivationObtains) ∧
            (distinctStageStabilityContext
              |>.RouteSourceStructuralGrowingModeExclusionExplanationAt
                distinctStageStabilityModel ()
                  availableMasterBoundaryChildDerivationObtains) ∧
              ¬(distinctStageHandoff
                |>.SourceSensitiveMasterGroundedScopedSchwarzschildLinearModeStabilityAt
                  distinctStageMasterContext distinctStageStabilityContext
                  .independentlyDerived
                  () availableMasterBoundaryChildDerivationObtains
                  availableMasterBoundaryChildDerivationObtains
                  () availableMasterBoundaryChildDerivationObtains
                  .absent missingMasterBoundaryHandoffDerivationObtains) := by
  have ordinary :=
    composed_master_and_stability_need_not_identify_frequencies_or_regimes
  have stabilityEstablished :
      distinctStageStabilityContext
        |>.EstablishedScopedSchwarzschildLinearModeStabilityAt
          distinctStageStabilityModel :=
    ⟨rfl, ordinary.1.2.2⟩
  have fullRoute :=
    distinctStageStabilityContext
      |>.established_linear_mode_stability_exposes_complete_route
        stabilityEstablished
  have boundaryRoute :=
    distinctStageStabilityContext
      |>.linear_mode_stability_route_exposes_growing_mode_exclusion_route
        fullRoute
  have boundaryExplanation :=
    distinctStageStabilityContext
      |>.source_derivation_and_applicable_growing_mode_exclusion_route_realize_source_structural_explanation
        () availableMasterBoundaryChildDerivationObtains trivial
          boundaryRoute
  refine
    ⟨ordinary.1, ordinary.2.1, ordinary.2.2,
      original_and_adopted_master_sources_cannot_be_identified.1,
      boundaryExplanation, ?_⟩
  intro sourced
  exact
    distinctStageHandoff
      |>.source_sensitive_master_boundary_exposes_handoff_derivation
        distinctStageMasterContext distinctStageStabilityContext sourced.2

end SchwarzschildOddMasterBoundaryHandoff.Countermodels

end PhysicsLogic.Framework
