import PhysicsLogic.Framework.TripartiteSharingConstraint
import PhysicsLogic.Framework.Entanglement
import PhysicsLogic.Paradigm.QuantumNonseparability
import PhysicsLogic.Philosophy.Observability
import PhysicsLogic.Philosophy.Observer
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Formal Logic of the AMPS 2012 Firewall Argument

This module parses the logical routes in the original arXiv v1 paper
*Black Holes: Complementarity or Firewalls?*. The strong-subadditivity and
mode/Bogoliubov arguments are separate. Mining and the extension to a black
hole shortly after its scrambling time remain explicitly conditional.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AMPS2012

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.Observer
open PhysicsLogic.Paradigm.QuantumNonseparability

universe u v

/-- Age regimes distinguished in the argument. -/
inductive BlackHoleAge where
  | beforeScrambling
  | afterScramblingBeforePage
  | afterPageTime
deriving DecidableEq, Repr

/-- Typed identity of the paper's old-hole entropy derivation. -/
inductive AMPSTripartiteSharingDerivation where
  | oldHoleStrongSubadditivityNoDramaEntropyRoute
deriving DecidableEq, Repr

/-- Typed identity of the paper's late/interior entanglement-witness route. -/
inductive AMPSBipartiteEntanglementDerivation where
  | oldHoleThermalPureInteriorPair
deriving DecidableEq, Repr

/-- Typed identity of the old-hole interior-pair/entropy handoff. -/
inductive AMPSEntanglementSharingHandoffDerivation where
  | oldHoleThermalInteriorPairStrongSubadditivityHandoff
deriving DecidableEq, Repr

/--
The three subsystem roles in the strong-subadditivity argument. The outgoing
and interior roles retain the selected Hawking mode whose entropy partition
is under discussion.
-/
inductive EntropySubsystem (Mode : Type u) where
  | earlyRadiation
  | outgoingLateMode (mode : Mode)
  | interiorPartner (mode : Mode)

/-- The angular-momentum scope of the selected outgoing mode. -/
inductive PartialWaveScope where
  | low
  | high
deriving DecidableEq, Repr

/-- Horizons discussed in the paper's final scope comparison. -/
inductive HorizonKind where
  | evaporatingBlackHole
  | rindler
  | deSitter
deriving DecidableEq, Repr

/-- Whether the paper applies, excludes, or leaves open its argument. -/
inductive HorizonArgumentStatus where
  | applies
  | excluded
  | open
deriving DecidableEq, Repr

/--
Entropy values for the early radiation `A`, outgoing mode `B`, and interior
partner `C`. These are data only; none of the entropy relations is stored as a
proof field.
-/
structure EntropyData where
  early : Real
  lateMode : Real
  earlyLate : Real
  lateInterior : Real
  earlyLateInterior : Real

/--
Numerical output data for the selected outgoing mode. The transmission
probability represents `|T|^2`. The eigenstate defect is a nonnegative squared
norm that vanishes when the selected state is a `b†b` eigenstate. The
creation-mixing strength is not stored independently: it is evaluated from
the represented `C(ω)` kernel below.
-/
structure BogoliubovNumberData where
  transmissionProbability : Real
  lateNumberEigenstateDefect : Real

/--
The coefficient kernels in the paper's equation
`b = ∫ dω (B(ω) a_ω + C(ω) a†_ω)`.
The operator equality itself is a separate proposition-valued calculation;
this structure stores only its paper-local numerical data.
-/
structure BogoliubovExpansionData where
  annihilationCoefficient : Real → Complex
  creationCoefficient : Real → Complex

/--
Paper-local physical data and predicates. Proposition-valued fields describe
physical notions but carry no proofs of the paper's conclusions.
-/
structure Framework (Mode : Type u) (Observer : Type v) where
  age : BlackHoleAge
  scramblingExtensionAge : BlackHoleAge
  horizon : HorizonKind
  selectedMode : Mode
  minedMode : Mode
  selectedObserver : Observer
  entropy : EntropyData
  interiorPairSeparableAt : EntropyData → Mode → BlackHoleAge → Prop
  interiorPairClassicallyCorrelatedAt :
    EntropyData → Mode → BlackHoleAge → Prop

  blackHoleMass : HorizonKind → Real
  schwarzschildRadius : HorizonKind → Real
  bekensteinEntropyAtMass : Real → Real
  blackHoleStateSubspaceDimensionAtMass : Real → Nat

  formationAndEvaporationUseStandardQuantumTheory :
    HorizonKind → Prop
  hasUnitarySMatrixFromInfallingMatterToHawkingRadiation :
    HorizonKind → Prop
  massiveBlackHole : HorizonKind → Prop
  semiclassicalFieldEquationsValidOutsideStretchedHorizon :
    HorizonKind → Prop
  discreteEnergyLevelsForDistantObserver : HorizonKind → Prop
  freelyFallsAcrossHorizon : Observer → HorizonKind → Prop
  observerHasNonzeroMass : Observer → Prop
  observerFallInIncreasesBlackHoleMassAndEntropy : Observer → Prop
  highEnergyEncounterProbability :
    Observer → HorizonKind → Real → Real
  adiabaticSuppressionFactor : HorizonKind → Real → Real

  hawkingStateTypicalAt : BlackHoleAge → Prop
  sampledSubsystemIntrinsicallyOldAt : BlackHoleAge → Prop
  partialWaveScope : Mode → PartialWaveScope

  naturallyRadiated : Mode → Prop
  extractableByMining : Mode → Prop
  miningBackreactionControlled : Mode → Prop
  miningRecordIncludedInLateRadiation : Mode → Prop
  accessibleAsLateRadiation : Mode → Prop

  observerKnowsInitialStateAndSMatrix : Observer → Prop
  earlyRadiationOperatorActsAsLateNumberProjection :
    Observer → Mode → Prop
  earlyRadiationPredictsLateNumber : Observer → Mode → Prop
  earlyRadiationLateNumberMeasurementPerformed :
    Observer → Mode → Prop
  lateNumberStateIsFixed : Mode → Prop
  evolvesSemiclassicallyOutsideHorizon : Mode → Prop
  separatedFromStretchedHorizonBeforeObserverMerge : Mode → Prop
  stretchedHorizonDynamicsCausalFor : Mode → Prop
  subsequentObserverMergeDoesNotAffectMode : Observer → Mode → Prop
  bogoliubovExpansion : Mode → BogoliubovExpansionData
  outgoingModeBogoliubovExpansionHolds :
    Mode → BogoliubovExpansionData → Prop
  creationKernelSquaredNorm : (Real → Complex) → Real
  bogoliubovNumberData : Mode → BogoliubovNumberData
  infallingAnnihilatorKillsSelectedState :
    Observer → Mode → Real → Prop
  partnerAnnihilatorKillsSelectedState :
    Observer → Mode → Real → Prop
  incomingExteriorAnnihilatorKillsSelectedState :
    Observer → Mode → Prop
  encountersHighEnergyQuantum : Observer → Mode → Prop

  finiteEntropy : HorizonKind → Prop
  evaporates : HorizonKind → Prop
  horizonArgumentStatus : HorizonKind → HorizonArgumentStatus

namespace EntropyData

/-- The old black hole loses entropy after emission of the selected mode. -/
def DecreasesAfterEmission (data : EntropyData) : Prop :=
  data.earlyLate < data.early

/-- No drama identifies the exterior mode and its interior partner as pure. -/
def InteriorPairIsPure (data : EntropyData) : Prop :=
  data.lateInterior = 0

/-- A pure `BC` pair is uncorrelated with the early radiation `A`. -/
def PurePairSeparatesFromEarly (data : EntropyData) : Prop :=
  data.earlyLateInterior = data.early

/-- The outgoing Hawking mode has nonzero entropy. -/
def LateModeIsThermal (data : EntropyData) : Prop :=
  0 < data.lateMode

/-- Entropy of the outgoing subsystem is nonnegative. -/
def LateModeEntropyIsNonnegative (data : EntropyData) : Prop :=
  0 ≤ data.lateMode

/-- Strong subadditivity for `A`, `B`, and `C`. -/
def StrongSubadditivity (data : EntropyData) : Prop :=
  data.lateMode + data.earlyLateInterior ≤
    data.earlyLate + data.lateInterior

/-- The stronger Page-typicality output mentioned after the core argument. -/
def MaximalPageDecrease (data : EntropyData) : Prop :=
  data.earlyLate = data.early - data.lateMode

theorem strong_subadditivity_conflict
    (data : EntropyData)
    (decrease : data.DecreasesAfterEmission)
    (purePair : data.InteriorPairIsPure)
    (separation : data.PurePairSeparatesFromEarly)
    (nonnegativeEntropy : data.LateModeEntropyIsNonnegative)
    (strongSubadditivity : data.StrongSubadditivity) :
    False := by
  unfold DecreasesAfterEmission at decrease
  unfold InteriorPairIsPure at purePair
  unfold PurePairSeparatesFromEarly at separation
  unfold LateModeEntropyIsNonnegative at nonnegativeEntropy
  unfold StrongSubadditivity at strongSubadditivity
  linarith

/--
Strict thermality is stronger than the entropy nonnegativity actually needed
by the displayed strong-subadditivity contradiction.
-/
theorem thermal_late_mode_has_nonnegative_entropy
    (data : EntropyData)
    (thermal : data.LateModeIsThermal) :
    data.LateModeEntropyIsNonnegative := by
  unfold LateModeIsThermal at thermal
  unfold LateModeEntropyIsNonnegative
  linarith

/--
The Page-typicality equality is stronger than the strict entropy decrease
needed by the strong-subadditivity route.
-/
theorem maximal_page_decrease_implies_decrease
    (data : EntropyData)
    (maximal : data.MaximalPageDecrease)
    (thermal : data.LateModeIsThermal) :
    data.DecreasesAfterEmission := by
  unfold MaximalPageDecrease at maximal
  unfold LateModeIsThermal at thermal
  unfold DecreasesAfterEmission
  linarith

end EntropyData

namespace EntropyData.Countermodels

/--
Entropy decrease, a pure `BC` pair, nonnegative `S_B`, and strong
subadditivity can coexist when the separate factorization output
`S_ABC = S_A` is absent. Thus pair purity cannot silently supply the
separation step.
-/
def missingSeparationData : EntropyData where
  early := 2
  lateMode := 1
  earlyLate := 1
  lateInterior := 0
  earlyLateInterior := 0

theorem pair_purity_does_not_by_itself_separate_bc_from_early_radiation :
    missingSeparationData.DecreasesAfterEmission ∧
      missingSeparationData.InteriorPairIsPure ∧
        missingSeparationData.LateModeEntropyIsNonnegative ∧
          missingSeparationData.StrongSubadditivity ∧
            ¬missingSeparationData.PurePairSeparatesFromEarly := by
  norm_num [missingSeparationData, DecreasesAfterEmission,
    InteriorPairIsPure, LateModeEntropyIsNonnegative,
    StrongSubadditivity, PurePairSeparatesFromEarly]

end EntropyData.Countermodels

namespace Framework

variable {Mode : Type u} {Observer : Type v}

/--
The adiabatic factor in postulate 4 decreases at least exponentially above
the Hawking scale. The rate is paper-local physical data; no QFT derivation is
stored here.
-/
def ExponentiallyDecreasingAbove
    (factor : Real → Real) (threshold : Real) : Prop :=
  ∃ rate,
    0 < rate ∧
      ∀ energy,
        threshold < energy →
          0 ≤ factor energy ∧
            factor energy ≤
              Real.exp (-rate * (energy - threshold))

/--
Postulate 1 in physical form: formation and evaporation obey standard quantum
theory for the selected horizon, with a unitary S-matrix from infalling matter
to outgoing Hawking-like radiation.
-/
def UnitaryFormationAndEvaporation
    (framework : Framework Mode Observer) : Prop :=
  framework.formationAndEvaporationUseStandardQuantumTheory
      framework.horizon ∧
    framework.hasUnitarySMatrixFromInfallingMatterToHawkingRadiation
      framework.horizon

/--
Postulate 2 in physical form: the selected object is a massive black hole and
semiclassical field equations approximate physics outside its stretched
horizon.
-/
def SemiclassicalExterior
    (framework : Framework Mode Observer) : Prop :=
  framework.massiveBlackHole framework.horizon ∧
    framework.semiclassicalFieldEquationsValidOutsideStretchedHorizon
      framework.horizon

/--
Postulate 3 in physical form. The state-space dimension is represented as a
natural number and its real coercion equals `exp(S(M))`.
-/
def FiniteBlackHoleStateCount
    (framework : Framework Mode Observer) : Prop :=
  framework.discreteEnergyLevelsForDistantObserver framework.horizon ∧
    (framework.blackHoleStateSubspaceDimensionAtMass
        (framework.blackHoleMass framework.horizon) : Real) =
      Real.exp
        (framework.bekensteinEntropyAtMass
          (framework.blackHoleMass framework.horizon))

/--
Postulate 4 in the quantitative sense stated by AMPS: the selected observer
freely crosses the horizon, the Schwarzschild radius is positive, and the
probability of quanta above the inverse-radius scale is bounded by an
exponentially decreasing adiabatic factor.
-/
def NoDramaAtHorizon
    (framework : Framework Mode Observer) : Prop :=
  framework.freelyFallsAcrossHorizon
      framework.selectedObserver framework.horizon ∧
    0 < framework.schwarzschildRadius framework.horizon ∧
    ExponentiallyDecreasingAbove
      (framework.adiabaticSuppressionFactor framework.horizon)
      (1 / framework.schwarzschildRadius framework.horizon) ∧
    ∀ energy,
      1 / framework.schwarzschildRadius framework.horizon < energy →
        0 ≤ framework.highEnergyEncounterProbability
              framework.selectedObserver framework.horizon energy ∧
          framework.highEnergyEncounterProbability
              framework.selectedObserver framework.horizon energy ≤
            framework.adiabaticSuppressionFactor
              framework.horizon energy

def Postulate1 (framework : Framework Mode Observer) : Prop :=
  framework.UnitaryFormationAndEvaporation

def Postulate2 (framework : Framework Mode Observer) : Prop :=
  framework.SemiclassicalExterior

def Postulate3 (framework : Framework Mode Observer) : Prop :=
  framework.FiniteBlackHoleStateCount

def Postulate4 (framework : Framework Mode Observer) : Prop :=
  framework.NoDramaAtHorizon

theorem postulate1_supplies_unitary_black_hole_smatrix
    (framework : Framework Mode Observer)
    (postulate1 : framework.Postulate1) :
    framework.formationAndEvaporationUseStandardQuantumTheory
        framework.horizon ∧
      framework.hasUnitarySMatrixFromInfallingMatterToHawkingRadiation
        framework.horizon :=
  postulate1

theorem postulate2_supplies_semiclassical_exterior_equations
    (framework : Framework Mode Observer)
    (postulate2 : framework.Postulate2) :
    framework.massiveBlackHole framework.horizon ∧
      framework.semiclassicalFieldEquationsValidOutsideStretchedHorizon
        framework.horizon :=
  postulate2

theorem postulate3_supplies_exponential_state_count
    (framework : Framework Mode Observer)
    (postulate3 : framework.Postulate3) :
    framework.discreteEnergyLevelsForDistantObserver framework.horizon ∧
      (framework.blackHoleStateSubspaceDimensionAtMass
          (framework.blackHoleMass framework.horizon) : Real) =
        Real.exp
          (framework.bekensteinEntropyAtMass
            (framework.blackHoleMass framework.horizon)) :=
  postulate3

theorem postulate4_bounds_high_energy_encounters
    (framework : Framework Mode Observer)
    (postulate4 : framework.Postulate4)
    (energy : Real)
    (highEnergy :
      1 / framework.schwarzschildRadius framework.horizon < energy) :
    0 ≤ framework.highEnergyEncounterProbability
          framework.selectedObserver framework.horizon energy ∧
      framework.highEnergyEncounterProbability
          framework.selectedObserver framework.horizon energy ≤
        framework.adiabaticSuppressionFactor framework.horizon energy :=
  postulate4.2.2.2 energy highEnergy

theorem postulate4_gives_exponential_high_energy_bound
    (framework : Framework Mode Observer)
    (postulate4 : framework.Postulate4) :
    ∃ rate,
      0 < rate ∧
        ∀ energy,
          1 / framework.schwarzschildRadius framework.horizon < energy →
            0 ≤ framework.highEnergyEncounterProbability
                  framework.selectedObserver framework.horizon energy ∧
              framework.highEnergyEncounterProbability
                  framework.selectedObserver framework.horizon energy ≤
                Real.exp
                  (-rate *
                    (energy -
                      1 / framework.schwarzschildRadius
                        framework.horizon)) := by
  rcases postulate4.2.2.1 with ⟨rate, ratePositive, factorBound⟩
  refine ⟨rate, ratePositive, ?_⟩
  intro energy highEnergy
  have probabilityBound :=
    framework.postulate4_bounds_high_energy_encounters
      postulate4 energy highEnergy
  have exponentialBound := factorBound energy highEnergy
  exact
    ⟨probabilityBound.1,
      probabilityBound.2.trans exponentialBound.2⟩

def IsOldBlackHole (framework : Framework Mode Observer) : Prop :=
  framework.age = .afterPageTime

def IsAfterScramblingBeforePage
    (framework : Framework Mode Observer) : Prop :=
  framework.scramblingExtensionAge = .afterScramblingBeforePage

def SelectedModeIsLowPartialWave
    (framework : Framework Mode Observer) : Prop :=
  framework.partialWaveScope framework.selectedMode = .low

def MinedModeIsHighPartialWave
    (framework : Framework Mode Observer) : Prop :=
  framework.partialWaveScope framework.minedMode = .high

def ModeIsAccessibleLateRadiation
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.accessibleAsLateRadiation mode

def SelectedModeIsAccessibleLateRadiation
    (framework : Framework Mode Observer) : Prop :=
  framework.ModeIsAccessibleLateRadiation framework.selectedMode

def MinedModeIsAccessibleLateRadiation
    (framework : Framework Mode Observer) : Prop :=
  framework.ModeIsAccessibleLateRadiation framework.minedMode

def TypicalHawkingState
    (framework : Framework Mode Observer) : Prop :=
  framework.hawkingStateTypicalAt framework.age

def SampledSubsystemIsIntrinsicallyOld
    (framework : Framework Mode Observer) : Prop :=
  framework.sampledSubsystemIntrinsicallyOldAt
    framework.scramblingExtensionAge

def ObserverKnowledge
    (framework : Framework Mode Observer) : Prop :=
  framework.observerKnowsInitialStateAndSMatrix framework.selectedObserver

def SelectedObserverHasNonzeroMass
    (framework : Framework Mode Observer) : Prop :=
  framework.observerHasNonzeroMass framework.selectedObserver

/--
The selected AMPS observer is one massive horizon-crossing physical system.
The observer scope retains the exact chosen horizon and infalling observer;
consciousness is neither assumed nor inferred.
-/
def toInfallingObserverRoleContext
    (framework : Framework Mode Observer) :
    PhysicalObserverRoleContext Observer HorizonKind where
  physicalSystemAt := fun observer horizon =>
    observer = framework.selectedObserver ∧
      horizon = framework.horizon ∧
        framework.observerHasNonzeroMass observer
  observerSystemAt := fun observer horizon =>
    observer = framework.selectedObserver ∧
      horizon = framework.horizon ∧
        framework.freelyFallsAcrossHorizon observer horizon

/-- Smooth infall and nonzero mass establish an inhabited physical-observer scope. -/
theorem massive_infalling_observer_realizes_nonvacuous_physical_observer_scope
    (framework : Framework Mode Observer)
    (infall : framework.NoDramaAtHorizon)
    (mass : framework.SelectedObserverHasNonzeroMass) :
    framework.toInfallingObserverRoleContext
      |>.NonvacuousAllObserversPhysicalAt framework.horizon := by
  constructor
  · intro observer selected
    rcases selected with ⟨rfl, _sameHorizon, _crossing⟩
    exact ⟨rfl, rfl, mass⟩
  · exact ⟨framework.selectedObserver, rfl, rfl, infall.1⟩

def SelectedObserverFallInIncreasesBlackHoleMassAndEntropy
    (framework : Framework Mode Observer) : Prop :=
  framework.observerFallInIncreasesBlackHoleMassAndEntropy
    framework.selectedObserver

def EarlyRadiationProjectionRepresentsSelectedMode
    (framework : Framework Mode Observer) : Prop :=
  framework.earlyRadiationOperatorActsAsLateNumberProjection
    framework.selectedObserver framework.selectedMode

def EarlyRadiationProjectionRepresentsMode
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.earlyRadiationOperatorActsAsLateNumberProjection
    framework.selectedObserver mode

def EarlyRadiationProjectionRepresentsMinedMode
    (framework : Framework Mode Observer) : Prop :=
  framework.EarlyRadiationProjectionRepresentsMode framework.minedMode

def EarlyRadiationPredictsSelectedMode
    (framework : Framework Mode Observer) : Prop :=
  framework.earlyRadiationPredictsLateNumber
    framework.selectedObserver framework.selectedMode

def EarlyRadiationPredictsMode
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.earlyRadiationPredictsLateNumber
    framework.selectedObserver mode

def EarlyRadiationPredictsMinedMode
    (framework : Framework Mode Observer) : Prop :=
  framework.EarlyRadiationPredictsMode framework.minedMode

def SelectedEarlyRadiationMeasurementWasPerformed
    (framework : Framework Mode Observer) : Prop :=
  framework.earlyRadiationLateNumberMeasurementPerformed
    framework.selectedObserver framework.selectedMode

def EarlyRadiationMeasurementWasPerformedFor
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.earlyRadiationLateNumberMeasurementPerformed
    framework.selectedObserver mode

/-!
## Operational-access realization

AMPS 2012, Section 2, pp. 3-4, distinguishes the availability of an
early-radiation measurement from its actual performance. The observer can use
the early radiation to predict the selected late occupation number, but the
paper explicitly says that the measurement need not be made. The following
adapter realizes that distinction in the neutral observability layer without
identifying accessibility, performance, or physical mode existence.
-/

structure EarlyRadiationMeasurementProcedure (Mode : Type u) where
  mode : Mode

structure EarlyRadiationMeasurementApparatus
    (Mode : Type u) (Observer : Type v) where
  observer : Observer
  mode : Mode

def toOperationalAccessContext
    (framework : Framework Mode Observer) :
    PhysicsLogic.Philosophy.Observability.OperationalAccessContext
      HorizonKind Mode (EarlyRadiationMeasurementProcedure Mode)
        (EarlyRadiationMeasurementApparatus Mode Observer)
          Observer BlackHoleAge where
  procedureMeasures := fun procedure mode horizon age =>
    procedure.mode = mode ∧
      horizon = framework.horizon ∧
        age = framework.age
  apparatusImplements := fun apparatus procedure age =>
    apparatus.observer = framework.selectedObserver ∧
      apparatus.mode = procedure.mode ∧
        age = framework.age ∧
          framework.accessibleAsLateRadiation procedure.mode
  accessibleTo := fun observer apparatus age =>
    observer = apparatus.observer ∧ age = framework.age

/--
Forgetting the selected observer and measurement implementation leaves the
weaker paper claim that a late mode is available on this horizon at this age.
This projection does not identify availability with a performed measurement.
-/
def lateModeAvailabilityContext
    (framework : Framework Mode Observer) :
    PhysicsLogic.Philosophy.Observability.ObservableAvailabilityContext
      HorizonKind Mode BlackHoleAge :=
  framework.toOperationalAccessContext.toObservableAvailabilityContext
    framework.selectedObserver

def toMeasurementPerformanceContext
    (framework : Framework Mode Observer) :
    PhysicsLogic.Philosophy.Observability.MeasurementPerformanceContext
      HorizonKind Mode (EarlyRadiationMeasurementProcedure Mode)
        Observer BlackHoleAge where
  procedureMeasures := fun procedure mode horizon age =>
    procedure.mode = mode ∧
      horizon = framework.horizon ∧
        age = framework.age
  procedurePerformedBy := fun observer procedure horizon age =>
    observer = framework.selectedObserver ∧
      horizon = framework.horizon ∧
        age = framework.age ∧
          framework.earlyRadiationLateNumberMeasurementPerformed
            observer procedure.mode

theorem accessible_late_mode_realizes_system_scoped_operational_access
    (framework : Framework Mode Observer) (mode : Mode)
    (accessible : framework.ModeIsAccessibleLateRadiation mode) :
    framework.toOperationalAccessContext.OperationallyAccessible
      framework.selectedObserver mode framework.horizon framework.age := by
  exact
    ⟨⟨mode⟩, ⟨framework.selectedObserver, mode⟩,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, accessible⟩, ⟨rfl, rfl⟩⟩

theorem accessible_late_mode_realizes_nonvacuous_available_sector
    (framework : Framework Mode Observer) (mode : Mode)
    (accessible : framework.ModeIsAccessibleLateRadiation mode) :
    framework.lateModeAvailabilityContext
      |>.NonvacuousAvailableSectorAt
        framework.horizon framework.age (fun candidate => candidate = mode) :=
  PhysicsLogic.Philosophy.Observability.operational_access_establishes_nonvacuous_singleton_availability
      framework.toOperationalAccessContext framework.selectedObserver mode
        framework.horizon framework.age
        (framework.accessible_late_mode_realizes_system_scoped_operational_access
          mode accessible)

theorem operational_performance_is_exactly_the_paper_measurement_claim
    (framework : Framework Mode Observer) (mode : Mode) :
    framework.toMeasurementPerformanceContext.MeasurementPerformedAt
        framework.selectedObserver mode framework.horizon framework.age ↔
      framework.EarlyRadiationMeasurementWasPerformedFor mode := by
  constructor
  · rintro ⟨procedure, ⟨procedureEq, _horizonEq, _ageEq⟩,
      observerEq, _performedHorizonEq, _performedAgeEq, performed⟩
    rw [procedureEq] at performed
    simpa [EarlyRadiationMeasurementWasPerformedFor] using performed
  · intro performed
    refine ⟨⟨mode⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_⟩
    simpa [EarlyRadiationMeasurementWasPerformedFor] using performed

def SelectedLateNumberStateIsFixed
    (framework : Framework Mode Observer) : Prop :=
  framework.lateNumberStateIsFixed framework.selectedMode

def LateNumberStateIsFixedFor
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.lateNumberStateIsFixed mode

def MinedLateNumberStateIsFixed
    (framework : Framework Mode Observer) : Prop :=
  framework.LateNumberStateIsFixedFor framework.minedMode

def SelectedModeEvolvesSemiclassically
    (framework : Framework Mode Observer) : Prop :=
  framework.evolvesSemiclassicallyOutsideHorizon framework.selectedMode

def SelectedModeSeparatedFromStretchedHorizonBeforeObserverMerge
    (framework : Framework Mode Observer) : Prop :=
  framework.separatedFromStretchedHorizonBeforeObserverMerge
    framework.selectedMode

def SelectedModeHasCausalStretchedHorizonDynamics
    (framework : Framework Mode Observer) : Prop :=
  framework.stretchedHorizonDynamicsCausalFor framework.selectedMode

def SelectedModeUnaffectedByObserverMerge
    (framework : Framework Mode Observer) : Prop :=
  framework.subsequentObserverMergeDoesNotAffectMode
    framework.selectedObserver framework.selectedMode

def ModeEvolvesSemiclassically
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.evolvesSemiclassicallyOutsideHorizon mode

def MinedModeEvolvesSemiclassically
    (framework : Framework Mode Observer) : Prop :=
  framework.ModeEvolvesSemiclassically framework.minedMode

def BogoliubovNumberDataFor
    (framework : Framework Mode Observer)
    (mode : Mode) : BogoliubovNumberData :=
  framework.bogoliubovNumberData mode

def SelectedBogoliubovNumberData
    (framework : Framework Mode Observer) : BogoliubovNumberData :=
  framework.BogoliubovNumberDataFor framework.selectedMode

def MinedBogoliubovNumberData
    (framework : Framework Mode Observer) : BogoliubovNumberData :=
  framework.BogoliubovNumberDataFor framework.minedMode

def BogoliubovExpansionFor
    (framework : Framework Mode Observer)
    (mode : Mode) : BogoliubovExpansionData :=
  framework.bogoliubovExpansion mode

def SelectedBogoliubovExpansion
    (framework : Framework Mode Observer) : BogoliubovExpansionData :=
  framework.BogoliubovExpansionFor framework.selectedMode

def MinedBogoliubovExpansion
    (framework : Framework Mode Observer) : BogoliubovExpansionData :=
  framework.BogoliubovExpansionFor framework.minedMode

def ModeHasBogoliubovExpansion
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.outgoingModeBogoliubovExpansionHolds mode
    (framework.BogoliubovExpansionFor mode)

def SelectedModeHasBogoliubovExpansion
    (framework : Framework Mode Observer) : Prop :=
  framework.ModeHasBogoliubovExpansion framework.selectedMode

def MinedModeHasBogoliubovExpansion
    (framework : Framework Mode Observer) : Prop :=
  framework.ModeHasBogoliubovExpansion framework.minedMode

def ModeHasNonzeroTransmission
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  0 <
    (framework.BogoliubovNumberDataFor mode).transmissionProbability

def SelectedModeHasNonzeroTransmission
    (framework : Framework Mode Observer) : Prop :=
  framework.ModeHasNonzeroTransmission framework.selectedMode

def MinedModeHasNonzeroTransmission
    (framework : Framework Mode Observer) : Prop :=
  framework.ModeHasNonzeroTransmission framework.minedMode

def ModeHasBogoliubovMixing
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  ∃ frequency,
    0 < frequency ∧
      (framework.BogoliubovExpansionFor mode).creationCoefficient frequency ≠ 0

def SelectedModeHasBogoliubovMixing
    (framework : Framework Mode Observer) : Prop :=
  framework.ModeHasBogoliubovMixing framework.selectedMode

def MinedModeHasBogoliubovMixing
    (framework : Framework Mode Observer) : Prop :=
  framework.ModeHasBogoliubovMixing framework.minedMode

def CreationMixingStrengthFor
    (framework : Framework Mode Observer) (mode : Mode) : Real :=
  framework.creationKernelSquaredNorm
    (framework.BogoliubovExpansionFor mode).creationCoefficient

def SelectedCreationMixingStrength
    (framework : Framework Mode Observer) : Real :=
  framework.CreationMixingStrengthFor framework.selectedMode

def MinedCreationMixingStrength
    (framework : Framework Mode Observer) : Real :=
  framework.CreationMixingStrengthFor framework.minedMode

def CreationMixingStrengthIsPositiveFor
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  0 < framework.CreationMixingStrengthFor mode

def SelectedCreationMixingStrengthIsPositive
    (framework : Framework Mode Observer) : Prop :=
  framework.CreationMixingStrengthIsPositiveFor framework.selectedMode

def MinedCreationMixingStrengthIsPositive
    (framework : Framework Mode Observer) : Prop :=
  framework.CreationMixingStrengthIsPositiveFor framework.minedMode

def InfallingObserverSeesVacuumFor
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  (∀ frequency,
      0 < frequency →
        framework.infallingAnnihilatorKillsSelectedState
            framework.selectedObserver mode frequency ∧
          framework.partnerAnnihilatorKillsSelectedState
            framework.selectedObserver mode frequency) ∧
    framework.incomingExteriorAnnihilatorKillsSelectedState
      framework.selectedObserver mode

def InfallingObserverSeesVacuum
    (framework : Framework Mode Observer) : Prop :=
  framework.InfallingObserverSeesVacuumFor framework.selectedMode

def InfallingObserverSeesMinedModeVacuum
    (framework : Framework Mode Observer) : Prop :=
  framework.InfallingObserverSeesVacuumFor framework.minedMode

def InfallingObserverEncountersHighEnergyQuantumFor
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.encountersHighEnergyQuantum framework.selectedObserver mode

def InfallingObserverEncountersHighEnergyQuantum
    (framework : Framework Mode Observer) : Prop :=
  framework.InfallingObserverEncountersHighEnergyQuantumFor
    framework.selectedMode

/-- Ordinary low partial waves escaping the gray-body barrier are accessible. -/
def NaturalLowModeAccessibility
    (framework : Framework Mode Observer) : Prop :=
  framework.SelectedModeIsLowPartialWave →
    framework.naturallyRadiated framework.selectedMode →
      framework.SelectedModeIsAccessibleLateRadiation

/-- The selected ordinary low partial wave has nonzero gray-body transmission. -/
def LowPartialWaveHasNonzeroTransmission
    (framework : Framework Mode Observer) : Prop :=
  framework.SelectedModeIsLowPartialWave →
    framework.SelectedModeHasNonzeroTransmission

/-- Mining makes a controlled high partial wave part of the late radiation. -/
def MiningAccessibilityPrinciple
    (framework : Framework Mode Observer) : Prop :=
  framework.MinedModeIsHighPartialWave →
    framework.extractableByMining framework.minedMode →
      framework.miningBackreactionControlled framework.minedMode →
        framework.miningRecordIncludedInLateRadiation
            framework.minedMode →
          framework.MinedModeIsAccessibleLateRadiation

/-- Postulate 1 gives decreasing entropy after the Page time. -/
def OldUnitaryRadiationEntropyPrinciple
    (framework : Framework Mode Observer) : Prop :=
  framework.Postulate1 →
    framework.IsOldBlackHole →
      framework.SelectedModeIsAccessibleLateRadiation →
        framework.entropy.DecreasesAfterEmission

/--
Semiclassical exterior mode identification together with no drama supplies
the pure near-horizon `BC` pair.
-/
def SemiclassicalNoDramaInteriorPairPrinciple
    (framework : Framework Mode Observer) : Prop :=
  framework.Postulate2 →
    framework.Postulate4 →
      framework.entropy.InteriorPairIsPure

/-- Purity of `BC` makes the entropy of `ABC` equal to that of `A`. -/
def PureInteriorPairFactorization
    (framework : Framework Mode Observer) : Prop :=
  framework.entropy.InteriorPairIsPure →
    framework.entropy.PurePairSeparatesFromEarly

/-- Postulate 2 supplies the thermal outgoing mode used in the entropy route. -/
def SemiclassicalExteriorThermality
    (framework : Framework Mode Observer) : Prop :=
  framework.Postulate2 →
    framework.SelectedModeIsAccessibleLateRadiation →
      framework.entropy.LateModeIsThermal

/-- A pure separable outgoing/interior pair has zero outgoing-mode entropy. -/
def PureInteriorPairSeparabilityEntropyBridgeAt
    (framework : Framework Mode Observer) : Prop :=
  framework.entropy.InteriorPairIsPure ->
    framework.interiorPairSeparableAt
        framework.entropy framework.selectedMode framework.age ->
      framework.entropy.lateMode = 0

/--
Raw source premises for the late/interior pair witness route. The old-hole
scope, semiclassical thermality, no-drama purity, and separable-pair entropy
bridge remain paper-local; no shared entanglement endpoint is stored.
-/
def AMPSBipartiteEntanglementDerivationObtains
    (framework : Framework Mode Observer) :
    AMPSBipartiteEntanglementDerivation -> Prop
  | .oldHoleThermalPureInteriorPair =>
      framework.IsOldBlackHole ∧
        framework.Postulate2 ∧
          framework.Postulate4 ∧
            framework.SelectedModeIsAccessibleLateRadiation ∧
              framework.SemiclassicalExteriorThermality ∧
                framework.SemiclassicalNoDramaInteriorPairPrinciple ∧
                  framework.PureInteriorPairSeparabilityEntropyBridgeAt

/-- The selected pair is `BC`, not the early/late `AB` entropy subsystem. -/
def toBipartiteEntanglementContext
    (framework : Framework Mode Observer) :
    BipartiteEntanglementContext
      EntropyData EntropyData EntropyData
        (EntropySubsystem Mode) BlackHoleAge where
  selectedDescription := framework.entropy
  selectedParentState := framework.entropy
  selectedJointState := framework.entropy
  selectedFirstSubsystem := .outgoingLateMode framework.selectedMode
  selectedSecondSubsystem := .interiorPartner framework.selectedMode
  selectedRegime := framework.age
  validity :=
    { validAt := fun data age =>
        data = framework.entropy ∧ age = framework.age }
  parentStatePreparedAt := fun parent description age =>
    parent = description ∧ age = framework.age ∧ framework.IsOldBlackHole
  jointStateReducedFromAt := fun joint parent first second age =>
    joint = parent ∧
      first = .outgoingLateMode framework.selectedMode ∧
        second = .interiorPartner framework.selectedMode ∧
          age = framework.age
  separableAt := fun data first second age =>
    first = .outgoingLateMode framework.selectedMode ∧
      second = .interiorPartner framework.selectedMode ∧
        age = framework.age ∧
          framework.interiorPairSeparableAt
            data framework.selectedMode age
  classicallyCorrelatedAt := fun data first second age =>
    first = .outgoingLateMode framework.selectedMode ∧
      second = .interiorPartner framework.selectedMode ∧
        age = framework.age ∧
        framework.interiorPairClassicallyCorrelatedAt
          data framework.selectedMode age
  jointStatePureAt := fun data age =>
    age = framework.age ∧ data.InteriorPairIsPure
  witnessCalibrationAt := fun _ _ _ _ =>
    framework.PureInteriorPairSeparabilityEntropyBridgeAt
  witnessValue := fun data => data.lateMode
  firstMarginalEntropy := fun data => data.lateMode

def sharedBipartiteEntanglementModel
    (framework : Framework Mode Observer) :
    BipartiteEntanglementModel
      EntropyData EntropyData EntropyData
        (EntropySubsystem Mode) BlackHoleAge :=
  framework.toBipartiteEntanglementContext.selectedModel

theorem bipartite_entanglement_model_retains_amps_interior_pair_semantics
    (framework : Framework Mode Observer) :
    framework.toBipartiteEntanglementContext
      |>.SelectedBipartiteEntanglementSemanticsAt
        framework.sharedBipartiteEntanglementModel :=
  rfl

theorem old_black_hole_preparation_realizes_shared_interior_pair_setup
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole) :
    framework.sharedBipartiteEntanglementModel.SelectedBipartiteSetupAt := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, old⟩, ?_,
    ⟨rfl, rfl, rfl, rfl⟩⟩
  change
    EntropySubsystem.outgoingLateMode framework.selectedMode ≠
      .interiorPartner framework.selectedMode
  simp

theorem thermal_outgoing_mode_realizes_shared_positive_entropy_witness
    (framework : Framework Mode Observer)
    (thermal : framework.entropy.LateModeIsThermal) :
    framework.sharedBipartiteEntanglementModel
      |>.PositiveEntanglementWitnessAt :=
  thermal

theorem no_drama_interior_pair_realizes_shared_pure_joint_state
    (framework : Framework Mode Observer)
    (pure : framework.entropy.InteriorPairIsPure) :
    framework.sharedBipartiteEntanglementModel.PureJointStateAt :=
  ⟨rfl, pure⟩

theorem pure_interior_pair_entropy_bridge_realizes_shared_marginal_bridge
    (framework : Framework Mode Observer)
    (bridge : framework.PureInteriorPairSeparabilityEntropyBridgeAt) :
    framework.sharedBipartiteEntanglementModel
      |>.PureSeparableMarginalEntropyBridgeAt := by
  intro pure separable
  change framework.age = framework.age ∧
    framework.entropy.InteriorPairIsPure at pure
  change
    EntropySubsystem.outgoingLateMode framework.selectedMode =
        .outgoingLateMode framework.selectedMode ∧
      EntropySubsystem.interiorPartner framework.selectedMode =
          .interiorPartner framework.selectedMode ∧
        framework.age = framework.age ∧
          framework.interiorPairSeparableAt
            framework.entropy framework.selectedMode framework.age
    at separable
  exact bridge pure.2 separable.2.2.2

theorem pure_interior_pair_entropy_bridge_realizes_shared_witness_bound
    (framework : Framework Mode Observer)
    (pure : framework.entropy.InteriorPairIsPure)
    (bridge : framework.PureInteriorPairSeparabilityEntropyBridgeAt) :
    framework.sharedBipartiteEntanglementModel
      |>.SeparableWitnessUpperBoundAt := by
  constructor
  · exact bridge
  · intro separable
    have vanishes :=
      framework.pure_interior_pair_entropy_bridge_realizes_shared_marginal_bridge
        bridge
        (framework.no_drama_interior_pair_realizes_shared_pure_joint_state pure)
        separable
    change framework.entropy.lateMode = 0 at vanishes
    change framework.entropy.lateMode <= 0
    rw [vanishes]

theorem pure_thermal_interior_pair_establishes_shared_bipartite_entanglement
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (postulate2 : framework.Postulate2)
    (postulate4 : framework.Postulate4)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (thermality : framework.SemiclassicalExteriorThermality)
    (noDrama : framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (bridge : framework.PureInteriorPairSeparabilityEntropyBridgeAt) :
    framework.toBipartiteEntanglementContext
      |>.EstablishedBipartiteEntanglementAt
        framework.sharedBipartiteEntanglementModel := by
  have thermal := thermality postulate2 accessible
  have pure := noDrama postulate2 postulate4
  apply
    BipartiteEntanglementContext.applicable_witness_route_establishes_bipartite_entanglement
      framework.toBipartiteEntanglementContext
  exact
    ⟨framework.bipartite_entanglement_model_retains_amps_interior_pair_semantics,
      framework.old_black_hole_preparation_realizes_shared_interior_pair_setup
        old,
      framework.thermal_outgoing_mode_realizes_shared_positive_entropy_witness
        thermal,
      framework.pure_interior_pair_entropy_bridge_realizes_shared_witness_bound
        pure bridge⟩

/--
The original thermal/no-drama route gives a source-sensitive explanation of
the prepared nonseparable late/interior pair without importing the later
strong-subadditivity sharing contradiction.
-/
theorem
    thermal_no_drama_route_realizes_source_structural_bipartite_entanglement_explanation
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (postulate2 : framework.Postulate2)
    (postulate4 : framework.Postulate4)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (thermality : framework.SemiclassicalExteriorThermality)
    (noDrama : framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (bridge : framework.PureInteriorPairSeparabilityEntropyBridgeAt) :
    framework.toBipartiteEntanglementContext
      |>.SourceStructuralBipartiteEntanglementExplanationAt
        framework.sharedBipartiteEntanglementModel
          .oldHoleThermalPureInteriorPair
            framework.AMPSBipartiteEntanglementDerivationObtains := by
  have thermal := thermality postulate2 accessible
  have pure := noDrama postulate2 postulate4
  have sourceRealized :
      framework.AMPSBipartiteEntanglementDerivationObtains
        .oldHoleThermalPureInteriorPair :=
    ⟨old, postulate2, postulate4, accessible, thermality, noDrama, bridge⟩
  exact
    framework.toBipartiteEntanglementContext
      |>.source_derivation_and_applicable_witness_route_realize_source_structural_bipartite_entanglement_explanation
        .oldHoleThermalPureInteriorPair
        framework.AMPSBipartiteEntanglementDerivationObtains
        sourceRealized
        ⟨framework.bipartite_entanglement_model_retains_amps_interior_pair_semantics,
          framework.old_black_hole_preparation_realizes_shared_interior_pair_setup
            old,
          framework.thermal_outgoing_mode_realizes_shared_positive_entropy_witness
            thermal,
          framework.pure_interior_pair_entropy_bridge_realizes_shared_witness_bound
            pure bridge⟩

theorem pure_thermal_interior_pair_exhibits_nonvacuous_bipartite_entanglement
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (postulate2 : framework.Postulate2)
    (postulate4 : framework.Postulate4)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (thermality : framework.SemiclassicalExteriorThermality)
    (noDrama : framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (bridge : framework.PureInteriorPairSeparabilityEntropyBridgeAt) :
    framework.sharedBipartiteEntanglementModel
      |>.NonvacuousBipartiteEntanglementAt :=
  framework.toBipartiteEntanglementContext
    |>.established_entanglement_exhibits_nonvacuous_bipartite_state
      (framework.pure_thermal_interior_pair_establishes_shared_bipartite_entanglement
        old postulate2 postulate4 accessible thermality noDrama bridge)

/-- AMPS's pure Hawking pair instantiates nonseparable quantum composition. -/
def interiorPairQuantumNonseparabilityContext
    (framework : Framework Mode Observer) :
    QuantumNonseparabilityContext
      EntropyData EntropyData EntropyData
        (EntropySubsystem Mode) BlackHoleAge :=
  framework.sharedBipartiteEntanglementModel.quantumNonseparabilityContext

theorem interior_pair_entanglement_realizes_paradigm_nonseparability
    (framework : Framework Mode Observer)
    (established :
      framework.toBipartiteEntanglementContext
        |>.EstablishedBipartiteEntanglementAt
          framework.sharedBipartiteEntanglementModel) :
    framework.interiorPairQuantumNonseparabilityContext
      |>.NonseparableCompositeAt
        framework.entropy framework.entropy framework.entropy
          (.outgoingLateMode framework.selectedMode)
            (.interiorPartner framework.selectedMode) framework.age := by
  exact framework.sharedBipartiteEntanglementModel
    |>.entangled_state_realizes_paradigm_quantum_nonseparability
      (framework.toBipartiteEntanglementContext
        |>.established_entanglement_exposes_prepared_reduced_nonseparable_state
          established).2.2

theorem thermal_pure_pair_realizes_paradigm_quantum_nonseparability
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (postulate2 : framework.Postulate2)
    (postulate4 : framework.Postulate4)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (thermality : framework.SemiclassicalExteriorThermality)
    (noDrama : framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (bridge : framework.PureInteriorPairSeparabilityEntropyBridgeAt) :
    framework.interiorPairQuantumNonseparabilityContext
      |>.NonseparableCompositeAt
        framework.entropy framework.entropy framework.entropy
          (.outgoingLateMode framework.selectedMode)
            (.interiorPartner framework.selectedMode) framework.age :=
  framework.interior_pair_entanglement_realizes_paradigm_nonseparability
    (framework.pure_thermal_interior_pair_establishes_shared_bipartite_entanglement
      old postulate2 postulate4 accessible thermality noDrama bridge)

def toBipartiteEntanglementInterpretation
    (framework : Framework Mode Observer) :
    BipartiteEntanglementInterpretation
      (Framework Mode Observer) HorizonKind
        EntropyData EntropyData EntropyData
          (EntropySubsystem Mode) BlackHoleAge where
  theoryUsesEntanglementModel := fun theory model =>
    theory = framework ∧ model = framework.sharedBipartiteEntanglementModel
  entanglementModelRepresentsWorld := fun model world =>
    world = framework.horizon ∧
      model = framework.sharedBipartiteEntanglementModel
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toBipartiteEntanglementContext.BipartiteEntanglementClaimHoldsAt
        model claim
  physicalClaim := fun world model claim =>
    world = framework.horizon ∧
      framework.toBipartiteEntanglementContext.BipartiteEntanglementClaimHoldsAt
        model claim

theorem interior_pair_model_inputs_establish_bipartite_theory_model_grounding
    (framework : Framework Mode Observer) :
    framework.toBipartiteEntanglementContext.TheoryModelGroundingAt
      framework.toBipartiteEntanglementInterpretation
        framework framework.horizon
          framework.sharedBipartiteEntanglementModel := by
  apply
    BipartiteEntanglementContext.entanglement_model_inputs_establish_theory_model_grounding
      framework.toBipartiteEntanglementContext
      framework.toBipartiteEntanglementInterpretation
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro claim holds
    exact ⟨rfl, holds⟩
  · intro claim holds
    exact ⟨rfl, holds⟩

theorem pure_thermal_interior_pair_establishes_grounded_bipartite_entanglement
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (postulate2 : framework.Postulate2)
    (postulate4 : framework.Postulate4)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (thermality : framework.SemiclassicalExteriorThermality)
    (noDrama : framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (bridge : framework.PureInteriorPairSeparabilityEntropyBridgeAt) :
    framework.toBipartiteEntanglementContext
      |>.TheoryModelGroundedBipartiteEntanglementAt
        framework.toBipartiteEntanglementInterpretation
          framework framework.horizon
            framework.sharedBipartiteEntanglementModel := by
  exact
    ⟨framework.pure_thermal_interior_pair_establishes_shared_bipartite_entanglement
        old postulate2 postulate4 accessible thermality noDrama bridge,
      framework.interior_pair_model_inputs_establish_bipartite_theory_model_grounding⟩

theorem grounded_amps_interior_pair_entanglement_transfers_every_shared_claim
    (framework : Framework Mode Observer)
    (grounded :
      framework.toBipartiteEntanglementContext
        |>.TheoryModelGroundedBipartiteEntanglementAt
          framework.toBipartiteEntanglementInterpretation
            framework framework.horizon
              framework.sharedBipartiteEntanglementModel) :
    forall claim,
      (framework.toBipartiteEntanglementContext.toTheoryModelContext
          framework.toBipartiteEntanglementInterpretation).theoryEntails
            (bipartiteEntanglementTheoryAt framework
              framework.sharedBipartiteEntanglementModel) claim () /\
        (framework.toBipartiteEntanglementContext.toTheoryModelContext
          framework.toBipartiteEntanglementInterpretation).trueIn
            (bipartiteEntanglementWorldAt framework.horizon
              framework.sharedBipartiteEntanglementModel) claim () := by
  exact BipartiteEntanglementContext.grounded_entanglement_transfers_every_shared_claim
      framework.toBipartiteEntanglementContext
      framework.toBipartiteEntanglementInterpretation grounded

/--
Raw source premises from the original arXiv v1 TeX, lines 114-175. The old
hole, postulates 1/2/4, selected late-mode accessibility, strong
subadditivity, unitary-radiation entropy principle, no-drama pair principle,
and pure-pair factorization remain separate; no shared bound, dominant
demand, exclusion, or contradiction endpoint is stored.
-/
def AMPSTripartiteSharingDerivationObtains
    (framework : Framework Mode Observer) :
    AMPSTripartiteSharingDerivation → Prop
  | .oldHoleStrongSubadditivityNoDramaEntropyRoute =>
      framework.IsOldBlackHole ∧
        framework.Postulate1 ∧
          framework.Postulate2 ∧
            framework.Postulate4 ∧
              framework.SelectedModeIsAccessibleLateRadiation ∧
                framework.entropy.StrongSubadditivity ∧
                  framework.OldUnitaryRadiationEntropyPrinciple ∧
                    framework.SemiclassicalNoDramaInteriorPairPrinciple ∧
                      framework.PureInteriorPairFactorization

/--
The neutral shared tripartite values are exactly the three terms in AMPS's
strong-subadditivity inequality:

`S_ABC + S_B <= S_AB + S_BC`.

Their entropy meaning remains paper-local.
-/
def toTripartiteSharingContext
    (framework : Framework Mode Observer) :
    TripartiteSharingContext
      EntropyData (EntropySubsystem Mode) BlackHoleAge where
  selectedDescription := framework.entropy
  selectedFirstSubsystem := .earlyRadiation
  selectedSecondSubsystem := .outgoingLateMode framework.selectedMode
  selectedThirdSubsystem := .interiorPartner framework.selectedMode
  selectedRegime := framework.age
  validity :=
    { validAt := fun data age =>
        data = framework.entropy ∧ age = framework.age }
  tripartiteSystem :=
    fun data firstSubsystem secondSubsystem thirdSubsystem age =>
    data = framework.entropy ∧
      firstSubsystem = .earlyRadiation ∧
        secondSubsystem = .outgoingLateMode framework.selectedMode ∧
          thirdSubsystem = .interiorPartner framework.selectedMode ∧
            age = framework.age ∧ age = .afterPageTime
  firstDemand := fun data _ _ _ _ => data.earlyLateInterior
  secondDemand := fun data _ _ _ _ => data.lateMode
  jointCapacity :=
    fun data _ _ _ _ => data.earlyLate + data.lateInterior

def sharedTripartiteSharingModel
    (framework : Framework Mode Observer) :
    TripartiteSharingModel
      EntropyData (EntropySubsystem Mode) BlackHoleAge :=
  framework.toTripartiteSharingContext.selectedModel

theorem tripartite_sharing_model_retains_paper_semantics
    (framework : Framework Mode Observer) :
    framework.toTripartiteSharingContext
      |>.SelectedTripartiteSharingSemanticsAt
        framework.sharedTripartiteSharingModel :=
  rfl

def toTripartiteSharingInterpretation
    (framework : Framework Mode Observer) :
    TripartiteSharingInterpretation
      (Framework Mode Observer) HorizonKind
        EntropyData (EntropySubsystem Mode) BlackHoleAge where
  theoryUsesTripartiteSharingModel := fun theory model =>
    theory = framework ∧
      model = framework.sharedTripartiteSharingModel
  tripartiteSharingModelRepresentsWorld := fun model world =>
    world = framework.horizon ∧
      model = framework.sharedTripartiteSharingModel
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toTripartiteSharingContext.SharedClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.horizon ∧
      framework.toTripartiteSharingContext.SharedClaimHoldsAt model claim

theorem old_black_hole_realizes_shared_tripartite_setup
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole) :
    framework.toTripartiteSharingContext.SelectedTripartiteSharingSetupAt
      framework.sharedTripartiteSharingModel := by
  unfold IsOldBlackHole at old
  have distinct :
      framework.sharedTripartiteSharingModel.PairwiseDistinctSubsystems := by
    change
      EntropySubsystem.earlyRadiation ≠
          .outgoingLateMode framework.selectedMode ∧
        EntropySubsystem.earlyRadiation ≠
            .interiorPartner framework.selectedMode ∧
          EntropySubsystem.outgoingLateMode framework.selectedMode ≠
            .interiorPartner framework.selectedMode
    simp
  exact
    ⟨framework.tripartite_sharing_model_retains_paper_semantics,
      ⟨⟨rfl, rfl⟩, distinct,
        rfl, rfl, rfl, rfl, rfl, old⟩⟩

theorem old_black_hole_setup_uses_distinct_entropy_subsystems
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole) :
    EntropySubsystem.earlyRadiation ≠
        .outgoingLateMode framework.selectedMode ∧
      EntropySubsystem.earlyRadiation ≠
          .interiorPartner framework.selectedMode ∧
        EntropySubsystem.outgoingLateMode framework.selectedMode ≠
          .interiorPartner framework.selectedMode :=
  (framework.old_black_hole_realizes_shared_tripartite_setup old).2.2.1

theorem strong_subadditivity_realizes_shared_sharing_bound
    (framework : Framework Mode Observer)
    (strongSubadditivity : framework.entropy.StrongSubadditivity) :
    framework.toTripartiteSharingContext.SharingBoundAt
      framework.sharedTripartiteSharingModel := by
  unfold EntropyData.StrongSubadditivity at strongSubadditivity
  unfold TripartiteSharingContext.SharingBoundAt
  simp [TripartiteSharingModel.SharingBound,
    sharedTripartiteSharingModel, TripartiteSharingContext.selectedModel,
    TripartiteSharingContext.modelAt, toTripartiteSharingContext]
  linarith

theorem old_unitarity_and_pure_pair_realize_shared_dominant_demand
    (framework : Framework Mode Observer)
    (decrease : framework.entropy.DecreasesAfterEmission)
    (purePair : framework.entropy.InteriorPairIsPure)
    (separation : framework.entropy.PurePairSeparatesFromEarly) :
    framework.toTripartiteSharingContext.DominantDemandAt
      framework.sharedTripartiteSharingModel := by
  unfold EntropyData.DecreasesAfterEmission at decrease
  unfold EntropyData.InteriorPairIsPure at purePair
  unfold EntropyData.PurePairSeparatesFromEarly at separation
  unfold TripartiteSharingContext.DominantDemandAt
  simp [TripartiteSharingModel.DominantDemand,
    sharedTripartiteSharingModel, TripartiteSharingContext.selectedModel,
    TripartiteSharingContext.modelAt, toTripartiteSharingContext]
  linarith

theorem thermal_mode_realizes_shared_positive_competing_demand
    (framework : Framework Mode Observer)
    (thermal : framework.entropy.LateModeIsThermal) :
    framework.toTripartiteSharingContext.PositiveCompetingDemandAt
      framework.sharedTripartiteSharingModel :=
  thermal

/--
The original old-hole setup and strong-subadditivity input execute directly
into the common applicable sharing route. No established shared constraint is
used to reconstruct the route.
-/
theorem old_hole_strong_subadditivity_makes_shared_route_applicable
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (strongSubadditivity : framework.entropy.StrongSubadditivity) :
    framework.toTripartiteSharingContext
      |>.TripartiteSharingConstraintRouteApplicableAt
        framework.sharedTripartiteSharingModel :=
  ⟨framework.tripartite_sharing_model_retains_paper_semantics,
    (framework.old_black_hole_realizes_shared_tripartite_setup old).2,
    framework.strong_subadditivity_realizes_shared_sharing_bound
      strongSubadditivity⟩

theorem entropy_inputs_establish_shared_tripartite_constraint
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (strongSubadditivity : framework.entropy.StrongSubadditivity) :
    framework.toTripartiteSharingContext
      |>.EstablishedTripartiteSharingConstraintAt
        framework.sharedTripartiteSharingModel := by
  apply
    TripartiteSharingContext.applicable_route_establishes_tripartite_sharing_constraint
  exact
    ⟨framework.tripartite_sharing_model_retains_paper_semantics,
      (framework.old_black_hole_realizes_shared_tripartite_setup old).2,
      framework.strong_subadditivity_realizes_shared_sharing_bound
        strongSubadditivity⟩

/--
The old-hole entropy route reaches the direct shared exclusion before the
thermal outgoing-mode input is added.  Decreasing radiation entropy and the
pure interior pair realize the dominant-demand antecedent, so strong
subadditivity now excludes a positive outgoing-mode entropy at the actual
tripartite setup.
-/
theorem
    old_entropy_route_exhibits_nonvacuous_shared_tripartite_constraint
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (strongSubadditivity : framework.entropy.StrongSubadditivity)
    (decrease : framework.entropy.DecreasesAfterEmission)
    (purePair : framework.entropy.InteriorPairIsPure)
    (separation : framework.entropy.PurePairSeparatesFromEarly) :
    framework.toTripartiteSharingContext
      |>.NonvacuousTripartiteSharingConstraintAt
        framework.sharedTripartiteSharingModel :=
  framework.toTripartiteSharingContext
    |>.established_constraint_and_dominant_demand_exhibit_nonvacuous_tripartite_sharing_constraint
      (framework.entropy_inputs_establish_shared_tripartite_constraint
        old strongSubadditivity)
      (framework.old_unitarity_and_pure_pair_realize_shared_dominant_demand
        decrease purePair separation)

/--
The paper-local handoff retains the original old-hole postulates, actual
entropy and thermality routes, pure-pair factorization, and separability
bridge; it is not inferred from a completed contradiction.
-/
def AMPSEntanglementSharingHandoffDerivationObtains
    (framework : Framework Mode Observer) :
    AMPSEntanglementSharingHandoffDerivation -> Prop
  | .oldHoleThermalInteriorPairStrongSubadditivityHandoff =>
      framework.IsOldBlackHole ∧
        framework.Postulate1 ∧
          framework.Postulate2 ∧
            framework.Postulate4 ∧
              framework.SelectedModeIsAccessibleLateRadiation ∧
                framework.entropy.StrongSubadditivity ∧
                  framework.OldUnitaryRadiationEntropyPrinciple ∧
                    framework.SemiclassicalExteriorThermality ∧
                      framework.SemiclassicalNoDramaInteriorPairPrinciple ∧
                        framework.PureInteriorPairFactorization ∧
                          framework.PureInteriorPairSeparabilityEntropyBridgeAt

/--
AMPS's selected entangled pair is the outgoing mode and its interior partner,
`BC`, rather than the dominant early-radiation/outgoing-mode channel. The
original postulates and independent entropy, thermality, purity, and
factorization bridges remain explicit paper-local calculation data.
-/
def selectedEntangledCompetingPairSharingHandoff
    (framework : Framework Mode Observer) :
    EntangledPairTripartiteSharingHandoff
      EntropyData EntropyData EntropyData
        (EntropySubsystem Mode) BlackHoleAge where
  entanglementContext := framework.toBipartiteEntanglementContext
  entanglementModel := framework.sharedBipartiteEntanglementModel
  sharingContext := framework.toTripartiteSharingContext
  sharingModel := framework.sharedTripartiteSharingModel
  pairDemandRole := .competing
  paperLocalPairSharingCalculationAt := fun pair sharing role =>
    role = .competing /\
      pair.firstSubsystem = .outgoingLateMode framework.selectedMode /\
        pair.secondSubsystem = .interiorPartner framework.selectedMode /\
          pair.witnessValue pair.jointState = framework.entropy.lateMode /\
            sharing.secondDemand
                sharing.description sharing.firstSubsystem
                sharing.secondSubsystem sharing.thirdSubsystem sharing.regime =
              framework.entropy.lateMode /\
                framework.IsOldBlackHole /\
                  framework.Postulate1 /\
                    framework.Postulate2 /\
                      framework.Postulate4 /\
                        framework.SelectedModeIsAccessibleLateRadiation /\
                          framework.entropy.StrongSubadditivity /\
                            framework.OldUnitaryRadiationEntropyPrinciple /\
                              framework.SemiclassicalExteriorThermality /\
                                framework.SemiclassicalNoDramaInteriorPairPrinciple /\
                                  framework.PureInteriorPairFactorization /\
                                    framework.PureInteriorPairSeparabilityEntropyBridgeAt

/--
The original old-hole premises yield both actual `BC` entanglement and the
sharing exclusion of its positive competing demand. Their contradiction is
derived through the shared composition, without treating tangle and entropy
as the same physical quantity or selecting a preferred resolution.
-/
theorem old_hole_interior_pair_contradicts_composed_entanglement_sharing
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (postulate1 : framework.Postulate1)
    (postulate2 : framework.Postulate2)
    (postulate4 : framework.Postulate4)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (strongSubadditivity : framework.entropy.StrongSubadditivity)
    (unitarity : framework.OldUnitaryRadiationEntropyPrinciple)
    (thermality : framework.SemiclassicalExteriorThermality)
    (noDrama : framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (factorization : framework.PureInteriorPairFactorization)
    (bridge : framework.PureInteriorPairSeparabilityEntropyBridgeAt) :
    False := by
  have decrease := unitarity postulate1 old accessible
  have purePair := noDrama postulate2 postulate4
  have separation := factorization purePair
  apply
    EntangledPairTripartiteSharingHandoff.entangled_competing_pair_and_sharing_constraint_are_inconsistent
      framework.selectedEntangledCompetingPairSharingHandoff rfl
  · exact
      framework
        |>.pure_thermal_interior_pair_exhibits_nonvacuous_bipartite_entanglement
          old postulate2 postulate4 accessible thermality noDrama bridge
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, old, postulate1, postulate2,
      postulate4, accessible, strongSubadditivity, unitarity, thermality,
      noDrama, factorization, bridge⟩
  · exact
      framework.old_entropy_route_exhibits_nonvacuous_shared_tripartite_constraint
        old strongSubadditivity decrease purePair separation

/--
The old-hole sharing bound and dominant-demand route structurally explain the
exclusion of a positive competing entropy demand. Thermality remains a
separate paper-local input used to derive the AMPS contradiction.
-/
theorem old_entropy_route_realizes_structural_tripartite_sharing_explanation
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (strongSubadditivity : framework.entropy.StrongSubadditivity)
    (decrease : framework.entropy.DecreasesAfterEmission)
    (purePair : framework.entropy.InteriorPairIsPure)
    (separation : framework.entropy.PurePairSeparatesFromEarly) :
    framework.toTripartiteSharingContext
      |>.DirectStructuralTripartiteSharingExclusionExplanationAt
        framework.sharedTripartiteSharingModel :=
  framework.toTripartiteSharingContext
    |>.applicable_route_and_dominant_demand_realize_structural_tripartite_exclusion
      (framework.old_hole_strong_subadditivity_makes_shared_route_applicable
        old strongSubadditivity)
      (framework.old_unitarity_and_pure_pair_realize_shared_dominant_demand
        decrease purePair separation)

/--
The original old-hole/postulate/strong-subadditivity route realizes a
source-sensitive explanation of the entropy exclusion. Thermality remains the
later conflicting positive-demand input, exactly as in the paper.
-/
theorem
    original_postulates_realize_source_structural_tripartite_entropy_exclusion
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (postulate1 : framework.Postulate1)
    (postulate2 : framework.Postulate2)
    (postulate4 : framework.Postulate4)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (strongSubadditivity : framework.entropy.StrongSubadditivity)
    (unitaryEntropy : framework.OldUnitaryRadiationEntropyPrinciple)
    (noDramaPair : framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (factorization : framework.PureInteriorPairFactorization) :
    framework.toTripartiteSharingContext
      |>.SourceStructuralTripartiteSharingExclusionExplanationAt
        framework.sharedTripartiteSharingModel
        .oldHoleStrongSubadditivityNoDramaEntropyRoute
        framework.AMPSTripartiteSharingDerivationObtains := by
  have decrease := unitaryEntropy postulate1 old accessible
  have purePair := noDramaPair postulate2 postulate4
  have separation := factorization purePair
  have sourceRealized :
      framework.AMPSTripartiteSharingDerivationObtains
        .oldHoleStrongSubadditivityNoDramaEntropyRoute :=
    ⟨old, postulate1, postulate2, postulate4, accessible,
      strongSubadditivity, unitaryEntropy, noDramaPair, factorization⟩
  exact
    framework.toTripartiteSharingContext
      |>.source_derivation_route_and_dominant_demand_realize_source_structural_tripartite_exclusion
        .oldHoleStrongSubadditivityNoDramaEntropyRoute
        framework.AMPSTripartiteSharingDerivationObtains
        sourceRealized
        (framework.old_hole_strong_subadditivity_makes_shared_route_applicable
          old strongSubadditivity)
        (framework.old_unitarity_and_pure_pair_realize_shared_dominant_demand
          decrease purePair separation)

/--
The original old-hole premises retain the separate thermal interior-pair
derivation, strong-subadditivity exclusion derivation, and paper-local
identification of the interior pair with the competing entropy demand.
-/
theorem
    old_hole_interior_pair_realizes_source_sensitive_entanglement_sharing_handoff
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (postulate1 : framework.Postulate1)
    (postulate2 : framework.Postulate2)
    (postulate4 : framework.Postulate4)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (strongSubadditivity : framework.entropy.StrongSubadditivity)
    (unitarity : framework.OldUnitaryRadiationEntropyPrinciple)
    (thermality : framework.SemiclassicalExteriorThermality)
    (noDrama : framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (factorization : framework.PureInteriorPairFactorization)
    (bridge : framework.PureInteriorPairSeparabilityEntropyBridgeAt) :
    framework.selectedEntangledCompetingPairSharingHandoff
      |>.SourceSensitiveEntangledPairSharingHandoffAt
        .oldHoleThermalPureInteriorPair
          framework.AMPSBipartiteEntanglementDerivationObtains
          .oldHoleStrongSubadditivityNoDramaEntropyRoute
            framework.AMPSTripartiteSharingDerivationObtains
            .oldHoleThermalInteriorPairStrongSubadditivityHandoff
              framework.AMPSEntanglementSharingHandoffDerivationObtains := by
  let handoff := framework.selectedEntangledCompetingPairSharingHandoff
  apply
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_pair_sharing_handoff
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, old, postulate1, postulate2,
        postulate4, accessible, strongSubadditivity, unitarity, thermality,
        noDrama, factorization, bridge⟩
  · exact
      framework
        |>.thermal_no_drama_route_realizes_source_structural_bipartite_entanglement_explanation
          old postulate2 postulate4 accessible thermality noDrama bridge
  · exact
      framework
        |>.original_postulates_realize_source_structural_tripartite_entropy_exclusion
          old postulate1 postulate2 postulate4 accessible
            strongSubadditivity unitarity noDrama factorization
  · exact
      ⟨old, postulate1, postulate2, postulate4, accessible,
        strongSubadditivity, unitarity, thermality, noDrama, factorization,
        bridge⟩

/--
AMPS's reductio survives the source-aware join: its positive thermal BC
entanglement and the independently derived entropy exclusion are
inconsistent only after the original competing-pair handoff is realized.
-/
theorem
    old_hole_source_sensitive_interior_pair_contradicts_entanglement_sharing
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (postulate1 : framework.Postulate1)
    (postulate2 : framework.Postulate2)
    (postulate4 : framework.Postulate4)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (strongSubadditivity : framework.entropy.StrongSubadditivity)
    (unitarity : framework.OldUnitaryRadiationEntropyPrinciple)
    (thermality : framework.SemiclassicalExteriorThermality)
    (noDrama : framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (factorization : framework.PureInteriorPairFactorization)
    (bridge : framework.PureInteriorPairSeparabilityEntropyBridgeAt) :
    False :=
  framework.selectedEntangledCompetingPairSharingHandoff
    |>.source_sensitive_competing_pair_sharing_handoff_is_inconsistent rfl
      (framework
        |>.old_hole_interior_pair_realizes_source_sensitive_entanglement_sharing_handoff
          old postulate1 postulate2 postulate4 accessible
            strongSubadditivity unitarity thermality noDrama factorization
              bridge)

/--
The exact old-hole tripartite entropy setup and paper-local interpretation
establish theory/model/world grounding without strong subadditivity,
dominant-demand inputs, or the exclusion.
-/
theorem entropy_tripartite_model_inputs_establish_theory_model_grounding
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole) :
    framework.toTripartiteSharingContext.TheoryModelGroundingAt
      framework.toTripartiteSharingInterpretation
        framework framework.horizon
          framework.sharedTripartiteSharingModel := by
  apply
    framework.toTripartiteSharingContext
      |>.theory_model_inputs_establish_grounding
        framework.toTripartiteSharingInterpretation
  · exact framework.old_black_hole_realizes_shared_tripartite_setup old
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem entropy_inputs_establish_grounded_shared_tripartite_constraint
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (strongSubadditivity : framework.entropy.StrongSubadditivity) :
    framework.toTripartiteSharingContext
      |>.TheoryModelGroundedTripartiteSharingConstraintAt
        framework.toTripartiteSharingInterpretation
          framework framework.horizon
            framework.sharedTripartiteSharingModel := by
  have established :=
    framework.entropy_inputs_establish_shared_tripartite_constraint
      old strongSubadditivity
  exact
    ⟨established,
      framework.entropy_tripartite_model_inputs_establish_theory_model_grounding
        old⟩

theorem grounded_entropy_constraint_transfers_every_shared_claim
    (framework : Framework Mode Observer)
    (decrease : framework.entropy.DecreasesAfterEmission)
    (purePair : framework.entropy.InteriorPairIsPure)
    (separation : framework.entropy.PurePairSeparatesFromEarly)
    (grounded :
      framework.toTripartiteSharingContext
        |>.TheoryModelGroundedTripartiteSharingConstraintAt
          framework.toTripartiteSharingInterpretation
            framework framework.horizon
              framework.sharedTripartiteSharingModel) :
    ∀ claim : TripartiteSharingClaim,
      (framework.toTripartiteSharingContext.toTheoryModelContext
        framework.toTripartiteSharingInterpretation
        |>.theoryEntails
          (TripartiteSharingContext.sharingTheoryAt
            framework framework.sharedTripartiteSharingModel)
          claim ()) ∧
        (framework.toTripartiteSharingContext.toTheoryModelContext
          framework.toTripartiteSharingInterpretation
          |>.trueIn
            (TripartiteSharingContext.sharingWorldAt
              framework.horizon framework.sharedTripartiteSharingModel)
            claim ()) :=
  framework.toTripartiteSharingContext
    |>.grounded_constraint_transfers_all_claims_to_theory_and_world
      framework.toTripartiteSharingInterpretation grounded
      (framework.old_unitarity_and_pure_pair_realize_shared_dominant_demand
        decrease purePair separation)

/--
The strong-subadditivity route. The exact entropy relations are explicit
inputs; Lean checks that they cannot coexist.
-/
theorem entropy_route_contradiction
    (framework : Framework Mode Observer)
    (postulate1 : framework.Postulate1)
    (postulate2 : framework.Postulate2)
    (postulate4 : framework.Postulate4)
    (old : framework.IsOldBlackHole)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (unitaryEntropy : framework.OldUnitaryRadiationEntropyPrinciple)
    (noDramaPair :
      framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (pairFactorization : framework.PureInteriorPairFactorization)
    (lateEntropyNonnegative :
      framework.entropy.LateModeEntropyIsNonnegative)
    (strongSubadditivity : framework.entropy.StrongSubadditivity) :
    False := by
  have decrease := unitaryEntropy postulate1 old accessible
  have purePair := noDramaPair postulate2 postulate4
  have separation := pairFactorization purePair
  exact EntropyData.strong_subadditivity_conflict
    framework.entropy decrease purePair separation lateEntropyNonnegative
      strongSubadditivity

/--
Postulates 1, 2, and 4 are incompatible for an old black hole. Postulate 3 is
background to the complementarity framework but is not needed in this route.
-/
theorem core_postulates_incompatible_via_entropy
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (unitaryEntropy : framework.OldUnitaryRadiationEntropyPrinciple)
    (noDramaPair :
      framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (pairFactorization : framework.PureInteriorPairFactorization)
    (thermality : framework.SemiclassicalExteriorThermality)
    (strongSubadditivity : framework.entropy.StrongSubadditivity) :
    ¬(framework.Postulate1 ∧ framework.Postulate2 ∧ framework.Postulate4) := by
  rintro ⟨postulate1, postulate2, postulate4⟩
  have decrease := unitaryEntropy postulate1 old accessible
  have purePair := noDramaPair postulate2 postulate4
  have separation := pairFactorization purePair
  have thermal := thermality postulate2 accessible
  have nonvacuous :=
    framework.old_entropy_route_exhibits_nonvacuous_shared_tripartite_constraint
      old strongSubadditivity decrease purePair separation
  have positive :=
    framework.thermal_mode_realizes_shared_positive_competing_demand thermal
  exact nonvacuous.2.2.2 positive

/--
For an old typical Hawking state, appendix A's deferred calculation constructs
an operator on the early radiation whose action on the state represents a
projection onto the selected late-number eigenspace. Observer knowledge is
needed to identify the state-dependent operator.
-/
def EarlyProjectionConstructionPrinciple
    (framework : Framework Mode Observer) : Prop :=
  framework.Postulate1 →
    framework.IsOldBlackHole →
      framework.TypicalHawkingState →
        framework.ObserverKnowledge →
          framework.SelectedModeIsAccessibleLateRadiation →
            framework.EarlyRadiationProjectionRepresentsSelectedMode

def EarlyProjectionConstructionForModePrinciple
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.Postulate1 →
    framework.IsOldBlackHole →
      framework.TypicalHawkingState →
        framework.ObserverKnowledge →
          framework.ModeIsAccessibleLateRadiation mode →
            framework.EarlyRadiationProjectionRepresentsMode mode

/--
Once the early operator representing the late-number projection is available,
the observer can predict the late occupation number. This is the epistemic
output of the construction, not the premise that selects the number state.
-/
def EarlyProjectionYieldsPrediction
    (framework : Framework Mode Observer) : Prop :=
  framework.EarlyRadiationProjectionRepresentsSelectedMode →
    framework.EarlyRadiationPredictsSelectedMode

def EarlyProjectionYieldsPredictionForMode
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.EarlyRadiationProjectionRepresentsMode mode →
    framework.EarlyRadiationPredictsMode mode

/--
The AMPS projection argument uses the possible early-radiation projection to
select the corresponding late-number eigenspace. It does not infer physical
state selection from the observer's knowledge alone.
-/
def ProjectionPossibilityFixesLateNumberState
    (framework : Framework Mode Observer) : Prop :=
  framework.EarlyRadiationProjectionRepresentsSelectedMode →
    framework.SelectedLateNumberStateIsFixed

def ProjectionPossibilityFixesLateNumberStateForMode
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.EarlyRadiationProjectionRepresentsMode mode →
    framework.LateNumberStateIsFixedFor mode

namespace ProjectionCountermodels

/--
Two physically distinct early-radiation capabilities. A predictive record can
encode an anticipated occupation number without supplying an operator whose
action represents projection onto that late-number eigenspace.
-/
structure EarlyRadiationProjectionReadout where
  earlyHilbertDimensionValue : Real
  lateHilbertDimensionValue : Real
  predictedOccupationValue : Nat
  selectedOccupationValue : Nat
  predictionErrorValue : Real
  projectionActionResidualValue : Real
  lateNumberEigenstateDefectValue : Real

def EarlyRadiationProjectionReadout.PredictsLateNumber
    (readout : EarlyRadiationProjectionReadout) : Prop :=
  0 < readout.lateHilbertDimensionValue /\
    readout.lateHilbertDimensionValue <
        readout.earlyHilbertDimensionValue /\
      readout.predictedOccupationValue = readout.selectedOccupationValue /\
        0 ≤ readout.predictionErrorValue /\
          readout.predictionErrorValue ≤
            readout.lateHilbertDimensionValue /
              readout.earlyHilbertDimensionValue

def EarlyRadiationProjectionReadout.RepresentsLateNumberProjection
    (readout : EarlyRadiationProjectionReadout) : Prop :=
  readout.projectionActionResidualValue = 0

def EarlyRadiationProjectionReadout.FixesLateNumberState
    (readout : EarlyRadiationProjectionReadout) : Prop :=
  readout.lateNumberEigenstateDefectValue = 0

noncomputable def predictiveRecordWithoutProjection :
    EarlyRadiationProjectionReadout where
  earlyHilbertDimensionValue := 100
  lateHilbertDimensionValue := 1
  predictedOccupationValue := 1
  selectedOccupationValue := 1
  predictionErrorValue := 0
  projectionActionResidualValue := 1
  lateNumberEigenstateDefectValue := 1

theorem prediction_alone_does_not_supply_projection_or_fixed_number_state :
    predictiveRecordWithoutProjection.PredictsLateNumber ∧
      ¬predictiveRecordWithoutProjection.RepresentsLateNumberProjection ∧
        ¬predictiveRecordWithoutProjection.FixesLateNumberState := by
  norm_num [EarlyRadiationProjectionReadout.PredictsLateNumber,
    EarlyRadiationProjectionReadout.RepresentsLateNumberProjection,
    EarlyRadiationProjectionReadout.FixesLateNumberState,
    predictiveRecordWithoutProjection]

end ProjectionCountermodels

/-- Postulate 2 evolves the selected mode backward outside the stretched horizon. -/
def SemiclassicalBackwardEvolutionPrinciple
    (framework : Framework Mode Observer) : Prop :=
  framework.Postulate2 →
    framework.SelectedModeIsAccessibleLateRadiation →
      framework.SelectedModeEvolvesSemiclassically

def SemiclassicalBackwardEvolutionForMode
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.Postulate2 →
    framework.ModeIsAccessibleLateRadiation mode →
      framework.ModeEvolvesSemiclassically mode

/--
The paper's candidate loophole begins with a physical infaller of nonzero
mass and the resulting increase in black-hole mass and entropy after fall-in.
-/
def MassiveObserverBackreactionPrinciple
    (framework : Framework Mode Observer) : Prop :=
  framework.SelectedObserverHasNonzeroMass →
    framework.SelectedObserverFallInIncreasesBlackHoleMassAndEntropy

theorem massive_observer_supplies_black_hole_backreaction
    (framework : Framework Mode Observer)
    (massive : framework.SelectedObserverHasNonzeroMass)
    (backreaction : framework.MassiveObserverBackreactionPrinciple) :
    framework.SelectedObserverFallInIncreasesBlackHoleMassAndEntropy :=
  backreaction massive

/--
The observer-backreaction loophole is closed only for a packet already
separated from the stretched horizon, under the paper's causal-horizon
assumption and postulate-2 exterior evolution.
-/
def SeparatedWavepacketBackreactionPrinciple
    (framework : Framework Mode Observer) : Prop :=
  framework.SelectedObserverFallInIncreasesBlackHoleMassAndEntropy →
    framework.Postulate2 →
      framework.SelectedModeIsAccessibleLateRadiation →
        framework.SelectedModeSeparatedFromStretchedHorizonBeforeObserverMerge →
          framework.SelectedModeHasCausalStretchedHorizonDynamics →
            framework.SelectedModeUnaffectedByObserverMerge

theorem separated_wavepacket_and_causality_close_observer_backreaction_loophole
    (framework : Framework Mode Observer)
    (observerBackreaction :
      framework.SelectedObserverFallInIncreasesBlackHoleMassAndEntropy)
    (postulate2 : framework.Postulate2)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (separated :
      framework.SelectedModeSeparatedFromStretchedHorizonBeforeObserverMerge)
    (causal : framework.SelectedModeHasCausalStretchedHorizonDynamics)
    (backreaction : framework.SeparatedWavepacketBackreactionPrinciple) :
    framework.SelectedModeUnaffectedByObserverMerge :=
  backreaction observerBackreaction postulate2 accessible separated causal

namespace BackreactionCountermodels

/--
A finite physical-data model keeps packet separation, causal horizon dynamics,
and merge-independence logically distinct. It witnesses why the paper's causal
stretched-horizon assumption cannot be dropped from the loophole closure.
-/
structure BackreactionLoopholeReadout where
  packetSeparationValue : Real
  availablePropagationTimeValue : Real
  horizonSignalSpeedValue : Real
  laterMergeInfluenceValue : Real

def BackreactionLoopholeReadout.PacketSeparated
    (readout : BackreactionLoopholeReadout) : Prop :=
  0 < readout.packetSeparationValue

def BackreactionLoopholeReadout.HorizonDynamicsCausal
    (readout : BackreactionLoopholeReadout) : Prop :=
  0 ≤ readout.availablePropagationTimeValue /\
    0 ≤ readout.horizonSignalSpeedValue /\
      readout.horizonSignalSpeedValue *
          readout.availablePropagationTimeValue <
        readout.packetSeparationValue

def BackreactionLoopholeReadout.UnaffectedByLaterMerge
    (readout : BackreactionLoopholeReadout) : Prop :=
  readout.laterMergeInfluenceValue = 0

def separatedWithoutCausality : BackreactionLoopholeReadout where
  packetSeparationValue := 1
  availablePropagationTimeValue := 1
  horizonSignalSpeedValue := 2
  laterMergeInfluenceValue := 1

theorem separation_alone_does_not_close_observer_backreaction_loophole :
    separatedWithoutCausality.PacketSeparated ∧
      ¬separatedWithoutCausality.HorizonDynamicsCausal ∧
        ¬separatedWithoutCausality.UnaffectedByLaterMerge := by
  norm_num [BackreactionLoopholeReadout.PacketSeparated,
    BackreactionLoopholeReadout.HorizonDynamicsCausal,
    BackreactionLoopholeReadout.UnaffectedByLaterMerge,
    separatedWithoutCausality]

end BackreactionCountermodels

/--
An exact `b†b` number eigenstate has zero squared eigenstate defect. This is
the abstract operator-theory output used by the paper's projection argument.
-/
def FixedLateNumberHasZeroEigenstateDefect
    (framework : Framework Mode Observer) : Prop :=
  framework.SelectedLateNumberStateIsFixed →
    framework.SelectedBogoliubovNumberData.lateNumberEigenstateDefect = 0

def FixedLateNumberHasZeroEigenstateDefectForMode
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.LateNumberStateIsFixedFor mode →
    (framework.BogoliubovNumberDataFor mode).lateNumberEigenstateDefect = 0

/--
The nonzero creation kernel in the represented Bogoliubov expansion has
positive squared norm. Evaluating the continuum norm is an imported operator
calculation, while its exact logical input and output are explicit.
-/
def CreationMixingNormCalculation
    (framework : Framework Mode Observer) : Prop :=
  framework.SelectedModeHasBogoliubovExpansion →
    framework.SelectedModeHasBogoliubovMixing →
      framework.SelectedCreationMixingStrengthIsPositive

def CreationMixingNormCalculationForMode
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.ModeHasBogoliubovExpansion mode →
    framework.ModeHasBogoliubovMixing mode →
      framework.CreationMixingStrengthIsPositiveFor mode

/-- The represented expansion contains the nonzero creation kernel of eq. (2.2). -/
def BogoliubovExpansionHasCreationMixing
    (framework : Framework Mode Observer) : Prop :=
  framework.SelectedModeHasBogoliubovExpansion →
    framework.SelectedModeHasBogoliubovMixing

def BogoliubovExpansionHasCreationMixingForMode
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.ModeHasBogoliubovExpansion mode →
    framework.ModeHasBogoliubovMixing mode

theorem nonzero_creation_kernel_has_positive_mixing_norm
    (framework : Framework Mode Observer)
    (expansion : framework.SelectedModeHasBogoliubovExpansion)
    (mixing : framework.SelectedModeHasBogoliubovMixing)
    (calculation : framework.CreationMixingNormCalculation) :
    0 <
      framework.creationKernelSquaredNorm
        framework.SelectedBogoliubovExpansion.creationCoefficient :=
  calculation expansion mixing

/--
The operator calculation from eq. (2.2), with the appendix gray-body
refinement, gives a positive late-number defect in an infalling vacuum when
the transmission probability and the squared norm of the represented
creation kernel `C(ω)` are positive. This records the logical output of
appendix equation (B.3) without replacing its operator equation by an
unjustified exact scalar normalization.
-/
def InfallingVacuumBogoliubovDefectCalculation
    (framework : Framework Mode Observer) : Prop :=
  framework.SelectedModeHasBogoliubovExpansion →
    framework.SelectedModeEvolvesSemiclassically →
      framework.SelectedModeHasNonzeroTransmission →
        framework.SelectedCreationMixingStrengthIsPositive →
          (∀ frequency,
            0 < frequency →
              framework.infallingAnnihilatorKillsSelectedState
                  framework.selectedObserver framework.selectedMode frequency ∧
                framework.partnerAnnihilatorKillsSelectedState
                  framework.selectedObserver framework.selectedMode frequency) →
            framework.incomingExteriorAnnihilatorKillsSelectedState
                framework.selectedObserver framework.selectedMode →
            0 <
              framework.SelectedBogoliubovNumberData.lateNumberEigenstateDefect

def InfallingVacuumBogoliubovDefectCalculationForMode
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.ModeHasBogoliubovExpansion mode →
    framework.ModeEvolvesSemiclassically mode →
      framework.ModeHasNonzeroTransmission mode →
        framework.CreationMixingStrengthIsPositiveFor mode →
          (∀ frequency,
            0 < frequency →
              framework.infallingAnnihilatorKillsSelectedState
                  framework.selectedObserver mode frequency ∧
                framework.partnerAnnihilatorKillsSelectedState
                  framework.selectedObserver mode frequency) →
            framework.incomingExteriorAnnihilatorKillsSelectedState
                framework.selectedObserver mode →
            0 <
              (framework.BogoliubovNumberDataFor mode).lateNumberEigenstateDefect

/--
A state cannot simultaneously have a fixed late occupation number and be the
infalling vacuum when the transmitted mode contains nonzero creation mixing.
The imported operator outputs are explicit; Lean checks the positivity
contradiction.
-/
theorem fixed_late_number_state_is_not_infalling_vacuum
    (framework : Framework Mode Observer)
    (expansion : framework.SelectedModeHasBogoliubovExpansion)
    (transmission : framework.SelectedModeHasNonzeroTransmission)
    (mixing : framework.SelectedModeHasBogoliubovMixing)
    (numberState : framework.SelectedLateNumberStateIsFixed)
    (evolves : framework.SelectedModeEvolvesSemiclassically)
    (eigenstateDefect :
      framework.FixedLateNumberHasZeroEigenstateDefect)
    (mixingNorm : framework.CreationMixingNormCalculation)
    (vacuumCalculation :
      framework.InfallingVacuumBogoliubovDefectCalculation) :
    ¬framework.InfallingObserverSeesVacuum := by
  intro vacuum
  have defectZero := eigenstateDefect numberState
  have positiveMixingStrength :=
    framework.nonzero_creation_kernel_has_positive_mixing_norm
      expansion mixing mixingNorm
  have positiveDefect :=
    vacuumCalculation expansion evolves transmission positiveMixingStrength
      vacuum.1 vacuum.2
  rw [defectZero] at positiveDefect
  linarith

theorem fixed_late_number_state_is_not_infalling_vacuum_for_mode
    (framework : Framework Mode Observer)
    (mode : Mode)
    (expansion : framework.ModeHasBogoliubovExpansion mode)
    (transmission : framework.ModeHasNonzeroTransmission mode)
    (mixing : framework.ModeHasBogoliubovMixing mode)
    (numberState : framework.LateNumberStateIsFixedFor mode)
    (evolves : framework.ModeEvolvesSemiclassically mode)
    (eigenstateDefect :
      framework.FixedLateNumberHasZeroEigenstateDefectForMode mode)
    (mixingNorm :
      framework.CreationMixingNormCalculationForMode mode)
    (vacuumCalculation :
      framework.InfallingVacuumBogoliubovDefectCalculationForMode mode) :
    ¬framework.InfallingObserverSeesVacuumFor mode := by
  intro vacuum
  have defectZero := eigenstateDefect numberState
  have positiveMixingStrength := mixingNorm expansion mixing
  have positiveDefect :=
    vacuumCalculation expansion evolves transmission positiveMixingStrength
      vacuum.1 vacuum.2
  rw [defectZero] at positiveDefect
  linarith

/--
The paper explicitly says that the early-radiation measurement need not be
performed. This proposition states the relevant counterfactual: even when it
was not performed, the already-derived nonvacuum conclusion remains.
-/
def UnperformedEarlyMeasurementStillExcludesInfallingVacuum
    (framework : Framework Mode Observer) : Prop :=
  ¬framework.SelectedEarlyRadiationMeasurementWasPerformed →
    ¬framework.InfallingObserverSeesVacuum

theorem nonvacuum_establishes_measurement_independence
    (framework : Framework Mode Observer)
    (notVacuum : ¬framework.InfallingObserverSeesVacuum) :
    framework.UnperformedEarlyMeasurementStillExcludesInfallingVacuum :=
  fun _notPerformed => notVacuum

theorem accessible_unperformed_mode_retains_nonvacuum_conclusion
    (framework : Framework Mode Observer)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (notPerformed :
      ¬framework.SelectedEarlyRadiationMeasurementWasPerformed)
    (notVacuum : ¬framework.InfallingObserverSeesVacuum) :
    framework.toOperationalAccessContext.OperationallyAccessible
          framework.selectedObserver framework.selectedMode
            framework.horizon framework.age ∧
      ¬framework.toMeasurementPerformanceContext.MeasurementPerformedAt
          framework.selectedObserver framework.selectedMode
            framework.horizon framework.age ∧
      ¬framework.InfallingObserverSeesVacuum := by
  refine
    ⟨framework.accessible_late_mode_realizes_system_scoped_operational_access
        framework.selectedMode accessible,
      ?_,
      framework.nonvacuum_establishes_measurement_independence
        notVacuum notPerformed⟩
  intro performed
  exact notPerformed
    ((framework.operational_performance_is_exactly_the_paper_measurement_claim
      framework.selectedMode).1 performed)

/-- Postulate 4 requires the infalling observer to see the local vacuum. -/
def NoDramaVacuumPrinciple
    (framework : Framework Mode Observer) : Prop :=
  framework.Postulate4 →
    framework.InfallingObserverSeesVacuum

def NoDramaVacuumForModePrinciple
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  framework.Postulate4 →
    framework.InfallingObserverSeesVacuumFor mode

/-- A nonvacuum backward-blue-shifted mode is encountered as a high-energy quantum. -/
def NonvacuumMeansHighEnergyEncounter
    (framework : Framework Mode Observer) : Prop :=
  ¬framework.InfallingObserverSeesVacuum →
    framework.InfallingObserverEncountersHighEnergyQuantum

def NonvacuumMeansHighEnergyEncounterForMode
    (framework : Framework Mode Observer) (mode : Mode) : Prop :=
  ¬framework.InfallingObserverSeesVacuumFor mode →
    framework.InfallingObserverEncountersHighEnergyQuantumFor mode

/--
The appendix-A projection construction has two distinct consequences: an
observer can predict the late occupation number, and the possible projection
selects the corresponding number eigenspace. The second consequence, rather
than the epistemic prediction by itself, feeds the Bogoliubov contradiction.
-/
theorem postulates_one_and_two_yield_prediction_and_infalling_excitation
    (framework : Framework Mode Observer)
    (postulate1 : framework.Postulate1)
    (postulate2 : framework.Postulate2)
    (old : framework.IsOldBlackHole)
    (typical : framework.TypicalHawkingState)
    (knowledge : framework.ObserverKnowledge)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (expansion : framework.SelectedModeHasBogoliubovExpansion)
    (transmission : framework.SelectedModeHasNonzeroTransmission)
    (mixing : framework.SelectedModeHasBogoliubovMixing)
    (projectionConstruction :
      framework.EarlyProjectionConstructionPrinciple)
    (prediction : framework.EarlyProjectionYieldsPrediction)
    (fixesNumber :
      framework.ProjectionPossibilityFixesLateNumberState)
    (backwardEvolution :
      framework.SemiclassicalBackwardEvolutionPrinciple)
    (eigenstateDefect :
      framework.FixedLateNumberHasZeroEigenstateDefect)
    (mixingNorm : framework.CreationMixingNormCalculation)
    (vacuumCalculation :
      framework.InfallingVacuumBogoliubovDefectCalculation)
    (highEnergy : framework.NonvacuumMeansHighEnergyEncounter) :
    framework.EarlyRadiationPredictsSelectedMode ∧
      framework.InfallingObserverEncountersHighEnergyQuantum := by
  have projection :=
    projectionConstruction postulate1 old typical knowledge accessible
  have predicts := prediction projection
  have numberState := fixesNumber projection
  have evolves := backwardEvolution postulate2 accessible
  have notVacuum :=
    framework.fixed_late_number_state_is_not_infalling_vacuum
      expansion transmission mixing numberState evolves eigenstateDefect
        mixingNorm
        vacuumCalculation
  exact ⟨predicts, highEnergy notVacuum⟩

/--
Postulates 1 and 2, plus the paper's explicit projection, typicality,
knowledge, and Bogoliubov inputs, predict a high-energy encounter.
-/
theorem postulates_one_and_two_predict_infalling_excitation
    (framework : Framework Mode Observer)
    (postulate1 : framework.Postulate1)
    (postulate2 : framework.Postulate2)
    (old : framework.IsOldBlackHole)
    (typical : framework.TypicalHawkingState)
    (knowledge : framework.ObserverKnowledge)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (expansion : framework.SelectedModeHasBogoliubovExpansion)
    (transmission : framework.SelectedModeHasNonzeroTransmission)
    (mixing : framework.SelectedModeHasBogoliubovMixing)
    (projectionConstruction :
      framework.EarlyProjectionConstructionPrinciple)
    (prediction : framework.EarlyProjectionYieldsPrediction)
    (fixesNumber :
      framework.ProjectionPossibilityFixesLateNumberState)
    (backwardEvolution :
      framework.SemiclassicalBackwardEvolutionPrinciple)
    (eigenstateDefect :
      framework.FixedLateNumberHasZeroEigenstateDefect)
    (mixingNorm : framework.CreationMixingNormCalculation)
    (vacuumCalculation :
      framework.InfallingVacuumBogoliubovDefectCalculation)
    (highEnergy : framework.NonvacuumMeansHighEnergyEncounter) :
    framework.InfallingObserverEncountersHighEnergyQuantum :=
  (framework.postulates_one_and_two_yield_prediction_and_infalling_excitation
    postulate1 postulate2 old typical knowledge accessible expansion
      transmission mixing projectionConstruction prediction fixesNumber
      backwardEvolution eigenstateDefect mixingNorm vacuumCalculation
      highEnergy).2

/-- The independent mode route also excludes simultaneous postulates 1, 2, and 4. -/
theorem core_postulates_incompatible_via_mode
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (typical : framework.TypicalHawkingState)
    (knowledge : framework.ObserverKnowledge)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (expansion : framework.SelectedModeHasBogoliubovExpansion)
    (transmission : framework.SelectedModeHasNonzeroTransmission)
    (mixing : framework.SelectedModeHasBogoliubovMixing)
    (projectionConstruction :
      framework.EarlyProjectionConstructionPrinciple)
    (fixesNumber :
      framework.ProjectionPossibilityFixesLateNumberState)
    (backwardEvolution :
      framework.SemiclassicalBackwardEvolutionPrinciple)
    (eigenstateDefect :
      framework.FixedLateNumberHasZeroEigenstateDefect)
    (mixingNorm : framework.CreationMixingNormCalculation)
    (vacuumCalculation :
      framework.InfallingVacuumBogoliubovDefectCalculation)
    (noDramaVacuum : framework.NoDramaVacuumPrinciple) :
    ¬(framework.Postulate1 ∧ framework.Postulate2 ∧ framework.Postulate4) := by
  rintro ⟨postulate1, postulate2, postulate4⟩
  have projection :=
    projectionConstruction postulate1 old typical knowledge accessible
  have numberState := fixesNumber projection
  have evolves := backwardEvolution postulate2 accessible
  have notVacuum :=
    framework.fixed_late_number_state_is_not_infalling_vacuum
      expansion transmission mixing numberState evolves eigenstateDefect
        mixingNorm
        vacuumCalculation
  exact notVacuum (noDramaVacuum postulate4)

def CausallyScopedModeIncompatibility
    (framework : Framework Mode Observer) : Prop :=
  framework.SelectedObserverFallInIncreasesBlackHoleMassAndEntropy ∧
    framework.SelectedModeUnaffectedByObserverMerge ∧
      ¬(framework.Postulate1 ∧ framework.Postulate2 ∧ framework.Postulate4)

theorem causally_separated_mode_excludes_core_postulates
    (framework : Framework Mode Observer)
    (old : framework.IsOldBlackHole)
    (typical : framework.TypicalHawkingState)
    (knowledge : framework.ObserverKnowledge)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (observerBackreaction :
      framework.SelectedObserverFallInIncreasesBlackHoleMassAndEntropy)
    (postulate2 : framework.Postulate2)
    (separated :
      framework.SelectedModeSeparatedFromStretchedHorizonBeforeObserverMerge)
    (causal : framework.SelectedModeHasCausalStretchedHorizonDynamics)
    (expansion : framework.SelectedModeHasBogoliubovExpansion)
    (transmission : framework.SelectedModeHasNonzeroTransmission)
    (mixing : framework.SelectedModeHasBogoliubovMixing)
    (projectionConstruction :
      framework.EarlyProjectionConstructionPrinciple)
    (fixesNumber :
      framework.ProjectionPossibilityFixesLateNumberState)
    (backwardEvolution :
      framework.SemiclassicalBackwardEvolutionPrinciple)
    (backreaction : framework.SeparatedWavepacketBackreactionPrinciple)
    (eigenstateDefect :
      framework.FixedLateNumberHasZeroEigenstateDefect)
    (mixingNorm : framework.CreationMixingNormCalculation)
    (vacuumCalculation :
      framework.InfallingVacuumBogoliubovDefectCalculation)
    (noDramaVacuum : framework.NoDramaVacuumPrinciple) :
    framework.CausallyScopedModeIncompatibility := by
  have unaffected :=
    framework
      |>.separated_wavepacket_and_causality_close_observer_backreaction_loophole
        observerBackreaction postulate2 accessible separated causal
          backreaction
  exact
    ⟨observerBackreaction, unaffected,
      framework.core_postulates_incompatible_via_mode
        old typical knowledge accessible expansion transmission mixing
          projectionConstruction fixesNumber backwardEvolution
          eigenstateDefect mixingNorm vacuumCalculation noDramaVacuum⟩

/-- The low-partial-wave thought experiment supplies the core route's access premise. -/
theorem natural_low_mode_supplies_access
    (framework : Framework Mode Observer)
    (low : framework.SelectedModeIsLowPartialWave)
    (radiated : framework.naturallyRadiated framework.selectedMode)
    (accessibility : framework.NaturalLowModeAccessibility) :
    framework.SelectedModeIsAccessibleLateRadiation :=
  accessibility low radiated

/-- The mining thought experiment extends mode accessibility to high partial waves. -/
theorem mining_supplies_high_partial_wave_access
    (framework : Framework Mode Observer)
    (high : framework.MinedModeIsHighPartialWave)
    (extractable : framework.extractableByMining framework.minedMode)
    (controlled :
      framework.miningBackreactionControlled framework.minedMode)
    (record :
      framework.miningRecordIncludedInLateRadiation framework.minedMode)
    (mining : framework.MiningAccessibilityPrinciple) :
    framework.MinedModeIsAccessibleLateRadiation :=
  mining high extractable controlled record

theorem natural_and_mined_modes_are_distinct
    (framework : Framework Mode Observer)
    (low : framework.SelectedModeIsLowPartialWave)
    (high : framework.MinedModeIsHighPartialWave) :
    framework.selectedMode ≠ framework.minedMode := by
  intro sameMode
  unfold SelectedModeIsLowPartialWave at low
  unfold MinedModeIsHighPartialWave at high
  rw [sameMode] at low
  rw [low] at high
  cases high

/--
Once the mining route has established access to its selected high-partial-
wave mode, the rest of the no-drama contradiction consumes that routed access
claim rather than replaying the mining construction.
-/
theorem mined_access_excludes_no_drama
    (framework : Framework Mode Observer)
    (postulate1 : framework.Postulate1)
    (postulate2 : framework.Postulate2)
    (old : framework.IsOldBlackHole)
    (typical : framework.TypicalHawkingState)
    (knowledge : framework.ObserverKnowledge)
    (accessible : framework.MinedModeIsAccessibleLateRadiation)
    (expansion : framework.MinedModeHasBogoliubovExpansion)
    (transmission : framework.MinedModeHasNonzeroTransmission)
    (mixing : framework.MinedModeHasBogoliubovMixing)
    (projectionConstruction :
      framework.EarlyProjectionConstructionForModePrinciple
        framework.minedMode)
    (fixesNumber :
      framework.ProjectionPossibilityFixesLateNumberStateForMode
        framework.minedMode)
    (backwardEvolution :
      framework.SemiclassicalBackwardEvolutionForMode framework.minedMode)
    (eigenstateDefect :
      framework.FixedLateNumberHasZeroEigenstateDefectForMode
        framework.minedMode)
    (mixingNorm :
      framework.CreationMixingNormCalculationForMode framework.minedMode)
    (vacuumCalculation :
      framework.InfallingVacuumBogoliubovDefectCalculationForMode
        framework.minedMode)
    (noDramaVacuum :
      framework.NoDramaVacuumForModePrinciple framework.minedMode) :
    ¬framework.Postulate4 := by
  intro postulate4
  have projection :=
    projectionConstruction postulate1 old typical knowledge accessible
  have numberState := fixesNumber projection
  have evolves := backwardEvolution postulate2 accessible
  exact
    (framework.fixed_late_number_state_is_not_infalling_vacuum_for_mode
      framework.minedMode expansion transmission mixing numberState evolves
        eigenstateDefect mixingNorm vacuumCalculation)
      (noDramaVacuum postulate4)

/--
Conditional high-partial-wave extension: with the mining premises and the
mode-route inputs, postulates 1 and 2 imply failure of no drama.
-/
theorem mining_extension_excludes_no_drama
    (framework : Framework Mode Observer)
    (postulate1 : framework.Postulate1)
    (postulate2 : framework.Postulate2)
    (old : framework.IsOldBlackHole)
    (typical : framework.TypicalHawkingState)
    (knowledge : framework.ObserverKnowledge)
    (high : framework.MinedModeIsHighPartialWave)
    (extractable : framework.extractableByMining framework.minedMode)
    (controlled :
      framework.miningBackreactionControlled framework.minedMode)
    (record :
      framework.miningRecordIncludedInLateRadiation framework.minedMode)
    (expansion : framework.MinedModeHasBogoliubovExpansion)
    (transmission : framework.MinedModeHasNonzeroTransmission)
    (mixing : framework.MinedModeHasBogoliubovMixing)
    (mining : framework.MiningAccessibilityPrinciple)
    (projectionConstruction :
      framework.EarlyProjectionConstructionForModePrinciple
        framework.minedMode)
    (fixesNumber :
      framework.ProjectionPossibilityFixesLateNumberStateForMode
        framework.minedMode)
    (backwardEvolution :
      framework.SemiclassicalBackwardEvolutionForMode framework.minedMode)
    (eigenstateDefect :
      framework.FixedLateNumberHasZeroEigenstateDefectForMode
        framework.minedMode)
    (mixingNorm :
      framework.CreationMixingNormCalculationForMode framework.minedMode)
    (vacuumCalculation :
      framework.InfallingVacuumBogoliubovDefectCalculationForMode
        framework.minedMode)
    (noDramaVacuum :
      framework.NoDramaVacuumForModePrinciple framework.minedMode) :
    ¬framework.Postulate4 := by
  have accessible :=
    framework.mining_supplies_high_partial_wave_access
      high extractable controlled record mining
  exact
    framework.mined_access_excludes_no_drama
      postulate1 postulate2 old typical knowledge accessible expansion
        transmission mixing projectionConstruction fixesNumber
        backwardEvolution eigenstateDefect mixingNorm vacuumCalculation
        noDramaVacuum

/--
The paper's scrambling-time extension is an expectation: intrinsic oldness is
not derived here and must be supplied by an explicit expectation principle.
-/
def ScramblingTypicalityExpectation
    (framework : Framework Mode Observer) : Prop :=
  framework.IsAfterScramblingBeforePage →
    framework.SampledSubsystemIsIntrinsicallyOld

/--
Intrinsic oldness is expected to license the same early-radiation projection
construction used after the Page time.
-/
def IntrinsicOldnessProjectionPrinciple
    (framework : Framework Mode Observer) : Prop :=
  framework.Postulate1 →
    framework.SampledSubsystemIsIntrinsicallyOld →
      framework.ObserverKnowledge →
        framework.SelectedModeIsAccessibleLateRadiation →
          framework.EarlyRadiationProjectionRepresentsSelectedMode

/--
Conditional early-black-hole extension. Given the author's typicality
expectation, postulate 1 forces a choice between failure of semiclassical
exterior evolution and failure of no drama.
-/
theorem after_scrambling_extension
    (framework : Framework Mode Observer)
    (postulate1 : framework.Postulate1)
    (intrinsicOld : framework.SampledSubsystemIsIntrinsicallyOld)
    (knowledge : framework.ObserverKnowledge)
    (accessible : framework.SelectedModeIsAccessibleLateRadiation)
    (expansion : framework.SelectedModeHasBogoliubovExpansion)
    (transmission : framework.SelectedModeHasNonzeroTransmission)
    (mixing : framework.SelectedModeHasBogoliubovMixing)
    (projectionConstruction :
      framework.IntrinsicOldnessProjectionPrinciple)
    (fixesNumber :
      framework.ProjectionPossibilityFixesLateNumberState)
    (backwardEvolution :
      framework.SemiclassicalBackwardEvolutionPrinciple)
    (eigenstateDefect :
      framework.FixedLateNumberHasZeroEigenstateDefect)
    (mixingNorm : framework.CreationMixingNormCalculation)
    (vacuumCalculation :
      framework.InfallingVacuumBogoliubovDefectCalculation)
    (noDramaVacuum : framework.NoDramaVacuumPrinciple) :
    ¬framework.Postulate2 ∨ ¬framework.Postulate4 := by
  by_cases postulate2 : framework.Postulate2
  · right
    intro postulate4
    have projection :=
      projectionConstruction postulate1 intrinsicOld knowledge accessible
    have numberState := fixesNumber projection
    have evolves := backwardEvolution postulate2 accessible
    exact
      (framework.fixed_late_number_state_is_not_infalling_vacuum
        expansion transmission mixing numberState evolves eigenstateDefect
          mixingNorm
          vacuumCalculation)
      (noDramaVacuum postulate4)
  · exact Or.inl postulate2

/-- Failure of postulate 4 is the firewall or drama branch. -/
def FirewallResolution (framework : Framework Mode Observer) : Prop :=
  ¬framework.Postulate4

/-- Failure of postulate 2 is the novel exterior-dynamics branch. -/
def NovelExteriorDynamicsResolution
    (framework : Framework Mode Observer) : Prop :=
  ¬framework.Postulate2

/-- Failure of postulate 1 is the information-loss branch. -/
def InformationLossResolution
    (framework : Framework Mode Observer) : Prop :=
  ¬framework.Postulate1

/--
The contradiction derives a disjunction of abandoned postulates. It does not
uniquely derive a firewall.
-/
theorem resolution_trilemma
    (framework : Framework Mode Observer)
    (incompatible :
      ¬(framework.Postulate1 ∧
        framework.Postulate2 ∧ framework.Postulate4)) :
    framework.InformationLossResolution ∨
      framework.NovelExteriorDynamicsResolution ∨
        framework.FirewallResolution := by
  by_cases postulate1 : framework.Postulate1
  · by_cases postulate2 : framework.Postulate2
    · right
      right
      intro postulate4
      exact incompatible ⟨postulate1, postulate2, postulate4⟩
    · exact Or.inr (Or.inl postulate2)
  · exact Or.inl postulate1

/-- The paper excludes Rindler horizons because they do not evaporate. -/
def RindlerCoreArgumentDoesNotApply
    (framework : Framework Mode Observer) : Prop :=
  ¬framework.finiteEntropy .rindler ∧
    ¬framework.evaporates .rindler ∧
      framework.horizonArgumentStatus .rindler = .excluded

/-- The application to de Sitter horizons is explicitly left open. -/
def DeSitterApplicationRemainsOpen
    (framework : Framework Mode Observer) : Prop :=
  framework.finiteEntropy .deSitter ∧
    ¬framework.evaporates .deSitter ∧
      framework.horizonArgumentStatus .deSitter = .open

theorem rindler_is_outside_evaporation_scope
    (framework : Framework Mode Observer)
    (rindlerInfiniteEntropy : ¬framework.finiteEntropy .rindler)
    (rindlerDoesNotEvaporate : ¬framework.evaporates .rindler)
    (rindlerExcluded :
      framework.horizonArgumentStatus .rindler = .excluded) :
    framework.RindlerCoreArgumentDoesNotApply :=
  ⟨rindlerInfiniteEntropy, rindlerDoesNotEvaporate, rindlerExcluded⟩

end Framework

/-! ## Finite Density-Matrix Realization of the Entropy Argument -/

namespace FiniteEntropy

open Matrix FiniteQuantumState
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe uEarly uLate uInterior

/-- Reorder `ABC` as `BCA` solely to trace over the early radiation. -/
def earlyToSpectator (A : Type uEarly) (B : Type uLate) (C : Type uInterior) :
    ((A × B) × C) ≃ ((B × C) × A) where
  toFun index := ((index.1.2, index.2), index.1.1)
  invFun index := ((index.2, index.1.1), index.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def lateInterior {A : Type uEarly} {B : Type uLate} {C : Type uInterior}
    [Fintype A] (rho : Operator ((A × B) × C)) : Operator (B × C) :=
  partialTraceRight (Matrix.reindex (earlyToSpectator A B C)
    (earlyToSpectator A B C) rho)

/-- All five source entropy entries are evaluated on the same parent state. -/
def readout {A : Type uEarly} {B : Type uLate} {C : Type uInterior}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (rho : Operator ((A × B) × C)) : EntropyData where
  early := vonNeumannEntropy (partialTraceRight (partialTraceRight rho))
  lateMode := vonNeumannEntropy (partialTraceLeft (partialTraceRight rho))
  earlyLate := vonNeumannEntropy (partialTraceRight rho)
  lateInterior := vonNeumannEntropy (lateInterior rho)
  earlyLateInterior := vonNeumannEntropy rho

theorem lateInterior_isDensity
    {A : Type uEarly} {B : Type uLate} {C : Type uInterior}
    [Fintype A] [Fintype B] [Fintype C]
    {rho : Operator ((A × B) × C)} (density : IsDensity rho) :
    IsDensity (lateInterior rho) :=
  partialTraceRight_preserves_density
    (reindex_preserves_density (earlyToSpectator A B C) density)

theorem late_mode_entropy_is_nonnegative
    {A : Type uEarly} {B : Type uLate} {C : Type uInterior}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (rho : Operator ((A × B) × C)) (density : IsDensity rho) :
    (readout rho).LateModeEntropyIsNonnegative :=
  vonNeumannEntropy_nonnegative _
    (partialTraceLeft_preserves_density (partialTraceRight_preserves_density density))

/-- An external mathematical theorem about a pure reduced density operator. -/
def PureMarginalEntropyFactorizationTheorem
    (A : Type uEarly) (B : Type uLate) (C : Type uInterior)
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] : Prop :=
  ∀ rho : Operator ((A × B) × C), IsDensity rho -> IsPure (lateInterior rho) ->
    vonNeumannEntropy rho =
      vonNeumannEntropy (partialTraceRight (partialTraceRight rho))

/-- Strong subadditivity is imported as an exact matrix-entropy theorem. -/
def StrongSubadditivityTheorem
    (A : Type uEarly) (B : Type uLate) (C : Type uInterior)
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] : Prop :=
  ∀ rho : Operator ((A × B) × C), IsDensity rho ->
    (readout rho).StrongSubadditivity

theorem actual_density_matrix_realizes_source_entropy_conflict
    {A : Type uEarly} {B : Type uLate} {C : Type uInterior}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (rho : Operator ((A × B) × C)) (density : IsDensity rho)
    (decrease : (readout rho).DecreasesAfterEmission)
    (purePair : IsPure (lateInterior rho))
    (factorization : PureMarginalEntropyFactorizationTheorem A B C)
    (subadditivity : StrongSubadditivityTheorem A B C) : False := by
  exact (readout rho).strong_subadditivity_conflict decrease
    (pure_vonNeumannEntropy_zero _ purePair)
    (factorization rho density purePair)
    (late_mode_entropy_is_nonnegative rho density)
    (subadditivity rho density)

theorem lateInterior_of_product
    {A : Type uEarly} {B : Type uLate} {C : Type uInterior}
    [Fintype A] (pair : Operator (A × B)) (interior : Operator C) :
    lateInterior (pair ⊗ₖ interior) = partialTraceLeft pair ⊗ₖ interior := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp [lateInterior, partialTraceRight, partialTraceLeft, earlyToSpectator,
    Matrix.reindex_apply, ← Finset.sum_mul]

theorem earlyLate_of_rotated_product
    {A : Type uEarly} {B : Type uLate} {C : Type uInterior}
    [Fintype C] (pair : Operator (B × C)) (early : Operator A) :
    partialTraceRight (Matrix.reindex (earlyToSpectator A B C).symm
      (earlyToSpectator A B C).symm (pair ⊗ₖ early)) =
        early ⊗ₖ partialTraceRight pair := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [partialTraceRight, earlyToSpectator, Matrix.reindex_apply,
    ← Finset.mul_sum, mul_comm]

theorem lateInterior_of_rotated_product
    {A : Type uEarly} {B : Type uLate} {C : Type uInterior}
    [Fintype A] (pair : Operator (B × C)) (early : Operator A) :
    lateInterior (Matrix.reindex (earlyToSpectator A B C).symm
      (earlyToSpectator A B C).symm (pair ⊗ₖ early)) =
        Matrix.trace early • pair := by
  have cancellation : Matrix.reindex (earlyToSpectator A B C)
      (earlyToSpectator A B C)
      (Matrix.reindex (earlyToSpectator A B C).symm
        (earlyToSpectator A B C).symm (pair ⊗ₖ early)) = pair ⊗ₖ early := by
    ext ⟨⟨b, c⟩, a⟩ ⟨⟨b', c'⟩, a'⟩
    rfl
  rw [lateInterior, cancellation, partialTraceRight_product]

abbrev ThreeQubitBasis := PairBasis × QubitBasis

/-- A finite pure `BC` pair with an independent pure early subsystem. -/
def smoothPairState : Operator ThreeQubitBasis :=
  Matrix.reindex (earlyToSpectator QubitBasis QubitBasis QubitBasis).symm
    (earlyToSpectator QubitBasis QubitBasis QubitBasis).symm
    (bellPair ⊗ₖ zeroState)

/-- A finite pure `AB` pair with an independent pure interior subsystem. -/
def pagePurifiedState : Operator ThreeQubitBasis := bellPair ⊗ₖ zeroState

theorem smoothPairState_isPure : IsPure smoothPairState :=
  reindex_preserves_purity _ (product_isPure bellPair_isPure zeroState_isPure)

theorem pagePurifiedState_isPure : IsPure pagePurifiedState :=
  product_isPure bellPair_isPure zeroState_isPure

theorem smoothPairState_reductions :
    partialTraceRight smoothPairState = zeroState ⊗ₖ maximallyMixedQubit /\
      lateInterior smoothPairState = bellPair := by
  constructor
  · rw [smoothPairState, earlyLate_of_rotated_product, bellPair_marginals.1]
  · rw [smoothPairState, lateInterior_of_rotated_product,
      zeroState_isDensity.2, one_smul]

theorem pagePurifiedState_reductions :
    partialTraceRight pagePurifiedState = bellPair /\
      lateInterior pagePurifiedState = maximallyMixedQubit ⊗ₖ zeroState := by
  constructor
  · rw [pagePurifiedState, partialTraceRight_product, zeroState_isDensity.2, one_smul]
  · rw [pagePurifiedState, lateInterior_of_product, bellPair_marginals.2]

theorem smoothPairState_entropy_values :
    readout smoothPairState =
      { early := 0, lateMode := Real.log 2, earlyLate := Real.log 2,
        lateInterior := 0, earlyLateInterior := 0 } := by
  simp [readout, smoothPairState_reductions.1, smoothPairState_reductions.2,
    partialTraceRight_product, partialTraceLeft_product,
    maximallyMixedQubit_isDensity.2, zeroState_isDensity.2,
    pure_vonNeumannEntropy_zero _ zeroState_isPure,
    pure_vonNeumannEntropy_zero _ bellPair_isPure,
    pure_vonNeumannEntropy_zero _ smoothPairState_isPure,
    maximallyMixedQubit_entropy, zeroState_tensor_maximallyMixed_entropy]

theorem pagePurifiedState_entropy_values :
    readout pagePurifiedState =
      { early := Real.log 2, lateMode := Real.log 2, earlyLate := 0,
        lateInterior := Real.log 2, earlyLateInterior := 0 } := by
  simp [readout, pagePurifiedState_reductions.1, pagePurifiedState_reductions.2,
    bellPair_marginals.1, bellPair_marginals.2,
    pure_vonNeumannEntropy_zero _ bellPair_isPure,
    pure_vonNeumannEntropy_zero _ pagePurifiedState_isPure,
    maximallyMixedQubit_entropy, maximallyMixed_tensor_zeroState_entropy]

theorem smooth_pair_preserves_thermality_and_ssa_but_not_page_decrease :
    IsPure smoothPairState /\ IsPure (lateInterior smoothPairState) /\
      ¬Separable (lateInterior smoothPairState) /\
        (readout smoothPairState).LateModeIsThermal /\
          (readout smoothPairState).StrongSubadditivity /\
            ¬(readout smoothPairState).DecreasesAfterEmission := by
  rw [smoothPairState_reductions.2, smoothPairState_entropy_values]
  have positive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨smoothPairState_isPure, bellPair_isPure, bellPair_not_separable,
    positive, by simp [EntropyData.StrongSubadditivity],
    by simpa [EntropyData.DecreasesAfterEmission] using not_lt_of_ge positive.le⟩

theorem page_decrease_preserves_ssa_but_not_no_drama_pair_purity :
    IsPure pagePurifiedState /\
      (readout pagePurifiedState).DecreasesAfterEmission /\
        (readout pagePurifiedState).StrongSubadditivity /\
          Separable (lateInterior pagePurifiedState) /\
            ¬(readout pagePurifiedState).InteriorPairIsPure := by
  rw [pagePurifiedState_entropy_values, pagePurifiedState_reductions.2]
  have positive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨pagePurifiedState_isPure, positive,
    by simp [EntropyData.StrongSubadditivity],
    product_separable maximallyMixedQubit_isDensity zeroState_isDensity,
    by simpa [EntropyData.InteriorPairIsPure] using ne_of_gt positive⟩

/-- The finite control is an actual realization, not a model of the full black hole. -/
theorem smooth_pair_realizes_shared_matrix_entanglement :
    (pptContext (bellPair ⊗ₖ zeroState) singletVector).EstablishedBipartiteEntanglementAt
      (pptContext (bellPair ⊗ₖ zeroState) singletVector).selectedModel := by
  apply positive_matrix_witness_establishes_shared_entanglement
  · exact product_isDensity bellPair_isDensity zeroState_isDensity
  · rw [partialTraceRight_product, zeroState_isDensity.2, one_smul,
      bellPair_has_positive_pptWitness]
    norm_num

end

end FiniteEntropy

end PhysicsLogic.Papers.AMPS2012
