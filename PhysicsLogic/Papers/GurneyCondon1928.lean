import PhysicsLogic.Framework.FiniteBarrierMetastableDecay
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Gurney-Condon 1928

This module parses the logic of Ronald W. Gurney and Edward U. Condon,
*Wave Mechanics and Radioactive Disintegration*, Nature 122, 439 (1928).

The paper's wavefunction-overlap and rate claims remain explicit
proposition-valued inputs. Lean checks their consequences while preserving
the conditional wording of the Geiger-Nuttall comparison, the separate
scattering consistency argument, and the status of field emission as an
analogy rather than the nuclear derivation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GurneyCondon1928

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.ProbabilityRoles

universe u

structure GurneyCondonTypes where
  Description : Type u
  System : Type u
  State : Type u
  Channel : Type u
  Barrier : Type u
  Potential : Type u
  Energy : Type u
  Wave : Type u
  Rate : Type u
  Experiment : Type u
  Analogy : Type u
  Regime : Type u

abbrev BarrierWavePair (T : GurneyCondonTypes) :=
  T.Wave × T.Wave

/--
Value-level readout for the Nature letter's selected interior/exterior wave
pair. The paper does not print an overlap integral or numerical decay law, so
the readout retains only what it states: positive energy, overlap small
relative to an explicit selected scale, and a strictly interior escape-chance
value representing the probability/rate language.
-/
structure WaveOverlapChanceReadout (T : GurneyCondonTypes) where
  system : T.System
  interiorState : T.State
  exteriorChannel : T.Channel
  barrier : T.Barrier
  energy : T.Energy
  interiorWave : T.Wave
  exteriorWave : T.Wave
  decayRate : T.Rate
  regime : T.Regime
  energyValue : Real
  overlapValue : Real
  overlapSmallnessScaleValue : Real
  decayRateValue : Real
  observationDurationValue : Real
  escapeChanceValue : Real

namespace WaveOverlapChanceReadout

variable {T : GurneyCondonTypes}

def ValueDomainAt (readout : WaveOverlapChanceReadout T) : Prop :=
  0 < readout.energyValue /\
    0 < readout.overlapSmallnessScaleValue /\
      readout.overlapSmallnessScaleValue < 1 /\
        0 < readout.decayRateValue /\
          0 < readout.observationDurationValue

/--
The source's "small but finite" overlap is a strict positive value below an
explicit selected comparison scale. No arbitrary numerical threshold is
silently chosen by the library.
-/
def SmallFiniteOverlapAt (readout : WaveOverlapChanceReadout T) : Prop :=
  0 < readout.overlapValue /\
    readout.overlapValue < readout.overlapSmallnessScaleValue

/--
The source calls escape a small but finite probability. The selected chance
value is therefore strictly between zero and one, without identifying it with
an unprinted tunneling formula.
-/
def SmallFiniteEscapeChanceAt
    (readout : WaveOverlapChanceReadout T) : Prop :=
  0 < readout.escapeChanceValue /\
    readout.escapeChanceValue < 1

def SourceValueAt (readout : WaveOverlapChanceReadout T) : Prop :=
  readout.ValueDomainAt /\
    readout.SmallFiniteOverlapAt /\
      readout.SmallFiniteEscapeChanceAt

theorem source_value_exposes_positive_overlap_and_escape_chance
    (readout : WaveOverlapChanceReadout T)
    (sourceValue : readout.SourceValueAt) :
    0 < readout.overlapValue /\
      0 < readout.escapeChanceValue :=
  ⟨sourceValue.2.1.1, sourceValue.2.2.1⟩

namespace Countermodels

def formulaTestTypes : GurneyCondonTypes where
  Description := Unit
  System := Unit
  State := Unit
  Channel := Unit
  Barrier := Unit
  Potential := Unit
  Energy := Unit
  Wave := Unit
  Rate := Unit
  Experiment := Unit
  Analogy := Unit
  Regime := Unit

noncomputable def testReadout
    (energyValue overlapValue escapeChanceValue : Real) :
    WaveOverlapChanceReadout formulaTestTypes where
  system := ()
  interiorState := ()
  exteriorChannel := ()
  barrier := ()
  energy := ()
  interiorWave := ()
  exteriorWave := ()
  decayRate := ()
  regime := ()
  energyValue := energyValue
  overlapValue := overlapValue
  overlapSmallnessScaleValue := 1 / 2
  decayRateValue := energyValue
  observationDurationValue := 1
  escapeChanceValue := escapeChanceValue

noncomputable def wrongNamedWaveOverlapReadout :
    WaveOverlapChanceReadout formulaTestTypes :=
  testReadout 1 0 0

def NamedWaveOverlapOutputAt
    (readout : WaveOverlapChanceReadout formulaTestTypes) : Prop :=
  readout.ValueDomainAt

/--
A named overlap-decay output does not supply the letter's small-finite
overlap and escape-chance inequalities.
-/
theorem named_overlap_output_does_not_supply_small_finite_source_values :
    NamedWaveOverlapOutputAt wrongNamedWaveOverlapReadout /\
      Not wrongNamedWaveOverlapReadout.SourceValueAt := by
  constructor
  · norm_num [NamedWaveOverlapOutputAt, wrongNamedWaveOverlapReadout,
      testReadout, ValueDomainAt]
  · intro sourceValue
    have overlap := sourceValue.2.1.1
    norm_num [wrongNamedWaveOverlapReadout, testReadout,
      SmallFiniteOverlapAt] at overlap

noncomputable def finiteEscapeChanceWithoutPositiveObservationDuration :
    WaveOverlapChanceReadout formulaTestTypes :=
  { testReadout 1 (1 / 4) (1 / 4) with observationDurationValue := 0 }

theorem finite_escape_chance_does_not_supply_a_positive_observation_duration :
    finiteEscapeChanceWithoutPositiveObservationDuration.SmallFiniteEscapeChanceAt ∧
      ¬finiteEscapeChanceWithoutPositiveObservationDuration.ValueDomainAt := by
  norm_num [finiteEscapeChanceWithoutPositiveObservationDuration, testReadout,
    SmallFiniteEscapeChanceAt, ValueDomainAt]

end Countermodels

end WaveOverlapChanceReadout

/--
Value-level readout for the letter's conditional comparison. The original
source gives strict higher-energy, greater-overlap, and faster-rate orderings
under similar potential curves, but no logarithmic law.
-/
structure ConditionalEnergyRateOrderingReadout (T : GurneyCondonTypes) where
  lowerReadout : WaveOverlapChanceReadout T
  higherReadout : WaveOverlapChanceReadout T
  comparisonRegime : T.Regime

namespace ConditionalEnergyRateOrderingReadout

variable {T : GurneyCondonTypes}

def HigherEnergyGreaterOverlapAndRateAt
    (readout : ConditionalEnergyRateOrderingReadout T) : Prop :=
  readout.lowerReadout.energyValue < readout.higherReadout.energyValue /\
    readout.lowerReadout.overlapValue <
        readout.higherReadout.overlapValue /\
      readout.lowerReadout.decayRateValue <
          readout.higherReadout.decayRateValue /\
        readout.lowerReadout.observationDurationValue =
            readout.higherReadout.observationDurationValue /\
          readout.lowerReadout.escapeChanceValue <
            readout.higherReadout.escapeChanceValue

theorem ordering_exposes_energy_overlap_and_rate_inequalities
    (readout : ConditionalEnergyRateOrderingReadout T)
    (ordering : readout.HigherEnergyGreaterOverlapAndRateAt) :
    readout.lowerReadout.energyValue < readout.higherReadout.energyValue /\
      readout.lowerReadout.overlapValue <
          readout.higherReadout.overlapValue /\
        readout.lowerReadout.decayRateValue <
            readout.higherReadout.decayRateValue /\
          readout.lowerReadout.observationDurationValue =
              readout.higherReadout.observationDurationValue /\
            readout.lowerReadout.escapeChanceValue <
              readout.higherReadout.escapeChanceValue :=
  ordering

namespace Countermodels

open WaveOverlapChanceReadout.Countermodels

noncomputable def wrongNamedConditionalOrderingReadout :
    ConditionalEnergyRateOrderingReadout formulaTestTypes where
  lowerReadout := testReadout 1 (1 / 4) (1 / 4)
  higherReadout := testReadout 2 (1 / 8) (1 / 8)
  comparisonRegime := ()

def NamedConditionalEnergyRateComparisonAt
    (readout : ConditionalEnergyRateOrderingReadout formulaTestTypes) :
    Prop :=
  readout.lowerReadout.SourceValueAt /\
    readout.higherReadout.SourceValueAt /\
      readout.lowerReadout.energyValue < readout.higherReadout.energyValue

/--
A named energy-rate comparison does not supply the source's strict
energy-overlap-rate ordering.
-/
theorem named_comparison_does_not_supply_value_ordering :
    NamedConditionalEnergyRateComparisonAt
        wrongNamedConditionalOrderingReadout /\
      Not
        (HigherEnergyGreaterOverlapAndRateAt
          wrongNamedConditionalOrderingReadout) := by
  constructor
  · norm_num [NamedConditionalEnergyRateComparisonAt,
      wrongNamedConditionalOrderingReadout,
      WaveOverlapChanceReadout.Countermodels.testReadout,
      WaveOverlapChanceReadout.SourceValueAt,
      WaveOverlapChanceReadout.ValueDomainAt,
      WaveOverlapChanceReadout.SmallFiniteOverlapAt,
      WaveOverlapChanceReadout.SmallFiniteEscapeChanceAt]
  · intro ordering
    have overlap := ordering.2.1
    norm_num [wrongNamedConditionalOrderingReadout,
      WaveOverlapChanceReadout.Countermodels.testReadout,
      HigherEnergyGreaterOverlapAndRateAt] at overlap

end Countermodels

end ConditionalEnergyRateOrderingReadout

/-- The original letter's numerical alpha example and exterior Coulomb-turning picture. -/
structure NatureAlphaIllustrationReadout where
  emittedAlphaEnergyMillionVoltValue : Real
  uraniumAlphaRangeCentimeterValue : Real
  incidentAlphaEnergyMillionVoltValue : Real
  exteriorCoulombScaleValue : Real
  nuclearRadiusValue : Real
  exteriorTurningRadiusValue : Real
  exteriorBarrierHeightValue : Real
  inverseSquareForceAtTurningPointValue : Real

namespace NatureAlphaIllustrationReadout

def RetainsPrintedAlphaEnergyRangeAndExteriorTurningPoint
    (readout : NatureAlphaIllustrationReadout) : Prop :=
  readout.emittedAlphaEnergyMillionVoltValue = 4 /\
    readout.uraniumAlphaRangeCentimeterValue = 27 / 10 /\
      0 < readout.nuclearRadiusValue /\
        readout.nuclearRadiusValue < readout.exteriorTurningRadiusValue /\
          readout.emittedAlphaEnergyMillionVoltValue <
              readout.incidentAlphaEnergyMillionVoltValue /\
            readout.incidentAlphaEnergyMillionVoltValue <
                readout.exteriorBarrierHeightValue /\
              readout.exteriorBarrierHeightValue =
                  readout.exteriorCoulombScaleValue /
                    readout.nuclearRadiusValue /\
                readout.incidentAlphaEnergyMillionVoltValue =
                    readout.exteriorCoulombScaleValue /
                      readout.exteriorTurningRadiusValue /\
                  readout.inverseSquareForceAtTurningPointValue =
                    readout.exteriorCoulombScaleValue /
                      readout.exteriorTurningRadiusValue ^ 2

noncomputable def physicalNatureAlphaAndUraniumScattering :
    NatureAlphaIllustrationReadout where
  emittedAlphaEnergyMillionVoltValue := 4
  uraniumAlphaRangeCentimeterValue := 27 / 10
  incidentAlphaEnergyMillionVoltValue := 5
  exteriorCoulombScaleValue := 10
  nuclearRadiusValue := 1
  exteriorTurningRadiusValue := 2
  exteriorBarrierHeightValue := 10
  inverseSquareForceAtTurningPointValue := 5 / 2

theorem original_four_million_volt_alpha_turns_outside_the_uranium_nuclear_region :
    physicalNatureAlphaAndUraniumScattering
      |>.RetainsPrintedAlphaEnergyRangeAndExteriorTurningPoint := by
  norm_num [RetainsPrintedAlphaEnergyRangeAndExteriorTurningPoint,
    physicalNatureAlphaAndUraniumScattering]
  rfl

end NatureAlphaIllustrationReadout

/-- The two paper-local interior/exterior wave-overlap derivations. -/
inductive GurneyCondonFiniteBarrierDecayDerivation where
  | lowerInteriorExteriorWaveOverlap
  | higherInteriorExteriorWaveOverlap
deriving DecidableEq, Repr

inductive GurneyCondonTheory where
  | waveMechanicalRadioactivity
deriving DecidableEq, Repr

inductive GurneyCondonWorld where
  | radioactiveNuclei
deriving DecidableEq, Repr

/-- Paper-local physical vocabulary for the Nature letter. -/
structure RadioactiveDisintegrationFramework (T : GurneyCondonTypes) where
  nuclearDescription : T.Description
  lowerSystem : T.System
  higherSystem : T.System
  lowerInteriorState : T.State
  higherInteriorState : T.State
  lowerExteriorChannel : T.Channel
  higherExteriorChannel : T.Channel
  lowerBarrier : T.Barrier
  higherBarrier : T.Barrier
  lowerPotential : T.Potential
  higherPotential : T.Potential
  lowerEnergy : T.Energy
  higherEnergy : T.Energy
  lowerInteriorWave : T.Wave
  lowerExteriorWave : T.Wave
  higherInteriorWave : T.Wave
  higherExteriorWave : T.Wave
  lowerDecayRate : T.Rate
  higherDecayRate : T.Rate
  uraniumScatteringExperiment : T.Experiment
  fieldEmissionAnalogy : T.Analogy
  nuclearRegime : T.Regime
  comparisonRegime : T.Regime
  scatteringRegime : T.Regime
  selectedNatureAlphaIllustration : NatureAlphaIllustrationReadout
  natureAlphaIllustrationRepresentsAt :
    NatureAlphaIllustrationReadout -> T.Experiment -> T.System ->
      T.Energy -> T.Regime -> Prop

  lowerWaveOverlapChanceReadout : WaveOverlapChanceReadout T
  higherWaveOverlapChanceReadout : WaveOverlapChanceReadout T
  lowerDecayTimeRecordLaw : DecayTimeRecordLaw Real
  higherDecayTimeRecordLaw : DecayTimeRecordLaw Real
  conditionalEnergyRateOrderingReadout :
    ConditionalEnergyRateOrderingReadout T
  energyValueRepresentsAt : Real -> T.Energy -> Prop
  overlapValueRepresentsAt :
    Real -> T.Wave -> T.Wave -> T.Barrier -> T.Regime -> Prop
  overlapSmallnessScaleRepresentsAt :
    Real -> T.Barrier -> T.Regime -> Prop
  escapeChanceValueRepresentsProbabilityAndRateAt :
    Real -> T.Wave -> T.Wave -> T.Rate -> T.System -> T.Regime -> Prop
  exponentialSurvivalReadoutRepresentsAt :
    ExponentialMetastableSurvivalReadout -> T.System -> T.Rate ->
      T.Regime -> Prop

  descriptionValidAt : T.Description → T.Regime → Prop
  exponentialDecayTimeHistoryIndependentAt :
    T.System → T.Regime → Prop
  disintegrationChanceGovernedAt : T.System → T.Regime → Prop
  priorSpecialInstabilityPostulateRequiredAt :
    T.System → T.Regime → Prop
  waveLengthRelevantAtNuclearScaleAt :
    T.System → T.Regime → Prop

  attractiveInteriorOrbitAt :
    T.Potential → T.System → T.State → T.Regime → Prop
  exteriorCoulombMotionAt :
    T.Potential → T.System → T.Channel → T.Regime → Prop
  finitePotentialBarrierSeparatesAt :
    T.Barrier → T.State → T.Channel → T.System → T.Regime → Prop
  selectedEnergyBelowBarrierAt :
    T.Energy → T.Barrier → T.System → T.Regime → Prop
  classicalMotionConfinedToInteriorAt :
    T.System → T.State → T.Channel → T.Barrier → T.Energy →
      T.Regime → Prop

  interiorWaveDecaysExponentiallyUnderBarrierAt :
    T.Wave → T.State → T.Barrier → T.Energy → T.Regime → Prop
  exteriorWaveDecaysExponentiallyUnderBarrierAt :
    T.Wave → T.Channel → T.Barrier → T.Energy → T.Regime → Prop
  interiorExteriorWavefunctionsOverlapAt :
    T.Wave → T.Wave → T.Barrier → T.Energy → T.Regime → Prop
  overlapIsSmallButFiniteAt :
    T.Wave → T.Wave → T.Barrier → T.Regime → Prop
  positiveEscapeProbabilityFromOverlapAt :
    T.Wave → T.Wave → T.System → T.State → T.Channel → T.Barrier →
      T.Energy → T.Regime → Prop
  decayRateObtainedFromOverlapAt :
    T.Rate → T.Wave → T.Wave → T.System → T.State → T.Channel →
      T.Barrier → T.Energy → T.Regime → Prop
  positiveDecayRateAt : T.Rate → T.System → T.Regime → Prop
  spontaneousChanceGovernedEscapeAt :
    T.System → T.Rate → T.Regime → Prop

  rateSensitiveToOverlapAt :
    T.Rate → T.Wave → T.Wave → T.Regime → Prop
  overlapSensitiveToBarrierHeightAt :
    T.Wave → T.Wave → T.Barrier → T.Regime → Prop
  broadLifetimeRangeExplainedAt :
    T.Rate → T.Rate → T.Regime → Prop
  potentialProfilesComparableAt :
    T.System → T.Barrier → T.System → T.Barrier → T.Regime → Prop
  higherAlphaEnergyThan : T.Energy → T.Energy → Prop
  higherEnergyGivesGreaterOverlapAt :
    T.Wave → T.Wave → T.System → T.Barrier → T.Energy →
      T.Wave → T.Wave → T.System → T.Barrier → T.Energy →
        T.Regime → Prop
  fasterDecayRateThanAt : T.Rate → T.Rate → T.Regime → Prop
  qualitativeGeigerNuttallTrendAt :
    T.System → T.Energy → T.Rate → T.System → T.Energy → T.Rate →
      T.Regime → Prop

  incidentAlphaEnergyInsufficientForNuclearRegionAt :
    T.Experiment → T.System → T.Energy → T.Regime → Prop
  incidentAlphaClimbsCoulombHillAndReturnsAt :
    T.Experiment → T.Potential → T.Regime → Prop
  incidentAlphaDoesNotReachNuclearParticlesAt :
    T.Experiment → T.System → T.Regime → Prop
  inverseSquareScatteringConsistencyAt :
    T.Experiment → T.System → T.Regime → Prop

  fieldEmissionUsesAnalogousFiniteBarrierEscapeAt :
    T.Analogy → T.Regime → Prop
  alphaSlipsAwayInterpretationAt :
    T.System → T.Regime → Prop
  explosiveEjectionRequiredAt : T.System → Prop

  theoryUsesSelectedDecayComparisonAt :
    GurneyCondonTheory →
      T.System → T.State → T.Channel → T.Barrier → T.Energy →
        T.Wave → T.Wave → T.Rate →
          T.System → T.State → T.Channel → T.Barrier → T.Energy →
            T.Wave → T.Wave → T.Rate → T.Regime → Prop
  selectedDecayComparisonRepresentsWorldAt :
    T.System → T.State → T.Channel → T.Barrier → T.Energy →
      T.Wave → T.Wave → T.Rate →
        T.System → T.State → T.Channel → T.Barrier → T.Energy →
          T.Wave → T.Wave → T.Rate → T.Regime →
            GurneyCondonWorld → Prop
  theoryAcceptsSharedClaimAt :
    GurneyCondonTheory →
      T.System → T.State → T.Channel → T.Barrier → T.Energy →
        T.Wave → T.Wave → T.Rate →
          T.System → T.State → T.Channel → T.Barrier → T.Energy →
            T.Wave → T.Wave → T.Rate → T.Regime →
              FiniteBarrierMetastableDecayClaim → Prop
  worldRealizesSharedClaimAt :
    GurneyCondonWorld →
      T.System → T.State → T.Channel → T.Barrier → T.Energy →
        T.Wave → T.Wave → T.Rate →
          T.System → T.State → T.Channel → T.Barrier → T.Energy →
            T.Wave → T.Wave → T.Rate → T.Regime →
              FiniteBarrierMetastableDecayClaim → Prop

namespace RadioactiveDisintegrationFramework

variable {T : GurneyCondonTypes}

noncomputable def lowerExponentialSurvivalReadout
    (framework : RadioactiveDisintegrationFramework T) : ExponentialMetastableSurvivalReadout :=
  framework.lowerDecayTimeRecordLaw.toSurvivalReadout framework.lowerWaveOverlapChanceReadout.decayRateValue

noncomputable def higherExponentialSurvivalReadout
    (framework : RadioactiveDisintegrationFramework T) : ExponentialMetastableSurvivalReadout :=
  framework.higherDecayTimeRecordLaw.toSurvivalReadout framework.higherWaveOverlapChanceReadout.decayRateValue

def lowerSelection (framework : RadioactiveDisintegrationFramework T) :
    BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
        T.Rate T.Regime :=
  ⟨framework.lowerSystem, framework.lowerInteriorState,
    framework.lowerExteriorChannel, framework.lowerBarrier,
    framework.lowerEnergy,
    (framework.lowerInteriorWave, framework.lowerExteriorWave),
    framework.lowerDecayRate,
    framework.comparisonRegime⟩

def higherSelection (framework : RadioactiveDisintegrationFramework T) :
    BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
        T.Rate T.Regime :=
  ⟨framework.higherSystem, framework.higherInteriorState,
    framework.higherExteriorChannel, framework.higherBarrier,
    framework.higherEnergy,
    (framework.higherInteriorWave, framework.higherExteriorWave),
    framework.higherDecayRate,
    framework.comparisonRegime⟩

/--
The source-local real readout is attached to one selected system, state,
channel, barrier, energy, interior/exterior wave pair, rate, and regime. This
prevents unrelated inequalities from counting as Gurney and Condon's overlap
logic.
-/
def WaveOverlapChanceReadoutRepresentsSelectionAt
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (readout : WaveOverlapChanceReadout T) : Prop :=
  readout.system = selection.system ∧
    readout.interiorState = selection.interiorState ∧
      readout.exteriorChannel = selection.exteriorChannel ∧
        readout.barrier = selection.barrier ∧
          readout.energy = selection.energy ∧
            readout.interiorWave = selection.waveConfiguration.1 ∧
              readout.exteriorWave = selection.waveConfiguration.2 ∧
                readout.decayRate = selection.decayRate ∧
                  readout.regime = selection.regime ∧
                    framework.energyValueRepresentsAt
                      readout.energyValue selection.energy ∧
                      framework.overlapValueRepresentsAt
                        readout.overlapValue selection.waveConfiguration.1
                          selection.waveConfiguration.2 selection.barrier
                            selection.regime ∧
                        framework.overlapSmallnessScaleRepresentsAt
                          readout.overlapSmallnessScaleValue
                            selection.barrier selection.regime ∧
                          framework.escapeChanceValueRepresentsProbabilityAndRateAt
                            readout.escapeChanceValue
                              selection.waveConfiguration.1
                                selection.waveConfiguration.2
                                  selection.decayRate selection.system
                                    selection.regime

def LowerWaveOverlapChanceFormulaPackageAt
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.WaveOverlapChanceReadoutRepresentsSelectionAt
      framework.lowerSelection framework.lowerWaveOverlapChanceReadout ∧
    framework.lowerWaveOverlapChanceReadout.SourceValueAt ∧
      framework.lowerExponentialSurvivalReadout.decayRateValue =
          framework.lowerWaveOverlapChanceReadout.decayRateValue ∧
        framework.lowerWaveOverlapChanceReadout.escapeChanceValue =
          framework.lowerExponentialSurvivalReadout.conditionalEscapeProbabilityAt
            0 framework.lowerWaveOverlapChanceReadout.observationDurationValue

def HigherWaveOverlapChanceFormulaPackageAt
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.WaveOverlapChanceReadoutRepresentsSelectionAt
      framework.higherSelection framework.higherWaveOverlapChanceReadout ∧
    framework.higherWaveOverlapChanceReadout.SourceValueAt ∧
      framework.higherExponentialSurvivalReadout.decayRateValue =
          framework.higherWaveOverlapChanceReadout.decayRateValue ∧
        framework.higherWaveOverlapChanceReadout.escapeChanceValue =
          framework.higherExponentialSurvivalReadout.conditionalEscapeProbabilityAt
            0 framework.higherWaveOverlapChanceReadout.observationDurationValue

def SelectedWaveOverlapChanceFormulaPackageAt
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime) : Prop :=
  (selection = framework.lowerSelection ∧
      framework.LowerWaveOverlapChanceFormulaPackageAt) ∨
    (selection = framework.higherSelection ∧
      framework.HigherWaveOverlapChanceFormulaPackageAt)

/--
The conditional comparison readout is tied to the two selected source-local
wave/chance readouts and the comparison regime before its strict inequalities
can count as the paper's energy-rate trend.
-/
def ConditionalEnergyRateOrderingReadoutRepresentsSelectedPhysicsAt
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.conditionalEnergyRateOrderingReadout.lowerReadout =
      framework.lowerWaveOverlapChanceReadout ∧
    framework.conditionalEnergyRateOrderingReadout.higherReadout =
        framework.higherWaveOverlapChanceReadout ∧
      framework.conditionalEnergyRateOrderingReadout.comparisonRegime =
        framework.comparisonRegime

def ConditionalEnergyRateOrderingFormulaPackageAt
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.ConditionalEnergyRateOrderingReadoutRepresentsSelectedPhysicsAt ∧
    ConditionalEnergyRateOrderingReadout.HigherEnergyGreaterOverlapAndRateAt
      framework.conditionalEnergyRateOrderingReadout

/-- The first paragraph's exponential history-independent decay is attached
to the actual selected nucleus and rate, not to an unrelated probability. -/
def SelectedExponentialSurvivalLawAt
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime) : Prop :=
  (selection = framework.lowerSelection ∧
      framework.exponentialSurvivalReadoutRepresentsAt
          framework.lowerExponentialSurvivalReadout
            selection.system selection.decayRate selection.regime ∧
        framework.lowerExponentialSurvivalReadout.ExponentialMemorylessDecayAt) ∨
    (selection = framework.higherSelection ∧
      framework.exponentialSurvivalReadoutRepresentsAt
          framework.higherExponentialSurvivalReadout
            selection.system selection.decayRate selection.regime ∧
        framework.higherExponentialSurvivalReadout.ExponentialMemorylessDecayAt)

/-- The record law and rate belong to the same selected nuclear decay.
The physical representation relation is retained separately from statistics. -/
def SelectedRecordLawAt
    (framework : RadioactiveDisintegrationFramework T)
    (selection : BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T) T.Rate T.Regime)
    (records : DecayTimeRecordLaw Real) (rate : Real) : Prop :=
  ((selection = framework.lowerSelection ∧ records = framework.lowerDecayTimeRecordLaw ∧
      rate = framework.lowerWaveOverlapChanceReadout.decayRateValue) ∨
    (selection = framework.higherSelection ∧ records = framework.higherDecayTimeRecordLaw ∧
      rate = framework.higherWaveOverlapChanceReadout.decayRateValue)) ∧
    framework.exponentialSurvivalReadoutRepresentsAt
      (records.toSurvivalReadout rate) selection.system selection.decayRate selection.regime

/-- Nature p. 439, first paragraph: the observed exponential law is an input
about actual decay-time events. Conditional future probabilities are derived,
not independently assigned functions. This does not assert arbitrary-history
independence under interventions or identify probability with ontology. -/
def RecordedExponentialLawAt
    (framework : RadioactiveDisintegrationFramework T)
    (selection : BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T) T.Rate T.Regime)
    (records : DecayTimeRecordLaw Real) (rate : Real) : Prop :=
  framework.SelectedRecordLawAt selection records rate ∧
    records.NormalizedPositiveTimeLawAt ∧ records.PositiveExponentialTailAt rate

def SelectedRecordedExponentialLawAt
    (framework : RadioactiveDisintegrationFramework T)
    (selection : BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T) T.Rate T.Regime) : Prop :=
  ∃ records rate, framework.RecordedExponentialLawAt selection records rate

theorem recorded_exponential_law_derives_selected_survival
    (framework : RadioactiveDisintegrationFramework T)
    (selection : BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T) T.Rate T.Regime)
    (recorded : framework.SelectedRecordedExponentialLawAt selection) :
    framework.SelectedExponentialSurvivalLawAt selection := by
  rcases recorded with ⟨records, rate, ⟨⟨binding, represents⟩, normalized, tail⟩⟩
  have decay := records.positive_exponential_tail_realizes_actual_conditioning rate normalized tail
  rcases binding with lower | higher
  · rcases lower with ⟨selected, recordEquality, rateEquality⟩
    rw [recordEquality, rateEquality] at decay represents
    exact Or.inl ⟨selected, represents, decay⟩
  · rcases higher with ⟨selected, recordEquality, rateEquality⟩
    rw [recordEquality, rateEquality] at decay represents
    exact Or.inr ⟨selected, represents, decay⟩

theorem selected_recorded_law_exhibits_nonvacuous_decay_times
    (framework : RadioactiveDisintegrationFramework T)
    (selection : BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T) T.Rate T.Regime)
    (records : DecayTimeRecordLaw Real) (rate age elapsed : Real)
    (source : framework.RecordedExponentialLawAt selection records rate)
    (nonnegativeAge : 0 ≤ age) (positiveElapsed : 0 < elapsed) :
    records.NonvacuousExponentialDecayTimeAt rate age elapsed ∧
      framework.SelectedRecordLawAt selection records rate :=
  ⟨records.actual_exponential_records_exhibit_nonvacuous_future_decay rate age elapsed
    source.2.1 source.2.2 nonnegativeAge positiveElapsed, source.1⟩

/-- Retain the author's history-independence assessment separately from the
actual observed lifetime law, whose residual-life conditioning is derived. -/
def HistoryIndependentRadioactivityAt
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime) : Prop :=
  framework.exponentialDecayTimeHistoryIndependentAt
      selection.system selection.regime ∧
    framework.SelectedRecordedExponentialLawAt selection

def PotentialAndRadioactivitySetupAt
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (potential : T.Potential) : Prop :=
  framework.descriptionValidAt
      framework.nuclearDescription selection.regime ∧
    framework.HistoryIndependentRadioactivityAt selection ∧
      framework.disintegrationChanceGovernedAt
          selection.system selection.regime ∧
        framework.priorSpecialInstabilityPostulateRequiredAt
            selection.system selection.regime ∧
          framework.waveLengthRelevantAtNuclearScaleAt
              selection.system selection.regime ∧
            framework.attractiveInteriorOrbitAt
                potential selection.system selection.interiorState
                  selection.regime ∧
              framework.exteriorCoulombMotionAt
                  potential selection.system selection.exteriorChannel
                    selection.regime ∧
                framework.finitePotentialBarrierSeparatesAt
                    selection.barrier selection.interiorState
                      selection.exteriorChannel selection.system
                        selection.regime ∧
                  framework.selectedEnergyBelowBarrierAt
                      selection.energy selection.barrier selection.system
                        selection.regime ∧
                    framework.classicalMotionConfinedToInteriorAt
                      selection.system selection.interiorState
                        selection.exteriorChannel selection.barrier
                          selection.energy selection.regime

def WaveOverlapCalculationAt
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (potential : T.Potential) : Prop :=
  framework.PotentialAndRadioactivitySetupAt selection potential →
    framework.interiorWaveDecaysExponentiallyUnderBarrierAt
        selection.waveConfiguration.1 selection.interiorState selection.barrier
          selection.energy selection.regime ∧
      framework.exteriorWaveDecaysExponentiallyUnderBarrierAt
          selection.waveConfiguration.2 selection.exteriorChannel
            selection.barrier
            selection.energy selection.regime ∧
        framework.interiorExteriorWavefunctionsOverlapAt
            selection.waveConfiguration.1 selection.waveConfiguration.2
              selection.barrier
              selection.energy selection.regime ∧
          framework.overlapIsSmallButFiniteAt
              selection.waveConfiguration.1 selection.waveConfiguration.2
                selection.barrier
                selection.regime ∧
            framework.positiveEscapeProbabilityFromOverlapAt
                selection.waveConfiguration.1 selection.waveConfiguration.2
                  selection.system selection.interiorState
                    selection.exteriorChannel selection.barrier
                      selection.energy selection.regime ∧
              framework.decayRateObtainedFromOverlapAt
                  selection.decayRate selection.waveConfiguration.1
                    selection.waveConfiguration.2 selection.system
                      selection.interiorState selection.exteriorChannel
                        selection.barrier selection.energy selection.regime ∧
                framework.positiveDecayRateAt
                    selection.decayRate selection.system
                      selection.regime ∧
                  framework.spontaneousChanceGovernedEscapeAt
                    selection.system selection.decayRate selection.regime ∧
                    framework.SelectedWaveOverlapChanceFormulaPackageAt
                      selection

def EstablishedWaveOverlapDecayAt
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (potential : T.Potential) : Prop :=
  framework.PotentialAndRadioactivitySetupAt selection potential ∧
    framework.interiorWaveDecaysExponentiallyUnderBarrierAt
        selection.waveConfiguration.1 selection.interiorState
          selection.barrier
          selection.energy selection.regime ∧
      framework.exteriorWaveDecaysExponentiallyUnderBarrierAt
          selection.waveConfiguration.2 selection.exteriorChannel
            selection.barrier
            selection.energy selection.regime ∧
        framework.interiorExteriorWavefunctionsOverlapAt
            selection.waveConfiguration.1 selection.waveConfiguration.2
              selection.barrier
              selection.energy selection.regime ∧
          framework.overlapIsSmallButFiniteAt
              selection.waveConfiguration.1 selection.waveConfiguration.2
                selection.barrier
                selection.regime ∧
            framework.positiveEscapeProbabilityFromOverlapAt
                selection.waveConfiguration.1 selection.waveConfiguration.2
                  selection.system selection.interiorState
                    selection.exteriorChannel selection.barrier
                      selection.energy selection.regime ∧
              framework.decayRateObtainedFromOverlapAt
                  selection.decayRate selection.waveConfiguration.1
                    selection.waveConfiguration.2 selection.system
                      selection.interiorState selection.exteriorChannel
                        selection.barrier selection.energy
                          selection.regime ∧
                framework.positiveDecayRateAt
                    selection.decayRate selection.system
                      selection.regime ∧
                  framework.spontaneousChanceGovernedEscapeAt
                    selection.system selection.decayRate selection.regime ∧
                    framework.SelectedWaveOverlapChanceFormulaPackageAt
                      selection

theorem overlapping_interior_and_exterior_waves_establish_spontaneous_decay
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (potential : T.Potential)
    (setup :
      framework.PotentialAndRadioactivitySetupAt selection potential)
    (calculation :
      framework.WaveOverlapCalculationAt selection potential) :
    framework.EstablishedWaveOverlapDecayAt selection potential :=
  ⟨setup, calculation setup⟩

theorem established_overlap_decay_retains_selected_source_value_package
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (potential : T.Potential)
    (result :
      framework.EstablishedWaveOverlapDecayAt selection potential) :
    framework.SelectedWaveOverlapChanceFormulaPackageAt selection :=
  result.2.2.2.2.2.2.2.2.2

/-- The observed history-independent exponential law is a real selected
survival/conditioning contract retained by each completed nuclear decay. -/
theorem established_overlap_decay_retains_selected_exponential_survival_law
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (potential : T.Potential)
    (result :
      framework.EstablishedWaveOverlapDecayAt selection potential) :
    framework.SelectedExponentialSurvivalLawAt selection :=
  framework.recorded_exponential_law_derives_selected_survival selection result.1.2.1.2

/-- The completed source route consumes the selected record law, not merely
an unconnected claim that a positive rate has a lifetime interpretation. -/
theorem established_overlap_decay_has_actual_decay_time_records
    (framework : RadioactiveDisintegrationFramework T)
    (selection : BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T) T.Rate T.Regime)
    (potential : T.Potential)
    (result : framework.EstablishedWaveOverlapDecayAt selection potential)
    (age elapsed : Real) (nonnegativeAge : 0 ≤ age) (positiveElapsed : 0 < elapsed) :
    ∃ records rate, framework.SelectedRecordLawAt selection records rate ∧
      records.NonvacuousExponentialDecayTimeAt rate age elapsed := by
  rcases result.1.2.1.2 with ⟨records, rate, source⟩
  have actual := framework.selected_recorded_law_exhibits_nonvacuous_decay_times
    selection records rate age elapsed source nonnegativeAge positiveElapsed
  exact ⟨records, rate, actual.2, actual.1⟩

/-- Gurney and Condon's chance is a future-time probability, independent of
the atom's prior age and strictly between zero and one for positive duration. -/
theorem established_overlap_decay_exhibits_history_independent_escape_probability
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (potential : T.Potential)
    (result :
      framework.EstablishedWaveOverlapDecayAt selection potential) :
    ∃ readout : ExponentialMetastableSurvivalReadout,
      framework.exponentialSurvivalReadoutRepresentsAt
          readout selection.system selection.decayRate selection.regime ∧
        readout.HistoryIndependentConditionalSurvivalAt ∧
          readout.HistoryIndependentConditionalEscapeAt ∧
            ∀ age elapsed, 0 ≤ age -> 0 < elapsed ->
              0 < readout.conditionalEscapeProbabilityAt age elapsed ∧
                readout.conditionalEscapeProbabilityAt age elapsed < 1 := by
  rcases
      framework.established_overlap_decay_retains_selected_exponential_survival_law
        selection potential result with
    lower | higher
  · obtain ⟨_selected, represents, decay⟩ := lower
    refine ⟨framework.lowerExponentialSurvivalReadout, represents, ?_, ?_, ?_⟩
    · exact
        (ExponentialMetastableSurvivalReadout.exponential_survival_and_conditional_consistency_imply_memorylessness
            framework.lowerExponentialSurvivalReadout decay).1
    · exact
        (ExponentialMetastableSurvivalReadout.exponential_survival_and_conditional_consistency_imply_memorylessness
            framework.lowerExponentialSurvivalReadout decay).2
    · intro age elapsed nonnegative positive
      exact
        ExponentialMetastableSurvivalReadout.positive_elapsed_escape_probability_is_strictly_between_zero_and_one
            framework.lowerExponentialSurvivalReadout decay age elapsed
              nonnegative positive
  · obtain ⟨_selected, represents, decay⟩ := higher
    refine ⟨framework.higherExponentialSurvivalReadout, represents, ?_, ?_, ?_⟩
    · exact
        (ExponentialMetastableSurvivalReadout.exponential_survival_and_conditional_consistency_imply_memorylessness
            framework.higherExponentialSurvivalReadout decay).1
    · exact
        (ExponentialMetastableSurvivalReadout.exponential_survival_and_conditional_consistency_imply_memorylessness
            framework.higherExponentialSurvivalReadout decay).2
    · intro age elapsed nonnegative positive
      exact
        ExponentialMetastableSurvivalReadout.positive_elapsed_escape_probability_is_strictly_between_zero_and_one
            framework.higherExponentialSurvivalReadout decay age elapsed
              nonnegative positive

def OverlapRateComparisonCalculation
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.EstablishedWaveOverlapDecayAt
      framework.lowerSelection framework.lowerPotential →
    framework.EstablishedWaveOverlapDecayAt
        framework.higherSelection framework.higherPotential →
      framework.rateSensitiveToOverlapAt
          framework.lowerDecayRate framework.lowerInteriorWave
            framework.lowerExteriorWave framework.comparisonRegime ∧
        framework.overlapSensitiveToBarrierHeightAt
            framework.lowerInteriorWave framework.lowerExteriorWave
              framework.lowerBarrier framework.comparisonRegime ∧
          framework.broadLifetimeRangeExplainedAt
              framework.lowerDecayRate framework.higherDecayRate
                framework.comparisonRegime ∧
            framework.potentialProfilesComparableAt
                framework.lowerSystem framework.lowerBarrier
                  framework.higherSystem framework.higherBarrier
                    framework.comparisonRegime ∧
              framework.higherAlphaEnergyThan
                  framework.higherEnergy framework.lowerEnergy ∧
                framework.higherEnergyGivesGreaterOverlapAt
                    framework.higherInteriorWave framework.higherExteriorWave
                      framework.higherSystem framework.higherBarrier
                        framework.higherEnergy framework.lowerInteriorWave
                          framework.lowerExteriorWave framework.lowerSystem
                            framework.lowerBarrier framework.lowerEnergy
                              framework.comparisonRegime ∧
                  framework.fasterDecayRateThanAt
                      framework.higherDecayRate framework.lowerDecayRate
                        framework.comparisonRegime ∧
                    framework.qualitativeGeigerNuttallTrendAt
                      framework.lowerSystem framework.lowerEnergy
                        framework.lowerDecayRate framework.higherSystem
                          framework.higherEnergy framework.higherDecayRate
                            framework.comparisonRegime ∧
                      framework.ConditionalEnergyRateOrderingFormulaPackageAt

def EstablishedOverlapRateComparison
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.EstablishedWaveOverlapDecayAt
      framework.lowerSelection framework.lowerPotential ∧
    framework.EstablishedWaveOverlapDecayAt
        framework.higherSelection framework.higherPotential ∧
      framework.rateSensitiveToOverlapAt
          framework.lowerDecayRate framework.lowerInteriorWave
            framework.lowerExteriorWave framework.comparisonRegime ∧
        framework.overlapSensitiveToBarrierHeightAt
            framework.lowerInteriorWave framework.lowerExteriorWave
              framework.lowerBarrier framework.comparisonRegime ∧
          framework.broadLifetimeRangeExplainedAt
              framework.lowerDecayRate framework.higherDecayRate
                framework.comparisonRegime ∧
            framework.potentialProfilesComparableAt
                framework.lowerSystem framework.lowerBarrier
                  framework.higherSystem framework.higherBarrier
                    framework.comparisonRegime ∧
              framework.higherAlphaEnergyThan
                  framework.higherEnergy framework.lowerEnergy ∧
                framework.higherEnergyGivesGreaterOverlapAt
                    framework.higherInteriorWave framework.higherExteriorWave
                      framework.higherSystem framework.higherBarrier
                        framework.higherEnergy framework.lowerInteriorWave
                          framework.lowerExteriorWave framework.lowerSystem
                            framework.lowerBarrier framework.lowerEnergy
                              framework.comparisonRegime ∧
                  framework.fasterDecayRateThanAt
                      framework.higherDecayRate framework.lowerDecayRate
                        framework.comparisonRegime ∧
                    framework.qualitativeGeigerNuttallTrendAt
                      framework.lowerSystem framework.lowerEnergy
                        framework.lowerDecayRate framework.higherSystem
                          framework.higherEnergy framework.higherDecayRate
                            framework.comparisonRegime ∧
                      framework.ConditionalEnergyRateOrderingFormulaPackageAt

theorem overlap_sensitivity_establishes_the_conditional_energy_rate_trend
    (framework : RadioactiveDisintegrationFramework T)
    (lower :
      framework.EstablishedWaveOverlapDecayAt
        framework.lowerSelection framework.lowerPotential)
    (higher :
      framework.EstablishedWaveOverlapDecayAt
        framework.higherSelection framework.higherPotential)
    (calculation : framework.OverlapRateComparisonCalculation) :
    framework.EstablishedOverlapRateComparison :=
  ⟨lower, higher, calculation lower higher⟩

theorem established_overlap_comparison_retains_conditional_value_ordering
    (framework : RadioactiveDisintegrationFramework T)
    (result : framework.EstablishedOverlapRateComparison) :
    framework.ConditionalEnergyRateOrderingFormulaPackageAt :=
  result.2.2.2.2.2.2.2.2.2.2

def SelectedPrintedNatureAlphaScatteringAt
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.natureAlphaIllustrationRepresentsAt
      framework.selectedNatureAlphaIllustration
        framework.uraniumScatteringExperiment framework.lowerSystem
          framework.higherEnergy framework.scatteringRegime /\
    (framework.selectedNatureAlphaIllustration
      |>.RetainsPrintedAlphaEnergyRangeAndExteriorTurningPoint)

def ScatteringConsistencyCalculation
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.EstablishedWaveOverlapDecayAt
      framework.lowerSelection framework.lowerPotential →
    framework.incidentAlphaEnergyInsufficientForNuclearRegionAt
        framework.uraniumScatteringExperiment framework.lowerSystem
          framework.higherEnergy framework.scatteringRegime ∧
      framework.incidentAlphaClimbsCoulombHillAndReturnsAt
          framework.uraniumScatteringExperiment framework.lowerPotential
            framework.scatteringRegime ∧
        framework.incidentAlphaDoesNotReachNuclearParticlesAt
            framework.uraniumScatteringExperiment framework.lowerSystem
              framework.scatteringRegime ∧
          framework.inverseSquareScatteringConsistencyAt
            framework.uraniumScatteringExperiment framework.lowerSystem
              framework.scatteringRegime ∧
            framework.SelectedPrintedNatureAlphaScatteringAt

def EstablishedScatteringConsistency
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.EstablishedWaveOverlapDecayAt
      framework.lowerSelection framework.lowerPotential ∧
    framework.incidentAlphaEnergyInsufficientForNuclearRegionAt
        framework.uraniumScatteringExperiment framework.lowerSystem
          framework.higherEnergy framework.scatteringRegime ∧
      framework.incidentAlphaClimbsCoulombHillAndReturnsAt
          framework.uraniumScatteringExperiment framework.lowerPotential
            framework.scatteringRegime ∧
        framework.incidentAlphaDoesNotReachNuclearParticlesAt
            framework.uraniumScatteringExperiment framework.lowerSystem
              framework.scatteringRegime ∧
          framework.inverseSquareScatteringConsistencyAt
            framework.uraniumScatteringExperiment framework.lowerSystem
              framework.scatteringRegime ∧
            framework.SelectedPrintedNatureAlphaScatteringAt

theorem exterior_turning_point_establishes_scattering_consistency
    (framework : RadioactiveDisintegrationFramework T)
    (decay :
      framework.EstablishedWaveOverlapDecayAt
        framework.lowerSelection framework.lowerPotential)
    (calculation : framework.ScatteringConsistencyCalculation) :
    framework.EstablishedScatteringConsistency :=
  ⟨decay, calculation decay⟩

theorem scattering_route_retains_original_alpha_energy_range_and_exterior_turning
    (framework : RadioactiveDisintegrationFramework T)
    (result : framework.EstablishedScatteringConsistency) :
    framework.SelectedPrintedNatureAlphaScatteringAt :=
  result.2.2.2.2.2

def InterpretiveScope
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.fieldEmissionUsesAnalogousFiniteBarrierEscapeAt
      framework.fieldEmissionAnalogy framework.nuclearRegime ∧
    framework.alphaSlipsAwayInterpretationAt
        framework.lowerSystem framework.nuclearRegime ∧
      ¬framework.explosiveEjectionRequiredAt framework.lowerSystem

def CompleteScopedResult
    (framework : RadioactiveDisintegrationFramework T) : Prop :=
  framework.EstablishedOverlapRateComparison ∧
    framework.EstablishedScatteringConsistency ∧
      framework.InterpretiveScope

theorem decay_comparison_scattering_and_scope_establish_complete_result
    (framework : RadioactiveDisintegrationFramework T)
    (comparison : framework.EstablishedOverlapRateComparison)
    (scattering : framework.EstablishedScatteringConsistency)
    (scope : framework.InterpretiveScope) :
    framework.CompleteScopedResult :=
  ⟨comparison, scattering, scope⟩

def toFiniteBarrierMetastableDecayContext
    (framework : RadioactiveDisintegrationFramework T) :
    FiniteBarrierMetastableDecayContext
      T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
        T.Rate T.Regime where
  selectedLowerEnergyDecay := framework.lowerSelection
  selectedHigherEnergyDecay := framework.higherSelection
  metastableInteriorStateAt := fun system state regime =>
    ∃ potential,
      framework.attractiveInteriorOrbitAt
        potential system state regime
  exteriorOutgoingChannelAt := fun system channel regime =>
    ∃ potential,
      framework.exteriorCoulombMotionAt
        potential system channel regime
  finiteBarrierSeparatesAt := framework.finitePotentialBarrierSeparatesAt
  selectedEnergyBelowBarrierAt := framework.selectedEnergyBelowBarrierAt
  classicalEscapeExcludedAt := framework.classicalMotionConfinedToInteriorAt
  waveAttenuatedInBarrierAt :=
    fun waveConfiguration _ state channel barrier energy regime =>
      framework.interiorWaveDecaysExponentiallyUnderBarrierAt
          waveConfiguration.1 state barrier energy regime ∧
        framework.exteriorWaveDecaysExponentiallyUnderBarrierAt
          waveConfiguration.2 channel barrier energy regime
  nonzeroInteriorExteriorCouplingAt :=
    fun waveConfiguration _ _ _ barrier _ regime =>
      framework.overlapIsSmallButFiniteAt
        waveConfiguration.1 waveConfiguration.2 barrier regime
  positiveEscapeProbabilityAt :=
    fun waveConfiguration system state channel barrier energy regime =>
      framework.positiveEscapeProbabilityFromOverlapAt
        waveConfiguration.1 waveConfiguration.2 system state channel
          barrier energy regime
  decayRateObtainedFromBarrierCouplingAt :=
    fun rate waveConfiguration system state channel barrier energy regime =>
      framework.decayRateObtainedFromOverlapAt
        rate waveConfiguration.1 waveConfiguration.2 system state channel
          barrier energy regime
  positiveDecayRateAt := framework.positiveDecayRateAt
  spontaneousMetastableDecayAt :=
    framework.spontaneousChanceGovernedEscapeAt
  comparableBarrierProfilesAt := framework.potentialProfilesComparableAt
  higherEnergyThan := framework.higherAlphaEnergyThan
  greaterBarrierPenetrationAt :=
    fun higherWave higherSystem higherBarrier higherEnergy
        lowerWave lowerSystem lowerBarrier lowerEnergy regime =>
      framework.higherEnergyGivesGreaterOverlapAt
        higherWave.1 higherWave.2 higherSystem higherBarrier higherEnergy
          lowerWave.1 lowerWave.2 lowerSystem lowerBarrier lowerEnergy regime
  fasterDecayRateThanAt := framework.fasterDecayRateThanAt
  qualitativeEnergyRateTrendAt :=
    framework.qualitativeGeigerNuttallTrendAt

def finiteBarrierDecayModel
    (framework : RadioactiveDisintegrationFramework T) :
    FiniteBarrierDecayComparisonModel
      T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
        T.Rate T.Regime :=
  framework.toFiniteBarrierMetastableDecayContext.modelAt
    framework.lowerSelection framework.higherSelection

/--
The Nature letter explicitly assigns its escape rates an objective-chance
role: the selected process is chance-governed, the overlap gives positive
escape probability and rate, and the resulting escape is spontaneous.
-/
def toObjectiveChanceContext
    (framework : RadioactiveDisintegrationFramework T) :
    ObjectiveChanceContext
      (BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
      T.Channel T.Rate T.Regime where
  objectiveChance := fun selection channel rate regime =>
    channel = selection.exteriorChannel ∧
      rate = selection.decayRate ∧
        regime = selection.regime ∧
          framework.disintegrationChanceGovernedAt
              selection.system regime ∧
            framework.positiveEscapeProbabilityFromOverlapAt
                selection.waveConfiguration.1 selection.waveConfiguration.2
                  selection.system selection.interiorState channel
                    selection.barrier selection.energy regime ∧
              framework.decayRateObtainedFromOverlapAt
                  rate selection.waveConfiguration.1
                    selection.waveConfiguration.2 selection.system
                      selection.interiorState channel selection.barrier
                        selection.energy regime ∧
                framework.positiveDecayRateAt
                    rate selection.system regime ∧
                  framework.spontaneousChanceGovernedEscapeAt
                    selection.system rate regime ∧
                    framework.SelectedWaveOverlapChanceFormulaPackageAt
                      selection

/-- The named comparison retains both wave pairs and every route relation. -/
theorem finite_barrier_decay_model_retains_paper_semantics
    (framework : RadioactiveDisintegrationFramework T) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.SelectedFiniteBarrierDecaySemanticsAt
        framework.finiteBarrierDecayModel :=
  rfl

/--
The two selected potential-and-radioactivity setups, comparable potential
profiles, and energy ordering supply exactly the shared pre-calculation
comparison setup. No overlap, escape-rate, or trend output is assumed.
-/
theorem potential_and_radioactivity_setups_realize_shared_selected_comparable_decay_setup
    (framework : RadioactiveDisintegrationFramework T)
    (lowerSetup :
      framework.PotentialAndRadioactivitySetupAt
        framework.lowerSelection framework.lowerPotential)
    (higherSetup :
      framework.PotentialAndRadioactivitySetupAt
        framework.higherSelection framework.higherPotential)
    (comparable :
      framework.potentialProfilesComparableAt
        framework.lowerSystem framework.lowerBarrier
          framework.higherSystem framework.higherBarrier
            framework.comparisonRegime)
    (ordered :
      framework.higherAlphaEnergyThan
        framework.higherEnergy framework.lowerEnergy) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.SelectedComparableDecaySetupAt
        framework.finiteBarrierDecayModel := by
  refine
    ⟨framework.finite_barrier_decay_model_retains_paper_semantics, ?_⟩
  exact
    ⟨⟨⟨framework.lowerPotential, lowerSetup.2.2.2.2.2.1⟩,
        ⟨framework.lowerPotential, lowerSetup.2.2.2.2.2.2.1⟩,
        lowerSetup.2.2.2.2.2.2.2.1,
        lowerSetup.2.2.2.2.2.2.2.2.1,
        lowerSetup.2.2.2.2.2.2.2.2.2⟩,
      ⟨⟨framework.higherPotential, higherSetup.2.2.2.2.2.1⟩,
        ⟨framework.higherPotential, higherSetup.2.2.2.2.2.2.1⟩,
        higherSetup.2.2.2.2.2.2.2.1,
        higherSetup.2.2.2.2.2.2.2.2.1,
        higherSetup.2.2.2.2.2.2.2.2.2⟩,
      comparable, ordered⟩

def toFiniteBarrierMetastableDecayInterpretation
    (framework : RadioactiveDisintegrationFramework T) :
    FiniteBarrierMetastableDecayInterpretation
      GurneyCondonTheory GurneyCondonWorld
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime where
  theoryUsesFiniteBarrierDecayModel := fun theory model =>
    theory = .waveMechanicalRadioactivity ∧
      model = framework.finiteBarrierDecayModel ∧
        framework.theoryUsesSelectedDecayComparisonAt
          theory
          model.lowerEnergySelection.system
          model.lowerEnergySelection.interiorState
          model.lowerEnergySelection.exteriorChannel
          model.lowerEnergySelection.barrier
          model.lowerEnergySelection.energy
          model.lowerEnergySelection.waveConfiguration.1
          model.lowerEnergySelection.waveConfiguration.2
          model.lowerEnergySelection.decayRate
          model.higherEnergySelection.system
          model.higherEnergySelection.interiorState
          model.higherEnergySelection.exteriorChannel
          model.higherEnergySelection.barrier
          model.higherEnergySelection.energy
          model.higherEnergySelection.waveConfiguration.1
          model.higherEnergySelection.waveConfiguration.2
          model.higherEnergySelection.decayRate
          model.higherEnergySelection.regime
  finiteBarrierDecayModelRepresentsWorld := fun model world =>
    world = .radioactiveNuclei ∧
      model = framework.finiteBarrierDecayModel ∧
        framework.selectedDecayComparisonRepresentsWorldAt
          model.lowerEnergySelection.system
          model.lowerEnergySelection.interiorState
          model.lowerEnergySelection.exteriorChannel
          model.lowerEnergySelection.barrier
          model.lowerEnergySelection.energy
          model.lowerEnergySelection.waveConfiguration.1
          model.lowerEnergySelection.waveConfiguration.2
          model.lowerEnergySelection.decayRate
          model.higherEnergySelection.system
          model.higherEnergySelection.interiorState
          model.higherEnergySelection.exteriorChannel
          model.higherEnergySelection.barrier
          model.higherEnergySelection.energy
          model.higherEnergySelection.waveConfiguration.1
          model.higherEnergySelection.waveConfiguration.2
          model.higherEnergySelection.decayRate
          model.higherEnergySelection.regime world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsSharedClaimAt
      theory
      model.lowerEnergySelection.system
      model.lowerEnergySelection.interiorState
      model.lowerEnergySelection.exteriorChannel
      model.lowerEnergySelection.barrier
      model.lowerEnergySelection.energy
      model.lowerEnergySelection.waveConfiguration.1
      model.lowerEnergySelection.waveConfiguration.2
      model.lowerEnergySelection.decayRate
      model.higherEnergySelection.system
      model.higherEnergySelection.interiorState
      model.higherEnergySelection.exteriorChannel
      model.higherEnergySelection.barrier
      model.higherEnergySelection.energy
      model.higherEnergySelection.waveConfiguration.1
      model.higherEnergySelection.waveConfiguration.2
      model.higherEnergySelection.decayRate
      model.higherEnergySelection.regime claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesSharedClaimAt
      world
      model.lowerEnergySelection.system
      model.lowerEnergySelection.interiorState
      model.lowerEnergySelection.exteriorChannel
      model.lowerEnergySelection.barrier
      model.lowerEnergySelection.energy
      model.lowerEnergySelection.waveConfiguration.1
      model.lowerEnergySelection.waveConfiguration.2
      model.lowerEnergySelection.decayRate
      model.higherEnergySelection.system
      model.higherEnergySelection.interiorState
      model.higherEnergySelection.exteriorChannel
      model.higherEnergySelection.barrier
      model.higherEnergySelection.energy
      model.higherEnergySelection.waveConfiguration.1
      model.higherEnergySelection.waveConfiguration.2
      model.higherEnergySelection.decayRate
      model.higherEnergySelection.regime claim

private theorem local_overlap_decay_makes_shared_route_applicable
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (potential : T.Potential)
    (result :
      framework.EstablishedWaveOverlapDecayAt selection potential) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.FiniteBarrierDecayRouteApplicableAt
        framework.finiteBarrierDecayModel selection := by
  rcases result with
    ⟨radioactivitySetup, interiorDecay, exteriorDecay, overlap,
      smallFiniteOverlap, positiveEscape, decayRate, positiveRate,
      chanceEscape, _sourceValues⟩
  let shared := framework.toFiniteBarrierMetastableDecayContext
  let model := framework.finiteBarrierDecayModel
  have interior :
      model.metastableInteriorStateAt
        selection.system selection.interiorState selection.regime := by
    exact ⟨potential, radioactivitySetup.2.2.2.2.2.1⟩
  have exterior :
      model.exteriorOutgoingChannelAt
        selection.system selection.exteriorChannel selection.regime := by
    exact ⟨potential, radioactivitySetup.2.2.2.2.2.2.1⟩
  have setup : shared.SelectedMetastableDecaySetupAt model selection :=
    ⟨interior, exterior, radioactivitySetup.2.2.2.2.2.2.2.1,
      radioactivitySetup.2.2.2.2.2.2.2.2.1,
      radioactivitySetup.2.2.2.2.2.2.2.2.2⟩
  have attenuation :
      model.waveAttenuatedInBarrierAt
        selection.waveConfiguration selection.system
          selection.interiorState selection.exteriorChannel
            selection.barrier selection.energy selection.regime :=
    ⟨interiorDecay, exteriorDecay⟩
  have coupling :
      model.nonzeroInteriorExteriorCouplingAt
        selection.waveConfiguration selection.system
          selection.interiorState selection.exteriorChannel
            selection.barrier selection.energy selection.regime :=
    smallFiniteOverlap
  have waveCalculation : shared.BarrierWaveCalculationAt model selection := by
    intro _
    exact ⟨attenuation, coupling⟩
  have rateCalculation : shared.EscapeRateCalculationAt model selection := by
    intro _ _
    exact
      ⟨positiveEscape, decayRate, positiveRate⟩
  have interpretation :
      shared.SpontaneousDecayInterpretationAt model selection := by
    intro _ _ _
    exact chanceEscape
  exact
    shared.setup_calculations_and_interpretation_make_decay_route_applicable
      model selection setup waveCalculation rateCalculation interpretation

private theorem local_overlap_decay_realizes_shared_decay
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (potential : T.Potential)
    (result :
      framework.EstablishedWaveOverlapDecayAt selection potential) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.EstablishedFiniteBarrierMetastableDecayAt
        framework.finiteBarrierDecayModel selection :=
  framework.toFiniteBarrierMetastableDecayContext
    |>.applicable_decay_route_establishes_finite_barrier_metastable_decay
      framework.finiteBarrierDecayModel selection
        (framework.local_overlap_decay_makes_shared_route_applicable
          selection potential result)

/-- Each source-specific wave-overlap decay realizes the complete tunneling
mechanism and an actual selected exponential/memoryless survival readout. -/
theorem overlap_decay_realizes_memoryless_finite_barrier_decay
    (framework : RadioactiveDisintegrationFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy (BarrierWavePair T)
          T.Rate T.Regime)
    (potential : T.Potential)
    (result :
      framework.EstablishedWaveOverlapDecayAt selection potential) :
    ∃ readout : ExponentialMetastableSurvivalReadout,
      framework.exponentialSurvivalReadoutRepresentsAt
          readout selection.system selection.decayRate selection.regime ∧
        framework.finiteBarrierDecayModel.NonvacuousMemorylessFiniteBarrierDecayAt
          selection readout := by
  have nonvacuous :=
    framework.toFiniteBarrierMetastableDecayContext
      |>.applicable_decay_route_exhibits_nonvacuous_finite_barrier_decay
        framework.finiteBarrierDecayModel selection
          (framework.local_overlap_decay_makes_shared_route_applicable
            selection potential result)
  rcases
      framework.established_overlap_decay_retains_selected_exponential_survival_law
        selection potential result with
    lower | higher
  · exact
      ⟨framework.lowerExponentialSurvivalReadout, lower.2.1,
        nonvacuous, lower.2.2⟩
  · exact
      ⟨framework.higherExponentialSurvivalReadout, higher.2.1,
        nonvacuous, higher.2.2⟩

theorem local_overlap_comparison_establishes_shared_finite_barrier_decay
    (framework : RadioactiveDisintegrationFramework T)
    (result : framework.EstablishedOverlapRateComparison) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.EstablishedFiniteBarrierMetastableDecayComparisonAt
        framework.finiteBarrierDecayModel := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  let model := framework.finiteBarrierDecayModel
  have lowerShared :=
    framework.local_overlap_decay_realizes_shared_decay
      framework.lowerSelection framework.lowerPotential result.1
  have higherShared :=
    framework.local_overlap_decay_realizes_shared_decay
      framework.higherSelection framework.higherPotential result.2.1
  have selectedComparisonSetup :=
    framework
      |>.potential_and_radioactivity_setups_realize_shared_selected_comparable_decay_setup
        result.1.1 result.2.1.1 result.2.2.2.2.2.1
          result.2.2.2.2.2.2.1
  have penetration :
      shared.PenetrationComparisonCalculationAt model := by
    intro _
    exact result.2.2.2.2.2.2.2.1
  have rate :
      shared.RateComparisonCalculationAt model := by
    intro _ _
    exact result.2.2.2.2.2.2.2.2.1
  have interpretation :
      shared.EnergyRateTrendInterpretationAt model := by
    intro _ _ _
    exact result.2.2.2.2.2.2.2.2.2.1
  exact
    shared
      |>.applicable_comparison_route_establishes_finite_barrier_decay_trend
        model
        (shared
          |>.decay_results_and_comparison_calculations_make_route_applicable
            model selectedComparisonSetup.1 lowerShared higherShared
              selectedComparisonSetup.2
                penetration rate interpretation)

/--
Gurney and Condon's finite wave-overlap calculation realizes the shared
mechanistic explanation for both selected disintegrations. Their additional
history-independent chance interpretation remains a separate probability-role
result and is not built into this endpoint.
-/
theorem
    local_overlap_comparison_realizes_both_mechanistic_decay_explanations
    (framework : RadioactiveDisintegrationFramework T)
    (result : framework.EstablishedOverlapRateComparison) :
    (framework.finiteBarrierDecayModel
      |>.DirectMechanisticFiniteBarrierDecayExplanationAt
        framework.lowerSelection) ∧
      (framework.finiteBarrierDecayModel
        |>.DirectMechanisticFiniteBarrierDecayExplanationAt
          framework.higherSelection) :=
  framework.toFiniteBarrierMetastableDecayContext
    |>.established_comparison_realizes_both_mechanistic_decay_explanations
      (framework
        |>.local_overlap_comparison_establishes_shared_finite_barrier_decay
          result)

/-!
Gurney and Condon's typed source relation keeps the lower and higher
interior/exterior wave-overlap calculations as independently realized
derivations.
-/
def gurneyCondonFiniteBarrierDecayDerivationObtains
    (framework : RadioactiveDisintegrationFramework T) :
    GurneyCondonFiniteBarrierDecayDerivation -> Prop
  | .lowerInteriorExteriorWaveOverlap =>
      framework.PotentialAndRadioactivitySetupAt
          framework.lowerSelection framework.lowerPotential ∧
        framework.WaveOverlapCalculationAt
          framework.lowerSelection framework.lowerPotential
  | .higherInteriorExteriorWaveOverlap =>
      framework.PotentialAndRadioactivitySetupAt
          framework.higherSelection framework.higherPotential ∧
        framework.WaveOverlapCalculationAt
          framework.higherSelection framework.higherPotential

/-- The two raw overlap calculations construct both shared decay routes. -/
theorem gurney_condon_source_inputs_make_both_shared_decay_routes_applicable
    (framework : RadioactiveDisintegrationFramework T)
    (lowerSetup :
      framework.PotentialAndRadioactivitySetupAt
        framework.lowerSelection framework.lowerPotential)
    (lowerCalculation :
      framework.WaveOverlapCalculationAt
        framework.lowerSelection framework.lowerPotential)
    (higherSetup :
      framework.PotentialAndRadioactivitySetupAt
        framework.higherSelection framework.higherPotential)
    (higherCalculation :
      framework.WaveOverlapCalculationAt
        framework.higherSelection framework.higherPotential) :
    (framework.toFiniteBarrierMetastableDecayContext
      |>.FiniteBarrierDecayRouteApplicableAt
        framework.finiteBarrierDecayModel framework.lowerSelection) ∧
      (framework.toFiniteBarrierMetastableDecayContext
        |>.FiniteBarrierDecayRouteApplicableAt
          framework.finiteBarrierDecayModel framework.higherSelection) := by
  have lowerDecay :=
    framework.overlapping_interior_and_exterior_waves_establish_spontaneous_decay
      framework.lowerSelection framework.lowerPotential lowerSetup
        lowerCalculation
  have higherDecay :=
    framework.overlapping_interior_and_exterior_waves_establish_spontaneous_decay
      framework.higherSelection framework.higherPotential higherSetup
        higherCalculation
  exact
    ⟨framework.local_overlap_decay_makes_shared_route_applicable
        framework.lowerSelection framework.lowerPotential lowerDecay,
      framework.local_overlap_decay_makes_shared_route_applicable
        framework.higherSelection framework.higherPotential higherDecay⟩

/--
Gurney and Condon's two source-stage wave-overlap calculations independently
realize both selected mechanistic decay explanations before the conditional
energy-rate comparison is formed. The history-independent objective-chance
claim remains a separate probability-role interpretation.

Primary-source anchor: Nature 122 p. 439 for each interior/exterior wave pair,
its exponentially attenuated but finite under-barrier overlap, the resulting
positive escape rate, and spontaneous radioactive disintegration.
-/
theorem
    gurney_condon_source_inputs_realize_both_mechanistic_decay_explanations
    (framework : RadioactiveDisintegrationFramework T)
    (lowerSetup :
      framework.PotentialAndRadioactivitySetupAt
        framework.lowerSelection framework.lowerPotential)
    (lowerCalculation :
      framework.WaveOverlapCalculationAt
        framework.lowerSelection framework.lowerPotential)
    (higherSetup :
      framework.PotentialAndRadioactivitySetupAt
        framework.higherSelection framework.higherPotential)
    (higherCalculation :
      framework.WaveOverlapCalculationAt
        framework.higherSelection framework.higherPotential) :
    (framework.finiteBarrierDecayModel
      |>.DirectMechanisticFiniteBarrierDecayExplanationAt
        framework.lowerSelection) ∧
      (framework.finiteBarrierDecayModel
        |>.DirectMechanisticFiniteBarrierDecayExplanationAt
          framework.higherSelection) := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  have routes :=
    framework
      |>.gurney_condon_source_inputs_make_both_shared_decay_routes_applicable
        lowerSetup lowerCalculation higherSetup higherCalculation
  exact
    ⟨shared.applicable_decay_route_realizes_mechanistic_explanation
        framework.finiteBarrierDecayModel framework.lowerSelection routes.1,
      shared.applicable_decay_route_realizes_mechanistic_explanation
        framework.finiteBarrierDecayModel framework.higherSelection
          routes.2⟩

/-!
The two raw overlap calculations realize both source-sensitive mechanisms.
Their lower and higher wave pairs remain distinct derivations, and this
theorem consumes neither the comparison, chance bridge, established shared
decay, nor ordinary mechanism.
-/
theorem
    interior_exterior_wave_overlaps_realize_both_source_mechanistic_decay_explanations
    (framework : RadioactiveDisintegrationFramework T)
    (lowerSetup :
      framework.PotentialAndRadioactivitySetupAt
        framework.lowerSelection framework.lowerPotential)
    (lowerCalculation :
      framework.WaveOverlapCalculationAt
        framework.lowerSelection framework.lowerPotential)
    (higherSetup :
      framework.PotentialAndRadioactivitySetupAt
        framework.higherSelection framework.higherPotential)
    (higherCalculation :
      framework.WaveOverlapCalculationAt
        framework.higherSelection framework.higherPotential) :
    (framework.finiteBarrierDecayModel
      |>.DirectSourceMechanisticFiniteBarrierDecayExplanationAt
        framework.lowerSelection .lowerInteriorExteriorWaveOverlap
          framework.gurneyCondonFiniteBarrierDecayDerivationObtains) ∧
      (framework.finiteBarrierDecayModel
        |>.DirectSourceMechanisticFiniteBarrierDecayExplanationAt
          framework.higherSelection .higherInteriorExteriorWaveOverlap
            framework.gurneyCondonFiniteBarrierDecayDerivationObtains) := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  have routes :=
    framework
      |>.gurney_condon_source_inputs_make_both_shared_decay_routes_applicable
        lowerSetup lowerCalculation higherSetup higherCalculation
  have lowerSource :
      framework.gurneyCondonFiniteBarrierDecayDerivationObtains
        .lowerInteriorExteriorWaveOverlap :=
    ⟨lowerSetup, lowerCalculation⟩
  have higherSource :
      framework.gurneyCondonFiniteBarrierDecayDerivationObtains
        .higherInteriorExteriorWaveOverlap :=
    ⟨higherSetup, higherCalculation⟩
  exact
    ⟨shared
        |>.source_derivation_and_applicable_decay_route_realize_source_mechanistic_explanation
          framework.finiteBarrierDecayModel framework.lowerSelection
            .lowerInteriorExteriorWaveOverlap
              framework.gurneyCondonFiniteBarrierDecayDerivationObtains
                lowerSource routes.1,
      shared
        |>.source_derivation_and_applicable_decay_route_realize_source_mechanistic_explanation
          framework.finiteBarrierDecayModel framework.higherSelection
            .higherInteriorExteriorWaveOverlap
              framework.gurneyCondonFiniteBarrierDecayDerivationObtains
                higherSource routes.2⟩

/--
Nature 122 p. 439 supplies both selected interior/exterior wave pairs, their
exponentially attenuated but finite under-barrier overlap, positive escape
rates, and spontaneous chance-governed decay. Its comparison is explicitly
conditional on similar potential curves before higher energy is related to
greater overlap and faster decay, exactly matching the complete shared route.
-/
theorem local_overlap_comparison_exhibits_nonvacuous_shared_decay
    (framework : RadioactiveDisintegrationFramework T)
    (result : framework.EstablishedOverlapRateComparison) :
    framework.finiteBarrierDecayModel
      |>.NonvacuousFiniteBarrierMetastableDecayComparisonAt :=
  framework.toFiniteBarrierMetastableDecayContext
    |>.established_comparison_exhibits_nonvacuous_finite_barrier_decay
      (framework
        |>.local_overlap_comparison_establishes_shared_finite_barrier_decay
          result)

/--
The chance-governed decay has real survival and escape alternatives. The
letter does not resolve ontic completeness or ontic branching.
-/
theorem gurney_condon_decay_realizes_physical_probability_branching
    (framework : RadioactiveDisintegrationFramework T)
    (result : framework.EstablishedOverlapRateComparison) :
    (framework.finiteBarrierDecayModel.toMetastableDecayProbabilityDescription
      |>.PredictivelyBranchesAt
        framework.finiteBarrierDecayModel
          framework.finiteBarrierDecayModel.lowerEnergySelection) ∧
      (framework.finiteBarrierDecayModel.toMetastableDecayPossibilityContext
        |>.PhysicallyBranchesAt
          framework.finiteBarrierDecayModel.lowerEnergySelection) := by
  exact
    (framework.finiteBarrierDecayModel
      |>.nonvacuous_decay_realizes_sound_physical_branching
        framework.finiteBarrierDecayModel.lowerEnergySelection
          (framework
            |>.local_overlap_comparison_exhibits_nonvacuous_shared_decay
              result).1).2

/-
Source: Nature 122 p. 439. The letter states that radioactive decay is
independent of prior history and governed solely by chance, then identifies
the disintegration rate with probability per unit time obtained from the
small but finite interior/exterior wave overlap.
-/
theorem local_overlap_comparison_realizes_both_objective_decay_chances
    (framework : RadioactiveDisintegrationFramework T)
    (result : framework.EstablishedOverlapRateComparison) :
    framework.toObjectiveChanceContext.objectiveChance
        framework.lowerSelection framework.lowerExteriorChannel
          framework.lowerDecayRate framework.comparisonRegime ∧
      framework.toObjectiveChanceContext.objectiveChance
        framework.higherSelection framework.higherExteriorChannel
          framework.higherDecayRate framework.comparisonRegime := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  have decays :=
    shared.established_comparison_exposes_both_decay_results
      (framework
        |>.local_overlap_comparison_establishes_shared_finite_barrier_decay
          result)
  have lowerChanceGoverned :
      framework.disintegrationChanceGovernedAt
        framework.lowerSystem framework.comparisonRegime :=
    result.1.1.2.2.1
  have higherChanceGoverned :
      framework.disintegrationChanceGovernedAt
        framework.higherSystem framework.comparisonRegime :=
    result.2.1.1.2.2.1
  have lowerSourceValues :
      framework.SelectedWaveOverlapChanceFormulaPackageAt
        framework.lowerSelection :=
    framework.established_overlap_decay_retains_selected_source_value_package
      framework.lowerSelection framework.lowerPotential result.1
  have higherSourceValues :
      framework.SelectedWaveOverlapChanceFormulaPackageAt
        framework.higherSelection :=
    framework.established_overlap_decay_retains_selected_source_value_package
      framework.higherSelection framework.higherPotential result.2.1
  constructor
  · apply shared.established_decay_with_objective_chance_semantics_realizes_chance
      framework.lowerSelection framework.toObjectiveChanceContext
        framework.lowerSelection decays.1
    intro probability obtained positive spontaneous
    exact
      ⟨rfl, rfl, rfl, lowerChanceGoverned, probability, obtained,
        positive, spontaneous, lowerSourceValues⟩
  · apply shared.established_decay_with_objective_chance_semantics_realizes_chance
      framework.higherSelection framework.toObjectiveChanceContext
        framework.higherSelection decays.2
    intro probability obtained positive spontaneous
    exact
      ⟨rfl, rfl, rfl, higherChanceGoverned, probability, obtained,
        positive, spontaneous, higherSourceValues⟩

theorem shared_decay_establishes_theory_model_grounding
    (framework : RadioactiveDisintegrationFramework T)
    (lowerSetup :
      framework.PotentialAndRadioactivitySetupAt
        framework.lowerSelection framework.lowerPotential)
    (higherSetup :
      framework.PotentialAndRadioactivitySetupAt
        framework.higherSelection framework.higherPotential)
    (comparable :
      framework.potentialProfilesComparableAt
        framework.lowerSystem framework.lowerBarrier
          framework.higherSystem framework.higherBarrier
            framework.comparisonRegime)
    (ordered :
      framework.higherAlphaEnergyThan
        framework.higherEnergy framework.lowerEnergy)
    (theoryUse :
      framework.theoryUsesSelectedDecayComparisonAt
        .waveMechanicalRadioactivity
          framework.lowerSystem framework.lowerInteriorState
            framework.lowerExteriorChannel framework.lowerBarrier
              framework.lowerEnergy framework.lowerInteriorWave
                framework.lowerExteriorWave framework.lowerDecayRate
                framework.higherSystem framework.higherInteriorState
                  framework.higherExteriorChannel framework.higherBarrier
                    framework.higherEnergy framework.higherInteriorWave
                      framework.higherExteriorWave framework.higherDecayRate
                      framework.comparisonRegime)
    (worldRepresentation :
      framework.selectedDecayComparisonRepresentsWorldAt
        framework.lowerSystem framework.lowerInteriorState
          framework.lowerExteriorChannel framework.lowerBarrier
            framework.lowerEnergy framework.lowerInteriorWave
              framework.lowerExteriorWave framework.lowerDecayRate
              framework.higherSystem framework.higherInteriorState
                framework.higherExteriorChannel framework.higherBarrier
                  framework.higherEnergy framework.higherInteriorWave
                    framework.higherExteriorWave framework.higherDecayRate
                    framework.comparisonRegime .radioactiveNuclei)
    (theoryTransfer :
      ∀ claim,
        (framework.toFiniteBarrierMetastableDecayContext
          |>.ClaimHoldsAt framework.finiteBarrierDecayModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .waveMechanicalRadioactivity
              framework.lowerSystem framework.lowerInteriorState
                framework.lowerExteriorChannel framework.lowerBarrier
                  framework.lowerEnergy framework.lowerInteriorWave
                    framework.lowerExteriorWave framework.lowerDecayRate
                    framework.higherSystem framework.higherInteriorState
                      framework.higherExteriorChannel framework.higherBarrier
                        framework.higherEnergy framework.higherInteriorWave
                          framework.higherExteriorWave framework.higherDecayRate
                          framework.comparisonRegime claim)
    (worldTransfer :
      ∀ claim,
        (framework.toFiniteBarrierMetastableDecayContext
          |>.ClaimHoldsAt framework.finiteBarrierDecayModel claim) →
          framework.worldRealizesSharedClaimAt
            .radioactiveNuclei
              framework.lowerSystem framework.lowerInteriorState
                framework.lowerExteriorChannel framework.lowerBarrier
                  framework.lowerEnergy framework.lowerInteriorWave
                    framework.lowerExteriorWave framework.lowerDecayRate
                    framework.higherSystem framework.higherInteriorState
                      framework.higherExteriorChannel framework.higherBarrier
                        framework.higherEnergy framework.higherInteriorWave
                          framework.higherExteriorWave framework.higherDecayRate
                          framework.comparisonRegime claim) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.TheoryModelGroundingAt
        framework.toFiniteBarrierMetastableDecayInterpretation
          .waveMechanicalRadioactivity .radioactiveNuclei
            framework.finiteBarrierDecayModel := by
  apply framework.toFiniteBarrierMetastableDecayContext
    |>.theory_model_inputs_establish_grounding
      framework.toFiniteBarrierMetastableDecayInterpretation
      .waveMechanicalRadioactivity .radioactiveNuclei
      framework.finiteBarrierDecayModel
  · exact
      framework
        |>.potential_and_radioactivity_setups_realize_shared_selected_comparable_decay_setup
          lowerSetup higherSetup comparable ordered
  · exact ⟨rfl, rfl, theoryUse⟩
  · exact ⟨rfl, rfl, worldRepresentation⟩
  · exact theoryTransfer
  · exact worldTransfer

theorem local_result_establishes_grounded_shared_decay
    (framework : RadioactiveDisintegrationFramework T)
    (result : framework.EstablishedOverlapRateComparison)
    (theoryUse :
      framework.theoryUsesSelectedDecayComparisonAt
        .waveMechanicalRadioactivity
          framework.lowerSystem framework.lowerInteriorState
            framework.lowerExteriorChannel framework.lowerBarrier
              framework.lowerEnergy framework.lowerInteriorWave
                framework.lowerExteriorWave framework.lowerDecayRate
                framework.higherSystem framework.higherInteriorState
                  framework.higherExteriorChannel framework.higherBarrier
                    framework.higherEnergy framework.higherInteriorWave
                      framework.higherExteriorWave framework.higherDecayRate
                      framework.comparisonRegime)
    (worldRepresentation :
      framework.selectedDecayComparisonRepresentsWorldAt
        framework.lowerSystem framework.lowerInteriorState
          framework.lowerExteriorChannel framework.lowerBarrier
            framework.lowerEnergy framework.lowerInteriorWave
              framework.lowerExteriorWave framework.lowerDecayRate
              framework.higherSystem framework.higherInteriorState
                framework.higherExteriorChannel framework.higherBarrier
                  framework.higherEnergy framework.higherInteriorWave
                    framework.higherExteriorWave framework.higherDecayRate
                    framework.comparisonRegime .radioactiveNuclei)
    (theoryTransfer :
      ∀ claim,
        (framework.toFiniteBarrierMetastableDecayContext
          |>.ClaimHoldsAt framework.finiteBarrierDecayModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .waveMechanicalRadioactivity
              framework.lowerSystem framework.lowerInteriorState
                framework.lowerExteriorChannel framework.lowerBarrier
                  framework.lowerEnergy framework.lowerInteriorWave
                    framework.lowerExteriorWave framework.lowerDecayRate
                    framework.higherSystem framework.higherInteriorState
                      framework.higherExteriorChannel framework.higherBarrier
                        framework.higherEnergy framework.higherInteriorWave
                          framework.higherExteriorWave framework.higherDecayRate
                          framework.comparisonRegime claim)
    (worldTransfer :
      ∀ claim,
        (framework.toFiniteBarrierMetastableDecayContext
          |>.ClaimHoldsAt framework.finiteBarrierDecayModel claim) →
          framework.worldRealizesSharedClaimAt
            .radioactiveNuclei
              framework.lowerSystem framework.lowerInteriorState
                framework.lowerExteriorChannel framework.lowerBarrier
                  framework.lowerEnergy framework.lowerInteriorWave
                    framework.lowerExteriorWave framework.lowerDecayRate
                    framework.higherSystem framework.higherInteriorState
                      framework.higherExteriorChannel framework.higherBarrier
                        framework.higherEnergy framework.higherInteriorWave
                          framework.higherExteriorWave framework.higherDecayRate
                          framework.comparisonRegime claim) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.TheoryModelGroundedFiniteBarrierMetastableDecayAt
        framework.toFiniteBarrierMetastableDecayInterpretation
          .waveMechanicalRadioactivity .radioactiveNuclei
            framework.finiteBarrierDecayModel := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  have established :=
    framework.local_overlap_comparison_establishes_shared_finite_barrier_decay
      result
  exact
    shared.established_comparison_and_grounding_establish_grounded_result
      framework.toFiniteBarrierMetastableDecayInterpretation
        .waveMechanicalRadioactivity .radioactiveNuclei
          framework.finiteBarrierDecayModel
      established
      (framework.shared_decay_establishes_theory_model_grounding
        result.1.1 result.2.1.1 result.2.2.2.2.2.1
          result.2.2.2.2.2.2.1
        theoryUse worldRepresentation theoryTransfer worldTransfer)

theorem grounded_gurney_condon_decay_transfers_every_shared_claim
    (framework : RadioactiveDisintegrationFramework T)
    (grounded :
      framework.toFiniteBarrierMetastableDecayContext
        |>.TheoryModelGroundedFiniteBarrierMetastableDecayAt
          framework.toFiniteBarrierMetastableDecayInterpretation
            .waveMechanicalRadioactivity .radioactiveNuclei
              framework.finiteBarrierDecayModel) :
    ∀ claim,
      (framework.toFiniteBarrierMetastableDecayContext
        |>.toTheoryModelContext
          framework.toFiniteBarrierMetastableDecayInterpretation
        |>.theoryEntails
          (FiniteBarrierMetastableDecayContext.theoryAt
            .waveMechanicalRadioactivity
              framework.finiteBarrierDecayModel)
          claim ()) ∧
        (framework.toFiniteBarrierMetastableDecayContext
          |>.toTheoryModelContext
            framework.toFiniteBarrierMetastableDecayInterpretation
          |>.trueIn
            (FiniteBarrierMetastableDecayContext.worldAt
              .radioactiveNuclei
                framework.finiteBarrierDecayModel)
            claim ()) :=
  framework.toFiniteBarrierMetastableDecayContext
    |>.grounded_decay_transfers_all_claims_to_theory_and_world
      framework.toFiniteBarrierMetastableDecayInterpretation grounded

namespace Countermodels

open PhysicsLogic.Framework.FiniteBarrierMetastableDecayContext.Countermodels

noncomputable def fixedNuclearDecayRecordLaw := DecayTimeRecordLaw.Countermodels.fixedDecayTime

theorem a_normalized_record_law_does_not_supply_the_observed_exponential_law :
    fixedNuclearDecayRecordLaw.NormalizedPositiveTimeLawAt ∧
      ¬∃ rate, fixedNuclearDecayRecordLaw.PositiveExponentialTailAt rate := by
  have exampleLaw := DecayTimeRecordLaw.Countermodels.a_valid_decay_time_law_need_not_be_exponential
  refine ⟨exampleLaw.1, ?_⟩
  rintro ⟨rate, tail⟩
  exact exampleLaw.2 rate tail

theorem an_empty_survivor_sample_does_not_define_future_chances :
    (fixedNuclearDecayRecordLaw.NormalizedPositiveTimeLawAt ∧
      fixedNuclearDecayRecordLaw.survivalProbabilityAt 1 = 0) ∧
      ¬(fixedNuclearDecayRecordLaw.conditionalSurvivalProbabilityAt 1 1 +
        fixedNuclearDecayRecordLaw.conditionalEscapeProbabilityAt 1 1 = 1) := by
  have emptySample := DecayTimeRecordLaw.Countermodels.no_surviving_records_do_not_define_a_conditional_probability_law
  exact ⟨⟨emptySample.1, emptySample.2.1⟩, emptySample.2.2⟩

def positiveNuclearRateWithoutSurvivalLaw :=
  ExponentialMetastableSurvivalReadout.Countermodels.positiveRateWithoutExponentialSurvival

theorem a_positive_escape_rate_does_not_supply_exponential_survival :
    0 < positiveNuclearRateWithoutSurvivalLaw.decayRateValue ∧
      ¬positiveNuclearRateWithoutSurvivalLaw.PositiveExponentialSurvivalLawAt :=
  ExponentialMetastableSurvivalReadout.Countermodels.positive_decay_rate_does_not_supply_exponential_survival

noncomputable def exponentialNuclearSurvivalWithAgeDependentChance :=
  ExponentialMetastableSurvivalReadout.Countermodels.exponentialSurvivalWithAgeDependentFuture

theorem exponential_survival_without_conditioning_does_not_ensure_history_independence :
    exponentialNuclearSurvivalWithAgeDependentChance.PositiveExponentialSurvivalLawAt ∧
      ¬exponentialNuclearSurvivalWithAgeDependentChance.ConditionalFutureProbabilitiesConsistentAt :=
  ExponentialMetastableSurvivalReadout.Countermodels.exponential_survival_without_conditionalization_is_not_memoryless

structure ReducedClassicalBarrierReadout where
  alphaEnergyValue : Real
  barrierHeightValue : Real
  barrierWidthValue : Real
  overlapValue : Real

def ClassicalConfinementAt
    (readout : ReducedClassicalBarrierReadout) : Prop :=
  0 < readout.alphaEnergyValue /\
    readout.alphaEnergyValue < readout.barrierHeightValue /\
      0 < readout.barrierWidthValue

def WavefunctionOverlapAt
    (readout : ReducedClassicalBarrierReadout) : Prop :=
  0 < readout.overlapValue /\ readout.overlapValue < 1

def classicallyConfinedWithoutOverlap : ReducedClassicalBarrierReadout where
  alphaEnergyValue := 1
  barrierHeightValue := 2
  barrierWidthValue := 1
  overlapValue := 0

structure ReducedDecayScatteringReadout where
  emittedAlphaEnergyValue : Real
  incidentAlphaEnergyValue : Real
  escapeChanceValue : Real
  coulombBarrierHeightValue : Real
  nuclearRadiusValue : Real
  closestApproachValue : Real

def CompletedDecayCalculationAt
    (readout : ReducedDecayScatteringReadout) : Prop :=
  0 < readout.emittedAlphaEnergyValue /\
    readout.emittedAlphaEnergyValue < readout.coulombBarrierHeightValue /\
      0 < readout.escapeChanceValue /\ readout.escapeChanceValue < 1

def InverseSquareScatteringConsistencyAt
    (readout : ReducedDecayScatteringReadout) : Prop :=
  readout.emittedAlphaEnergyValue < readout.incidentAlphaEnergyValue /\
    readout.incidentAlphaEnergyValue < readout.coulombBarrierHeightValue /\
      0 < readout.nuclearRadiusValue /\
        readout.nuclearRadiusValue < readout.closestApproachValue

noncomputable def decayWithoutScatteringConsistency :
    ReducedDecayScatteringReadout where
  emittedAlphaEnergyValue := 1
  incidentAlphaEnergyValue := 4
  escapeChanceValue := 1 / 4
  coulombBarrierHeightValue := 3
  nuclearRadiusValue := 1
  closestApproachValue := 1 / 2

structure ReducedFieldEmissionReadout where
  attractivePotentialSlopeValue : Real
  appliedFieldSlopeValue : Real
  reversalDistanceValue : Real
  nuclearAlphaEnergyValue : Real
  nuclearBarrierHeightValue : Real
  nuclearOverlapValue : Real

def FieldEmissionAnalogyAt
    (readout : ReducedFieldEmissionReadout) : Prop :=
  0 < readout.attractivePotentialSlopeValue /\
    readout.attractivePotentialSlopeValue <
      readout.appliedFieldSlopeValue /\
      0 < readout.reversalDistanceValue

def NuclearWaveOverlapDerivationAt
    (readout : ReducedFieldEmissionReadout) : Prop :=
  0 < readout.nuclearAlphaEnergyValue /\
    readout.nuclearAlphaEnergyValue < readout.nuclearBarrierHeightValue /\
      0 < readout.nuclearOverlapValue /\ readout.nuclearOverlapValue < 1

def fieldEmissionWithoutNuclearOverlap : ReducedFieldEmissionReadout where
  attractivePotentialSlopeValue := 1
  appliedFieldSlopeValue := 2
  reversalDistanceValue := 1
  nuclearAlphaEnergyValue := 1
  nuclearBarrierHeightValue := 2
  nuclearOverlapValue := 0

theorem classical_confinement_does_not_supply_wavefunction_overlap :
    ClassicalConfinementAt classicallyConfinedWithoutOverlap /\
      ¬WavefunctionOverlapAt classicallyConfinedWithoutOverlap := by
  norm_num [ClassicalConfinementAt, WavefunctionOverlapAt,
    classicallyConfinedWithoutOverlap]

theorem a_decay_calculation_does_not_supply_the_scattering_consistency_check :
    CompletedDecayCalculationAt decayWithoutScatteringConsistency /\
      ¬InverseSquareScatteringConsistencyAt
        decayWithoutScatteringConsistency := by
  norm_num [CompletedDecayCalculationAt,
    InverseSquareScatteringConsistencyAt, decayWithoutScatteringConsistency]

theorem field_emission_analogy_is_not_the_nuclear_decay_derivation :
    FieldEmissionAnalogyAt fieldEmissionWithoutNuclearOverlap /\
      ¬NuclearWaveOverlapDerivationAt fieldEmissionWithoutNuclearOverlap := by
  norm_num [FieldEmissionAnalogyAt, NuclearWaveOverlapDerivationAt,
    fieldEmissionWithoutNuclearOverlap]

def HasPrintedFourMillionVoltAlphaAt
    (readout : NatureAlphaIllustrationReadout) : Prop :=
  readout.emittedAlphaEnergyMillionVoltValue = 4

def HasPrintedUraniumAlphaRangeAt
    (readout : NatureAlphaIllustrationReadout) : Prop :=
  readout.uraniumAlphaRangeCentimeterValue = 27 / 10

def HasSubBarrierIncomingAlphaAt
    (readout : NatureAlphaIllustrationReadout) : Prop :=
  readout.emittedAlphaEnergyMillionVoltValue <
      readout.incidentAlphaEnergyMillionVoltValue /\
    readout.incidentAlphaEnergyMillionVoltValue <
      readout.exteriorBarrierHeightValue

def HasExteriorCoulombTurningPointAt
    (readout : NatureAlphaIllustrationReadout) : Prop :=
  readout.nuclearRadiusValue < readout.exteriorTurningRadiusValue /\
    readout.incidentAlphaEnergyMillionVoltValue =
      readout.exteriorCoulombScaleValue /
        readout.exteriorTurningRadiusValue

def HasInverseSquareForceAtExteriorTurningPoint
    (readout : NatureAlphaIllustrationReadout) : Prop :=
  readout.inverseSquareForceAtTurningPointValue =
    readout.exteriorCoulombScaleValue /
      readout.exteriorTurningRadiusValue ^ 2

noncomputable def fourMillionVoltAlphaWithWrongUraniumRange :=
  { NatureAlphaIllustrationReadout.physicalNatureAlphaAndUraniumScattering with
    uraniumAlphaRangeCentimeterValue := 3 }

noncomputable def printedUraniumRangeWithBarrierCrossingIncidentAlpha :=
  { NatureAlphaIllustrationReadout.physicalNatureAlphaAndUraniumScattering with
    incidentAlphaEnergyMillionVoltValue := 12 }

noncomputable def subBarrierIncidentAlphaWithoutExteriorTurningPoint :=
  { NatureAlphaIllustrationReadout.physicalNatureAlphaAndUraniumScattering with
    exteriorTurningRadiusValue := 1 / 2 }

noncomputable def exteriorCoulombTurningWithoutInverseSquareForce :=
  { NatureAlphaIllustrationReadout.physicalNatureAlphaAndUraniumScattering with
    inverseSquareForceAtTurningPointValue := 1 }

theorem the_four_million_volt_alpha_example_does_not_fix_the_uranium_range :
    HasPrintedFourMillionVoltAlphaAt
        fourMillionVoltAlphaWithWrongUraniumRange /\
      ¬HasPrintedUraniumAlphaRangeAt
        fourMillionVoltAlphaWithWrongUraniumRange := by
  norm_num [HasPrintedFourMillionVoltAlphaAt, HasPrintedUraniumAlphaRangeAt,
    fourMillionVoltAlphaWithWrongUraniumRange,
    NatureAlphaIllustrationReadout.physicalNatureAlphaAndUraniumScattering]

theorem the_uranium_range_does_not_supply_a_sub_barrier_incoming_alpha :
    HasPrintedUraniumAlphaRangeAt
        printedUraniumRangeWithBarrierCrossingIncidentAlpha /\
      ¬HasSubBarrierIncomingAlphaAt
        printedUraniumRangeWithBarrierCrossingIncidentAlpha := by
  norm_num [HasPrintedUraniumAlphaRangeAt, HasSubBarrierIncomingAlphaAt,
    printedUraniumRangeWithBarrierCrossingIncidentAlpha,
    NatureAlphaIllustrationReadout.physicalNatureAlphaAndUraniumScattering]

theorem sub_barrier_incident_energy_does_not_fix_the_exterior_turning_point :
    HasSubBarrierIncomingAlphaAt
        subBarrierIncidentAlphaWithoutExteriorTurningPoint /\
      ¬HasExteriorCoulombTurningPointAt
        subBarrierIncidentAlphaWithoutExteriorTurningPoint := by
  norm_num [HasSubBarrierIncomingAlphaAt, HasExteriorCoulombTurningPointAt,
    subBarrierIncidentAlphaWithoutExteriorTurningPoint,
    NatureAlphaIllustrationReadout.physicalNatureAlphaAndUraniumScattering]

theorem an_exterior_turning_point_does_not_fix_the_inverse_square_force :
    HasExteriorCoulombTurningPointAt
        exteriorCoulombTurningWithoutInverseSquareForce /\
      ¬HasInverseSquareForceAtExteriorTurningPoint
        exteriorCoulombTurningWithoutInverseSquareForce := by
  norm_num [HasExteriorCoulombTurningPointAt,
    HasInverseSquareForceAtExteriorTurningPoint,
    exteriorCoulombTurningWithoutInverseSquareForce,
    NatureAlphaIllustrationReadout.physicalNatureAlphaAndUraniumScattering]
  rfl

def HasPositiveClassicallyForbiddenSourceAlpha
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  0 < readout.lowerEnergyValue /\
    readout.lowerEnergyValue < readout.barrierHeightValue

def HasPositiveSourceWaveOverlap
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  0 < readout.lowerWaveOverlapValue

def HasStrictlyInteriorSourceEscapeChance
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  0 < readout.lowerEscapeChanceValue /\
    readout.lowerEscapeChanceValue < 1

def HasIncreasingSourceAlphaEnergy
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  readout.lowerEnergyValue < readout.higherEnergyValue

def HasSubBarrierSourceIncomingAlpha
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  readout.lowerEnergyValue < readout.incomingAlphaEnergyValue /\
    readout.incomingAlphaEnergyValue <
      readout.exteriorCoulombBarrierHeightValue

theorem forbidden_alpha_energy_does_not_supply_nonzero_wave_overlap :
    HasPositiveClassicallyForbiddenSourceAlpha physicalGurneyZeroWaveOverlapControl /\
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyZeroWaveOverlapControl := by
  refine ⟨?_,
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent.2.1⟩
  norm_num [HasPositiveClassicallyForbiddenSourceAlpha,
    physicalGurneyZeroWaveOverlapControl,
    physicalGurneyCondon1928LowerOverlapReadout,
    physicalGamow1928RadialDecayReadout]

theorem positive_overlap_does_not_make_it_small_relative_to_the_source_scale :
    HasPositiveSourceWaveOverlap physicalGurneyNonsmallWaveOverlapControl /\
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyNonsmallWaveOverlapControl := by
  refine ⟨?_,
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent.2.2.1⟩
  norm_num [HasPositiveSourceWaveOverlap,
    physicalGurneyNonsmallWaveOverlapControl]

theorem positive_overlap_does_not_supply_positive_escape_chance :
    HasPositiveSourceWaveOverlap physicalGurneyZeroEscapeChanceControl /\
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyZeroEscapeChanceControl := by
  refine ⟨?_,
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent.2.2.2.1⟩
  norm_num [HasPositiveSourceWaveOverlap,
    physicalGurneyZeroEscapeChanceControl,
    physicalGurneyCondon1928LowerOverlapReadout]

theorem positive_overlap_does_not_keep_escape_probability_below_one :
    HasPositiveSourceWaveOverlap physicalGurneyUnitEscapeChanceControl /\
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyUnitEscapeChanceControl := by
  refine ⟨?_,
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent.2.2.2.2.1⟩
  norm_num [HasPositiveSourceWaveOverlap,
    physicalGurneyUnitEscapeChanceControl,
    physicalGurneyCondon1928LowerOverlapReadout]

theorem the_exterior_wave_tail_does_not_supply_the_independent_interior_tail :
    physicalGurneyMissingInteriorWaveTailControl.exteriorWaveExponentialTailRetained =
        true /\
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyMissingInteriorWaveTailControl := by
  exact ⟨rfl,
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent.2.2.2.2.2.1⟩

theorem the_interior_wave_tail_does_not_supply_the_independent_exterior_tail :
    physicalGurneyMissingExteriorWaveTailControl.interiorWaveExponentialTailRetained =
        true /\
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyMissingExteriorWaveTailControl := by
  exact ⟨rfl,
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent.2.2.2.2.2.2.1⟩

theorem finite_escape_probability_does_not_supply_history_independence :
    HasStrictlyInteriorSourceEscapeChance
        physicalGurneyHistoryDependentChanceControl /\
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyHistoryDependentChanceControl := by
  refine ⟨?_,
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent.2.2.2.2.2.2.2.1⟩
  norm_num [HasStrictlyInteriorSourceEscapeChance,
    physicalGurneyHistoryDependentChanceControl,
    physicalGurneyCondon1928LowerOverlapReadout]

theorem finite_escape_chance_does_not_require_an_arbitrary_instability_postulate :
    HasStrictlyInteriorSourceEscapeChance
        physicalGurneyRequiredArbitraryInstabilityControl /\
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyRequiredArbitraryInstabilityControl := by
  refine ⟨?_,
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent.2.2.2.2.2.2.2.2.1⟩
  norm_num [HasStrictlyInteriorSourceEscapeChance,
    physicalGurneyRequiredArbitraryInstabilityControl,
    physicalGurneyCondon1928LowerOverlapReadout]

theorem a_finite_overlap_does_not_print_a_quantitative_tunneling_formula :
    HasPositiveSourceWaveOverlap physicalGurneyClaimedPrintedDecayFormulaControl /\
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyClaimedPrintedDecayFormulaControl := by
  refine ⟨?_,
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent.2.2.2.2.2.2.2.2.2.1⟩
  norm_num [HasPositiveSourceWaveOverlap,
    physicalGurneyClaimedPrintedDecayFormulaControl,
    physicalGurneyCondon1928LowerOverlapReadout]

theorem a_finite_overlap_does_not_supply_gamows_complex_energy_calculation :
    HasPositiveSourceWaveOverlap physicalGurneyClaimedComplexEnergyCalculationControl /\
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyClaimedComplexEnergyCalculationControl := by
  refine ⟨?_,
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent.2.2.2.2.2.2.2.2.2.2⟩
  norm_num [HasPositiveSourceWaveOverlap,
    physicalGurneyClaimedComplexEnergyCalculationControl,
    physicalGurneyCondon1928LowerOverlapReadout]

theorem higher_alpha_energy_does_not_supply_similar_nuclear_potentials :
    HasIncreasingSourceAlphaEnergy physicalGurneyMissingComparablePotentialControl /\
      ¬PhysicalGurneyCondonConditionalOverlapOrderingAt
        physicalGurneyMissingComparablePotentialControl := by
  refine ⟨?_,
    gurney_condon_energy_overlap_rate_ordering_and_comparable_potentials_are_independent.2.2.2.2.2.1⟩
  norm_num [HasIncreasingSourceAlphaEnergy,
    physicalGurneyMissingComparablePotentialControl,
    physicalGurneyCondon1928ConditionalComparisonReadout,
    physicalGurneyCondon1928LowerOverlapReadout,
    physicalGamow1928RadialDecayReadout]

theorem comparable_potentials_do_not_establish_universal_energy_rate_ordering :
    physicalGurneyClaimedUniversalEnergyOrderingControl.comparableNuclearPotentialProfiles =
        true /\
      ¬PhysicalGurneyCondonConditionalOverlapOrderingAt
        physicalGurneyClaimedUniversalEnergyOrderingControl := by
  exact ⟨rfl,
    gurney_condon_energy_overlap_rate_ordering_and_comparable_potentials_are_independent.2.2.2.2.2.2⟩

theorem a_sub_barrier_incoming_alpha_does_not_reach_the_nuclear_region :
    HasSubBarrierSourceIncomingAlpha
        physicalGurneyIncomingAlphaReachesNucleusControl /\
      ¬PhysicalGurneyCondonScatteringAndAnalogyAt
        physicalGurneyIncomingAlphaReachesNucleusControl := by
  refine ⟨?_,
    gurney_condon_scattering_turning_and_field_analogy_are_independent.2.1⟩
  norm_num [HasSubBarrierSourceIncomingAlpha,
    physicalGurneyIncomingAlphaReachesNucleusControl,
    physicalGurneyCondon1928ConditionalComparisonReadout,
    physicalGurneyCondon1928LowerOverlapReadout,
    physicalGamow1928RadialDecayReadout]

theorem incoming_sub_barrier_energy_does_not_supply_the_turning_calculation :
    HasSubBarrierSourceIncomingAlpha
        physicalGurneyMissingIncomingTurningPointControl /\
      ¬PhysicalGurneyCondonScatteringAndAnalogyAt
        physicalGurneyMissingIncomingTurningPointControl := by
  refine ⟨?_,
    gurney_condon_scattering_turning_and_field_analogy_are_independent.2.2.1⟩
  norm_num [HasSubBarrierSourceIncomingAlpha,
    physicalGurneyMissingIncomingTurningPointControl,
    physicalGurneyCondon1928ConditionalComparisonReadout,
    physicalGurneyCondon1928LowerOverlapReadout,
    physicalGamow1928RadialDecayReadout]

theorem an_exterior_turning_point_does_not_prove_inverse_square_scattering :
    physicalGurneyBrokenInverseSquareScatteringControl.incomingAlphaTurnsBeforeNuclearInterior =
        true /\
      ¬PhysicalGurneyCondonScatteringAndAnalogyAt
        physicalGurneyBrokenInverseSquareScatteringControl := by
  exact ⟨rfl,
    gurney_condon_scattering_turning_and_field_analogy_are_independent.2.2.2.1⟩

theorem atomic_field_reversal_does_not_derive_nuclear_alpha_escape :
    physicalGurneyAnalogyClaimedAsNuclearDerivationControl.appliedFieldReversesAtomicAttraction =
        true /\
      ¬PhysicalGurneyCondonScatteringAndAnalogyAt
        physicalGurneyAnalogyClaimedAsNuclearDerivationControl := by
  exact ⟨rfl,
    gurney_condon_scattering_turning_and_field_analogy_are_independent.2.2.2.2.1⟩

theorem a_finite_nuclear_escape_chance_does_not_require_explosive_ejection :
    HasStrictlyInteriorSourceEscapeChance
        physicalGurneyClaimedExplosiveAlphaEjectionControl /\
      ¬PhysicalGurneyCondonScatteringAndAnalogyAt
        physicalGurneyClaimedExplosiveAlphaEjectionControl := by
  refine ⟨?_,
    gurney_condon_scattering_turning_and_field_analogy_are_independent.2.2.2.2.2.1⟩
  norm_num [HasStrictlyInteriorSourceEscapeChance,
    physicalGurneyClaimedExplosiveAlphaEjectionControl,
    physicalGurneyCondon1928ConditionalComparisonReadout,
    physicalGurneyCondon1928LowerOverlapReadout]

theorem an_exterior_turning_point_does_not_supply_independent_scattering_analysis :
    physicalGurneyMissingIndependentScatteringControl.incomingAlphaTurnsBeforeNuclearInterior =
        true /\
      ¬PhysicalGurneyCondonScatteringAndAnalogyAt
        physicalGurneyMissingIndependentScatteringControl := by
  exact ⟨rfl,
    gurney_condon_scattering_turning_and_field_analogy_are_independent.2.2.2.2.2.2⟩

end Countermodels

end RadioactiveDisintegrationFramework

end PhysicsLogic.Papers.GurneyCondon1928
