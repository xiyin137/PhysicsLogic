import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Probability
import PhysicsLogic.Philosophy.ProbabilityRoles
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Barrier Metastable Decay

Gamow 1928 and Gurney-Condon 1928 independently use the same narrow
wave-mechanical inference. A selected interior metastable state and exterior
outgoing channel are separated by a finite classically forbidden barrier. A
paper-local wave calculation establishes attenuation but nonzero coupling. A
separate calculation establishes positive escape probability and decay rate,
and a paper-local bridge interprets the result as spontaneous metastable
decay.

The resulting rate reaches the philosophy layer as objective chance only
through a further paper-local probability-role bridge. The technical route
does not identify positive rate with objective chance by itself.

Both papers also compare two systems. Only an explicit comparable-barrier
premise plus separate penetration, rate, and interpretation bridges supports
their qualitative higher-energy/faster-decay trend.

The component defines no alpha particle, nucleus, Coulomb potential,
Schrodinger equation, WKB integral, complex energy, flux formula,
Geiger-Nuttall law, scattering experiment, or field-emission analogy.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Probability
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.ProbabilityRoles
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uSystem uState uChannel uBarrier uEnergy uWave uRate uRegime uTheory uWorld
  uChanceState uDerivation

/-- Proof-free physical data selected for one finite-barrier decay route. -/
structure BarrierDecaySelection
    (System : Type uSystem)
    (State : Type uState)
    (Channel : Type uChannel)
    (Barrier : Type uBarrier)
    (Energy : Type uEnergy)
    (Wave : Type uWave)
    (Rate : Type uRate)
    (Regime : Type uRegime) where
  system : System
  interiorState : State
  exteriorChannel : Channel
  barrier : Barrier
  energy : Energy
  waveConfiguration : Wave
  decayRate : Rate
  regime : Regime

/-- The distinct survival and selected exterior-channel outcomes of one decay. -/
inductive MetastableDecayOutcome (Channel : Type uChannel) where
  | remainsMetastable
  | escapesInto (channel : Channel)

/--
Rate, survival, and conditional future outcomes have different physical
roles. In particular, a positive decay rate is not itself a probability:
the chance of escape is attached to a specified elapsed time and a state
that has already survived to the selected preparation age.
-/
structure ExponentialMetastableSurvivalReadout where
  decayRateValue : Real
  survivalProbabilityAt : Real -> Real
  conditionalSurvivalProbabilityAt : Real -> Real -> Real
  conditionalEscapeProbabilityAt : Real -> Real -> Real

namespace ExponentialMetastableSurvivalReadout

/-- The observed radioactive survival law, restricted to physical times. -/
def PositiveExponentialSurvivalLawAt
    (readout : ExponentialMetastableSurvivalReadout) : Prop :=
  0 < readout.decayRateValue ∧
    ∀ time, 0 ≤ time ->
      readout.survivalProbabilityAt time =
        Real.exp (-(readout.decayRateValue * time))

/-- Correct conditionalization after actual survival to the preparation age. -/
def ConditionalFutureProbabilitiesConsistentAt
    (readout : ExponentialMetastableSurvivalReadout) : Prop :=
  ∀ age elapsed, 0 ≤ age -> 0 ≤ elapsed ->
    readout.survivalProbabilityAt (age + elapsed) =
        readout.survivalProbabilityAt age *
          readout.conditionalSurvivalProbabilityAt age elapsed ∧
      readout.conditionalSurvivalProbabilityAt age elapsed +
          readout.conditionalEscapeProbabilityAt age elapsed = 1

/-- The source-level content needed to deduce history-independent decay. -/
def ExponentialMemorylessDecayAt
    (readout : ExponentialMetastableSurvivalReadout) : Prop :=
  readout.PositiveExponentialSurvivalLawAt ∧
    readout.ConditionalFutureProbabilitiesConsistentAt

/-- The chance of surviving a future interval depends on elapsed time only. -/
def HistoryIndependentConditionalSurvivalAt
    (readout : ExponentialMetastableSurvivalReadout) : Prop :=
  ∀ age elapsed, 0 ≤ age -> 0 ≤ elapsed ->
    readout.conditionalSurvivalProbabilityAt age elapsed =
      Real.exp (-(readout.decayRateValue * elapsed))

/-- The corresponding escape probability is likewise preparation-age free. -/
def HistoryIndependentConditionalEscapeAt
    (readout : ExponentialMetastableSurvivalReadout) : Prop :=
  ∀ age elapsed, 0 ≤ age -> 0 ≤ elapsed ->
    readout.conditionalEscapeProbabilityAt age elapsed =
      1 - Real.exp (-(readout.decayRateValue * elapsed))

theorem exponential_survival_and_conditional_consistency_imply_memorylessness
    (readout : ExponentialMetastableSurvivalReadout)
    (decay : readout.ExponentialMemorylessDecayAt) :
    readout.HistoryIndependentConditionalSurvivalAt ∧
      readout.HistoryIndependentConditionalEscapeAt := by
  obtain ⟨⟨_positiveRate, survival⟩, conditional⟩ := decay
  have futureSurvival : readout.HistoryIndependentConditionalSurvivalAt := by
    intro age elapsed nonnegativeAge nonnegativeElapsed
    obtain ⟨conditioning, _complement⟩ :=
      conditional age elapsed nonnegativeAge nonnegativeElapsed
    rw [survival (age + elapsed) (add_nonneg nonnegativeAge nonnegativeElapsed),
      survival age nonnegativeAge] at conditioning
    have exponentSum :
        -(readout.decayRateValue * (age + elapsed)) =
          -(readout.decayRateValue * age) +
            -(readout.decayRateValue * elapsed) := by
      ring
    rw [exponentSum, Real.exp_add] at conditioning
    have nonzero :=
      ne_of_gt (Real.exp_pos (-(readout.decayRateValue * age)))
    exact mul_left_cancel₀ nonzero conditioning.symm
  refine ⟨futureSurvival, ?_⟩
  intro age elapsed nonnegativeAge nonnegativeElapsed
  obtain ⟨_conditioning, complement⟩ :=
    conditional age elapsed nonnegativeAge nonnegativeElapsed
  rw [futureSurvival age elapsed nonnegativeAge nonnegativeElapsed] at complement
  linarith

theorem positive_elapsed_escape_probability_is_strictly_between_zero_and_one
    (readout : ExponentialMetastableSurvivalReadout)
    (decay : readout.ExponentialMemorylessDecayAt)
    (age elapsed : Real)
    (nonnegativeAge : 0 ≤ age)
    (positiveElapsed : 0 < elapsed) :
    0 < readout.conditionalEscapeProbabilityAt age elapsed ∧
      readout.conditionalEscapeProbabilityAt age elapsed < 1 := by
  have escape :=
    (readout.exponential_survival_and_conditional_consistency_imply_memorylessness
      decay).2 age elapsed nonnegativeAge (le_of_lt positiveElapsed)
  have negativeExponent : -(readout.decayRateValue * elapsed) < 0 := by
    have positiveRate := decay.1.1
    nlinarith
  have belowOne : Real.exp (-(readout.decayRateValue * elapsed)) < 1 :=
    (Real.exp_lt_one_iff).2 negativeExponent
  have positiveExponential :=
    Real.exp_pos (-(readout.decayRateValue * elapsed))
  rw [escape]
  constructor <;> linarith

/-- A decay rate describes a probability only after a nonzero time interval
is specified; at zero elapsed time the escape probability vanishes. -/
theorem zero_elapsed_escape_probability_vanishes
    (readout : ExponentialMetastableSurvivalReadout)
    (decay : readout.ExponentialMemorylessDecayAt)
    (age : Real) (nonnegativeAge : 0 ≤ age) :
    readout.conditionalEscapeProbabilityAt age 0 = 0 := by
  have escape :=
    (readout.exponential_survival_and_conditional_consistency_imply_memorylessness
      decay).2 age 0 nonnegativeAge (by norm_num)
  simpa using escape

/-- Comparing escape probabilities measures relative decay rates only when
the two history-independent systems are observed for the same duration. -/
theorem higher_decay_rate_gives_greater_escape_chance_at_common_elapsed_time
    (lower higher : ExponentialMetastableSurvivalReadout)
    (lowerDecay : lower.ExponentialMemorylessDecayAt)
    (higherDecay : higher.ExponentialMemorylessDecayAt)
    (higherRate : lower.decayRateValue < higher.decayRateValue)
    (lowerAge higherAge duration : Real)
    (nonnegativeLowerAge : 0 ≤ lowerAge)
    (nonnegativeHigherAge : 0 ≤ higherAge)
    (positiveDuration : 0 < duration) :
    lower.conditionalEscapeProbabilityAt lowerAge duration <
      higher.conditionalEscapeProbabilityAt higherAge duration := by
  have lowerChance :=
    (lower.exponential_survival_and_conditional_consistency_imply_memorylessness
      lowerDecay).2 lowerAge duration nonnegativeLowerAge
        (le_of_lt positiveDuration)
  have higherChance :=
    (higher.exponential_survival_and_conditional_consistency_imply_memorylessness
      higherDecay).2 higherAge duration nonnegativeHigherAge
        (le_of_lt positiveDuration)
  have exponentOrdering :
      -(higher.decayRateValue * duration) <
        -(lower.decayRateValue * duration) := by
    nlinarith
  have probabilityOrdering := Real.exp_lt_exp.mpr exponentOrdering
  rw [lowerChance, higherChance]
  linarith

/-- A damped quantum amplitude determines survival through its square. -/
def ofDampedAmplitude
    (decayRate : Real) (amplitude : Real -> Real) :
    ExponentialMetastableSurvivalReadout where
  decayRateValue := decayRate
  survivalProbabilityAt := fun time => amplitude time ^ 2
  conditionalSurvivalProbabilityAt := fun _age elapsed => amplitude elapsed ^ 2
  conditionalEscapeProbabilityAt :=
    fun _age elapsed => 1 - amplitude elapsed ^ 2

theorem damped_amplitude_squared_realizes_memoryless_survival
    (decayRate : Real) (amplitude : Real -> Real)
    (positiveRate : 0 < decayRate)
    (damping : ∀ time,
      amplitude time = Real.exp (-((decayRate / 2) * time))) :
    (ofDampedAmplitude decayRate amplitude).ExponentialMemorylessDecayAt := by
  have squared (time : Real) :
      amplitude time ^ 2 = Real.exp (-(decayRate * time)) := by
    rw [damping time, pow_two, ← Real.exp_add]
    congr 1
    ring
  refine ⟨⟨positiveRate, fun time _nonnegative => squared time⟩, ?_⟩
  intro age elapsed _nonnegativeAge _nonnegativeElapsed
  change
    amplitude (age + elapsed) ^ 2 =
        amplitude age ^ 2 * amplitude elapsed ^ 2 ∧
      amplitude elapsed ^ 2 + (1 - amplitude elapsed ^ 2) = 1
  constructor
  · rw [squared, squared, squared, ← Real.exp_add]
    congr 1
    ring
  · ring

namespace Countermodels

def positiveRateWithoutExponentialSurvival :
    ExponentialMetastableSurvivalReadout where
  decayRateValue := 1
  survivalProbabilityAt := fun _time => 1
  conditionalSurvivalProbabilityAt := fun _age _elapsed => 1
  conditionalEscapeProbabilityAt := fun _age _elapsed => 0

theorem positive_decay_rate_does_not_supply_exponential_survival :
    0 < positiveRateWithoutExponentialSurvival.decayRateValue ∧
      ¬positiveRateWithoutExponentialSurvival.PositiveExponentialSurvivalLawAt := by
  refine ⟨by norm_num [positiveRateWithoutExponentialSurvival], ?_⟩
  intro law
  have atOne := law.2 1 (by norm_num)
  have belowOne : Real.exp (-1) < 1 :=
    (Real.exp_lt_one_iff).2 (by norm_num)
  norm_num [positiveRateWithoutExponentialSurvival] at atOne
  linarith

noncomputable def exponentialSurvivalWithAgeDependentFuture :
    ExponentialMetastableSurvivalReadout where
  decayRateValue := 1
  survivalProbabilityAt := fun time => Real.exp (-time)
  conditionalSurvivalProbabilityAt :=
    fun age elapsed => Real.exp (-(age + elapsed))
  conditionalEscapeProbabilityAt :=
    fun age elapsed => 1 - Real.exp (-(age + elapsed))

theorem exponential_survival_without_conditionalization_is_not_memoryless :
    exponentialSurvivalWithAgeDependentFuture.PositiveExponentialSurvivalLawAt ∧
      ¬exponentialSurvivalWithAgeDependentFuture.ConditionalFutureProbabilitiesConsistentAt := by
  refine ⟨⟨by norm_num [exponentialSurvivalWithAgeDependentFuture], ?_⟩, ?_⟩
  · intro time _nonnegative
    simp [exponentialSurvivalWithAgeDependentFuture]
  · intro conditional
    have conditioning :=
      (conditional 1 0 (by norm_num) (by norm_num)).1
    norm_num [exponentialSurvivalWithAgeDependentFuture] at conditioning

end Countermodels

end ExponentialMetastableSurvivalReadout

universe uRecord

/-- A statistical law of decay-time records measured from preparation.
It is not an assignment of ontic trajectories or a quantum monitoring rule. -/
structure DecayTimeRecordLaw (Record : Type uRecord) [MeasurableSpace Record] where
  law : MeasureTheory.Measure Record
  decayTime : Record -> Real

namespace DecayTimeRecordLaw

open MeasureTheory

variable {Record : Type uRecord} [MeasurableSpace Record]

def survivalEvent (data : DecayTimeRecordLaw Record) (time : Real) : Set Record :=
  {record | time < data.decayTime record}

def jointSurvivalEvent (data : DecayTimeRecordLaw Record) (age elapsed : Real) : Set Record :=
  data.survivalEvent age ∩ data.survivalEvent (age + elapsed)

def escapeEvent (data : DecayTimeRecordLaw Record) (age elapsed : Real) : Set Record :=
  data.survivalEvent age \ data.survivalEvent (age + elapsed)

noncomputable def survivalProbabilityAt (data : DecayTimeRecordLaw Record) (time : Real) : Real :=
  data.law.real (data.survivalEvent time)

noncomputable def conditionalSurvivalProbabilityAt
    (data : DecayTimeRecordLaw Record) (age elapsed : Real) : Real :=
  data.law.real (data.jointSurvivalEvent age elapsed) / data.survivalProbabilityAt age

noncomputable def conditionalEscapeProbabilityAt
    (data : DecayTimeRecordLaw Record) (age elapsed : Real) : Real :=
  data.law.real (data.escapeEvent age elapsed) / data.survivalProbabilityAt age

/-- Normalization and positive recorded lifetimes are mathematical conditions,
not a physical identification of this law with a particular experiment. -/
def NormalizedPositiveTimeLawAt (data : DecayTimeRecordLaw Record) : Prop :=
  IsProbabilityMeasure data.law ∧ Measurable data.decayTime ∧
    data.survivalProbabilityAt 0 = 1

def PositiveExponentialTailAt (data : DecayTimeRecordLaw Record) (rate : Real) : Prop :=
  0 < rate ∧ ∀ time, 0 ≤ time ->
    data.survivalProbabilityAt time = Real.exp (-(rate * time))

/-- Equality of the selected one-time readouts. Physical interpretation of a
decay record, and any relation to repeated quantum measurements, is separate. -/
def RepresentsSurvivalAt (data : DecayTimeRecordLaw Record) (survival : Real -> Real) : Prop :=
  ∀ time, 0 ≤ time -> data.survivalProbabilityAt time = survival time

noncomputable def toSurvivalReadout (data : DecayTimeRecordLaw Record) (rate : Real) :
    ExponentialMetastableSurvivalReadout where
  decayRateValue := rate
  survivalProbabilityAt := data.survivalProbabilityAt
  conditionalSurvivalProbabilityAt := data.conditionalSurvivalProbabilityAt
  conditionalEscapeProbabilityAt := data.conditionalEscapeProbabilityAt

theorem survival_events_are_nested (data : DecayTimeRecordLaw Record)
    {earlier later : Real} (ordered : earlier ≤ later) :
    data.survivalEvent later ⊆ data.survivalEvent earlier := by
  intro record survives
  exact lt_of_le_of_lt ordered survives

theorem survival_event_is_measurable (data : DecayTimeRecordLaw Record)
    (measurableTime : Measurable data.decayTime) (time : Real) :
    MeasurableSet (data.survivalEvent time) :=
  measurableSet_lt measurable_const measurableTime

theorem survival_probability_is_antitone (data : DecayTimeRecordLaw Record)
    (normalized : data.NormalizedPositiveTimeLawAt) :
    Antitone data.survivalProbabilityAt := by
  letI : IsProbabilityMeasure data.law := normalized.1
  intro earlier later ordered
  exact measureReal_mono (data.survival_events_are_nested ordered)

theorem nonnegative_window_joint_survival_is_future_event
    (data : DecayTimeRecordLaw Record) (age elapsed : Real) (nonnegative : 0 ≤ elapsed) :
    data.jointSurvivalEvent age elapsed = data.survivalEvent (age + elapsed) := by
  exact Set.inter_eq_right.mpr (data.survival_events_are_nested (le_add_of_nonneg_right nonnegative))

theorem conditional_survival_is_the_actual_tail_ratio
    (data : DecayTimeRecordLaw Record) (age elapsed : Real) (nonnegative : 0 ≤ elapsed) :
    data.conditionalSurvivalProbabilityAt age elapsed =
      data.survivalProbabilityAt (age + elapsed) / data.survivalProbabilityAt age := by
  rw [conditionalSurvivalProbabilityAt,
    data.nonnegative_window_joint_survival_is_future_event age elapsed nonnegative]
  rfl

theorem escape_probability_is_the_actual_survival_drop
    (data : DecayTimeRecordLaw Record) (normalized : data.NormalizedPositiveTimeLawAt)
    (age elapsed : Real) (nonnegative : 0 ≤ elapsed) :
    data.law.real (data.escapeEvent age elapsed) =
      data.survivalProbabilityAt age - data.survivalProbabilityAt (age + elapsed) := by
  letI : IsProbabilityMeasure data.law := normalized.1
  exact measureReal_diff
    (data.survival_events_are_nested (le_add_of_nonneg_right nonnegative))
    (data.survival_event_is_measurable normalized.2.1 (age + elapsed))

theorem actual_conditioned_outcomes_are_normalized
    (data : DecayTimeRecordLaw Record) (normalized : data.NormalizedPositiveTimeLawAt)
    (age elapsed : Real) (survivors : 0 < data.survivalProbabilityAt age) :
    data.conditionalSurvivalProbabilityAt age elapsed +
      data.conditionalEscapeProbabilityAt age elapsed = 1 := by
  letI : IsProbabilityMeasure data.law := normalized.1
  unfold conditionalSurvivalProbabilityAt conditionalEscapeProbabilityAt jointSurvivalEvent escapeEvent
  rw [← add_div, measureReal_inter_add_diff
    (data.survival_event_is_measurable normalized.2.1 (age + elapsed))]
  exact div_self (ne_of_gt survivors)

theorem positive_survivors_give_the_actual_conditional_balance
    (data : DecayTimeRecordLaw Record) (age elapsed : Real)
    (nonnegative : 0 ≤ elapsed) (survivors : 0 < data.survivalProbabilityAt age) :
    data.survivalProbabilityAt (age + elapsed) =
      data.survivalProbabilityAt age * data.conditionalSurvivalProbabilityAt age elapsed := by
  rw [data.conditional_survival_is_the_actual_tail_ratio age elapsed nonnegative]
  field_simp

theorem zero_elapsed_has_no_escape_event (data : DecayTimeRecordLaw Record) (age : Real) :
    data.escapeEvent age 0 = ∅ ∧ data.conditionalEscapeProbabilityAt age 0 = 0 := by
  have empty : data.escapeEvent age 0 = (∅ : Set Record) := by
    ext record
    change (age < data.decayTime record ∧ ¬age + 0 < data.decayTime record) ↔ False
    simp only [add_zero, and_not_self_iff]
  refine ⟨empty, ?_⟩
  rw [conditionalEscapeProbabilityAt, empty, measureReal_empty, zero_div]

/-- Real division is totalized at zero, but those values are not a normalized
conditional distribution when the conditioning event has zero probability. -/
theorem zero_survivor_probability_does_not_normalize_conditioning
    (data : DecayTimeRecordLaw Record) (age elapsed : Real)
    (noSurvivors : data.survivalProbabilityAt age = 0) :
    data.conditionalSurvivalProbabilityAt age elapsed = 0 ∧
      data.conditionalEscapeProbabilityAt age elapsed = 0 ∧
      ¬(data.conditionalSurvivalProbabilityAt age elapsed +
        data.conditionalEscapeProbabilityAt age elapsed = 1) := by
  simp [conditionalSurvivalProbabilityAt, conditionalEscapeProbabilityAt, noSurvivors]

theorem positive_exponential_tail_realizes_actual_conditioning
    (data : DecayTimeRecordLaw Record) (rate : Real)
    (normalized : data.NormalizedPositiveTimeLawAt)
    (tail : data.PositiveExponentialTailAt rate) :
    (data.toSurvivalReadout rate).ExponentialMemorylessDecayAt := by
  refine ⟨tail, ?_⟩
  intro age elapsed nonnegativeAge nonnegativeElapsed
  have survivors : 0 < data.survivalProbabilityAt age := by
    rw [tail.2 age nonnegativeAge]
    exact Real.exp_pos _
  exact ⟨data.positive_survivors_give_the_actual_conditional_balance
    age elapsed nonnegativeElapsed survivors,
    data.actual_conditioned_outcomes_are_normalized normalized age elapsed survivors⟩

theorem represented_exponential_survival_gives_actual_conditioning
    (data : DecayTimeRecordLaw Record) (readout : ExponentialMetastableSurvivalReadout)
    (normalized : data.NormalizedPositiveTimeLawAt)
    (represents : data.RepresentsSurvivalAt readout.survivalProbabilityAt)
    (tail : readout.PositiveExponentialSurvivalLawAt) :
    (data.toSurvivalReadout readout.decayRateValue).ExponentialMemorylessDecayAt := by
  apply data.positive_exponential_tail_realizes_actual_conditioning _ normalized
  exact ⟨tail.1, fun time nonnegative => (represents time nonnegative).trans (tail.2 time nonnegative)⟩

theorem exponential_survival_strictly_decreases
    (data : DecayTimeRecordLaw Record) (rate : Real)
    (tail : data.PositiveExponentialTailAt rate)
    (earlier later : Real) (nonnegative : 0 ≤ earlier) (ordered : earlier < later) :
    data.survivalProbabilityAt later < data.survivalProbabilityAt earlier := by
  rw [tail.2 earlier nonnegative, tail.2 later (le_trans nonnegative ordered.le)]
  apply Real.exp_lt_exp.mpr
  nlinarith [tail.1]

/-- Both actual record events have positive probability in the selected
future window. Age independence concerns conditioning on survival only. -/
def NonvacuousExponentialDecayTimeAt
    (data : DecayTimeRecordLaw Record) (rate age elapsed : Real) : Prop :=
  data.NormalizedPositiveTimeLawAt ∧ data.PositiveExponentialTailAt rate ∧
    0 ≤ age ∧ 0 < elapsed ∧ 0 < data.survivalProbabilityAt age ∧
    data.conditionalSurvivalProbabilityAt age elapsed = Real.exp (-(rate * elapsed)) ∧
    data.conditionalEscapeProbabilityAt age elapsed = 1 - Real.exp (-(rate * elapsed)) ∧
    0 < data.law.real (data.jointSurvivalEvent age elapsed) ∧
    0 < data.law.real (data.escapeEvent age elapsed)

theorem actual_exponential_records_exhibit_nonvacuous_future_decay
    (data : DecayTimeRecordLaw Record) (rate age elapsed : Real)
    (normalized : data.NormalizedPositiveTimeLawAt)
    (tail : data.PositiveExponentialTailAt rate)
    (nonnegativeAge : 0 ≤ age) (positiveElapsed : 0 < elapsed) :
    data.NonvacuousExponentialDecayTimeAt rate age elapsed := by
  have decay := data.positive_exponential_tail_realizes_actual_conditioning rate normalized tail
  have memory := (data.toSurvivalReadout rate).exponential_survival_and_conditional_consistency_imply_memorylessness decay
  have survivors : 0 < data.survivalProbabilityAt age := by
    rw [tail.2 age nonnegativeAge]
    exact Real.exp_pos _
  refine ⟨normalized, tail, nonnegativeAge, positiveElapsed, survivors,
    memory.1 age elapsed nonnegativeAge positiveElapsed.le,
    memory.2 age elapsed nonnegativeAge positiveElapsed.le, ?_, ?_⟩
  · rw [data.nonnegative_window_joint_survival_is_future_event age elapsed positiveElapsed.le]
    change 0 < data.survivalProbabilityAt (age + elapsed)
    rw [tail.2 (age + elapsed) (add_nonneg nonnegativeAge positiveElapsed.le)]
    exact Real.exp_pos _
  · rw [data.escape_probability_is_the_actual_survival_drop normalized age elapsed positiveElapsed.le]
    exact sub_pos.mpr (data.exponential_survival_strictly_decreases rate tail age
      (age + elapsed) nonnegativeAge (lt_add_of_pos_right _ positiveElapsed))

theorem nonvacuous_decay_has_actual_surviving_and_decaying_records
    (data : DecayTimeRecordLaw Record) (rate age elapsed : Real)
    (decay : data.NonvacuousExponentialDecayTimeAt rate age elapsed) :
    (data.jointSurvivalEvent age elapsed).Nonempty ∧ (data.escapeEvent age elapsed).Nonempty := by
  rcases decay with ⟨_, _, _, _, _, _, _, survive, escape⟩
  constructor
  · by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty, measureReal_empty] at survive
    exact (lt_irrefl (0 : Real)) survive
  · by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty, measureReal_empty] at escape
    exact (lt_irrefl (0 : Real)) escape

/-- A canonical statistical realization of the exponential survival curve.
Its identification with physical records still needs a source-local bridge. -/
noncomputable def exponential (rate : Real) : DecayTimeRecordLaw Real where
  law := ProbabilityTheory.expMeasure rate
  decayTime := id

theorem exponential_survival_probability (rate time : Real)
    (positiveRate : 0 < rate) (nonnegativeTime : 0 ≤ time) :
    (exponential rate).survivalProbabilityAt time = Real.exp (-(rate * time)) := by
  letI := ProbabilityTheory.isProbabilityMeasure_expMeasure positiveRate
  change (ProbabilityTheory.expMeasure rate).real (Set.Ioi time) = _
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq positiveRate,
    if_pos nonnegativeTime]
  ring

theorem exponential_is_a_normalized_positive_time_law (rate : Real) (positiveRate : 0 < rate) :
    (exponential rate).NormalizedPositiveTimeLawAt := by
  refine ⟨ProbabilityTheory.isProbabilityMeasure_expMeasure positiveRate, measurable_id, ?_⟩
  simpa using exponential_survival_probability rate 0 positiveRate (by norm_num)

theorem exponential_has_the_selected_positive_tail (rate : Real) (positiveRate : 0 < rate) :
    (exponential rate).PositiveExponentialTailAt rate :=
  ⟨positiveRate, fun time nonnegative => exponential_survival_probability rate time positiveRate nonnegative⟩

theorem exponential_record_law_exhibits_nonvacuous_decay
    (rate age elapsed : Real) (positiveRate : 0 < rate)
    (nonnegativeAge : 0 ≤ age) (positiveElapsed : 0 < elapsed) :
    (exponential rate).NonvacuousExponentialDecayTimeAt rate age elapsed :=
  (exponential rate).actual_exponential_records_exhibit_nonvacuous_future_decay rate age elapsed
    (exponential_is_a_normalized_positive_time_law rate positiveRate)
    (exponential_has_the_selected_positive_tail rate positiveRate) nonnegativeAge positiveElapsed

namespace Countermodels

noncomputable def fixedDecayTime : DecayTimeRecordLaw Real where
  law := Measure.dirac 1
  decayTime := id

theorem fixed_decay_time_is_a_normalized_positive_record_law :
    fixedDecayTime.NormalizedPositiveTimeLawAt := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac (1 : Real))), measurable_id, ?_⟩
  norm_num [survivalProbabilityAt, survivalEvent, fixedDecayTime, Measure.real]

theorem a_valid_decay_time_law_need_not_be_exponential :
    fixedDecayTime.NormalizedPositiveTimeLawAt ∧
      ∀ rate, ¬fixedDecayTime.PositiveExponentialTailAt rate := by
  refine ⟨fixed_decay_time_is_a_normalized_positive_record_law, ?_⟩
  intro rate tail
  have atOne := tail.2 1 (by norm_num)
  norm_num [survivalProbabilityAt, survivalEvent, fixedDecayTime, Measure.real] at atOne
  exact (ne_of_gt (Real.exp_pos (-rate))) atOne.symm

theorem no_surviving_records_do_not_define_a_conditional_probability_law :
    fixedDecayTime.NormalizedPositiveTimeLawAt ∧
      fixedDecayTime.survivalProbabilityAt 1 = 0 ∧
      ¬(fixedDecayTime.conditionalSurvivalProbabilityAt 1 1 +
        fixedDecayTime.conditionalEscapeProbabilityAt 1 1 = 1) := by
  have noSurvivors : fixedDecayTime.survivalProbabilityAt 1 = 0 := by
    norm_num [survivalProbabilityAt, survivalEvent, fixedDecayTime, Measure.real]
  exact ⟨fixed_decay_time_is_a_normalized_positive_record_law, noSurvivors,
    (fixedDecayTime.zero_survivor_probability_does_not_normalize_conditioning 1 1 noSurvivors).2.2⟩

end Countermodels

end DecayTimeRecordLaw

/-- The metastable interior, outgoing channel, and separating barrier. -/
structure FiniteBarrierDecayComponent
    (State : Type uState)
    (Channel : Type uChannel)
    (Barrier : Type uBarrier) where
  interiorState : State
  exteriorChannel : Channel
  barrier : Barrier

/-- The selected under-barrier wave activity and its calculated rate. -/
structure UnderBarrierEscapeActivity
    (Energy : Type uEnergy)
    (Wave : Type uWave)
    (Rate : Type uRate) where
  energy : Energy
  waveConfiguration : Wave
  decayRate : Rate

/-!
The source-sensitive activity retains the ordinary under-barrier escape
activity together with one typed paper-local derivation and an independent
proposition saying whether that derivation obtains. It stores no proof of
attenuation, coupling, escape probability, rate extraction, or decay.
-/
structure UnderBarrierEscapeDerivationSourceActivity
    (Energy : Type uEnergy)
    (Wave : Type uWave)
    (Rate : Type uRate)
    (Derivation : Type uDerivation) where
  escapeActivity : UnderBarrierEscapeActivity Energy Wave Rate
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- Spontaneous decay of one system through one channel at a selected rate. -/
structure SpontaneousMetastableDecayPhenomenon
    (System : Type uSystem)
    (Channel : Type uChannel)
    (Rate : Type uRate) where
  system : System
  exteriorChannel : Channel
  decayRate : Rate

/--
Exact proof-free model for the two selected decays. It retains all sixteen
selected data values and all sixteen relation families used by the route.
-/
structure FiniteBarrierDecayComparisonModel
    (System : Type uSystem)
    (State : Type uState)
    (Channel : Type uChannel)
    (Barrier : Type uBarrier)
    (Energy : Type uEnergy)
    (Wave : Type uWave)
    (Rate : Type uRate)
    (Regime : Type uRegime) where
  lowerEnergySelection :
    BarrierDecaySelection System State Channel Barrier Energy Wave Rate Regime
  higherEnergySelection :
    BarrierDecaySelection System State Channel Barrier Energy Wave Rate Regime
  metastableInteriorStateAt : System → State → Regime → Prop
  exteriorOutgoingChannelAt : System → Channel → Regime → Prop
  finiteBarrierSeparatesAt :
    Barrier → State → Channel → System → Regime → Prop
  selectedEnergyBelowBarrierAt :
    Energy → Barrier → System → Regime → Prop
  classicalEscapeExcludedAt :
    System → State → Channel → Barrier → Energy → Regime → Prop
  waveAttenuatedInBarrierAt :
    Wave → System → State → Channel → Barrier → Energy → Regime → Prop
  nonzeroInteriorExteriorCouplingAt :
    Wave → System → State → Channel → Barrier → Energy → Regime → Prop
  positiveEscapeProbabilityAt :
    Wave → System → State → Channel → Barrier → Energy → Regime → Prop
  decayRateObtainedFromBarrierCouplingAt :
    Rate → Wave → System → State → Channel → Barrier → Energy → Regime → Prop
  positiveDecayRateAt : Rate → System → Regime → Prop
  spontaneousMetastableDecayAt : System → Rate → Regime → Prop
  comparableBarrierProfilesAt :
    System → Barrier → System → Barrier → Regime → Prop
  higherEnergyThan : Energy → Energy → Prop
  greaterBarrierPenetrationAt :
    Wave → System → Barrier → Energy →
      Wave → System → Barrier → Energy → Regime → Prop
  fasterDecayRateThanAt : Rate → Rate → Regime → Prop
  qualitativeEnergyRateTrendAt :
    System → Energy → Rate → System → Energy → Rate → Regime → Prop

namespace FiniteBarrierDecayComparisonModel

variable
  {System : Type uSystem}
  {State : Type uState}
  {Channel : Type uChannel}
  {Barrier : Type uBarrier}
  {Energy : Type uEnergy}
  {Wave : Type uWave}
  {Rate : Type uRate}
  {Regime : Type uRegime}

/--
Every physical relation used by one selected finite-barrier decay route,
stated directly on the proof-free model rather than as an implication-valued
calculation contract.
-/
def NonvacuousFiniteBarrierMetastableDecayAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  model.metastableInteriorStateAt
      selection.system selection.interiorState selection.regime ∧
    model.exteriorOutgoingChannelAt
        selection.system selection.exteriorChannel selection.regime ∧
      model.finiteBarrierSeparatesAt
          selection.barrier selection.interiorState selection.exteriorChannel
            selection.system selection.regime ∧
        model.selectedEnergyBelowBarrierAt
            selection.energy selection.barrier selection.system
              selection.regime ∧
          model.classicalEscapeExcludedAt
              selection.system selection.interiorState
                selection.exteriorChannel selection.barrier selection.energy
                  selection.regime ∧
            model.waveAttenuatedInBarrierAt
                selection.waveConfiguration selection.system
                  selection.interiorState selection.exteriorChannel
                    selection.barrier selection.energy selection.regime ∧
              model.nonzeroInteriorExteriorCouplingAt
                  selection.waveConfiguration selection.system
                    selection.interiorState selection.exteriorChannel
                      selection.barrier selection.energy selection.regime ∧
                model.positiveEscapeProbabilityAt
                    selection.waveConfiguration selection.system
                      selection.interiorState selection.exteriorChannel
                        selection.barrier selection.energy selection.regime ∧
                  model.decayRateObtainedFromBarrierCouplingAt
                      selection.decayRate selection.waveConfiguration
                        selection.system selection.interiorState
                          selection.exteriorChannel selection.barrier
                            selection.energy selection.regime ∧
                    model.positiveDecayRateAt
                        selection.decayRate selection.system selection.regime ∧
                      model.spontaneousMetastableDecayAt
                        selection.system selection.decayRate selection.regime

/-- An actual tunneling-decay mechanism together with a normalized,
correctly conditioned, history-independent radioactive survival law. -/
def NonvacuousMemorylessFiniteBarrierDecayAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (readout : ExponentialMetastableSurvivalReadout) : Prop :=
  model.NonvacuousFiniteBarrierMetastableDecayAt selection ∧
    readout.ExponentialMemorylessDecayAt

/--
Physical possibility retains the actual metastable state or the selected
outgoing channel, finite barrier, sub-barrier energy, and positive escape
probability. Completeness of the nuclear microstate is deliberately not
asserted.
-/
def toMetastableDecayPossibilityContext
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) :
    PhysicalPossibilityContext
      (BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
      (MetastableDecayOutcome Channel) where
  physicallyPossible := fun selection outcome =>
    match outcome with
    | .remainsMetastable =>
        model.metastableInteriorStateAt
          selection.system selection.interiorState selection.regime
    | .escapesInto channel =>
        channel = selection.exteriorChannel ∧
          model.exteriorOutgoingChannelAt
              selection.system channel selection.regime ∧
            model.finiteBarrierSeparatesAt
                selection.barrier selection.interiorState channel
                  selection.system selection.regime ∧
              model.selectedEnergyBelowBarrierAt
                  selection.energy selection.barrier selection.system
                    selection.regime ∧
                model.positiveEscapeProbabilityAt
                  selection.waveConfiguration selection.system
                    selection.interiorState channel selection.barrier
                      selection.energy selection.regime

/--
The paper's positive escape assignment is stronger than bare physical
possibility: it also retains classical obstruction, attenuated under-barrier
coupling, positive decay rate, and spontaneous decay.
-/
def toMetastableDecayProbabilityDescription
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) :
    ProbabilisticDescription
      (FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
      (BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
      (MetastableDecayOutcome Channel) where
  assignsPositiveWeight := fun candidate selection outcome =>
    candidate = model ∧
      match outcome with
      | .remainsMetastable =>
          model.metastableInteriorStateAt
            selection.system selection.interiorState selection.regime
      | .escapesInto channel =>
          channel = selection.exteriorChannel ∧
            model.exteriorOutgoingChannelAt
                selection.system channel selection.regime ∧
              model.finiteBarrierSeparatesAt
                  selection.barrier selection.interiorState channel
                    selection.system selection.regime ∧
                model.selectedEnergyBelowBarrierAt
                    selection.energy selection.barrier selection.system
                      selection.regime ∧
                  model.classicalEscapeExcludedAt
                      selection.system selection.interiorState channel
                        selection.barrier selection.energy selection.regime ∧
                    model.waveAttenuatedInBarrierAt
                        selection.waveConfiguration selection.system
                          selection.interiorState channel selection.barrier
                            selection.energy selection.regime ∧
                      model.nonzeroInteriorExteriorCouplingAt
                          selection.waveConfiguration selection.system
                            selection.interiorState channel selection.barrier
                              selection.energy selection.regime ∧
                        model.positiveEscapeProbabilityAt
                            selection.waveConfiguration selection.system
                              selection.interiorState channel selection.barrier
                                selection.energy selection.regime ∧
                          model.positiveDecayRateAt
                              selection.decayRate selection.system
                                selection.regime ∧
                            model.spontaneousMetastableDecayAt
                              selection.system selection.decayRate
                                selection.regime

/-- Every positively weighted selected nuclear-decay outcome is physically possible. -/
theorem metastable_decay_probability_description_is_sound
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) :
  model.toMetastableDecayProbabilityDescription.PhysicallySoundFor
      model.toMetastableDecayPossibilityContext model := by
  intro selection outcome assigned
  rcases assigned with ⟨_sameModel, weighted⟩
  cases outcome with
  | remainsMetastable => exact weighted
  | escapesInto channel =>
      rcases weighted with
        ⟨same, outgoing, barrier, below, _classical, _attenuated, _coupling,
          positive, _rate, _spontaneous⟩
      exact ⟨same, outgoing, barrier, below, positive⟩

/--
Metastability and positive escape yield two genuine physical outcomes.
Neither original argument determines whether the selected state is ontically
complete; therefore no positive or negative ontic-branching claim follows.
-/
theorem nonvacuous_decay_realizes_sound_physical_branching
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (result : model.NonvacuousFiniteBarrierMetastableDecayAt selection) :
    model.toMetastableDecayProbabilityDescription.PhysicallySoundFor
          model.toMetastableDecayPossibilityContext model ∧
      model.toMetastableDecayProbabilityDescription.PredictivelyBranchesAt
          model selection ∧
        model.toMetastableDecayPossibilityContext.PhysicallyBranchesAt
            selection := by
  rcases result with
    ⟨inside, outgoing, barrier, below, classical, attenuated, coupling,
      positive, _calculated, positiveRate, spontaneous⟩
  have sound := model.metastable_decay_probability_description_is_sound
  have branching :
      model.toMetastableDecayProbabilityDescription.PredictivelyBranchesAt
        model selection := by
    refine
      ⟨.remainsMetastable, .escapesInto selection.exteriorChannel,
        ⟨rfl, inside⟩, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, outgoing, barrier, below, classical, attenuated,
          coupling, positive, positiveRate, spontaneous⟩
    · intro equal
      cases equal
  exact
    ⟨sound, branching,
      physically_sound_predictive_branching_implies_physical_branching
        model.toMetastableDecayProbabilityDescription
          model.toMetastableDecayPossibilityContext model selection sound
            branching⟩

/--
The complete physical content of the two-system decay comparison. Both
single-system routes and all five comparison relations must hold at the
selected data.
-/
def NonvacuousFiniteBarrierMetastableDecayComparisonAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  model.NonvacuousFiniteBarrierMetastableDecayAt
      model.lowerEnergySelection ∧
    model.NonvacuousFiniteBarrierMetastableDecayAt
        model.higherEnergySelection ∧
      model.comparableBarrierProfilesAt
          model.lowerEnergySelection.system model.lowerEnergySelection.barrier
            model.higherEnergySelection.system
              model.higherEnergySelection.barrier
                model.higherEnergySelection.regime ∧
        model.higherEnergyThan
            model.higherEnergySelection.energy
              model.lowerEnergySelection.energy ∧
          model.greaterBarrierPenetrationAt
              model.higherEnergySelection.waveConfiguration
                model.higherEnergySelection.system
                  model.higherEnergySelection.barrier
                    model.higherEnergySelection.energy
              model.lowerEnergySelection.waveConfiguration
                model.lowerEnergySelection.system
                  model.lowerEnergySelection.barrier
                    model.lowerEnergySelection.energy
                      model.higherEnergySelection.regime ∧
            model.fasterDecayRateThanAt
                model.higherEnergySelection.decayRate
                  model.lowerEnergySelection.decayRate
                    model.higherEnergySelection.regime ∧
              model.qualitativeEnergyRateTrendAt
                model.lowerEnergySelection.system
                  model.lowerEnergySelection.energy
                    model.lowerEnergySelection.decayRate
                model.higherEnergySelection.system
                  model.higherEnergySelection.energy
                    model.higherEnergySelection.decayRate
                      model.higherEnergySelection.regime

/-- The selected metastable component as role-typed physical data. -/
def selectedFiniteBarrierDecayComponent
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) :
    FiniteBarrierDecayComponent State Channel Barrier where
  interiorState := selection.interiorState
  exteriorChannel := selection.exteriorChannel
  barrier := selection.barrier

/-- The selected under-barrier escape activity as role-typed physical data. -/
def selectedUnderBarrierEscapeActivity
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) :
    UnderBarrierEscapeActivity Energy Wave Rate where
  energy := selection.energy
  waveConfiguration := selection.waveConfiguration
  decayRate := selection.decayRate

/-- The selected escape activity with one paper-local derivation. -/
def selectedUnderBarrierEscapeDerivationSourceActivity
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    UnderBarrierEscapeDerivationSourceActivity
      Energy Wave Rate Derivation where
  escapeActivity := selectedUnderBarrierEscapeActivity selection
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The spontaneous-decay phenomenon selected by one decay route. -/
def selectedSpontaneousMetastableDecayPhenomenon
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) :
    SpontaneousMetastableDecayPhenomenon System Channel Rate where
  system := selection.system
  exteriorChannel := selection.exteriorChannel
  decayRate := selection.decayRate

/-!
The mechanistic projection separates the roles repeated by both original
papers. The metastable interior, outgoing channel, and finite barrier form the
component. The attenuated but nonzero under-barrier wave is its activity. The
selected system organizes that component below the barrier, and the calculated
escape probability and rate produce the spontaneous-decay phenomenon. This
projection does not classify the rate as objective chance or explain the time
of an individual decay event.
-/
def toMechanisticExplanationContext
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) :
    MechanisticExplanationContext
      (FiniteBarrierDecayComponent State Channel Barrier)
      (UnderBarrierEscapeActivity Energy Wave Rate)
      System
      (SpontaneousMetastableDecayPhenomenon System Channel Rate)
      Regime where
  componentIn := fun component organization regime =>
    component = selectedFiniteBarrierDecayComponent selection ∧
      organization = selection.system ∧
        regime = selection.regime ∧
          model.metastableInteriorStateAt
              organization component.interiorState regime ∧
            model.exteriorOutgoingChannelAt
                organization component.exteriorChannel regime ∧
              model.finiteBarrierSeparatesAt
                component.barrier component.interiorState
                  component.exteriorChannel organization regime
  activityOf := fun activity component regime =>
    activity = selectedUnderBarrierEscapeActivity selection ∧
      component = selectedFiniteBarrierDecayComponent selection ∧
        regime = selection.regime ∧
          model.waveAttenuatedInBarrierAt
              activity.waveConfiguration selection.system
                component.interiorState component.exteriorChannel
                  component.barrier activity.energy regime ∧
            model.nonzeroInteriorExteriorCouplingAt
              activity.waveConfiguration selection.system
                component.interiorState component.exteriorChannel
                  component.barrier activity.energy regime
  organizedAs := fun organization regime =>
    organization = selection.system ∧
      regime = selection.regime ∧
        model.selectedEnergyBelowBarrierAt
            selection.energy selection.barrier organization regime ∧
          model.classicalEscapeExcludedAt
            organization selection.interiorState selection.exteriorChannel
              selection.barrier selection.energy regime
  organizationProduces := fun organization phenomenon regime =>
    organization = selection.system ∧
      phenomenon = selectedSpontaneousMetastableDecayPhenomenon selection ∧
        regime = selection.regime ∧
          model.positiveEscapeProbabilityAt
              selection.waveConfiguration organization
                selection.interiorState phenomenon.exteriorChannel
                  selection.barrier selection.energy regime ∧
            model.decayRateObtainedFromBarrierCouplingAt
                phenomenon.decayRate selection.waveConfiguration organization
                  selection.interiorState phenomenon.exteriorChannel
                    selection.barrier selection.energy regime ∧
              model.positiveDecayRateAt
                phenomenon.decayRate organization regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = selectedSpontaneousMetastableDecayPhenomenon selection ∧
      regime = selection.regime ∧
        model.spontaneousMetastableDecayAt
          phenomenon.system phenomenon.decayRate regime

/-- The complete one-system barrier route mechanistically explains its decay. -/
def DirectMechanisticFiniteBarrierDecayExplanationAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  (model.toMechanisticExplanationContext selection).MechanisticallyExplains
    (selectedSpontaneousMetastableDecayPhenomenon selection) selection.regime

/-!
Source-sensitive mechanistic semantics. The component, selected system,
ordinary escape activity, production relations, and predicted decay agree
with the neutral projection. Activity realization additionally requires one
independently realized paper-local derivation, so the common barrier-decay
mechanism does not identify Gamow's damped radial-transfer construction with
Gurney and Condon's interior/exterior wave-overlap construction.
-/
def toSourceSensitiveMechanisticExplanationContext
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MechanisticExplanationContext
      (FiniteBarrierDecayComponent State Channel Barrier)
      (UnderBarrierEscapeDerivationSourceActivity
        Energy Wave Rate Derivation)
      System
      (SpontaneousMetastableDecayPhenomenon System Channel Rate)
      Regime where
  componentIn := fun component organization regime =>
    component = selectedFiniteBarrierDecayComponent selection ∧
      organization = selection.system ∧
        regime = selection.regime ∧
          model.metastableInteriorStateAt
              organization component.interiorState regime ∧
            model.exteriorOutgoingChannelAt
                organization component.exteriorChannel regime ∧
              model.finiteBarrierSeparatesAt
                component.barrier component.interiorState
                  component.exteriorChannel organization regime
  activityOf := fun activity component regime =>
    activity =
        selectedUnderBarrierEscapeDerivationSourceActivity
          selection sourceDerivation derivationObtains ∧
      component = selectedFiniteBarrierDecayComponent selection ∧
        regime = selection.regime ∧
          derivationObtains sourceDerivation ∧
            model.waveAttenuatedInBarrierAt
                activity.escapeActivity.waveConfiguration selection.system
                  component.interiorState component.exteriorChannel
                    component.barrier activity.escapeActivity.energy regime ∧
              model.nonzeroInteriorExteriorCouplingAt
                activity.escapeActivity.waveConfiguration selection.system
                  component.interiorState component.exteriorChannel
                    component.barrier activity.escapeActivity.energy regime
  organizedAs := fun organization regime =>
    organization = selection.system ∧
      regime = selection.regime ∧
        model.selectedEnergyBelowBarrierAt
            selection.energy selection.barrier organization regime ∧
          model.classicalEscapeExcludedAt
            organization selection.interiorState selection.exteriorChannel
              selection.barrier selection.energy regime
  organizationProduces := fun organization phenomenon regime =>
    organization = selection.system ∧
      phenomenon = selectedSpontaneousMetastableDecayPhenomenon selection ∧
        regime = selection.regime ∧
          model.positiveEscapeProbabilityAt
              selection.waveConfiguration organization
                selection.interiorState phenomenon.exteriorChannel
                  selection.barrier selection.energy regime ∧
            model.decayRateObtainedFromBarrierCouplingAt
                phenomenon.decayRate selection.waveConfiguration organization
                  selection.interiorState phenomenon.exteriorChannel
                    selection.barrier selection.energy regime ∧
              model.positiveDecayRateAt
                phenomenon.decayRate organization regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = selectedSpontaneousMetastableDecayPhenomenon selection ∧
      regime = selection.regime ∧
        model.spontaneousMetastableDecayAt
          phenomenon.system phenomenon.decayRate regime

/-- A source-sensitive mechanistic explanation of one selected decay. -/
def DirectSourceMechanisticFiniteBarrierDecayExplanationAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (model.toSourceSensitiveMechanisticExplanationContext
      selection sourceDerivation derivationObtains).MechanisticallyExplains
    (selectedSpontaneousMetastableDecayPhenomenon selection) selection.regime

theorem nonvacuous_decay_realizes_mechanistic_explanation
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (decay : model.NonvacuousFiniteBarrierMetastableDecayAt selection) :
    model.DirectMechanisticFiniteBarrierDecayExplanationAt selection := by
  rcases decay with
    ⟨metastable, exterior, barrier, belowBarrier, classicallyExcluded,
      attenuation, coupling, probability, obtained, positive, spontaneous⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨selectedFiniteBarrierDecayComponent selection,
        selectedUnderBarrierEscapeActivity selection, selection.system,
        ?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, rfl, metastable, exterior, barrier⟩
    · exact ⟨rfl, rfl, rfl, attenuation, coupling⟩
    · exact ⟨rfl, rfl, belowBarrier, classicallyExcluded⟩
    · exact ⟨rfl, rfl, rfl, probability, obtained, positive⟩
  · exact ⟨rfl, rfl, spontaneous⟩

/-!
A realized paper-local derivation and inhabited finite-barrier decay realize
the source-sensitive mechanism without consuming an established shared result
or the ordinary mechanistic explanation.
-/
theorem
    source_derivation_and_nonvacuous_decay_realize_source_mechanistic_explanation
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (decay : model.NonvacuousFiniteBarrierMetastableDecayAt selection) :
    model.DirectSourceMechanisticFiniteBarrierDecayExplanationAt
      selection sourceDerivation derivationObtains := by
  rcases decay with
    ⟨metastable, exterior, barrier, belowBarrier, classicallyExcluded,
      attenuation, coupling, probability, obtained, positive, spontaneous⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨selectedFiniteBarrierDecayComponent selection,
        selectedUnderBarrierEscapeDerivationSourceActivity
          selection sourceDerivation derivationObtains,
        selection.system, ?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, rfl, metastable, exterior, barrier⟩
    · exact
        ⟨rfl, rfl, rfl, sourceRealized, attenuation, coupling⟩
    · exact ⟨rfl, rfl, belowBarrier, classicallyExcluded⟩
    · exact ⟨rfl, rfl, rfl, probability, obtained, positive⟩
  · exact ⟨rfl, rfl, spontaneous⟩

/-- A source-sensitive decay explanation exposes its paper-local derivation. -/
theorem source_mechanistic_finite_barrier_decay_explanation_exposes_derivation
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticFiniteBarrierDecayExplanationAt
        selection sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation.1 with
    ⟨_component, _activity, _organization, _componentIn, activityOf,
      _organized, _produces⟩
  exact activityOf.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary finite-
barrier escape mechanism. The metastable component, under-barrier activity,
system organization, decay production, and spontaneous-decay prediction are
unchanged; only the independently realized source derivation is discarded.
-/
theorem
    source_mechanistic_finite_barrier_decay_explanation_entails_ordinary_explanation
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticFiniteBarrierDecayExplanationAt
        selection sourceDerivation derivationObtains) :
    model.DirectMechanisticFiniteBarrierDecayExplanationAt selection := by
  rcases explanation with
    ⟨⟨component, _sourceActivity, organization, componentIn, activityOf,
      organizedAs, produces⟩, prediction⟩
  rcases activityOf with
    ⟨rfl, componentEq, regimeEq, _sourceRealized, attenuation, coupling⟩
  exact
    ⟨⟨component, selectedUnderBarrierEscapeActivity selection, organization,
      componentIn, ⟨rfl, componentEq, regimeEq, attenuation, coupling⟩,
      organizedAs, produces⟩, prediction⟩

/--
Classify one completed finite-barrier decay as an objective chance only
through an explicit paper-local probability-role bridge. A positive escape
probability and decay rate do not, by themselves, decide whether the rate is
an objective chance, predictive probability, ensemble parameter, or another
paper-specific quantity.
-/
theorem nonvacuous_decay_with_objective_chance_semantics_realizes_chance
    {ChanceState : Type uChanceState}
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (chanceContext :
      ObjectiveChanceContext ChanceState Channel Rate Regime)
    (chanceState : ChanceState)
    (decay : model.NonvacuousFiniteBarrierMetastableDecayAt selection)
    (roleBridge :
      model.positiveEscapeProbabilityAt
          selection.waveConfiguration selection.system selection.interiorState
            selection.exteriorChannel selection.barrier selection.energy
              selection.regime ->
        model.decayRateObtainedFromBarrierCouplingAt
            selection.decayRate selection.waveConfiguration selection.system
              selection.interiorState selection.exteriorChannel
                selection.barrier selection.energy selection.regime ->
          model.positiveDecayRateAt
              selection.decayRate selection.system selection.regime ->
            model.spontaneousMetastableDecayAt
                selection.system selection.decayRate selection.regime ->
              chanceContext.objectiveChance
                chanceState selection.exteriorChannel selection.decayRate
                  selection.regime) :
    chanceContext.objectiveChance
      chanceState selection.exteriorChannel selection.decayRate
        selection.regime := by
  rcases decay with
    ⟨_metastable, _exterior, _barrier, _belowBarrier,
      _classicallyExcluded, _attenuation, _coupling, probability, obtained,
      positive, spontaneous⟩
  exact roleBridge probability obtained positive spontaneous

end FiniteBarrierDecayComparisonModel

/-- A theory using the exact selected comparison model. -/
structure FiniteBarrierDecayTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (State : Type uState)
    (Channel : Type uChannel)
    (Barrier : Type uBarrier)
    (Energy : Type uEnergy)
    (Wave : Type uWave)
    (Rate : Type uRate)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    FiniteBarrierDecayComparisonModel
      System State Channel Barrier Energy Wave Rate Regime

/-- A represented physical pair kept distinct from model and theory. -/
structure FiniteBarrierDecayWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (State : Type uState)
    (Channel : Type uChannel)
    (Barrier : Type uBarrier)
    (Energy : Type uEnergy)
    (Wave : Type uWave)
    (Rate : Type uRate)
    (Regime : Type uRegime) where
  world : World
  model :
    FiniteBarrierDecayComparisonModel
      System State Channel Barrier Energy Wave Rate Regime

/-- Every proposition retained by the shared comparison route. -/
inductive FiniteBarrierMetastableDecayClaim where
  | selectedFiniteBarrierDecaySemantics
  | lowerDecaySetup
  | lowerBarrierWaveCalculation
  | lowerEscapeRateCalculation
  | lowerSpontaneousDecayInterpretation
  | lowerDecayEstablished
  | higherDecaySetup
  | higherBarrierWaveCalculation
  | higherEscapeRateCalculation
  | higherSpontaneousDecayInterpretation
  | higherDecayEstablished
  | comparableDecaySetup
  | penetrationComparisonCalculation
  | greaterBarrierPenetration
  | rateComparisonCalculation
  | fasterDecayRate
  | energyRateTrendInterpretation
  | qualitativeEnergyRateTrend
  | comparisonRouteApplicable
  | establishedDecayComparison
deriving DecidableEq, Repr

/-- Paper-local theory and world interpretations of the exact model. -/
structure FiniteBarrierMetastableDecayInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (State : Type uState)
    (Channel : Type uChannel)
    (Barrier : Type uBarrier)
    (Energy : Type uEnergy)
    (Wave : Type uWave)
    (Rate : Type uRate)
    (Regime : Type uRegime) where
  theoryUsesFiniteBarrierDecayModel :
    Theory →
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime → Prop
  finiteBarrierDecayModelRepresentsWorld :
    FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime → World → Prop
  theoryClaim :
    Theory →
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime →
      FiniteBarrierMetastableDecayClaim → Prop
  physicalClaim :
    World →
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime →
      FiniteBarrierMetastableDecayClaim → Prop

/-- Paper-local relations together with one exact lower/higher selection. -/
structure FiniteBarrierMetastableDecayContext
    (System : Type uSystem)
    (State : Type uState)
    (Channel : Type uChannel)
    (Barrier : Type uBarrier)
    (Energy : Type uEnergy)
    (Wave : Type uWave)
    (Rate : Type uRate)
    (Regime : Type uRegime) where
  selectedLowerEnergyDecay :
    BarrierDecaySelection System State Channel Barrier Energy Wave Rate Regime
  selectedHigherEnergyDecay :
    BarrierDecaySelection System State Channel Barrier Energy Wave Rate Regime
  metastableInteriorStateAt : System → State → Regime → Prop
  exteriorOutgoingChannelAt : System → Channel → Regime → Prop
  finiteBarrierSeparatesAt :
    Barrier → State → Channel → System → Regime → Prop
  selectedEnergyBelowBarrierAt :
    Energy → Barrier → System → Regime → Prop
  classicalEscapeExcludedAt :
    System → State → Channel → Barrier → Energy → Regime → Prop
  waveAttenuatedInBarrierAt :
    Wave → System → State → Channel → Barrier → Energy → Regime → Prop
  nonzeroInteriorExteriorCouplingAt :
    Wave → System → State → Channel → Barrier → Energy → Regime → Prop
  positiveEscapeProbabilityAt :
    Wave → System → State → Channel → Barrier → Energy → Regime → Prop
  decayRateObtainedFromBarrierCouplingAt :
    Rate → Wave → System → State → Channel → Barrier → Energy → Regime → Prop
  positiveDecayRateAt : Rate → System → Regime → Prop
  spontaneousMetastableDecayAt : System → Rate → Regime → Prop
  comparableBarrierProfilesAt :
    System → Barrier → System → Barrier → Regime → Prop
  higherEnergyThan : Energy → Energy → Prop
  greaterBarrierPenetrationAt :
    Wave → System → Barrier → Energy →
      Wave → System → Barrier → Energy → Regime → Prop
  fasterDecayRateThanAt : Rate → Rate → Regime → Prop
  qualitativeEnergyRateTrendAt :
    System → Energy → Rate → System → Energy → Rate → Regime → Prop

namespace FiniteBarrierMetastableDecayContext

variable
  {System : Type uSystem}
  {State : Type uState}
  {Channel : Type uChannel}
  {Barrier : Type uBarrier}
  {Energy : Type uEnergy}
  {Wave : Type uWave}
  {Rate : Type uRate}
  {Regime : Type uRegime}
  (context :
    FiniteBarrierMetastableDecayContext
      System State Channel Barrier Energy Wave Rate Regime)

/-- The exact model induced by the context at explicit selections. -/
def modelAt
    (lower higher :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) :
    FiniteBarrierDecayComparisonModel
      System State Channel Barrier Energy Wave Rate Regime :=
  {
    lowerEnergySelection := lower
    higherEnergySelection := higher
    metastableInteriorStateAt := context.metastableInteriorStateAt
    exteriorOutgoingChannelAt := context.exteriorOutgoingChannelAt
    finiteBarrierSeparatesAt := context.finiteBarrierSeparatesAt
    selectedEnergyBelowBarrierAt := context.selectedEnergyBelowBarrierAt
    classicalEscapeExcludedAt := context.classicalEscapeExcludedAt
    waveAttenuatedInBarrierAt := context.waveAttenuatedInBarrierAt
    nonzeroInteriorExteriorCouplingAt :=
      context.nonzeroInteriorExteriorCouplingAt
    positiveEscapeProbabilityAt := context.positiveEscapeProbabilityAt
    decayRateObtainedFromBarrierCouplingAt :=
      context.decayRateObtainedFromBarrierCouplingAt
    positiveDecayRateAt := context.positiveDecayRateAt
    spontaneousMetastableDecayAt := context.spontaneousMetastableDecayAt
    comparableBarrierProfilesAt := context.comparableBarrierProfilesAt
    higherEnergyThan := context.higherEnergyThan
    greaterBarrierPenetrationAt := context.greaterBarrierPenetrationAt
    fasterDecayRateThanAt := context.fasterDecayRateThanAt
    qualitativeEnergyRateTrendAt := context.qualitativeEnergyRateTrendAt
  }

/-- Exact equality with the one paper-selected comparison model. -/
def SelectedFiniteBarrierDecaySemanticsAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  model = context.modelAt
    context.selectedLowerEnergyDecay context.selectedHigherEnergyDecay

def SelectedMetastableDecaySetupAt
    (_context :
      FiniteBarrierMetastableDecayContext
        System State Channel Barrier Energy Wave Rate Regime)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  model.metastableInteriorStateAt
      selection.system selection.interiorState selection.regime ∧
    model.exteriorOutgoingChannelAt
        selection.system selection.exteriorChannel selection.regime ∧
      model.finiteBarrierSeparatesAt
          selection.barrier selection.interiorState selection.exteriorChannel
            selection.system selection.regime ∧
        model.selectedEnergyBelowBarrierAt
            selection.energy selection.barrier selection.system selection.regime ∧
          model.classicalEscapeExcludedAt
            selection.system selection.interiorState selection.exteriorChannel
              selection.barrier selection.energy selection.regime

/-- Exact output of the paper-local barrier-wave calculation. -/
def BarrierWaveCalculationAt
    (_context :
      FiniteBarrierMetastableDecayContext
        System State Channel Barrier Energy Wave Rate Regime)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  _context.SelectedMetastableDecaySetupAt model selection →
    model.waveAttenuatedInBarrierAt
        selection.waveConfiguration selection.system selection.interiorState
          selection.exteriorChannel selection.barrier selection.energy
            selection.regime ∧
      model.nonzeroInteriorExteriorCouplingAt
        selection.waveConfiguration selection.system selection.interiorState
          selection.exteriorChannel selection.barrier selection.energy
            selection.regime

/-- The separate escape-probability and decay-rate calculation. -/
def EscapeRateCalculationAt
    (_context :
      FiniteBarrierMetastableDecayContext
        System State Channel Barrier Energy Wave Rate Regime)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  _context.SelectedMetastableDecaySetupAt model selection →
    _context.BarrierWaveCalculationAt model selection →
      model.positiveEscapeProbabilityAt
          selection.waveConfiguration selection.system selection.interiorState
            selection.exteriorChannel selection.barrier selection.energy
              selection.regime ∧
        model.decayRateObtainedFromBarrierCouplingAt
            selection.decayRate selection.waveConfiguration selection.system
              selection.interiorState selection.exteriorChannel
                selection.barrier selection.energy selection.regime ∧
          model.positiveDecayRateAt
            selection.decayRate selection.system selection.regime

/-- Paper-local interpretation of a calculated positive rate. -/
def SpontaneousDecayInterpretationAt
    (_context :
      FiniteBarrierMetastableDecayContext
        System State Channel Barrier Energy Wave Rate Regime)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  model.nonzeroInteriorExteriorCouplingAt
      selection.waveConfiguration selection.system selection.interiorState
        selection.exteriorChannel selection.barrier selection.energy
          selection.regime →
    model.positiveEscapeProbabilityAt
        selection.waveConfiguration selection.system selection.interiorState
          selection.exteriorChannel selection.barrier selection.energy
            selection.regime →
      model.positiveDecayRateAt
          selection.decayRate selection.system selection.regime →
        model.spontaneousMetastableDecayAt
          selection.system selection.decayRate selection.regime

def FiniteBarrierDecayRouteApplicableAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  context.SelectedMetastableDecaySetupAt model selection ∧
    context.BarrierWaveCalculationAt model selection ∧
      context.EscapeRateCalculationAt model selection ∧
        context.SpontaneousDecayInterpretationAt model selection

def EstablishedFiniteBarrierMetastableDecayAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  context.SelectedMetastableDecaySetupAt model selection ∧
    model.waveAttenuatedInBarrierAt
        selection.waveConfiguration selection.system selection.interiorState
          selection.exteriorChannel selection.barrier selection.energy
            selection.regime ∧
      model.nonzeroInteriorExteriorCouplingAt
          selection.waveConfiguration selection.system selection.interiorState
            selection.exteriorChannel selection.barrier selection.energy
              selection.regime ∧
        model.positiveEscapeProbabilityAt
            selection.waveConfiguration selection.system selection.interiorState
              selection.exteriorChannel selection.barrier selection.energy
                selection.regime ∧
          model.decayRateObtainedFromBarrierCouplingAt
              selection.decayRate selection.waveConfiguration selection.system
                selection.interiorState selection.exteriorChannel
                  selection.barrier selection.energy selection.regime ∧
            model.positiveDecayRateAt
                selection.decayRate selection.system selection.regime ∧
              model.spontaneousMetastableDecayAt
                selection.system selection.decayRate selection.regime

theorem established_decay_iff_nonvacuous
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime) :
    context.EstablishedFiniteBarrierMetastableDecayAt model selection ↔
      model.NonvacuousFiniteBarrierMetastableDecayAt selection := by
  constructor
  · rintro ⟨setup, attenuation, coupling, probability, obtained, positive,
      spontaneous⟩
    exact
      ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
        setup.2.2.2.2, attenuation, coupling, probability, obtained, positive,
        spontaneous⟩
  · rintro ⟨metastable, exterior, barrier, belowBarrier, classicallyExcluded,
      attenuation, coupling, probability, obtained, positive, spontaneous⟩
    exact
      ⟨⟨metastable, exterior, barrier, belowBarrier, classicallyExcluded⟩,
        attenuation, coupling, probability, obtained, positive, spontaneous⟩

theorem setup_calculations_and_interpretation_make_decay_route_applicable
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (setup : context.SelectedMetastableDecaySetupAt model selection)
    (wave : context.BarrierWaveCalculationAt model selection)
    (rate : context.EscapeRateCalculationAt model selection)
    (interpretation :
      context.SpontaneousDecayInterpretationAt model selection) :
    context.FiniteBarrierDecayRouteApplicableAt model selection :=
  ⟨setup, wave, rate, interpretation⟩

/-- The applicable route directly exposes the inhabited one-decay result. -/
theorem applicable_decay_route_exhibits_nonvacuous_finite_barrier_decay
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (applicable :
      context.FiniteBarrierDecayRouteApplicableAt model selection) :
    model.NonvacuousFiniteBarrierMetastableDecayAt selection := by
  rcases applicable with
    ⟨setup, waveCalculation, rateCalculation, interpretation⟩
  rcases waveCalculation setup with ⟨attenuation, coupling⟩
  rcases rateCalculation setup waveCalculation with
    ⟨probability, obtained, positive⟩
  have spontaneous := interpretation coupling probability positive
  exact
    ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2, attenuation, coupling, probability, obtained,
      positive, spontaneous⟩

/--
The complete one-system technical route directly realizes the mechanistic
explanation. This source-facing projection does not require an established
single-decay endpoint or the later two-system energy-rate comparison.
-/
theorem applicable_decay_route_realizes_mechanistic_explanation
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (applicable : context.FiniteBarrierDecayRouteApplicableAt model selection) :
    model.DirectMechanisticFiniteBarrierDecayExplanationAt selection :=
  model.nonvacuous_decay_realizes_mechanistic_explanation selection
    (context.applicable_decay_route_exhibits_nonvacuous_finite_barrier_decay
      model selection applicable)

/-!
A realized paper-local derivation and the complete applicable route yield the
source-sensitive mechanism directly, without consuming an established decay
or the ordinary mechanistic explanation.
-/
theorem
    source_derivation_and_applicable_decay_route_realize_source_mechanistic_explanation
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.FiniteBarrierDecayRouteApplicableAt model selection) :
    model.DirectSourceMechanisticFiniteBarrierDecayExplanationAt
      selection sourceDerivation derivationObtains :=
  model
    |>.source_derivation_and_nonvacuous_decay_realize_source_mechanistic_explanation
      selection sourceDerivation derivationObtains sourceRealized
        (context
          |>.applicable_decay_route_exhibits_nonvacuous_finite_barrier_decay
            model selection applicable)

theorem applicable_decay_route_establishes_finite_barrier_metastable_decay
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (applicable : context.FiniteBarrierDecayRouteApplicableAt model selection) :
    context.EstablishedFiniteBarrierMetastableDecayAt model selection := by
  rcases applicable with ⟨setup, wave, rate, interpretation⟩
  rcases wave setup with ⟨attenuation, coupling⟩
  rcases rate setup wave with ⟨probability, obtained, positive⟩
  have spontaneous := interpretation coupling probability positive
  exact
    ⟨setup, attenuation, coupling, probability, obtained, positive,
      spontaneous⟩

theorem established_decay_exposes_complete_route
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (established :
      context.EstablishedFiniteBarrierMetastableDecayAt model selection) :
    context.FiniteBarrierDecayRouteApplicableAt model selection :=
  by
    rcases established with
      ⟨setup, attenuation, coupling, probability, obtained, positive,
        spontaneous⟩
    exact
      ⟨setup,
        (fun _setup => ⟨attenuation, coupling⟩),
        (fun _setup _wave => ⟨probability, obtained, positive⟩),
        (fun _coupling _probability _positive => spontaneous)⟩

theorem established_decay_exposes_barrier_outputs
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (established :
      context.EstablishedFiniteBarrierMetastableDecayAt model selection) :
    model.waveAttenuatedInBarrierAt
        selection.waveConfiguration selection.system selection.interiorState
          selection.exteriorChannel selection.barrier selection.energy
            selection.regime ∧
      model.nonzeroInteriorExteriorCouplingAt
        selection.waveConfiguration selection.system selection.interiorState
          selection.exteriorChannel selection.barrier selection.energy
            selection.regime :=
  by
    rcases established with
      ⟨_setup, attenuation, coupling, _rest⟩
    exact ⟨attenuation, coupling⟩

theorem established_decay_exposes_rate_and_spontaneous_decay
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (established :
      context.EstablishedFiniteBarrierMetastableDecayAt model selection) :
    model.positiveEscapeProbabilityAt
        selection.waveConfiguration selection.system selection.interiorState
          selection.exteriorChannel selection.barrier selection.energy
            selection.regime ∧
      model.decayRateObtainedFromBarrierCouplingAt
          selection.decayRate selection.waveConfiguration selection.system
            selection.interiorState selection.exteriorChannel
              selection.barrier selection.energy selection.regime ∧
        model.positiveDecayRateAt
            selection.decayRate selection.system selection.regime ∧
          model.spontaneousMetastableDecayAt
            selection.system selection.decayRate selection.regime :=
  by
    rcases established with
      ⟨_setup, _attenuation, _coupling,
        probability, obtained, positive, spontaneous⟩
    exact ⟨probability, obtained, positive, spontaneous⟩

/-- An established one-system route realizes its mechanistic explanation. -/
theorem established_decay_realizes_mechanistic_explanation
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (established :
      context.EstablishedFiniteBarrierMetastableDecayAt model selection) :
    model.DirectMechanisticFiniteBarrierDecayExplanationAt selection :=
  model.nonvacuous_decay_realizes_mechanistic_explanation selection
    ((context.established_decay_iff_nonvacuous model selection).mp established)

/--
An established technical decay realizes an objective-chance assignment only
after a paper-local bridge classifies its calculated positive rate and
spontaneous-decay interpretation in that role.
-/
theorem established_decay_with_objective_chance_semantics_realizes_chance
    {ChanceState : Type uChanceState}
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (chanceContext :
      ObjectiveChanceContext ChanceState Channel Rate Regime)
    (chanceState : ChanceState)
    (established :
      context.EstablishedFiniteBarrierMetastableDecayAt model selection)
    (roleBridge :
      model.positiveEscapeProbabilityAt
          selection.waveConfiguration selection.system selection.interiorState
            selection.exteriorChannel selection.barrier selection.energy
              selection.regime ->
        model.decayRateObtainedFromBarrierCouplingAt
            selection.decayRate selection.waveConfiguration selection.system
              selection.interiorState selection.exteriorChannel
                selection.barrier selection.energy selection.regime ->
          model.positiveDecayRateAt
              selection.decayRate selection.system selection.regime ->
            model.spontaneousMetastableDecayAt
                selection.system selection.decayRate selection.regime ->
              chanceContext.objectiveChance
                chanceState selection.exteriorChannel selection.decayRate
                  selection.regime) :
    chanceContext.objectiveChance
      chanceState selection.exteriorChannel selection.decayRate
        selection.regime :=
  model.nonvacuous_decay_with_objective_chance_semantics_realizes_chance
    selection chanceContext chanceState
      ((context.established_decay_iff_nonvacuous model selection).mp
        established)
      roleBridge

def ComparableDecaySetupAt
    (_context :
      FiniteBarrierMetastableDecayContext
        System State Channel Barrier Energy Wave Rate Regime)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  _context.SelectedMetastableDecaySetupAt model model.lowerEnergySelection ∧
    _context.SelectedMetastableDecaySetupAt model model.higherEnergySelection ∧
      model.comparableBarrierProfilesAt
          model.lowerEnergySelection.system model.lowerEnergySelection.barrier
            model.higherEnergySelection.system model.higherEnergySelection.barrier
              model.higherEnergySelection.regime ∧
        model.higherEnergyThan
          model.higherEnergySelection.energy model.lowerEnergySelection.energy

/--
The exact pre-calculation two-decay setup. It retains both metastable barrier
setups, comparable barrier profiles, and the selected energy ordering, but no
wave, rate, or qualitative-trend output.
-/
def SelectedComparableDecaySetupAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  context.SelectedFiniteBarrierDecaySemanticsAt model ∧
    context.ComparableDecaySetupAt model

def PenetrationComparisonCalculationAt
    (_context :
      FiniteBarrierMetastableDecayContext
        System State Channel Barrier Energy Wave Rate Regime)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  _context.ComparableDecaySetupAt model →
    model.greaterBarrierPenetrationAt
      model.higherEnergySelection.waveConfiguration
        model.higherEnergySelection.system model.higherEnergySelection.barrier
          model.higherEnergySelection.energy
      model.lowerEnergySelection.waveConfiguration
        model.lowerEnergySelection.system model.lowerEnergySelection.barrier
          model.lowerEnergySelection.energy model.higherEnergySelection.regime

def RateComparisonCalculationAt
    (_context :
      FiniteBarrierMetastableDecayContext
        System State Channel Barrier Energy Wave Rate Regime)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  _context.ComparableDecaySetupAt model →
    model.greaterBarrierPenetrationAt
        model.higherEnergySelection.waveConfiguration
          model.higherEnergySelection.system model.higherEnergySelection.barrier
            model.higherEnergySelection.energy
        model.lowerEnergySelection.waveConfiguration
          model.lowerEnergySelection.system model.lowerEnergySelection.barrier
            model.lowerEnergySelection.energy model.higherEnergySelection.regime →
      model.fasterDecayRateThanAt
        model.higherEnergySelection.decayRate
          model.lowerEnergySelection.decayRate model.higherEnergySelection.regime

def EnergyRateTrendInterpretationAt
    (_context :
      FiniteBarrierMetastableDecayContext
        System State Channel Barrier Energy Wave Rate Regime)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  model.comparableBarrierProfilesAt
      model.lowerEnergySelection.system model.lowerEnergySelection.barrier
        model.higherEnergySelection.system model.higherEnergySelection.barrier
          model.higherEnergySelection.regime →
    model.higherEnergyThan
        model.higherEnergySelection.energy model.lowerEnergySelection.energy →
      model.fasterDecayRateThanAt
          model.higherEnergySelection.decayRate
            model.lowerEnergySelection.decayRate
              model.higherEnergySelection.regime →
        model.qualitativeEnergyRateTrendAt
          model.lowerEnergySelection.system model.lowerEnergySelection.energy
            model.lowerEnergySelection.decayRate
          model.higherEnergySelection.system model.higherEnergySelection.energy
            model.higherEnergySelection.decayRate
              model.higherEnergySelection.regime

def FiniteBarrierEnergyRateRouteApplicableAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  context.SelectedFiniteBarrierDecaySemanticsAt model ∧
    context.EstablishedFiniteBarrierMetastableDecayAt
        model model.lowerEnergySelection ∧
      context.EstablishedFiniteBarrierMetastableDecayAt
          model model.higherEnergySelection ∧
        context.ComparableDecaySetupAt model ∧
          context.PenetrationComparisonCalculationAt model ∧
            context.RateComparisonCalculationAt model ∧
              context.EnergyRateTrendInterpretationAt model

def EstablishedFiniteBarrierMetastableDecayComparisonAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  context.SelectedFiniteBarrierDecaySemanticsAt model ∧
    model.NonvacuousFiniteBarrierMetastableDecayComparisonAt

theorem established_comparison_iff_selected_nonvacuous
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) :
    context.EstablishedFiniteBarrierMetastableDecayComparisonAt model ↔
      context.SelectedFiniteBarrierDecaySemanticsAt model ∧
        model.NonvacuousFiniteBarrierMetastableDecayComparisonAt :=
  Iff.rfl

theorem decay_results_and_comparison_calculations_make_route_applicable
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selected : context.SelectedFiniteBarrierDecaySemanticsAt model)
    (lowerDecay :
      context.EstablishedFiniteBarrierMetastableDecayAt
        model model.lowerEnergySelection)
    (higherDecay :
      context.EstablishedFiniteBarrierMetastableDecayAt
        model model.higherEnergySelection)
    (comparisonSetup : context.ComparableDecaySetupAt model)
    (penetration : context.PenetrationComparisonCalculationAt model)
    (rate : context.RateComparisonCalculationAt model)
    (interpretation : context.EnergyRateTrendInterpretationAt model) :
    context.FiniteBarrierEnergyRateRouteApplicableAt model :=
  ⟨selected, lowerDecay, higherDecay, comparisonSetup,
    penetration, rate, interpretation⟩

theorem applicable_comparison_route_establishes_finite_barrier_decay_trend
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (applicable : context.FiniteBarrierEnergyRateRouteApplicableAt model) :
    context.EstablishedFiniteBarrierMetastableDecayComparisonAt model := by
  rcases applicable with
    ⟨selected, lowerDecay, higherDecay, comparisonSetup,
      penetrationCalculation, rateCalculation, interpretation⟩
  have penetration := penetrationCalculation comparisonSetup
  have faster := rateCalculation comparisonSetup penetration
  have trend :=
    interpretation comparisonSetup.2.2.1 comparisonSetup.2.2.2 faster
  have lowerDirect :=
    (context.established_decay_iff_nonvacuous
      model model.lowerEnergySelection).mp lowerDecay
  have higherDirect :=
    (context.established_decay_iff_nonvacuous
      model model.higherEnergySelection).mp higherDecay
  exact
    ⟨selected, lowerDirect, higherDirect, comparisonSetup.2.2.1,
      comparisonSetup.2.2.2, penetration, faster, trend⟩

theorem established_comparison_exposes_selected_semantics
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (established :
      context.EstablishedFiniteBarrierMetastableDecayComparisonAt model) :
    context.SelectedFiniteBarrierDecaySemanticsAt model :=
  established.1

theorem established_comparison_exposes_complete_route
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (established :
      context.EstablishedFiniteBarrierMetastableDecayComparisonAt model) :
    context.FiniteBarrierEnergyRateRouteApplicableAt model :=
  by
    rcases established with
      ⟨selected, lowerDirect, higherDirect, comparable, ordered,
        penetration, faster, trend⟩
    have lowerDecay :=
      (context.established_decay_iff_nonvacuous
        model model.lowerEnergySelection).mpr lowerDirect
    have higherDecay :=
      (context.established_decay_iff_nonvacuous
        model model.higherEnergySelection).mpr higherDirect
    have lowerRoute :=
      context.established_decay_exposes_complete_route
        model model.lowerEnergySelection lowerDecay
    have higherRoute :=
      context.established_decay_exposes_complete_route
        model model.higherEnergySelection higherDecay
    have comparisonSetup : context.ComparableDecaySetupAt model :=
      ⟨lowerRoute.1, higherRoute.1, comparable, ordered⟩
    exact
      ⟨selected, lowerDecay, higherDecay, comparisonSetup,
        (fun _setup => penetration),
        (fun _setup _penetration => faster),
        (fun _comparable _ordered _faster => trend)⟩

theorem established_comparison_exposes_both_decay_results
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (established :
      context.EstablishedFiniteBarrierMetastableDecayComparisonAt model) :
    context.EstablishedFiniteBarrierMetastableDecayAt
        model model.lowerEnergySelection ∧
      context.EstablishedFiniteBarrierMetastableDecayAt
        model model.higherEnergySelection :=
  ⟨(context.established_decay_iff_nonvacuous
      model model.lowerEnergySelection).mpr established.2.1,
    (context.established_decay_iff_nonvacuous
      model model.higherEnergySelection).mpr established.2.2.1⟩

/-- A completed comparison contains two independently explained decays. -/
theorem established_comparison_realizes_both_mechanistic_decay_explanations
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (established :
      context.EstablishedFiniteBarrierMetastableDecayComparisonAt model) :
    model.DirectMechanisticFiniteBarrierDecayExplanationAt
        model.lowerEnergySelection ∧
      model.DirectMechanisticFiniteBarrierDecayExplanationAt
        model.higherEnergySelection := by
  have decays :=
    context.established_comparison_exposes_both_decay_results established
  exact
    ⟨context.established_decay_realizes_mechanistic_explanation
        model model.lowerEnergySelection decays.1,
      context.established_decay_realizes_mechanistic_explanation
        model model.higherEnergySelection decays.2⟩

theorem established_comparison_exposes_qualified_energy_rate_trend
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (established :
      context.EstablishedFiniteBarrierMetastableDecayComparisonAt model) :
    model.comparableBarrierProfilesAt
        model.lowerEnergySelection.system model.lowerEnergySelection.barrier
          model.higherEnergySelection.system model.higherEnergySelection.barrier
            model.higherEnergySelection.regime ∧
      model.higherEnergyThan
          model.higherEnergySelection.energy model.lowerEnergySelection.energy ∧
        model.greaterBarrierPenetrationAt
            model.higherEnergySelection.waveConfiguration
              model.higherEnergySelection.system
                model.higherEnergySelection.barrier
                  model.higherEnergySelection.energy
            model.lowerEnergySelection.waveConfiguration
              model.lowerEnergySelection.system model.lowerEnergySelection.barrier
                model.lowerEnergySelection.energy
                  model.higherEnergySelection.regime ∧
          model.fasterDecayRateThanAt
              model.higherEnergySelection.decayRate
                model.lowerEnergySelection.decayRate
                  model.higherEnergySelection.regime ∧
            model.qualitativeEnergyRateTrendAt
              model.lowerEnergySelection.system model.lowerEnergySelection.energy
                model.lowerEnergySelection.decayRate
              model.higherEnergySelection.system
                model.higherEnergySelection.energy
                  model.higherEnergySelection.decayRate
                    model.higherEnergySelection.regime :=
  ⟨established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.1,
    established.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2⟩

theorem established_decay_exhibits_nonvacuous_finite_barrier_route
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selection :
      BarrierDecaySelection
        System State Channel Barrier Energy Wave Rate Regime)
    (established :
      context.EstablishedFiniteBarrierMetastableDecayAt model selection) :
    model.NonvacuousFiniteBarrierMetastableDecayAt selection := by
  exact (context.established_decay_iff_nonvacuous model selection).mp established

theorem established_comparison_exhibits_nonvacuous_finite_barrier_decay
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (established :
      context.EstablishedFiniteBarrierMetastableDecayComparisonAt model) :
    model.NonvacuousFiniteBarrierMetastableDecayComparisonAt := by
  exact established.2

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) :
    FiniteBarrierDecayTheory
      Theory System State Channel Barrier Energy Wave Rate Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) :
    FiniteBarrierDecayWorld
      World System State Channel Barrier Energy Wave Rate Regime :=
  ⟨world, model⟩

def ClaimHoldsAt
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) :
    FiniteBarrierMetastableDecayClaim → Prop
  | .selectedFiniteBarrierDecaySemantics =>
      context.SelectedFiniteBarrierDecaySemanticsAt model
  | .lowerDecaySetup =>
      context.SelectedMetastableDecaySetupAt model model.lowerEnergySelection
  | .lowerBarrierWaveCalculation =>
      context.BarrierWaveCalculationAt model model.lowerEnergySelection
  | .lowerEscapeRateCalculation =>
      context.EscapeRateCalculationAt model model.lowerEnergySelection
  | .lowerSpontaneousDecayInterpretation =>
      context.SpontaneousDecayInterpretationAt
        model model.lowerEnergySelection
  | .lowerDecayEstablished =>
      context.EstablishedFiniteBarrierMetastableDecayAt
        model model.lowerEnergySelection
  | .higherDecaySetup =>
      context.SelectedMetastableDecaySetupAt model model.higherEnergySelection
  | .higherBarrierWaveCalculation =>
      context.BarrierWaveCalculationAt model model.higherEnergySelection
  | .higherEscapeRateCalculation =>
      context.EscapeRateCalculationAt model model.higherEnergySelection
  | .higherSpontaneousDecayInterpretation =>
      context.SpontaneousDecayInterpretationAt
        model model.higherEnergySelection
  | .higherDecayEstablished =>
      context.EstablishedFiniteBarrierMetastableDecayAt
        model model.higherEnergySelection
  | .comparableDecaySetup => context.ComparableDecaySetupAt model
  | .penetrationComparisonCalculation =>
      context.PenetrationComparisonCalculationAt model
  | .greaterBarrierPenetration =>
      model.greaterBarrierPenetrationAt
        model.higherEnergySelection.waveConfiguration
          model.higherEnergySelection.system model.higherEnergySelection.barrier
            model.higherEnergySelection.energy
        model.lowerEnergySelection.waveConfiguration
          model.lowerEnergySelection.system model.lowerEnergySelection.barrier
            model.lowerEnergySelection.energy model.higherEnergySelection.regime
  | .rateComparisonCalculation =>
      context.RateComparisonCalculationAt model
  | .fasterDecayRate =>
      model.fasterDecayRateThanAt
        model.higherEnergySelection.decayRate
          model.lowerEnergySelection.decayRate model.higherEnergySelection.regime
  | .energyRateTrendInterpretation =>
      context.EnergyRateTrendInterpretationAt model
  | .qualitativeEnergyRateTrend =>
      model.qualitativeEnergyRateTrendAt
        model.lowerEnergySelection.system model.lowerEnergySelection.energy
          model.lowerEnergySelection.decayRate
        model.higherEnergySelection.system model.higherEnergySelection.energy
          model.higherEnergySelection.decayRate model.higherEnergySelection.regime
  | .comparisonRouteApplicable =>
      context.FiniteBarrierEnergyRateRouteApplicableAt model
  | .establishedDecayComparison =>
      context.EstablishedFiniteBarrierMetastableDecayComparisonAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteBarrierMetastableDecayInterpretation
        Theory World System State Channel Barrier Energy Wave Rate Regime) :
    TheoryModelContext
      (FiniteBarrierDecayWorld
        World System State Channel Barrier Energy Wave Rate Regime)
      (FiniteBarrierDecayTheory
        Theory System State Channel Barrier Energy Wave Rate Regime)
      (FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
      FiniteBarrierMetastableDecayClaim Unit where
  modelOf model theoryUse :=
    model = theoryUse.model ∧
      context.SelectedComparableDecaySetupAt model ∧
        interpretation.theoryUsesFiniteBarrierDecayModel theoryUse.theory model
  represents model representedWorld _ :=
    model = representedWorld.model ∧
      context.SelectedComparableDecaySetupAt model ∧
        interpretation.finiteBarrierDecayModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedFiniteBarrierDecaySemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesFiniteBarrierDecayModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.finiteBarrierDecayModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

theorem established_comparison_realizes_every_shared_claim
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (established :
      context.EstablishedFiniteBarrierMetastableDecayComparisonAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  have lowerDecay :=
    (context.established_decay_iff_nonvacuous
      model model.lowerEnergySelection).mpr established.2.1
  have higherDecay :=
    (context.established_decay_iff_nonvacuous
      model model.higherEnergySelection).mpr established.2.2.1
  have lowerRoute :=
    context.established_decay_exposes_complete_route
      model model.lowerEnergySelection lowerDecay
  have higherRoute :=
    context.established_decay_exposes_complete_route
      model model.higherEnergySelection higherDecay
  have comparisonRoute :=
    context.established_comparison_exposes_complete_route established
  have comparisonSetup := comparisonRoute.2.2.2.1
  have penetrationCalculation := comparisonRoute.2.2.2.2.1
  have rateCalculation := comparisonRoute.2.2.2.2.2.1
  have trendInterpretation := comparisonRoute.2.2.2.2.2.2
  intro claim
  cases claim with
  | selectedFiniteBarrierDecaySemantics => exact established.1
  | lowerDecaySetup => exact lowerRoute.1
  | lowerBarrierWaveCalculation => exact lowerRoute.2.1
  | lowerEscapeRateCalculation => exact lowerRoute.2.2.1
  | lowerSpontaneousDecayInterpretation => exact lowerRoute.2.2.2
  | lowerDecayEstablished => exact lowerDecay
  | higherDecaySetup => exact higherRoute.1
  | higherBarrierWaveCalculation => exact higherRoute.2.1
  | higherEscapeRateCalculation => exact higherRoute.2.2.1
  | higherSpontaneousDecayInterpretation => exact higherRoute.2.2.2
  | higherDecayEstablished => exact higherDecay
  | comparableDecaySetup => exact comparisonSetup
  | penetrationComparisonCalculation => exact penetrationCalculation
  | greaterBarrierPenetration => exact established.2.2.2.2.2.1
  | rateComparisonCalculation => exact rateCalculation
  | fasterDecayRate => exact established.2.2.2.2.2.2.1
  | energyRateTrendInterpretation => exact trendInterpretation
  | qualitativeEnergyRateTrend => exact established.2.2.2.2.2.2.2
  | comparisonRouteApplicable => exact comparisonRoute
  | establishedDecayComparison => exact established

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteBarrierMetastableDecayInterpretation
        Theory World System State Channel Barrier Energy Wave Rate Regime)
    (theory : Theory)
    (world : World)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  let theoryUse := theoryAt theory model
  let representedWorld := worldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedFiniteBarrierMetastableDecayAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteBarrierMetastableDecayInterpretation
        Theory World System State Channel Barrier Energy Wave Rate Regime)
    (theory : Theory)
    (world : World)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime) : Prop :=
  context.EstablishedFiniteBarrierMetastableDecayComparisonAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteBarrierMetastableDecayInterpretation
        Theory World System State Channel Barrier Energy Wave Rate Regime)
    (theory : Theory)
    (world : World)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (selectedSetup : context.SelectedComparableDecaySetupAt model)
    (theoryUses : interpretation.theoryUsesFiniteBarrierDecayModel theory model)
    (represents :
      interpretation.finiteBarrierDecayModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim, context.ClaimHoldsAt model claim →
        interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim, context.ClaimHoldsAt model claim →
        interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_comparable_decay_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteBarrierMetastableDecayInterpretation
        Theory World System State Channel Barrier Energy Wave Rate Regime}
    {theory : Theory}
    {world : World}
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedComparableDecaySetupAt model :=
  grounding.1.1.2.1

theorem established_comparison_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteBarrierMetastableDecayInterpretation
        Theory World System State Channel Barrier Energy Wave Rate Regime)
    (theory : Theory)
    (world : World)
    (model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime)
    (established :
      context.EstablishedFiniteBarrierMetastableDecayComparisonAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedFiniteBarrierMetastableDecayAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_decay_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteBarrierMetastableDecayInterpretation
        Theory World System State Channel Barrier Energy Wave Rate Regime}
    {theory : Theory}
    {world : World}
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (grounded :
      context.TheoryModelGroundedFiniteBarrierMetastableDecayAt
        interpretation theory world model) :
    context.FiniteBarrierEnergyRateRouteApplicableAt model :=
  context.established_comparison_exposes_complete_route grounded.1

theorem grounded_decay_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteBarrierMetastableDecayInterpretation
        Theory World System State Channel Barrier Energy Wave Rate Regime}
    {theory : Theory}
    {world : World}
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (grounded :
      context.TheoryModelGroundedFiniteBarrierMetastableDecayAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_decay_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteBarrierMetastableDecayInterpretation
        Theory World System State Channel Barrier Energy Wave Rate Regime)
    {theory : Theory}
    {world : World}
    {model :
      FiniteBarrierDecayComparisonModel
        System State Channel Barrier Energy Wave Rate Regime}
    (grounded :
      context.TheoryModelGroundedFiniteBarrierMetastableDecayAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have selected :=
    context.established_comparison_exposes_selected_semantics grounded.1
  have claimHolds :=
    context.established_comparison_realizes_every_shared_claim grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨selected, claimHolds⟩
  exact ⟨grounded.2.1.2 claim modelConclusion,
    grounded.2.2.2 claim modelConclusion⟩

namespace Countermodels

inductive TestSystem where
  | lower
  | higher
deriving DecidableEq

inductive TestEnergy where
  | lower
  | higher
deriving DecidableEq

def lowerSelection :
    BarrierDecaySelection
      TestSystem Unit Unit Unit TestEnergy Unit Unit Unit :=
  ⟨.lower, (), (), (), .lower, (), (), ()⟩

def higherSelection :
    BarrierDecaySelection
      TestSystem Unit Unit Unit TestEnergy Unit Unit Unit :=
  ⟨.higher, (), (), (), .higher, (), (), ()⟩

def testContext
    (setup attenuation coupling probability obtained positive spontaneous
      comparable ordered penetration faster trend : Prop) :
    FiniteBarrierMetastableDecayContext
      TestSystem Unit Unit Unit TestEnergy Unit Unit Unit where
  selectedLowerEnergyDecay := lowerSelection
  selectedHigherEnergyDecay := higherSelection
  metastableInteriorStateAt := fun _ _ _ => setup
  exteriorOutgoingChannelAt := fun _ _ _ => setup
  finiteBarrierSeparatesAt := fun _ _ _ _ _ => setup
  selectedEnergyBelowBarrierAt := fun _ _ _ _ => setup
  classicalEscapeExcludedAt := fun _ _ _ _ _ _ => setup
  waveAttenuatedInBarrierAt := fun _ _ _ _ _ _ _ => attenuation
  nonzeroInteriorExteriorCouplingAt := fun _ _ _ _ _ _ _ => coupling
  positiveEscapeProbabilityAt := fun _ _ _ _ _ _ _ => probability
  decayRateObtainedFromBarrierCouplingAt :=
    fun _ _ _ _ _ _ _ _ => obtained
  positiveDecayRateAt := fun _ _ _ => positive
  spontaneousMetastableDecayAt := fun _ _ _ => spontaneous
  comparableBarrierProfilesAt := fun _ _ _ _ _ => comparable
  higherEnergyThan := fun _ _ => ordered
  greaterBarrierPenetrationAt := fun _ _ _ _ _ _ _ _ _ => penetration
  fasterDecayRateThanAt := fun _ _ _ => faster
  qualitativeEnergyRateTrendAt := fun _ _ _ _ _ _ _ => trend

def modelOf
    (context :
      FiniteBarrierMetastableDecayContext
        TestSystem Unit Unit Unit TestEnergy Unit Unit Unit) :
    FiniteBarrierDecayComparisonModel
      TestSystem Unit Unit Unit TestEnergy Unit Unit Unit :=
  context.modelAt lowerSelection higherSelection

def vacuousSingleDecayContractsWithoutSetup :=
  testContext False False False False False False
    False False False False False False

def vacuousSingleDecayModel :=
  modelOf vacuousSingleDecayContractsWithoutSetup

theorem
    implication_valued_single_decay_contracts_without_setup_are_not_directly_nonvacuous :
    vacuousSingleDecayContractsWithoutSetup.BarrierWaveCalculationAt
        vacuousSingleDecayModel lowerSelection ∧
      vacuousSingleDecayContractsWithoutSetup.EscapeRateCalculationAt
          vacuousSingleDecayModel lowerSelection ∧
        vacuousSingleDecayContractsWithoutSetup.SpontaneousDecayInterpretationAt
            vacuousSingleDecayModel lowerSelection ∧
          ¬vacuousSingleDecayModel.NonvacuousFiniteBarrierMetastableDecayAt
            lowerSelection := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro coupling
    exact False.elim coupling
  · intro direct
    exact direct.1

def setupWithoutWave :=
  testContext True False False False False False False False False False False False

theorem a_finite_classically_forbidden_barrier_does_not_supply_wave_coupling :
    setupWithoutWave.SelectedMetastableDecaySetupAt
        (modelOf setupWithoutWave) lowerSelection ∧
      ¬(modelOf setupWithoutWave).nonzeroInteriorExteriorCouplingAt
        lowerSelection.waveConfiguration lowerSelection.system
          lowerSelection.interiorState lowerSelection.exteriorChannel
            lowerSelection.barrier lowerSelection.energy lowerSelection.regime :=
  ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, id⟩

def couplingWithoutRate :=
  testContext True True True False False False False False False False False False

theorem nonzero_barrier_coupling_does_not_supply_a_positive_decay_rate :
    couplingWithoutRate.BarrierWaveCalculationAt
        (modelOf couplingWithoutRate) lowerSelection ∧
      ¬(modelOf couplingWithoutRate).positiveDecayRateAt
        lowerSelection.decayRate lowerSelection.system lowerSelection.regime := by
  constructor
  · intro _setup
    exact ⟨trivial, trivial⟩
  · exact id

def positiveRateWithoutInterpretation :=
  testContext True True True True True True False False False False False False

theorem a_positive_rate_does_not_supply_the_spontaneous_decay_interpretation :
    (modelOf positiveRateWithoutInterpretation).positiveDecayRateAt
        lowerSelection.decayRate lowerSelection.system lowerSelection.regime ∧
      ¬positiveRateWithoutInterpretation.SpontaneousDecayInterpretationAt
        (modelOf positiveRateWithoutInterpretation) lowerSelection := by
  refine ⟨trivial, ?_⟩
  intro interpretation
  exact interpretation trivial trivial trivial

/--
The selected rate and spontaneous-decay output can be declared while the
under-barrier attenuation and coupling activity is absent. Output and
prediction labels therefore do not manufacture a mechanism.
-/
def decayOutputsWithoutBarrierActivity :=
  testContext True False False True True True True False False False False False

def decayOutputsWithoutBarrierActivityModel :=
  modelOf decayOutputsWithoutBarrierActivity

theorem
    decay_outputs_without_barrier_activity_do_not_realize_mechanistic_explanation :
    let model := decayOutputsWithoutBarrierActivityModel
    let phenomenon :=
      PhysicsLogic.Framework.FiniteBarrierDecayComparisonModel.selectedSpontaneousMetastableDecayPhenomenon
        lowerSelection
    (model.toMechanisticExplanationContext lowerSelection
        |>.organizationProduces
          lowerSelection.system phenomenon lowerSelection.regime) ∧
      (model.toMechanisticExplanationContext lowerSelection
        |>.predictsPhenomenon phenomenon lowerSelection.regime) ∧
        ¬model.DirectMechanisticFiniteBarrierDecayExplanationAt
          lowerSelection := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, trivial, trivial, trivial⟩
  · exact ⟨rfl, rfl, trivial⟩
  · intro explanation
    rcases explanation.1 with
      ⟨_component, _activity, _organization, _componentIn, activityOf,
        _organized, _produces⟩
    exact activityOf.2.2.2.1

def completedSinglesWithoutComparison :=
  testContext True True True True True True True False True False False False

private theorem completedSingleWithoutComparison
    (selection :
      BarrierDecaySelection
        TestSystem Unit Unit Unit TestEnergy Unit Unit Unit) :
    completedSinglesWithoutComparison.EstablishedFiniteBarrierMetastableDecayAt
      (modelOf completedSinglesWithoutComparison) selection := by
  let model := modelOf completedSinglesWithoutComparison
  have setup :
      completedSinglesWithoutComparison.SelectedMetastableDecaySetupAt
        model selection :=
    ⟨trivial, trivial, trivial, trivial, trivial⟩
  have wave :
      completedSinglesWithoutComparison.BarrierWaveCalculationAt
        model selection := fun _ => ⟨trivial, trivial⟩
  have rate :
      completedSinglesWithoutComparison.EscapeRateCalculationAt
        model selection := fun _ _ => ⟨trivial, trivial, trivial⟩
  have interpretation :
      completedSinglesWithoutComparison.SpontaneousDecayInterpretationAt
        model selection := fun _ _ _ => trivial
  exact completedSinglesWithoutComparison
    |>.applicable_decay_route_establishes_finite_barrier_metastable_decay
      model selection
      (completedSinglesWithoutComparison
        |>.setup_calculations_and_interpretation_make_decay_route_applicable
          model selection setup wave rate interpretation)

/-!
The common one-decay route, established endpoint, and ordinary mechanistic
explanation do not determine whether Gamow's or Gurney-Condon's paper-local
derivation obtained.
-/
theorem
    completed_decay_route_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation :
    let model := modelOf completedSinglesWithoutComparison
    completedSinglesWithoutComparison.EstablishedFiniteBarrierMetastableDecayAt
        model lowerSelection ∧
      completedSinglesWithoutComparison.FiniteBarrierDecayRouteApplicableAt
          model lowerSelection ∧
        model.DirectMechanisticFiniteBarrierDecayExplanationAt
            lowerSelection ∧
          ¬model.DirectSourceMechanisticFiniteBarrierDecayExplanationAt
            lowerSelection () (fun _ : Unit => False) := by
  dsimp only
  let model := modelOf completedSinglesWithoutComparison
  have established := completedSingleWithoutComparison lowerSelection
  have route :=
    completedSinglesWithoutComparison.established_decay_exposes_complete_route
      model lowerSelection established
  have ordinary :=
    completedSinglesWithoutComparison.established_decay_realizes_mechanistic_explanation
      model lowerSelection established
  refine ⟨established, route, ordinary, ?_⟩
  intro sourced
  exact
    model.source_mechanistic_finite_barrier_decay_explanation_exposes_derivation
      lowerSelection sourced

def absentObjectiveChanceRole :
    ObjectiveChanceContext Unit Unit Unit Unit where
  objectiveChance := fun _ _ _ _ => False

/--
A complete positive-rate and spontaneous-decay route does not classify its
rate as objective chance when the paper-local probability-role relation is
absent.
-/
theorem completed_decay_does_not_supply_an_objective_chance_role :
    let model := modelOf completedSinglesWithoutComparison
    completedSinglesWithoutComparison.EstablishedFiniteBarrierMetastableDecayAt
        model lowerSelection ∧
      ¬absentObjectiveChanceRole.objectiveChance
        () lowerSelection.exteriorChannel lowerSelection.decayRate
          lowerSelection.regime := by
  dsimp [absentObjectiveChanceRole]
  exact ⟨completedSingleWithoutComparison lowerSelection, id⟩

theorem two_decay_results_without_comparable_barriers_do_not_supply_a_trend :
    let model := modelOf completedSinglesWithoutComparison
    completedSinglesWithoutComparison.EstablishedFiniteBarrierMetastableDecayAt
        model lowerSelection ∧
      completedSinglesWithoutComparison.EstablishedFiniteBarrierMetastableDecayAt
          model higherSelection ∧
        ¬model.qualitativeEnergyRateTrendAt
          lowerSelection.system lowerSelection.energy lowerSelection.decayRate
            higherSelection.system higherSelection.energy
              higherSelection.decayRate higherSelection.regime := by
  dsimp
  exact ⟨completedSingleWithoutComparison lowerSelection,
    completedSingleWithoutComparison higherSelection, id⟩

def completedContext :=
  testContext True True True True True True True True True True True True

private theorem completedDecay
    (selection :
      BarrierDecaySelection
        TestSystem Unit Unit Unit TestEnergy Unit Unit Unit) :
    completedContext.EstablishedFiniteBarrierMetastableDecayAt
      (modelOf completedContext) selection := by
  let model := modelOf completedContext
  have setup : completedContext.SelectedMetastableDecaySetupAt model selection :=
    ⟨trivial, trivial, trivial, trivial, trivial⟩
  have wave : completedContext.BarrierWaveCalculationAt model selection :=
    fun _ => ⟨trivial, trivial⟩
  have rate : completedContext.EscapeRateCalculationAt model selection :=
    fun _ _ => ⟨trivial, trivial, trivial⟩
  have interpretation :
      completedContext.SpontaneousDecayInterpretationAt model selection :=
    fun _ _ _ => trivial
  exact completedContext
    |>.applicable_decay_route_establishes_finite_barrier_metastable_decay
      model selection
      (completedContext
        |>.setup_calculations_and_interpretation_make_decay_route_applicable
          model selection setup wave rate interpretation)

def completedComparison :
    completedContext.EstablishedFiniteBarrierMetastableDecayComparisonAt
      (modelOf completedContext) := by
  let model := modelOf completedContext
  have comparisonSetup : completedContext.ComparableDecaySetupAt model :=
    ⟨⟨trivial, trivial, trivial, trivial, trivial⟩,
      ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial⟩
  have penetration :
      completedContext.PenetrationComparisonCalculationAt model :=
    fun _ => trivial
  have rate : completedContext.RateComparisonCalculationAt model :=
    fun _ _ => trivial
  have interpretation : completedContext.EnergyRateTrendInterpretationAt model :=
    fun _ _ _ => trivial
  exact completedContext
    |>.applicable_comparison_route_establishes_finite_barrier_decay_trend model
      (completedContext
        |>.decay_results_and_comparison_calculations_make_route_applicable
          model rfl (completedDecay lowerSelection)
            (completedDecay higherSelection) comparisonSetup
              penetration rate interpretation)

def rejectingInterpretation :
    FiniteBarrierMetastableDecayInterpretation
      Unit Unit TestSystem Unit Unit Unit TestEnergy Unit Unit Unit where
  theoryUsesFiniteBarrierDecayModel := fun _ _ => False
  finiteBarrierDecayModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_decay_comparison_does_not_supply_theory_model_grounding :
    completedContext.EstablishedFiniteBarrierMetastableDecayComparisonAt
        (modelOf completedContext) ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () (modelOf completedContext) := by
  refine ⟨completedComparison, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

def allClaimsDeclaredTrue :
    FiniteBarrierMetastableDecayInterpretation
      Unit Unit TestSystem Unit Unit Unit TestEnergy Unit Unit Unit where
  theoryUsesFiniteBarrierDecayModel := fun _ _ => True
  finiteBarrierDecayModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def comparisonSetupWithoutDecay :=
  testContext True False False False False False
    False True True False False False

def comparisonSetupWithoutDecayModel :=
  modelOf comparisonSetupWithoutDecay

def groundingWithoutDecayRoute :
    comparisonSetupWithoutDecay.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () comparisonSetupWithoutDecayModel := by
  apply comparisonSetupWithoutDecay.theory_model_inputs_establish_grounding
      allClaimsDeclaredTrue () () comparisonSetupWithoutDecayModel
  · exact
      ⟨rfl,
        ⟨⟨trivial, trivial, trivial, trivial, trivial⟩,
          ⟨trivial, trivial, trivial, trivial, trivial⟩,
          trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _claimHolds
    trivial
  · intro _claim _claimHolds
    trivial

theorem theory_model_grounding_does_not_supply_decay_route :
    comparisonSetupWithoutDecay.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () comparisonSetupWithoutDecayModel ∧
      ¬comparisonSetupWithoutDecay.FiniteBarrierEnergyRateRouteApplicableAt
        comparisonSetupWithoutDecayModel := by
  refine ⟨groundingWithoutDecayRoute, ?_⟩
  intro route
  exact route.2.1.2.1

theorem exact_selection_without_comparable_decay_setup_cannot_ground :
    setupWithoutWave.SelectedFiniteBarrierDecaySemanticsAt
        (modelOf setupWithoutWave) ∧
      ¬setupWithoutWave.SelectedComparableDecaySetupAt
        (modelOf setupWithoutWave) ∧
      ¬setupWithoutWave.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () (modelOf setupWithoutWave) := by
  have absentSetup :
      ¬setupWithoutWave.SelectedComparableDecaySetupAt
        (modelOf setupWithoutWave) := by
    intro selectedSetup
    exact selectedSetup.2.2.2.1
  refine ⟨rfl, absentSetup, ?_⟩
  intro grounding
  exact absentSetup
    (setupWithoutWave
      |>.theory_model_grounding_exposes_selected_comparable_decay_setup
        grounding)

theorem comparable_decay_setup_can_ground_without_decay_outputs :
    comparisonSetupWithoutDecay.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () comparisonSetupWithoutDecayModel ∧
      ¬EstablishedFiniteBarrierMetastableDecayComparisonAt
        comparisonSetupWithoutDecay comparisonSetupWithoutDecayModel := by
  refine ⟨groundingWithoutDecayRoute, ?_⟩
  intro established
  exact theory_model_grounding_does_not_supply_decay_route.2
    (comparisonSetupWithoutDecay
      |>.established_comparison_exposes_complete_route established)

theorem theory_and_world_claims_do_not_reconstruct_the_decay_calculation :
    let model := comparisonSetupWithoutDecayModel
    let semantics :=
      comparisonSetupWithoutDecay.toTheoryModelContext allClaimsDeclaredTrue
    (∀ claim, semantics.theoryEntails (theoryAt () model) claim ()) ∧
      (∀ claim, semantics.trueIn (worldAt () model) claim ()) ∧
        ¬EstablishedFiniteBarrierMetastableDecayComparisonAt
          comparisonSetupWithoutDecay model := by
  dsimp
  constructor
  · intro _claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro _claim
      exact ⟨trivial, trivial⟩
    · intro established
      exact theory_model_grounding_does_not_supply_decay_route.2
        (comparisonSetupWithoutDecay
          |>.established_comparison_exposes_complete_route established)

inductive PhysicalBarrierSystem where
  | gamowLowerNucleus
  | gamowHigherNucleus
  | gurneyLowerNucleus
  | gurneyHigherNucleus
deriving DecidableEq, Repr

inductive PhysicalBarrierState where
  | gamowInterior
  | gurneyInterior
deriving DecidableEq, Repr

inductive PhysicalBarrierChannel where
  | gamowAlphaChannel
  | gurneyAlphaChannel
deriving DecidableEq, Repr

inductive PhysicalNuclearBarrier where
  | gamowCoulombBarrier
  | gurneyCoulombBarrier
deriving DecidableEq, Repr

inductive PhysicalBarrierEnergy where
  | gamowLowerEnergy
  | gamowHigherEnergy
  | gurneyLowerEnergy
  | gurneyHigherEnergy
  | aboveBarrierEnergy
deriving DecidableEq, Repr

inductive PhysicalBarrierWave where
  | gamowLowerTunnelWave
  | gamowHigherTunnelWave
  | gurneyLowerTunnelWave
  | gurneyHigherTunnelWave
deriving DecidableEq, Repr

inductive PhysicalNuclearDecayRate where
  | gamowSlowRate
  | gamowFastRate
  | gurneySlowRate
  | gurneyFastRate
  | zeroRate
deriving DecidableEq, Repr

inductive PhysicalBarrierRegime where
  | gamowNuclearDecay
  | gurneyNuclearDecay
deriving DecidableEq, Repr

def physicalGamowLowerSelection :
    BarrierDecaySelection
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime where
  system := .gamowLowerNucleus
  interiorState := .gamowInterior
  exteriorChannel := .gamowAlphaChannel
  barrier := .gamowCoulombBarrier
  energy := .gamowLowerEnergy
  waveConfiguration := .gamowLowerTunnelWave
  decayRate := .gamowSlowRate
  regime := .gamowNuclearDecay

def physicalGamowHigherSelection :
    BarrierDecaySelection
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime where
  system := .gamowHigherNucleus
  interiorState := .gamowInterior
  exteriorChannel := .gamowAlphaChannel
  barrier := .gamowCoulombBarrier
  energy := .gamowHigherEnergy
  waveConfiguration := .gamowHigherTunnelWave
  decayRate := .gamowFastRate
  regime := .gamowNuclearDecay

def physicalGurneyLowerSelection :
    BarrierDecaySelection
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime where
  system := .gurneyLowerNucleus
  interiorState := .gurneyInterior
  exteriorChannel := .gurneyAlphaChannel
  barrier := .gurneyCoulombBarrier
  energy := .gurneyLowerEnergy
  waveConfiguration := .gurneyLowerTunnelWave
  decayRate := .gurneySlowRate
  regime := .gurneyNuclearDecay

def physicalGurneyHigherSelection :
    BarrierDecaySelection
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime where
  system := .gurneyHigherNucleus
  interiorState := .gurneyInterior
  exteriorChannel := .gurneyAlphaChannel
  barrier := .gurneyCoulombBarrier
  energy := .gurneyHigherEnergy
  waveConfiguration := .gurneyHigherTunnelWave
  decayRate := .gurneyFastRate
  regime := .gurneyNuclearDecay

def physicalGamowBarrierContext :
    FiniteBarrierMetastableDecayContext
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime where
  selectedLowerEnergyDecay := physicalGamowLowerSelection
  selectedHigherEnergyDecay := physicalGamowHigherSelection
  metastableInteriorStateAt := fun system state regime =>
    match system, state, regime with
    | .gamowLowerNucleus, .gamowInterior, .gamowNuclearDecay => True
    | .gamowHigherNucleus, .gamowInterior, .gamowNuclearDecay => True
    | .gurneyLowerNucleus, .gurneyInterior, .gurneyNuclearDecay => True
    | .gurneyHigherNucleus, .gurneyInterior, .gurneyNuclearDecay => True
    | _, _, _ => False
  exteriorOutgoingChannelAt := fun system channel regime =>
    match system, channel, regime with
    | .gamowLowerNucleus, .gamowAlphaChannel, .gamowNuclearDecay => True
    | .gamowHigherNucleus, .gamowAlphaChannel, .gamowNuclearDecay => True
    | .gurneyLowerNucleus, .gurneyAlphaChannel, .gurneyNuclearDecay => True
    | .gurneyHigherNucleus, .gurneyAlphaChannel, .gurneyNuclearDecay => True
    | _, _, _ => False
  finiteBarrierSeparatesAt := fun barrier state channel system regime =>
    match barrier, state, channel, system, regime with
    | .gamowCoulombBarrier, .gamowInterior, .gamowAlphaChannel,
        .gamowLowerNucleus, .gamowNuclearDecay => True
    | .gamowCoulombBarrier, .gamowInterior, .gamowAlphaChannel,
        .gamowHigherNucleus, .gamowNuclearDecay => True
    | .gurneyCoulombBarrier, .gurneyInterior, .gurneyAlphaChannel,
        .gurneyLowerNucleus, .gurneyNuclearDecay => True
    | .gurneyCoulombBarrier, .gurneyInterior, .gurneyAlphaChannel,
        .gurneyHigherNucleus, .gurneyNuclearDecay => True
    | _, _, _, _, _ => False
  selectedEnergyBelowBarrierAt := fun energy barrier system regime =>
    match energy, barrier, system, regime with
    | .gamowLowerEnergy, .gamowCoulombBarrier,
        .gamowLowerNucleus, .gamowNuclearDecay => True
    | .gamowHigherEnergy, .gamowCoulombBarrier,
        .gamowHigherNucleus, .gamowNuclearDecay => True
    | .gurneyLowerEnergy, .gurneyCoulombBarrier,
        .gurneyLowerNucleus, .gurneyNuclearDecay => True
    | .gurneyHigherEnergy, .gurneyCoulombBarrier,
        .gurneyHigherNucleus, .gurneyNuclearDecay => True
    | _, _, _, _ => False
  classicalEscapeExcludedAt :=
    fun system state channel barrier energy regime =>
      match system, state, channel, barrier, energy, regime with
      | .gamowLowerNucleus, .gamowInterior, .gamowAlphaChannel,
          .gamowCoulombBarrier, .gamowLowerEnergy,
            .gamowNuclearDecay => True
      | .gamowHigherNucleus, .gamowInterior, .gamowAlphaChannel,
          .gamowCoulombBarrier, .gamowHigherEnergy,
            .gamowNuclearDecay => True
      | .gurneyLowerNucleus, .gurneyInterior, .gurneyAlphaChannel,
          .gurneyCoulombBarrier, .gurneyLowerEnergy,
            .gurneyNuclearDecay => True
      | .gurneyHigherNucleus, .gurneyInterior, .gurneyAlphaChannel,
          .gurneyCoulombBarrier, .gurneyHigherEnergy,
            .gurneyNuclearDecay => True
      | _, _, _, _, _, _ => False
  waveAttenuatedInBarrierAt :=
    fun wave system state channel barrier energy regime =>
      match wave, system, state, channel, barrier, energy, regime with
      | .gamowLowerTunnelWave, .gamowLowerNucleus, .gamowInterior,
          .gamowAlphaChannel, .gamowCoulombBarrier,
            .gamowLowerEnergy, .gamowNuclearDecay => True
      | .gamowHigherTunnelWave, .gamowHigherNucleus, .gamowInterior,
          .gamowAlphaChannel, .gamowCoulombBarrier,
            .gamowHigherEnergy, .gamowNuclearDecay => True
      | .gurneyLowerTunnelWave, .gurneyLowerNucleus, .gurneyInterior,
          .gurneyAlphaChannel, .gurneyCoulombBarrier,
            .gurneyLowerEnergy, .gurneyNuclearDecay => True
      | .gurneyHigherTunnelWave, .gurneyHigherNucleus, .gurneyInterior,
          .gurneyAlphaChannel, .gurneyCoulombBarrier,
            .gurneyHigherEnergy, .gurneyNuclearDecay => True
      | _, _, _, _, _, _, _ => False
  nonzeroInteriorExteriorCouplingAt :=
    fun wave system state channel barrier energy regime =>
      match wave, system, state, channel, barrier, energy, regime with
      | .gamowLowerTunnelWave, .gamowLowerNucleus, .gamowInterior,
          .gamowAlphaChannel, .gamowCoulombBarrier,
            .gamowLowerEnergy, .gamowNuclearDecay => True
      | .gamowHigherTunnelWave, .gamowHigherNucleus, .gamowInterior,
          .gamowAlphaChannel, .gamowCoulombBarrier,
            .gamowHigherEnergy, .gamowNuclearDecay => True
      | .gurneyLowerTunnelWave, .gurneyLowerNucleus, .gurneyInterior,
          .gurneyAlphaChannel, .gurneyCoulombBarrier,
            .gurneyLowerEnergy, .gurneyNuclearDecay => True
      | .gurneyHigherTunnelWave, .gurneyHigherNucleus, .gurneyInterior,
          .gurneyAlphaChannel, .gurneyCoulombBarrier,
            .gurneyHigherEnergy, .gurneyNuclearDecay => True
      | _, _, _, _, _, _, _ => False
  positiveEscapeProbabilityAt :=
    fun wave system state channel barrier energy regime =>
      match wave, system, state, channel, barrier, energy, regime with
      | .gamowLowerTunnelWave, .gamowLowerNucleus, .gamowInterior,
          .gamowAlphaChannel, .gamowCoulombBarrier,
            .gamowLowerEnergy, .gamowNuclearDecay => True
      | .gamowHigherTunnelWave, .gamowHigherNucleus, .gamowInterior,
          .gamowAlphaChannel, .gamowCoulombBarrier,
            .gamowHigherEnergy, .gamowNuclearDecay => True
      | .gurneyLowerTunnelWave, .gurneyLowerNucleus, .gurneyInterior,
          .gurneyAlphaChannel, .gurneyCoulombBarrier,
            .gurneyLowerEnergy, .gurneyNuclearDecay => True
      | .gurneyHigherTunnelWave, .gurneyHigherNucleus, .gurneyInterior,
          .gurneyAlphaChannel, .gurneyCoulombBarrier,
            .gurneyHigherEnergy, .gurneyNuclearDecay => True
      | _, _, _, _, _, _, _ => False
  decayRateObtainedFromBarrierCouplingAt :=
    fun rate wave system state channel barrier energy regime =>
      match rate, wave, system, state, channel, barrier, energy, regime with
      | .gamowSlowRate, .gamowLowerTunnelWave,
          .gamowLowerNucleus, .gamowInterior, .gamowAlphaChannel,
            .gamowCoulombBarrier, .gamowLowerEnergy,
              .gamowNuclearDecay => True
      | .gamowFastRate, .gamowHigherTunnelWave,
          .gamowHigherNucleus, .gamowInterior, .gamowAlphaChannel,
            .gamowCoulombBarrier, .gamowHigherEnergy,
              .gamowNuclearDecay => True
      | .gurneySlowRate, .gurneyLowerTunnelWave,
          .gurneyLowerNucleus, .gurneyInterior, .gurneyAlphaChannel,
            .gurneyCoulombBarrier, .gurneyLowerEnergy,
              .gurneyNuclearDecay => True
      | .gurneyFastRate, .gurneyHigherTunnelWave,
          .gurneyHigherNucleus, .gurneyInterior, .gurneyAlphaChannel,
            .gurneyCoulombBarrier, .gurneyHigherEnergy,
              .gurneyNuclearDecay => True
      | _, _, _, _, _, _, _, _ => False
  positiveDecayRateAt := fun rate system regime =>
    match rate, system, regime with
    | .gamowSlowRate, .gamowLowerNucleus, .gamowNuclearDecay => True
    | .gamowFastRate, .gamowHigherNucleus, .gamowNuclearDecay => True
    | .gurneySlowRate, .gurneyLowerNucleus, .gurneyNuclearDecay => True
    | .gurneyFastRate, .gurneyHigherNucleus, .gurneyNuclearDecay => True
    | _, _, _ => False
  spontaneousMetastableDecayAt := fun system rate regime =>
    match system, rate, regime with
    | .gamowLowerNucleus, .gamowSlowRate, .gamowNuclearDecay => True
    | .gamowHigherNucleus, .gamowFastRate, .gamowNuclearDecay => True
    | .gurneyLowerNucleus, .gurneySlowRate, .gurneyNuclearDecay => True
    | .gurneyHigherNucleus, .gurneyFastRate, .gurneyNuclearDecay => True
    | _, _, _ => False
  comparableBarrierProfilesAt :=
    fun lower lowerBarrier higher higherBarrier regime =>
      match lower, lowerBarrier, higher, higherBarrier, regime with
      | .gamowLowerNucleus, .gamowCoulombBarrier,
          .gamowHigherNucleus, .gamowCoulombBarrier,
            .gamowNuclearDecay => True
      | .gurneyLowerNucleus, .gurneyCoulombBarrier,
          .gurneyHigherNucleus, .gurneyCoulombBarrier,
            .gurneyNuclearDecay => True
      | _, _, _, _, _ => False
  higherEnergyThan := fun higher lower =>
    match higher, lower with
    | .gamowHigherEnergy, .gamowLowerEnergy => True
    | .gurneyHigherEnergy, .gurneyLowerEnergy => True
    | _, _ => False
  greaterBarrierPenetrationAt :=
    fun higherWave higher higherBarrier higherEnergy
        lowerWave lower lowerBarrier lowerEnergy regime =>
      match higherWave, higher, higherBarrier, higherEnergy,
          lowerWave, lower, lowerBarrier, lowerEnergy, regime with
      | .gamowHigherTunnelWave, .gamowHigherNucleus,
          .gamowCoulombBarrier, .gamowHigherEnergy,
            .gamowLowerTunnelWave, .gamowLowerNucleus,
              .gamowCoulombBarrier, .gamowLowerEnergy,
                .gamowNuclearDecay => True
      | .gurneyHigherTunnelWave, .gurneyHigherNucleus,
          .gurneyCoulombBarrier, .gurneyHigherEnergy,
            .gurneyLowerTunnelWave, .gurneyLowerNucleus,
              .gurneyCoulombBarrier, .gurneyLowerEnergy,
                .gurneyNuclearDecay => True
      | _, _, _, _, _, _, _, _, _ => False
  fasterDecayRateThanAt := fun faster slower regime =>
    match faster, slower, regime with
    | .gamowFastRate, .gamowSlowRate, .gamowNuclearDecay => True
    | .gurneyFastRate, .gurneySlowRate, .gurneyNuclearDecay => True
    | _, _, _ => False
  qualitativeEnergyRateTrendAt :=
    fun lower lowerEnergy lowerRate higher higherEnergy higherRate regime =>
      match lower, lowerEnergy, lowerRate,
          higher, higherEnergy, higherRate, regime with
      | .gamowLowerNucleus, .gamowLowerEnergy, .gamowSlowRate,
          .gamowHigherNucleus, .gamowHigherEnergy, .gamowFastRate,
            .gamowNuclearDecay => True
      | .gurneyLowerNucleus, .gurneyLowerEnergy, .gurneySlowRate,
          .gurneyHigherNucleus, .gurneyHigherEnergy, .gurneyFastRate,
            .gurneyNuclearDecay => True
      | _, _, _, _, _, _, _ => False

def physicalGamowBarrierModel :
    FiniteBarrierDecayComparisonModel
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime :=
  physicalGamowBarrierContext.modelAt
    physicalGamowLowerSelection physicalGamowHigherSelection

def physicalBarrierAttenuationWithoutCouplingContext :
    FiniteBarrierMetastableDecayContext
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime :=
  { physicalGamowBarrierContext with
    nonzeroInteriorExteriorCouplingAt :=
      fun wave system state channel barrier energy regime =>
        match wave, system, state, channel, barrier, energy, regime with
        | .gurneyLowerTunnelWave, .gurneyLowerNucleus,
            .gurneyInterior, .gurneyAlphaChannel,
              .gurneyCoulombBarrier, .gurneyLowerEnergy,
                .gurneyNuclearDecay => True
        | .gurneyHigherTunnelWave, .gurneyHigherNucleus,
            .gurneyInterior, .gurneyAlphaChannel,
              .gurneyCoulombBarrier, .gurneyHigherEnergy,
                .gurneyNuclearDecay => True
        | _, _, _, _, _, _, _ => False }

def physicalBarrierAttenuationWithoutCouplingModel :
    FiniteBarrierDecayComparisonModel
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime :=
  physicalBarrierAttenuationWithoutCouplingContext.modelAt
    physicalGamowLowerSelection physicalGamowHigherSelection

def physicalHigherEnergyWithoutPenetrationContext :
    FiniteBarrierMetastableDecayContext
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime :=
  { physicalGamowBarrierContext with
    greaterBarrierPenetrationAt :=
      fun higherWave higher higherBarrier higherEnergy
          lowerWave lower lowerBarrier lowerEnergy regime =>
        match higherWave, higher, higherBarrier, higherEnergy,
            lowerWave, lower, lowerBarrier, lowerEnergy, regime with
        | .gurneyHigherTunnelWave, .gurneyHigherNucleus,
            .gurneyCoulombBarrier, .gurneyHigherEnergy,
              .gurneyLowerTunnelWave, .gurneyLowerNucleus,
                .gurneyCoulombBarrier, .gurneyLowerEnergy,
                  .gurneyNuclearDecay => True
        | _, _, _, _, _, _, _, _, _ => False }

def physicalHigherEnergyWithoutPenetrationModel :
    FiniteBarrierDecayComparisonModel
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime :=
  physicalHigherEnergyWithoutPenetrationContext.modelAt
    physicalGamowLowerSelection physicalGamowHigherSelection

def gurneyCondonBarrierControlContext :
    FiniteBarrierMetastableDecayContext
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime :=
  { physicalGamowBarrierContext with
    selectedLowerEnergyDecay := physicalGurneyLowerSelection
    selectedHigherEnergyDecay := physicalGurneyHigherSelection }

def gurneyCondonBarrierControlModel :
    FiniteBarrierDecayComparisonModel
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime :=
  gurneyCondonBarrierControlContext.modelAt
    physicalGurneyLowerSelection physicalGurneyHigherSelection

theorem nuclear_barrier_decay_distinguishes_energies_channels_couplings_rates_and_controls :
    physicalGamowBarrierModel.lowerEnergySelection.energy ≠
        physicalGamowBarrierModel.higherEnergySelection.energy ∧
      physicalGamowBarrierModel.lowerEnergySelection.decayRate ≠
          physicalGamowBarrierModel.higherEnergySelection.decayRate ∧
        physicalGamowBarrierModel.lowerEnergySelection.exteriorChannel ≠
            gurneyCondonBarrierControlModel.lowerEnergySelection.exteriorChannel ∧
          physicalBarrierAttenuationWithoutCouplingModel.waveAttenuatedInBarrierAt
              .gamowLowerTunnelWave .gamowLowerNucleus .gamowInterior
                .gamowAlphaChannel .gamowCoulombBarrier
                  .gamowLowerEnergy .gamowNuclearDecay ∧
            ¬physicalBarrierAttenuationWithoutCouplingModel.nonzeroInteriorExteriorCouplingAt
                .gamowLowerTunnelWave .gamowLowerNucleus .gamowInterior
                  .gamowAlphaChannel .gamowCoulombBarrier
                    .gamowLowerEnergy .gamowNuclearDecay ∧
              physicalHigherEnergyWithoutPenetrationModel.higherEnergyThan
                  .gamowHigherEnergy .gamowLowerEnergy ∧
                ¬physicalHigherEnergyWithoutPenetrationModel.greaterBarrierPenetrationAt
                    .gamowHigherTunnelWave .gamowHigherNucleus
                      .gamowCoulombBarrier .gamowHigherEnergy
                        .gamowLowerTunnelWave .gamowLowerNucleus
                          .gamowCoulombBarrier .gamowLowerEnergy
                            .gamowNuclearDecay ∧
                  physicalGamowBarrierContext.EstablishedFiniteBarrierMetastableDecayComparisonAt
                      physicalGamowBarrierModel ∧
                    gurneyCondonBarrierControlContext.EstablishedFiniteBarrierMetastableDecayComparisonAt
                        gurneyCondonBarrierControlModel := by
  simp [physicalGamowBarrierModel, gurneyCondonBarrierControlModel,
    physicalBarrierAttenuationWithoutCouplingModel,
    physicalHigherEnergyWithoutPenetrationModel,
    physicalGamowBarrierContext, gurneyCondonBarrierControlContext,
    physicalBarrierAttenuationWithoutCouplingContext,
    physicalHigherEnergyWithoutPenetrationContext,
    physicalGamowLowerSelection, physicalGamowHigherSelection,
    physicalGurneyLowerSelection, physicalGurneyHigherSelection,
    EstablishedFiniteBarrierMetastableDecayComparisonAt,
    SelectedFiniteBarrierDecaySemanticsAt,
    FiniteBarrierDecayComparisonModel.NonvacuousFiniteBarrierMetastableDecayComparisonAt,
    FiniteBarrierDecayComparisonModel.NonvacuousFiniteBarrierMetastableDecayAt,
    modelAt]

inductive PhysicalNuclearDecaySource where
  | gamow1928
  | gurneyCondon1928
deriving DecidableEq, Repr

inductive PhysicalNuclearDecayDerivation where
  | rectangularMatchingComplexEnergyAndRadialBarrierIntegral
  | higherAngularMomentumPreparationAndApproximateCoulombSlope
  | exponentiallyOverlappingInteriorExteriorWaves
  | similarPotentialConditionalOverlapAndChanceOrdering
deriving DecidableEq, Repr

inductive PhysicalNuclearDecayBranch where
  | gamowRectangularAndLowerRadial
  | gamowApproximateCoulombComparison
  | gurneyCondonLowerOverlapChance
  | gurneyCondonConditionalHigherOverlap
deriving DecidableEq, Repr

inductive PhysicalNuclearDecayScopeClaim where
  | sourceQualifiedFiniteBarrierDecay
  | gamowExactNuclearPotentialIsKnown
  | gamowTransitionGammaCausationIsEstablished
  | gamowGeigerNuttallLawIsExactlyLinear
  | gamowHigherAngularMomentumEscapesWithoutPreparation
  | gurneyCondonLetterDerivesQuantitativeTunnelingExponent
  | gurneyCondonFieldEmissionAnalogyDerivesNuclearDecay
  | gurneyCondonEnergyOrderingAloneGivesUniversalRateOrdering
  | gurneyCondonIncomingAlphaReachesNuclearInterior
  | classicalSubBarrierConfinementForbidsQuantumEscape
deriving DecidableEq, Repr

/-- Source-valued rectangular, radial, overlap, comparison, and scope data. -/
structure PhysicalNuclearDecaySourceReadout where
  source : PhysicalNuclearDecaySource
  derivation : PhysicalNuclearDecayDerivation
  branch : PhysicalNuclearDecayBranch
  model :
    FiniteBarrierDecayComparisonModel
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime
  lowerSelection :
    BarrierDecaySelection
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime
  higherSelection :
    BarrierDecaySelection
      PhysicalBarrierSystem PhysicalBarrierState PhysicalBarrierChannel
        PhysicalNuclearBarrier PhysicalBarrierEnergy PhysicalBarrierWave
          PhysicalNuclearDecayRate PhysicalBarrierRegime
  particleMassValue : Real
  planckConstantValue : Real
  lowerEnergyValue : Real
  higherEnergyValue : Real
  barrierHeightValue : Real
  barrierWidthValue : Real
  allowedWaveNumberValue : Real
  forbiddenWaveNumberValue : Real
  amplitudeBarrierExponentValue : Real
  probabilityBarrierExponentValue : Real
  transmittedAmplitudeSuppressionValue : Real
  lowerDecayPrefactorValue : Real
  lowerDecayRateValue : Real
  higherDecayRateValue : Real
  complexEnergyValue : Complex
  dampingTimeValue : Real
  dampedAmplitudeFactorValue : Real
  innerTurningRadiusValue : Real
  outerTurningRadiusValue : Real
  radialBarrierIntegralValue : Real
  radialDecayPrefactorValue : Real
  radialDecayRateValue : Real
  sWaveAngularMomentumValue : Nat
  higherAngularMomentumValue : Nat
  sWaveEffectiveBarrierValue : Real
  higherAngularMomentumEffectiveBarrierValue : Real
  sWaveDampingRateValue : Real
  higherAngularMomentumDampingRateValue : Real
  referenceEnergyValue : Real
  comparisonEnergyIncrementValue : Real
  coulombChargeScaleValue : Real
  logarithmBaseValue : Real
  theoreticalLogSlopeValue : Real
  actualLogRateValue : Real
  approximateLogRateValue : Real
  curvatureResidualValue : Real
  approximationErrorBoundValue : Real
  lowerWaveOverlapValue : Real
  higherWaveOverlapValue : Real
  overlapSmallnessScaleValue : Real
  lowerEscapeChanceValue : Real
  higherEscapeChanceValue : Real
  incomingAlphaEnergyValue : Real
  exteriorCoulombBarrierHeightValue : Real
  observedGammaEnergyValue : Real
  preparationTransitionEnergyValue : Real
  rectangularPotentialSpecified : Bool
  allowedRegionsOscillatory : Bool
  forbiddenRegionExponentiallyAttenuated : Bool
  bothBarrierInterfacesMatched : Bool
  outgoingBoundaryConditionUsed : Bool
  complexEnergyDampingRetained : Bool
  probabilityCurrentConserved : Bool
  printedQuantitativeDecayFormulaRetained : Bool
  radialBarrierIntegralRetained : Bool
  radialPrefactorEnergyDependenceNeglected : Bool
  exactNuclearPotentialKnown : Bool
  higherAngularMomentumRaisesBarrier : Bool
  higherAngularMomentumRequiresSWaveTransition : Bool
  sWaveSelectedForEmission : Bool
  gammaRadiationAccompaniesEmission : Bool
  preparationTransitionMayCauseGammaRadiation : Bool
  preparationTransitionGammaMechanismEstablished : Bool
  comparableNuclearPotentialProfiles : Bool
  approximateCoulombIntegralSubstitution : Bool
  approximateGeigerNuttallLawRetained : Bool
  exactLinearGeigerNuttallLawEstablished : Bool
  slightCurvaturePredicted : Bool
  interiorWaveExponentialTailRetained : Bool
  exteriorWaveExponentialTailRetained : Bool
  waveOverlapInterpretedAsEscapeChance : Bool
  historyIndependentChanceRetained : Bool
  arbitraryInstabilityPostulateRequired : Bool
  incomingScatteringAnalyzedIndependently : Bool
  incomingAlphaTurnsBeforeNuclearInterior : Bool
  incomingAlphaReachesNuclearInterior : Bool
  inverseSquareScatteringPreserved : Bool
  fieldEmissionAnalogyRetained : Bool
  appliedFieldReversesAtomicAttraction : Bool
  fieldEmissionAnalogyDerivesNuclearEscape : Bool
  explosiveAlphaEjectionRequired : Bool
  universalEnergyRateOrderingWithoutComparableProfiles : Bool

/-- Gamow's matched rectangular barrier, complex energy, and doubled exponent. -/
def PhysicalGamowRectangularDampedDecayAt
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  readout.source = .gamow1928 ∧
    (readout.derivation =
        .rectangularMatchingComplexEnergyAndRadialBarrierIntegral ∨
      readout.derivation =
        .higherAngularMomentumPreparationAndApproximateCoulombSlope) ∧
      (readout.branch = .gamowRectangularAndLowerRadial ∨
        readout.branch = .gamowApproximateCoulombComparison) ∧
        readout.lowerSelection = readout.model.lowerEnergySelection ∧
          readout.higherSelection = readout.model.higherEnergySelection ∧
            readout.model.NonvacuousFiniteBarrierMetastableDecayAt
                readout.lowerSelection ∧
              0 < readout.particleMassValue ∧
                0 < readout.planckConstantValue ∧
                  0 < readout.lowerEnergyValue ∧
                    readout.lowerEnergyValue < readout.barrierHeightValue ∧
                      0 < readout.barrierWidthValue ∧
                        0 < readout.allowedWaveNumberValue ∧
                          0 < readout.forbiddenWaveNumberValue ∧
                            readout.amplitudeBarrierExponentValue =
                                readout.barrierWidthValue *
                                  readout.forbiddenWaveNumberValue ∧
                              readout.probabilityBarrierExponentValue =
                                  2 * readout.amplitudeBarrierExponentValue ∧
                                readout.transmittedAmplitudeSuppressionValue =
                                    Real.exp
                                      (-readout.amplitudeBarrierExponentValue) ∧
                                  0 < readout.lowerDecayPrefactorValue ∧
                                    readout.lowerDecayRateValue =
                                        readout.lowerDecayPrefactorValue *
                                          Real.exp
                                            (-readout.probabilityBarrierExponentValue) ∧
                                      0 < readout.lowerDecayRateValue ∧
                                        readout.complexEnergyValue =
                                            (readout.lowerEnergyValue : Complex) +
                                              Complex.I *
                                                ((readout.planckConstantValue *
                                                  readout.lowerDecayRateValue /
                                                    (4 * Real.pi) : Real) : Complex) ∧
                                          0 < readout.dampingTimeValue ∧
                                            readout.dampedAmplitudeFactorValue =
                                                Real.exp
                                                  (-(readout.lowerDecayRateValue /
                                                    2 * readout.dampingTimeValue)) ∧
                                              readout.rectangularPotentialSpecified =
                                                  true ∧
                                                readout.allowedRegionsOscillatory =
                                                    true ∧
                                                  readout.forbiddenRegionExponentiallyAttenuated =
                                                      true ∧
                                                    readout.bothBarrierInterfacesMatched =
                                                        true ∧
                                                      readout.outgoingBoundaryConditionUsed =
                                                          true ∧
                                                        readout.complexEnergyDampingRetained =
                                                            true ∧
                                                          readout.probabilityCurrentConserved =
                                                              true ∧
                                                            readout.printedQuantitativeDecayFormulaRetained =
                                                              true

/-- Gamow's radial integral, higher-angular-momentum preparation, and open gamma cause. -/
def PhysicalGamowRadialPreparationAndDecayAt
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  PhysicalGamowRectangularDampedDecayAt readout ∧
    0 ≤ readout.innerTurningRadiusValue ∧
      readout.innerTurningRadiusValue < readout.outerTurningRadiusValue ∧
        0 < readout.radialBarrierIntegralValue ∧
          0 < readout.radialDecayPrefactorValue ∧
            readout.radialDecayRateValue =
                readout.radialDecayPrefactorValue *
                  Real.exp
                    (-((2 * Real.pi *
                      Real.sqrt (2 * readout.particleMassValue)) /
                        readout.planckConstantValue) *
                          readout.radialBarrierIntegralValue) ∧
              readout.radialDecayRateValue = readout.lowerDecayRateValue ∧
                readout.sWaveAngularMomentumValue = 0 ∧
                  0 < readout.higherAngularMomentumValue ∧
                    readout.sWaveEffectiveBarrierValue <
                        readout.higherAngularMomentumEffectiveBarrierValue ∧
                      readout.higherAngularMomentumDampingRateValue <
                          readout.sWaveDampingRateValue ∧
                        readout.radialBarrierIntegralRetained = true ∧
                          readout.radialPrefactorEnergyDependenceNeglected =
                              true ∧
                            readout.exactNuclearPotentialKnown = false ∧
                              readout.higherAngularMomentumRaisesBarrier =
                                  true ∧
                                readout.higherAngularMomentumRequiresSWaveTransition =
                                    true ∧
                                  readout.sWaveSelectedForEmission = true ∧
                                    0 < readout.observedGammaEnergyValue ∧
                                      0 <
                                          readout.preparationTransitionEnergyValue ∧
                                        readout.gammaRadiationAccompaniesEmission =
                                            true ∧
                                          readout.preparationTransitionMayCauseGammaRadiation =
                                              true ∧
                                            readout.preparationTransitionGammaMechanismEstablished =
                                              false

/-- Gamow's Coulomb/logarithmic comparison remains explicitly approximate. -/
def PhysicalGamowApproximateGeigerNuttallAt
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  PhysicalGamowRadialPreparationAndDecayAt readout ∧
    readout.derivation =
        .higherAngularMomentumPreparationAndApproximateCoulombSlope ∧
      readout.branch = .gamowApproximateCoulombComparison ∧
        0 < readout.referenceEnergyValue ∧
          0 < readout.comparisonEnergyIncrementValue ∧
            readout.higherEnergyValue =
                readout.referenceEnergyValue +
                  readout.comparisonEnergyIncrementValue ∧
              0 < readout.coulombChargeScaleValue ∧
                1 < readout.logarithmBaseValue ∧
                  readout.theoreticalLogSlopeValue =
                      (Real.pi ^ 2 *
                        Real.sqrt (2 * readout.particleMassValue) *
                          readout.coulombChargeScaleValue) /
                            (readout.planckConstantValue *
                              Real.rpow readout.referenceEnergyValue
                                (3 / 2 : Real)) ∧
                    0 < readout.theoreticalLogSlopeValue ∧
                      readout.actualLogRateValue =
                          Real.log readout.higherDecayRateValue /
                            Real.log readout.logarithmBaseValue ∧
                        readout.actualLogRateValue =
                            readout.approximateLogRateValue +
                              readout.curvatureResidualValue ∧
                          0 < readout.approximationErrorBoundValue ∧
                            |readout.curvatureResidualValue| ≤
                                readout.approximationErrorBoundValue ∧
                              readout.curvatureResidualValue ≠ 0 ∧
                                readout.lowerEnergyValue <
                                    readout.higherEnergyValue ∧
                                  readout.lowerDecayRateValue <
                                      readout.higherDecayRateValue ∧
                                    readout.comparableNuclearPotentialProfiles =
                                        true ∧
                                      readout.approximateCoulombIntegralSubstitution =
                                          true ∧
                                        readout.approximateGeigerNuttallLawRetained =
                                            true ∧
                                          readout.exactLinearGeigerNuttallLawEstablished =
                                              false ∧
                                            readout.slightCurvaturePredicted = true ∧
                                              readout.universalEnergyRateOrderingWithoutComparableProfiles =
                                                false

/-- The Nature letter supplies finite overlap and objective-chance language, not a WKB law. -/
def PhysicalGurneyCondonFiniteOverlapChanceAt
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  readout.source = .gurneyCondon1928 ∧
    (readout.derivation = .exponentiallyOverlappingInteriorExteriorWaves ∨
      readout.derivation =
        .similarPotentialConditionalOverlapAndChanceOrdering) ∧
      (readout.branch = .gurneyCondonLowerOverlapChance ∨
        readout.branch = .gurneyCondonConditionalHigherOverlap) ∧
        readout.lowerSelection = readout.model.lowerEnergySelection ∧
          readout.higherSelection = readout.model.higherEnergySelection ∧
            readout.model.NonvacuousFiniteBarrierMetastableDecayAt
                readout.lowerSelection ∧
              0 < readout.lowerEnergyValue ∧
                readout.lowerEnergyValue < readout.barrierHeightValue ∧
                  0 < readout.barrierWidthValue ∧
                    0 < readout.overlapSmallnessScaleValue ∧
                      readout.overlapSmallnessScaleValue < 1 ∧
                        0 < readout.lowerWaveOverlapValue ∧
                          readout.lowerWaveOverlapValue <
                              readout.overlapSmallnessScaleValue ∧
                            0 < readout.lowerEscapeChanceValue ∧
                              readout.lowerEscapeChanceValue < 1 ∧
                                readout.lowerDecayRateValue =
                                    readout.lowerEscapeChanceValue ∧
                                  readout.interiorWaveExponentialTailRetained =
                                      true ∧
                                    readout.exteriorWaveExponentialTailRetained =
                                        true ∧
                                      readout.waveOverlapInterpretedAsEscapeChance =
                                          true ∧
                                        readout.historyIndependentChanceRetained =
                                            true ∧
                                          readout.arbitraryInstabilityPostulateRequired =
                                              false ∧
                                            readout.printedQuantitativeDecayFormulaRetained =
                                                false ∧
                                              readout.complexEnergyDampingRetained =
                                                false

/-- Gurney and Condon compare rates only for explicitly similar nuclear potentials. -/
def PhysicalGurneyCondonConditionalOverlapOrderingAt
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  PhysicalGurneyCondonFiniteOverlapChanceAt readout ∧
    readout.derivation =
        .similarPotentialConditionalOverlapAndChanceOrdering ∧
      readout.branch = .gurneyCondonConditionalHigherOverlap ∧
        readout.model.NonvacuousFiniteBarrierMetastableDecayAt
            readout.higherSelection ∧
          readout.lowerEnergyValue < readout.higherEnergyValue ∧
            readout.lowerWaveOverlapValue < readout.higherWaveOverlapValue ∧
              readout.higherWaveOverlapValue <
                  readout.overlapSmallnessScaleValue ∧
                readout.lowerEscapeChanceValue <
                    readout.higherEscapeChanceValue ∧
                  readout.higherEscapeChanceValue < 1 ∧
                    readout.lowerDecayRateValue <
                        readout.higherDecayRateValue ∧
                      readout.comparableNuclearPotentialProfiles = true ∧
                        readout.approximateGeigerNuttallLawRetained = true ∧
                          readout.exactLinearGeigerNuttallLawEstablished =
                              false ∧
                            readout.universalEnergyRateOrderingWithoutComparableProfiles =
                              false

/-- Incoming scattering and field-emission analogy do not replace the nuclear escape route. -/
def PhysicalGurneyCondonScatteringAndAnalogyAt
    (readout : PhysicalNuclearDecaySourceReadout) : Prop :=
  PhysicalGurneyCondonConditionalOverlapOrderingAt readout ∧
    readout.lowerEnergyValue < readout.incomingAlphaEnergyValue ∧
      readout.incomingAlphaEnergyValue <
          readout.exteriorCoulombBarrierHeightValue ∧
        readout.incomingScatteringAnalyzedIndependently = true ∧
          readout.incomingAlphaTurnsBeforeNuclearInterior = true ∧
            readout.incomingAlphaReachesNuclearInterior = false ∧
              readout.inverseSquareScatteringPreserved = true ∧
                readout.fieldEmissionAnalogyRetained = true ∧
                  readout.appliedFieldReversesAtomicAttraction = true ∧
                    readout.fieldEmissionAnalogyDerivesNuclearEscape = false ∧
                      readout.explosiveAlphaEjectionRequired = false

noncomputable def physicalGamow1928RadialDecayReadout :
    PhysicalNuclearDecaySourceReadout where
  source := .gamow1928
  derivation := .rectangularMatchingComplexEnergyAndRadialBarrierIntegral
  branch := .gamowRectangularAndLowerRadial
  model := physicalGamowBarrierModel
  lowerSelection := physicalGamowLowerSelection
  higherSelection := physicalGamowHigherSelection
  particleMassValue := 1 / 2
  planckConstantValue := 2 * Real.pi
  lowerEnergyValue := 1
  higherEnergyValue := 2
  barrierHeightValue := 3
  barrierWidthValue := 1
  allowedWaveNumberValue := 1
  forbiddenWaveNumberValue := 1
  amplitudeBarrierExponentValue := 1
  probabilityBarrierExponentValue := 2
  transmittedAmplitudeSuppressionValue := Real.exp (-1)
  lowerDecayPrefactorValue := 1
  lowerDecayRateValue := Real.exp (-2)
  higherDecayRateValue := Real.exp (-1)
  complexEnergyValue :=
    (1 : Complex) +
      Complex.I *
        (((2 * Real.pi) * Real.exp (-2) / (4 * Real.pi) : Real) : Complex)
  dampingTimeValue := 2
  dampedAmplitudeFactorValue :=
    Real.exp (-((Real.exp (-2) / 2) * 2))
  innerTurningRadiusValue := 0
  outerTurningRadiusValue := 2
  radialBarrierIntegralValue := 2
  radialDecayPrefactorValue := 1
  radialDecayRateValue := Real.exp (-2)
  sWaveAngularMomentumValue := 0
  higherAngularMomentumValue := 1
  sWaveEffectiveBarrierValue := 3
  higherAngularMomentumEffectiveBarrierValue := 4
  sWaveDampingRateValue := Real.exp (-2)
  higherAngularMomentumDampingRateValue := Real.exp (-3)
  referenceEnergyValue := 1
  comparisonEnergyIncrementValue := 1
  coulombChargeScaleValue := 1
  logarithmBaseValue := 2
  theoreticalLogSlopeValue :=
    (Real.pi ^ 2 * Real.sqrt (2 * (1 / 2 : Real)) * 1) /
      ((2 * Real.pi) * Real.rpow 1 (3 / 2 : Real))
  actualLogRateValue := Real.log (Real.exp (-1)) / Real.log 2
  approximateLogRateValue :=
    Real.log (Real.exp (-1)) / Real.log 2 - 1 / 10
  curvatureResidualValue := 1 / 10
  approximationErrorBoundValue := 1 / 5
  lowerWaveOverlapValue := 0
  higherWaveOverlapValue := 0
  overlapSmallnessScaleValue := 0
  lowerEscapeChanceValue := 0
  higherEscapeChanceValue := 0
  incomingAlphaEnergyValue := 0
  exteriorCoulombBarrierHeightValue := 0
  observedGammaEnergyValue := 1
  preparationTransitionEnergyValue := 1
  rectangularPotentialSpecified := true
  allowedRegionsOscillatory := true
  forbiddenRegionExponentiallyAttenuated := true
  bothBarrierInterfacesMatched := true
  outgoingBoundaryConditionUsed := true
  complexEnergyDampingRetained := true
  probabilityCurrentConserved := true
  printedQuantitativeDecayFormulaRetained := true
  radialBarrierIntegralRetained := true
  radialPrefactorEnergyDependenceNeglected := true
  exactNuclearPotentialKnown := false
  higherAngularMomentumRaisesBarrier := true
  higherAngularMomentumRequiresSWaveTransition := true
  sWaveSelectedForEmission := true
  gammaRadiationAccompaniesEmission := true
  preparationTransitionMayCauseGammaRadiation := true
  preparationTransitionGammaMechanismEstablished := false
  comparableNuclearPotentialProfiles := true
  approximateCoulombIntegralSubstitution := true
  approximateGeigerNuttallLawRetained := true
  exactLinearGeigerNuttallLawEstablished := false
  slightCurvaturePredicted := true
  interiorWaveExponentialTailRetained := false
  exteriorWaveExponentialTailRetained := false
  waveOverlapInterpretedAsEscapeChance := false
  historyIndependentChanceRetained := false
  arbitraryInstabilityPostulateRequired := false
  incomingScatteringAnalyzedIndependently := false
  incomingAlphaTurnsBeforeNuclearInterior := false
  incomingAlphaReachesNuclearInterior := false
  inverseSquareScatteringPreserved := false
  fieldEmissionAnalogyRetained := false
  appliedFieldReversesAtomicAttraction := false
  fieldEmissionAnalogyDerivesNuclearEscape := false
  explosiveAlphaEjectionRequired := false
  universalEnergyRateOrderingWithoutComparableProfiles := false

noncomputable def physicalGamow1928ApproximateCoulombComparisonReadout :=
  { physicalGamow1928RadialDecayReadout with
    derivation := .higherAngularMomentumPreparationAndApproximateCoulombSlope
    branch := .gamowApproximateCoulombComparison }

noncomputable def physicalGurneyCondon1928LowerOverlapReadout :=
  { physicalGamow1928RadialDecayReadout with
    source := .gurneyCondon1928
    derivation := .exponentiallyOverlappingInteriorExteriorWaves
    branch := .gurneyCondonLowerOverlapChance
    model := gurneyCondonBarrierControlModel
    lowerSelection := physicalGurneyLowerSelection
    higherSelection := physicalGurneyHigherSelection
    barrierHeightValue := 4
    lowerDecayRateValue := 1 / 10
    higherDecayRateValue := 3 / 10
    complexEnergyValue := 1
    lowerWaveOverlapValue := 1 / 10
    higherWaveOverlapValue := 1 / 5
    overlapSmallnessScaleValue := 1 / 2
    lowerEscapeChanceValue := 1 / 10
    higherEscapeChanceValue := 3 / 10
    incomingAlphaEnergyValue := 3
    exteriorCoulombBarrierHeightValue := 4
    rectangularPotentialSpecified := false
    bothBarrierInterfacesMatched := false
    outgoingBoundaryConditionUsed := false
    complexEnergyDampingRetained := false
    printedQuantitativeDecayFormulaRetained := false
    radialBarrierIntegralRetained := false
    radialPrefactorEnergyDependenceNeglected := false
    higherAngularMomentumRaisesBarrier := false
    higherAngularMomentumRequiresSWaveTransition := false
    sWaveSelectedForEmission := false
    gammaRadiationAccompaniesEmission := false
    preparationTransitionMayCauseGammaRadiation := false
    approximateCoulombIntegralSubstitution := false
    slightCurvaturePredicted := false
    interiorWaveExponentialTailRetained := true
    exteriorWaveExponentialTailRetained := true
    waveOverlapInterpretedAsEscapeChance := true
    historyIndependentChanceRetained := true
    incomingScatteringAnalyzedIndependently := true
    incomingAlphaTurnsBeforeNuclearInterior := true
    inverseSquareScatteringPreserved := true
    fieldEmissionAnalogyRetained := true
    appliedFieldReversesAtomicAttraction := true }

noncomputable def physicalGurneyCondon1928ConditionalComparisonReadout :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    derivation := .similarPotentialConditionalOverlapAndChanceOrdering
    branch := .gurneyCondonConditionalHigherOverlap }

theorem physical_gamow_rectangular_barrier_complex_energy_and_rate_exponent_are_nonvacuous :
    PhysicalGamowRectangularDampedDecayAt
      physicalGamow1928RadialDecayReadout := by
  obtain ⟨_energies, _rates, _channels, _attenuation, _noCoupling,
      _higherEnergy, _noPenetration, gamow, _gurney⟩ :=
    nuclear_barrier_decay_distinguishes_energies_channels_couplings_rates_and_controls
  refine ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, gamow.2.1, ?_⟩
  norm_num [physicalGamow1928RadialDecayReadout, Real.exp_pos]
  positivity

theorem physical_gamow_radial_integral_s_wave_preparation_and_open_gamma_cause_are_nonvacuous :
    PhysicalGamowRadialPreparationAndDecayAt
      physicalGamow1928RadialDecayReadout := by
  refine ⟨
    physical_gamow_rectangular_barrier_complex_energy_and_rate_exponent_are_nonvacuous,
    ?_⟩
  norm_num [physicalGamow1928RadialDecayReadout, Real.pi_ne_zero]
  rfl

theorem physical_gamow_approximate_coulomb_branch_retains_distinct_radial_derivation :
    PhysicalGamowRadialPreparationAndDecayAt
        physicalGamow1928ApproximateCoulombComparisonReadout ∧
      physicalGamow1928ApproximateCoulombComparisonReadout.derivation =
          .higherAngularMomentumPreparationAndApproximateCoulombSlope ∧
        physicalGamow1928ApproximateCoulombComparisonReadout.branch =
          .gamowApproximateCoulombComparison := by
  obtain ⟨_energies, _rates, _channels, _attenuation, _noCoupling,
      _higherEnergy, _noPenetration, gamow, _gurney⟩ :=
    nuclear_barrier_decay_distinguishes_energies_channels_couplings_rates_and_controls
  have rectangular :
      PhysicalGamowRectangularDampedDecayAt
        physicalGamow1928ApproximateCoulombComparisonReadout := by
    refine ⟨rfl, Or.inr rfl, Or.inr rfl, rfl, rfl, gamow.2.1, ?_⟩
    norm_num [physicalGamow1928ApproximateCoulombComparisonReadout,
      physicalGamow1928RadialDecayReadout, Real.exp_pos]
    positivity
  refine ⟨⟨rectangular, ?_⟩, rfl, rfl⟩
  norm_num [physicalGamow1928ApproximateCoulombComparisonReadout,
    physicalGamow1928RadialDecayReadout, Real.pi_ne_zero]
  rfl

theorem physical_gamow_approximate_geiger_nuttall_slope_and_curvature_are_nonvacuous :
    PhysicalGamowApproximateGeigerNuttallAt
      physicalGamow1928ApproximateCoulombComparisonReadout := by
  obtain ⟨radial, derivation, branch⟩ :=
    physical_gamow_approximate_coulomb_branch_retains_distinct_radial_derivation
  refine ⟨radial, derivation, branch, ?_⟩
  norm_num [physicalGamow1928ApproximateCoulombComparisonReadout,
    physicalGamow1928RadialDecayReadout, Real.pi_ne_zero]
  all_goals
    first
      | rfl
      | exact
          div_pos
            (mul_pos (sq_pos_of_pos Real.pi_pos)
              (Real.sqrt_pos.2 (show (0 : Real) < 1 by norm_num)))
            (mul_pos (by norm_num) Real.pi_pos)

theorem physical_gurney_condon_small_overlap_and_history_independent_chance_are_nonvacuous :
    PhysicalGurneyCondonFiniteOverlapChanceAt
      physicalGurneyCondon1928LowerOverlapReadout := by
  obtain ⟨_energies, _rates, _channels, _attenuation, _noCoupling,
      _higherEnergy, _noPenetration, _gamow, gurney⟩ :=
    nuclear_barrier_decay_distinguishes_energies_channels_couplings_rates_and_controls
  refine ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, gurney.2.1, ?_⟩
  norm_num [physicalGurneyCondon1928LowerOverlapReadout,
    physicalGamow1928RadialDecayReadout]

theorem physical_gurney_condon_energy_overlap_and_chance_ordering_requires_similar_potentials :
    PhysicalGurneyCondonConditionalOverlapOrderingAt
      physicalGurneyCondon1928ConditionalComparisonReadout := by
  obtain ⟨_energies, _rates, _channels, _attenuation, _noCoupling,
      _higherEnergy, _noPenetration, _gamow, gurney⟩ :=
    nuclear_barrier_decay_distinguishes_energies_channels_couplings_rates_and_controls
  have lower :
      PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyCondon1928ConditionalComparisonReadout := by
    refine ⟨rfl, Or.inr rfl, Or.inr rfl, rfl, rfl, gurney.2.1, ?_⟩
    norm_num [physicalGurneyCondon1928ConditionalComparisonReadout,
      physicalGurneyCondon1928LowerOverlapReadout,
      physicalGamow1928RadialDecayReadout]
  refine ⟨lower, rfl, rfl, gurney.2.2.1, ?_⟩
  norm_num [physicalGurneyCondon1928ConditionalComparisonReadout,
    physicalGurneyCondon1928LowerOverlapReadout,
    physicalGamow1928RadialDecayReadout]

theorem physical_gurney_condon_incoming_scattering_and_field_analogy_are_independent :
    PhysicalGurneyCondonScatteringAndAnalogyAt
      physicalGurneyCondon1928ConditionalComparisonReadout := by
  refine ⟨
    physical_gurney_condon_energy_overlap_and_chance_ordering_requires_similar_potentials,
    ?_⟩
  norm_num [physicalGurneyCondon1928ConditionalComparisonReadout,
    physicalGurneyCondon1928LowerOverlapReadout,
    physicalGamow1928RadialDecayReadout]

noncomputable def physicalGamowWrongAmplitudeExponentControl :=
  { physicalGamow1928RadialDecayReadout with
    amplitudeBarrierExponentValue := 2 }

noncomputable def physicalGamowWrongProbabilityExponentControl :=
  { physicalGamow1928RadialDecayReadout with
    probabilityBarrierExponentValue := 3 }

noncomputable def physicalGamowZeroTransmissionAmplitudeControl :=
  { physicalGamow1928RadialDecayReadout with
    transmittedAmplitudeSuppressionValue := 0 }

noncomputable def physicalGamowZeroDecayRateControl :=
  { physicalGamow1928RadialDecayReadout with
    lowerDecayRateValue := 0 }

noncomputable def physicalGamowUnmatchedBarrierInterfaceControl :=
  { physicalGamow1928RadialDecayReadout with
    bothBarrierInterfacesMatched := false }

noncomputable def physicalGamowMissingOutgoingBoundaryControl :=
  { physicalGamow1928RadialDecayReadout with
    outgoingBoundaryConditionUsed := false }

noncomputable def physicalGamowWrongComplexEnergyControl :=
  { physicalGamow1928RadialDecayReadout with complexEnergyValue := 1 }

noncomputable def physicalGamowNonconservingProbabilityCurrentControl :=
  { physicalGamow1928RadialDecayReadout with
    probabilityCurrentConserved := false }

noncomputable def physicalGamowZeroDampingAmplitudeControl :=
  { physicalGamow1928RadialDecayReadout with
    dampedAmplitudeFactorValue := 0 }

noncomputable def physicalGamowZeroRadialBarrierIntegralControl :=
  { physicalGamow1928RadialDecayReadout with
    radialBarrierIntegralValue := 0 }

noncomputable def physicalGamowWrongRadialDecayRateControl :=
  { physicalGamow1928RadialDecayReadout with radialDecayRateValue := 0 }

noncomputable def physicalGamowZeroHigherAngularMomentumControl :=
  { physicalGamow1928RadialDecayReadout with
    higherAngularMomentumValue := 0 }

noncomputable def physicalGamowUnraisedCentrifugalBarrierControl :=
  { physicalGamow1928RadialDecayReadout with
    higherAngularMomentumEffectiveBarrierValue := 3 }

noncomputable def physicalGamowUnreducedHigherAngularMomentumDampingControl :=
  { physicalGamow1928RadialDecayReadout with
    higherAngularMomentumDampingRateValue := Real.exp (-2) }

noncomputable def physicalGamowMissingSWavePreparationControl :=
  { physicalGamow1928RadialDecayReadout with
    higherAngularMomentumRequiresSWaveTransition := false }

noncomputable def physicalGamowClaimedExactNuclearPotentialControl :=
  { physicalGamow1928RadialDecayReadout with exactNuclearPotentialKnown := true }

noncomputable def physicalGamowClaimedEstablishedGammaCausationControl :=
  { physicalGamow1928RadialDecayReadout with
    preparationTransitionGammaMechanismEstablished := true }

noncomputable def physicalGamowClaimedExactGeigerNuttallLawControl :=
  { physicalGamow1928ApproximateCoulombComparisonReadout with
    exactLinearGeigerNuttallLawEstablished := true }

noncomputable def physicalGamowErasedLogarithmicCurvatureControl :=
  { physicalGamow1928ApproximateCoulombComparisonReadout with
    curvatureResidualValue := 0 }

noncomputable def physicalGamowZeroApproximationErrorBoundControl :=
  { physicalGamow1928ApproximateCoulombComparisonReadout with
    approximationErrorBoundValue := 0 }

noncomputable def physicalGamowUniversalEnergyOrderingControl :=
  { physicalGamow1928ApproximateCoulombComparisonReadout with
    universalEnergyRateOrderingWithoutComparableProfiles := true }

noncomputable def physicalGurneyZeroWaveOverlapControl :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    lowerWaveOverlapValue := 0 }

noncomputable def physicalGurneyNonsmallWaveOverlapControl :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    lowerWaveOverlapValue := 1 / 2 }

noncomputable def physicalGurneyZeroEscapeChanceControl :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    lowerEscapeChanceValue := 0 }

noncomputable def physicalGurneyUnitEscapeChanceControl :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    lowerEscapeChanceValue := 1 }

noncomputable def physicalGurneyMissingInteriorWaveTailControl :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    interiorWaveExponentialTailRetained := false }

noncomputable def physicalGurneyMissingExteriorWaveTailControl :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    exteriorWaveExponentialTailRetained := false }

noncomputable def physicalGurneyHistoryDependentChanceControl :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    historyIndependentChanceRetained := false }

noncomputable def physicalGurneyRequiredArbitraryInstabilityControl :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    arbitraryInstabilityPostulateRequired := true }

noncomputable def physicalGurneyClaimedPrintedDecayFormulaControl :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    printedQuantitativeDecayFormulaRetained := true }

noncomputable def physicalGurneyClaimedComplexEnergyCalculationControl :=
  { physicalGurneyCondon1928LowerOverlapReadout with
    complexEnergyDampingRetained := true }

noncomputable def physicalGurneyNonincreasingEnergyControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    higherEnergyValue := 1 }

noncomputable def physicalGurneyNonincreasingOverlapControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    higherWaveOverlapValue := 1 / 20 }

noncomputable def physicalGurneyNonincreasingEscapeChanceControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    higherEscapeChanceValue := 1 / 20 }

noncomputable def physicalGurneyNonincreasingDecayRateControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    higherDecayRateValue := 1 / 20 }

noncomputable def physicalGurneyMissingComparablePotentialControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    comparableNuclearPotentialProfiles := false }

noncomputable def physicalGurneyClaimedUniversalEnergyOrderingControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    universalEnergyRateOrderingWithoutComparableProfiles := true }

noncomputable def physicalGurneyIncomingAlphaReachesNucleusControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    incomingAlphaReachesNuclearInterior := true }

noncomputable def physicalGurneyMissingIncomingTurningPointControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    incomingAlphaTurnsBeforeNuclearInterior := false }

noncomputable def physicalGurneyBrokenInverseSquareScatteringControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    inverseSquareScatteringPreserved := false }

noncomputable def physicalGurneyAnalogyClaimedAsNuclearDerivationControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    fieldEmissionAnalogyDerivesNuclearEscape := true }

noncomputable def physicalGurneyClaimedExplosiveAlphaEjectionControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    explosiveAlphaEjectionRequired := true }

noncomputable def physicalGurneyMissingIndependentScatteringControl :=
  { physicalGurneyCondon1928ConditionalComparisonReadout with
    incomingScatteringAnalyzedIndependently := false }

theorem gamow_rectangular_exponents_matching_outgoing_current_and_complex_energy_are_independent :
    PhysicalGamowRectangularDampedDecayAt
        physicalGamow1928RadialDecayReadout ∧
      ¬PhysicalGamowRectangularDampedDecayAt
          physicalGamowWrongAmplitudeExponentControl ∧
        ¬PhysicalGamowRectangularDampedDecayAt
            physicalGamowWrongProbabilityExponentControl ∧
          ¬PhysicalGamowRectangularDampedDecayAt
              physicalGamowZeroTransmissionAmplitudeControl ∧
            ¬PhysicalGamowRectangularDampedDecayAt
                physicalGamowZeroDecayRateControl ∧
              ¬PhysicalGamowRectangularDampedDecayAt
                  physicalGamowUnmatchedBarrierInterfaceControl ∧
                ¬PhysicalGamowRectangularDampedDecayAt
                    physicalGamowMissingOutgoingBoundaryControl ∧
                  ¬PhysicalGamowRectangularDampedDecayAt
                      physicalGamowWrongComplexEnergyControl ∧
                    ¬PhysicalGamowRectangularDampedDecayAt
                        physicalGamowNonconservingProbabilityCurrentControl ∧
                      ¬PhysicalGamowRectangularDampedDecayAt
                          physicalGamowZeroDampingAmplitudeControl := by
  refine ⟨
    physical_gamow_rectangular_barrier_complex_energy_and_rate_exponent_are_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalGamowRectangularDampedDecayAt,
      physicalGamowWrongAmplitudeExponentControl,
      physicalGamowWrongProbabilityExponentControl,
      physicalGamowZeroTransmissionAmplitudeControl,
      physicalGamowZeroDecayRateControl,
      physicalGamowUnmatchedBarrierInterfaceControl,
      physicalGamowMissingOutgoingBoundaryControl,
      physicalGamowWrongComplexEnergyControl,
      physicalGamowNonconservingProbabilityCurrentControl,
      physicalGamowZeroDampingAmplitudeControl,
      physicalGamow1928RadialDecayReadout, Real.pi_ne_zero, Real.exp_pos]
    <;> intro _lower _higher _route _pi
    <;> exact (ne_of_gt (Real.exp_pos _)).symm

theorem gamow_radial_integral_centrifugal_s_wave_and_open_gamma_cause_are_independent :
    PhysicalGamowRadialPreparationAndDecayAt
        physicalGamow1928RadialDecayReadout ∧
      ¬PhysicalGamowRadialPreparationAndDecayAt
          physicalGamowZeroRadialBarrierIntegralControl ∧
        ¬PhysicalGamowRadialPreparationAndDecayAt
            physicalGamowWrongRadialDecayRateControl ∧
          ¬PhysicalGamowRadialPreparationAndDecayAt
              physicalGamowZeroHigherAngularMomentumControl ∧
            ¬PhysicalGamowRadialPreparationAndDecayAt
                physicalGamowUnraisedCentrifugalBarrierControl ∧
              ¬PhysicalGamowRadialPreparationAndDecayAt
                  physicalGamowUnreducedHigherAngularMomentumDampingControl ∧
                ¬PhysicalGamowRadialPreparationAndDecayAt
                    physicalGamowMissingSWavePreparationControl ∧
                  ¬PhysicalGamowRadialPreparationAndDecayAt
                      physicalGamowClaimedExactNuclearPotentialControl ∧
                    ¬PhysicalGamowRadialPreparationAndDecayAt
                        physicalGamowClaimedEstablishedGammaCausationControl := by
  refine ⟨
    physical_gamow_radial_integral_s_wave_preparation_and_open_gamma_cause_are_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalGamowRadialPreparationAndDecayAt,
      physicalGamowZeroRadialBarrierIntegralControl,
      physicalGamowWrongRadialDecayRateControl,
      physicalGamowZeroHigherAngularMomentumControl,
      physicalGamowUnraisedCentrifugalBarrierControl,
      physicalGamowUnreducedHigherAngularMomentumDampingControl,
      physicalGamowMissingSWavePreparationControl,
      physicalGamowClaimedExactNuclearPotentialControl,
      physicalGamowClaimedEstablishedGammaCausationControl,
      physicalGamow1928RadialDecayReadout, Real.pi_ne_zero, Real.exp_pos]
    <;> intro _rectangular _wrongRate
    <;> exact (ne_of_gt (Real.exp_pos _)).symm

theorem gamow_approximate_coulomb_slope_curvature_and_comparable_scope_are_independent :
    PhysicalGamowApproximateGeigerNuttallAt
        physicalGamow1928ApproximateCoulombComparisonReadout ∧
      ¬PhysicalGamowApproximateGeigerNuttallAt
          physicalGamowClaimedExactGeigerNuttallLawControl ∧
        ¬PhysicalGamowApproximateGeigerNuttallAt
            physicalGamowErasedLogarithmicCurvatureControl ∧
          ¬PhysicalGamowApproximateGeigerNuttallAt
              physicalGamowZeroApproximationErrorBoundControl ∧
            ¬PhysicalGamowApproximateGeigerNuttallAt
                physicalGamowUniversalEnergyOrderingControl := by
  refine ⟨
    physical_gamow_approximate_geiger_nuttall_slope_and_curvature_are_nonvacuous,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalGamowApproximateGeigerNuttallAt,
      physicalGamowClaimedExactGeigerNuttallLawControl,
      physicalGamowErasedLogarithmicCurvatureControl,
      physicalGamowZeroApproximationErrorBoundControl,
      physicalGamowUniversalEnergyOrderingControl,
      physicalGamow1928ApproximateCoulombComparisonReadout,
      physicalGamow1928RadialDecayReadout]

theorem gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent :
    PhysicalGurneyCondonFiniteOverlapChanceAt
        physicalGurneyCondon1928LowerOverlapReadout ∧
      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
          physicalGurneyZeroWaveOverlapControl ∧
        ¬PhysicalGurneyCondonFiniteOverlapChanceAt
            physicalGurneyNonsmallWaveOverlapControl ∧
          ¬PhysicalGurneyCondonFiniteOverlapChanceAt
              physicalGurneyZeroEscapeChanceControl ∧
            ¬PhysicalGurneyCondonFiniteOverlapChanceAt
                physicalGurneyUnitEscapeChanceControl ∧
              ¬PhysicalGurneyCondonFiniteOverlapChanceAt
                  physicalGurneyMissingInteriorWaveTailControl ∧
                ¬PhysicalGurneyCondonFiniteOverlapChanceAt
                    physicalGurneyMissingExteriorWaveTailControl ∧
                  ¬PhysicalGurneyCondonFiniteOverlapChanceAt
                      physicalGurneyHistoryDependentChanceControl ∧
                    ¬PhysicalGurneyCondonFiniteOverlapChanceAt
                        physicalGurneyRequiredArbitraryInstabilityControl ∧
                      ¬PhysicalGurneyCondonFiniteOverlapChanceAt
                          physicalGurneyClaimedPrintedDecayFormulaControl ∧
                        ¬PhysicalGurneyCondonFiniteOverlapChanceAt
                            physicalGurneyClaimedComplexEnergyCalculationControl := by
  refine ⟨
    physical_gurney_condon_small_overlap_and_history_independent_chance_are_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalGurneyCondonFiniteOverlapChanceAt,
      physicalGurneyZeroWaveOverlapControl,
      physicalGurneyNonsmallWaveOverlapControl,
      physicalGurneyZeroEscapeChanceControl,
      physicalGurneyUnitEscapeChanceControl,
      physicalGurneyMissingInteriorWaveTailControl,
      physicalGurneyMissingExteriorWaveTailControl,
      physicalGurneyHistoryDependentChanceControl,
      physicalGurneyRequiredArbitraryInstabilityControl,
      physicalGurneyClaimedPrintedDecayFormulaControl,
      physicalGurneyClaimedComplexEnergyCalculationControl,
      physicalGurneyCondon1928LowerOverlapReadout,
      physicalGamow1928RadialDecayReadout]

theorem gurney_condon_energy_overlap_rate_ordering_and_comparable_potentials_are_independent :
    PhysicalGurneyCondonConditionalOverlapOrderingAt
        physicalGurneyCondon1928ConditionalComparisonReadout ∧
      ¬PhysicalGurneyCondonConditionalOverlapOrderingAt
          physicalGurneyNonincreasingEnergyControl ∧
        ¬PhysicalGurneyCondonConditionalOverlapOrderingAt
            physicalGurneyNonincreasingOverlapControl ∧
          ¬PhysicalGurneyCondonConditionalOverlapOrderingAt
              physicalGurneyNonincreasingEscapeChanceControl ∧
            ¬PhysicalGurneyCondonConditionalOverlapOrderingAt
                physicalGurneyNonincreasingDecayRateControl ∧
              ¬PhysicalGurneyCondonConditionalOverlapOrderingAt
                  physicalGurneyMissingComparablePotentialControl ∧
                ¬PhysicalGurneyCondonConditionalOverlapOrderingAt
                    physicalGurneyClaimedUniversalEnergyOrderingControl := by
  refine ⟨
    physical_gurney_condon_energy_overlap_and_chance_ordering_requires_similar_potentials,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalGurneyCondonConditionalOverlapOrderingAt,
      physicalGurneyNonincreasingEnergyControl,
      physicalGurneyNonincreasingOverlapControl,
      physicalGurneyNonincreasingEscapeChanceControl,
      physicalGurneyNonincreasingDecayRateControl,
      physicalGurneyMissingComparablePotentialControl,
      physicalGurneyClaimedUniversalEnergyOrderingControl,
      physicalGurneyCondon1928ConditionalComparisonReadout,
      physicalGurneyCondon1928LowerOverlapReadout,
      physicalGamow1928RadialDecayReadout]

theorem gurney_condon_scattering_turning_and_field_analogy_are_independent :
    PhysicalGurneyCondonScatteringAndAnalogyAt
        physicalGurneyCondon1928ConditionalComparisonReadout ∧
      ¬PhysicalGurneyCondonScatteringAndAnalogyAt
          physicalGurneyIncomingAlphaReachesNucleusControl ∧
        ¬PhysicalGurneyCondonScatteringAndAnalogyAt
            physicalGurneyMissingIncomingTurningPointControl ∧
          ¬PhysicalGurneyCondonScatteringAndAnalogyAt
              physicalGurneyBrokenInverseSquareScatteringControl ∧
            ¬PhysicalGurneyCondonScatteringAndAnalogyAt
                physicalGurneyAnalogyClaimedAsNuclearDerivationControl ∧
              ¬PhysicalGurneyCondonScatteringAndAnalogyAt
                  physicalGurneyClaimedExplosiveAlphaEjectionControl ∧
                ¬PhysicalGurneyCondonScatteringAndAnalogyAt
                    physicalGurneyMissingIndependentScatteringControl := by
  refine ⟨
    physical_gurney_condon_incoming_scattering_and_field_analogy_are_independent,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalGurneyCondonScatteringAndAnalogyAt,
      physicalGurneyIncomingAlphaReachesNucleusControl,
      physicalGurneyMissingIncomingTurningPointControl,
      physicalGurneyBrokenInverseSquareScatteringControl,
      physicalGurneyAnalogyClaimedAsNuclearDerivationControl,
      physicalGurneyClaimedExplosiveAlphaEjectionControl,
      physicalGurneyMissingIndependentScatteringControl,
      physicalGurneyCondon1928ConditionalComparisonReadout,
      physicalGurneyCondon1928LowerOverlapReadout,
      physicalGamow1928RadialDecayReadout]

theorem gamow_quantitative_damping_and_gurney_overlap_chance_are_physically_distinct :
    physicalGamow1928RadialDecayReadout.source ≠
        physicalGurneyCondon1928LowerOverlapReadout.source ∧
      physicalGamow1928RadialDecayReadout.derivation ≠
          physicalGurneyCondon1928LowerOverlapReadout.derivation ∧
        physicalGamow1928RadialDecayReadout.printedQuantitativeDecayFormulaRetained =
            true ∧
          physicalGurneyCondon1928LowerOverlapReadout.printedQuantitativeDecayFormulaRetained =
              false ∧
            physicalGamow1928RadialDecayReadout.complexEnergyDampingRetained =
                true ∧
              physicalGurneyCondon1928LowerOverlapReadout.complexEnergyDampingRetained =
                  false ∧
                physicalGamow1928RadialDecayReadout.historyIndependentChanceRetained =
                    false ∧
                  physicalGurneyCondon1928LowerOverlapReadout.historyIndependentChanceRetained =
                      true := by
  simp [physicalGamow1928RadialDecayReadout,
    physicalGurneyCondon1928LowerOverlapReadout]

def physicalNuclearDecayScopePossibility :
    PossibilityStatusContext PhysicalNuclearDecayScopeClaim
      PhysicalNuclearDecaySource where
  consideredPossibleAt := fun claim source =>
    (source = .gamow1928 ∧
      (claim = .gamowExactNuclearPotentialIsKnown ∨
        claim = .gamowTransitionGammaCausationIsEstablished ∨
        claim = .gamowGeigerNuttallLawIsExactlyLinear ∨
        claim = .gamowHigherAngularMomentumEscapesWithoutPreparation)) ∨
      (source = .gurneyCondon1928 ∧
        (claim = .gurneyCondonLetterDerivesQuantitativeTunnelingExponent ∨
          claim = .gurneyCondonFieldEmissionAnalogyDerivesNuclearDecay ∨
          claim = .gurneyCondonEnergyOrderingAloneGivesUniversalRateOrdering ∨
          claim = .gurneyCondonIncomingAlphaReachesNuclearInterior ∨
          claim = .classicalSubBarrierConfinementForbidsQuantumEscape))

def physicalNuclearDecayScopeEstablishment :
    EstablishmentStatusContext PhysicalNuclearDecayScopeClaim
      PhysicalNuclearDecaySource where
  establishedAt := fun claim _ =>
    claim = .sourceQualifiedFiniteBarrierDecay

theorem nuclear_decay_source_overclaims_remain_epistemically_open :
    physicalNuclearDecayScopePossibility.TentativeAt
        physicalNuclearDecayScopeEstablishment
          .gamowExactNuclearPotentialIsKnown .gamow1928 ∧
      physicalNuclearDecayScopePossibility.TentativeAt
          physicalNuclearDecayScopeEstablishment
            .gamowTransitionGammaCausationIsEstablished .gamow1928 ∧
        physicalNuclearDecayScopePossibility.TentativeAt
            physicalNuclearDecayScopeEstablishment
              .gamowGeigerNuttallLawIsExactlyLinear .gamow1928 ∧
          physicalNuclearDecayScopePossibility.TentativeAt
              physicalNuclearDecayScopeEstablishment
                .gamowHigherAngularMomentumEscapesWithoutPreparation .gamow1928 ∧
            physicalNuclearDecayScopePossibility.TentativeAt
                physicalNuclearDecayScopeEstablishment
                  .gurneyCondonLetterDerivesQuantitativeTunnelingExponent
                    .gurneyCondon1928 ∧
              physicalNuclearDecayScopePossibility.TentativeAt
                  physicalNuclearDecayScopeEstablishment
                    .gurneyCondonFieldEmissionAnalogyDerivesNuclearDecay
                      .gurneyCondon1928 ∧
                physicalNuclearDecayScopePossibility.TentativeAt
                    physicalNuclearDecayScopeEstablishment
                      .gurneyCondonEnergyOrderingAloneGivesUniversalRateOrdering
                        .gurneyCondon1928 ∧
                  physicalNuclearDecayScopePossibility.TentativeAt
                      physicalNuclearDecayScopeEstablishment
                        .gurneyCondonIncomingAlphaReachesNuclearInterior
                          .gurneyCondon1928 ∧
                    physicalNuclearDecayScopePossibility.TentativeAt
                        physicalNuclearDecayScopeEstablishment
                          .classicalSubBarrierConfinementForbidsQuantumEscape
                            .gurneyCondon1928 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalNuclearDecayScopePossibility,
    physicalNuclearDecayScopeEstablishment]

theorem
    nuclear_decay_sources_distinguish_rectangular_damping_radial_gamma_overlap_chance_and_scope :
    PhysicalGamowApproximateGeigerNuttallAt
        physicalGamow1928ApproximateCoulombComparisonReadout ∧
      PhysicalGurneyCondonScatteringAndAnalogyAt
          physicalGurneyCondon1928ConditionalComparisonReadout ∧
        physicalGamow1928ApproximateCoulombComparisonReadout.source ≠
            physicalGurneyCondon1928ConditionalComparisonReadout.source ∧
          physicalGamow1928ApproximateCoulombComparisonReadout.derivation ≠
              physicalGurneyCondon1928ConditionalComparisonReadout.derivation ∧
            ¬PhysicalGamowRectangularDampedDecayAt
                physicalGamowWrongProbabilityExponentControl ∧
              ¬PhysicalGamowRadialPreparationAndDecayAt
                  physicalGamowClaimedEstablishedGammaCausationControl ∧
                ¬PhysicalGamowApproximateGeigerNuttallAt
                    physicalGamowClaimedExactGeigerNuttallLawControl ∧
                  ¬PhysicalGurneyCondonFiniteOverlapChanceAt
                      physicalGurneyClaimedPrintedDecayFormulaControl ∧
                    ¬PhysicalGurneyCondonConditionalOverlapOrderingAt
                        physicalGurneyMissingComparablePotentialControl ∧
                      ¬PhysicalGurneyCondonScatteringAndAnalogyAt
                          physicalGurneyAnalogyClaimedAsNuclearDerivationControl := by
  obtain ⟨_gamowRectangular, _wrongAmplitude, wrongProbability,
      _zeroAmplitude, _zeroRate, _interface, _outgoing, _complex,
      _current, _damping⟩ :=
    gamow_rectangular_exponents_matching_outgoing_current_and_complex_energy_are_independent
  obtain ⟨_radial, _zeroIntegral, _wrongRate, _zeroAngularMomentum,
      _unraised, _unreduced, _noPreparation, _knownPotential,
      gammaNotEstablished⟩ :=
    gamow_radial_integral_centrifugal_s_wave_and_open_gamma_cause_are_independent
  obtain ⟨gamowApproximate, notExact, _curvature, _error, _universal⟩ :=
    gamow_approximate_coulomb_slope_curvature_and_comparable_scope_are_independent
  obtain ⟨_gurneyOverlap, _zeroOverlap, _largeOverlap, _zeroChance,
      _unitChance, _interior, _exterior, _history, _instability,
      noPrintedFormula, _complexCalculation⟩ :=
    gurney_condon_overlap_probability_history_and_unprinted_formulas_are_independent
  obtain ⟨_gurneyOrdering, _energy, _overlap, _chance, _rate,
      noUnqualifiedComparison, _universalOrdering⟩ :=
    gurney_condon_energy_overlap_rate_ordering_and_comparable_potentials_are_independent
  obtain ⟨gurneyScattering, _incoming, _turning, _inverseSquare,
      noAnalogyDerivation, _explosion, _independent⟩ :=
    gurney_condon_scattering_turning_and_field_analogy_are_independent
  refine ⟨gamowApproximate, gurneyScattering, ?_, ?_, wrongProbability,
    gammaNotEstablished, notExact, noPrintedFormula,
    noUnqualifiedComparison, noAnalogyDerivation⟩
  all_goals
    simp [physicalGamow1928ApproximateCoulombComparisonReadout,
      physicalGamow1928RadialDecayReadout,
      physicalGurneyCondon1928ConditionalComparisonReadout,
      physicalGurneyCondon1928LowerOverlapReadout]

end Countermodels

namespace ModelSensitivity

def falseSelection :
    BarrierDecaySelection Bool Bool Bool Bool Bool Bool Bool Bool :=
  ⟨false, false, false, false, false, false, false, false⟩

def trueSelection :
    BarrierDecaySelection Bool Bool Bool Bool Bool Bool Bool Bool :=
  ⟨true, true, true, true, true, true, true, true⟩

def selectedContext :
    FiniteBarrierMetastableDecayContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedLowerEnergyDecay := falseSelection
  selectedHigherEnergyDecay := trueSelection
  metastableInteriorStateAt := fun system state regime =>
    (system = false ∧ state = false ∧ regime = false) ∨
      (system = true ∧ state = true ∧ regime = true)
  exteriorOutgoingChannelAt := fun system channel regime =>
    (system = false ∧ channel = false ∧ regime = false) ∨
      (system = true ∧ channel = true ∧ regime = true)
  finiteBarrierSeparatesAt := fun barrier state channel system regime =>
    (barrier = false ∧ state = false ∧ channel = false ∧
        system = false ∧ regime = false) ∨
      (barrier = true ∧ state = true ∧ channel = true ∧
        system = true ∧ regime = true)
  selectedEnergyBelowBarrierAt := fun energy barrier system regime =>
    (energy = false ∧ barrier = false ∧ system = false ∧
        regime = false) ∨
      (energy = true ∧ barrier = true ∧ system = true ∧
        regime = true)
  classicalEscapeExcludedAt := fun system state channel barrier energy regime =>
    (system = false ∧ state = false ∧ channel = false ∧
        barrier = false ∧ energy = false ∧ regime = false) ∨
      (system = true ∧ state = true ∧ channel = true ∧
        barrier = true ∧ energy = true ∧ regime = true)
  waveAttenuatedInBarrierAt :=
    fun wave system state channel barrier energy regime =>
      (wave = false ∧ system = false ∧ state = false ∧
          channel = false ∧ barrier = false ∧ energy = false ∧
            regime = false) ∨
        (wave = true ∧ system = true ∧ state = true ∧
          channel = true ∧ barrier = true ∧ energy = true ∧
            regime = true)
  nonzeroInteriorExteriorCouplingAt :=
    fun wave system state channel barrier energy regime =>
      (wave = false ∧ system = false ∧ state = false ∧
          channel = false ∧ barrier = false ∧ energy = false ∧
            regime = false) ∨
        (wave = true ∧ system = true ∧ state = true ∧
          channel = true ∧ barrier = true ∧ energy = true ∧
            regime = true)
  positiveEscapeProbabilityAt :=
    fun wave system state channel barrier energy regime =>
      (wave = false ∧ system = false ∧ state = false ∧
          channel = false ∧ barrier = false ∧ energy = false ∧
            regime = false) ∨
        (wave = true ∧ system = true ∧ state = true ∧
          channel = true ∧ barrier = true ∧ energy = true ∧
            regime = true)
  decayRateObtainedFromBarrierCouplingAt :=
    fun rate wave system state channel barrier energy regime =>
      (rate = false ∧ wave = false ∧ system = false ∧ state = false ∧
          channel = false ∧ barrier = false ∧ energy = false ∧
            regime = false) ∨
        (rate = true ∧ wave = true ∧ system = true ∧ state = true ∧
          channel = true ∧ barrier = true ∧ energy = true ∧
            regime = true)
  positiveDecayRateAt := fun rate system regime =>
    (rate = false ∧ system = false ∧ regime = false) ∨
      (rate = true ∧ system = true ∧ regime = true)
  spontaneousMetastableDecayAt := fun system rate regime =>
    (system = false ∧ rate = false ∧ regime = false) ∨
      (system = true ∧ rate = true ∧ regime = true)
  comparableBarrierProfilesAt :=
    fun lowerSystem lowerBarrier higherSystem higherBarrier regime =>
      lowerSystem = false ∧ lowerBarrier = false ∧
        higherSystem = true ∧ higherBarrier = true ∧ regime = true
  higherEnergyThan := fun higher lower => higher = true ∧ lower = false
  greaterBarrierPenetrationAt :=
    fun higherWave higherSystem higherBarrier higherEnergy
        lowerWave lowerSystem lowerBarrier lowerEnergy regime =>
      higherWave = true ∧ higherSystem = true ∧ higherBarrier = true ∧
        higherEnergy = true ∧ lowerWave = false ∧ lowerSystem = false ∧
          lowerBarrier = false ∧ lowerEnergy = false ∧ regime = true
  fasterDecayRateThanAt := fun higher lower regime =>
    higher = true ∧ lower = false ∧ regime = true
  qualitativeEnergyRateTrendAt :=
    fun lowerSystem lowerEnergy lowerRate higherSystem higherEnergy higherRate
        regime =>
      lowerSystem = false ∧ lowerEnergy = false ∧ lowerRate = false ∧
        higherSystem = true ∧ higherEnergy = true ∧ higherRate = true ∧
          regime = true

def selectedModel :
    FiniteBarrierDecayComparisonModel Bool Bool Bool Bool Bool Bool Bool Bool :=
  selectedContext.modelAt falseSelection trueSelection

def lowerSystemChanged :=
  { selectedModel with
    lowerEnergySelection := { falseSelection with system := true } }
def lowerStateChanged :=
  { selectedModel with
    lowerEnergySelection := { falseSelection with interiorState := true } }
def lowerChannelChanged :=
  { selectedModel with
    lowerEnergySelection := { falseSelection with exteriorChannel := true } }
def lowerBarrierChanged :=
  { selectedModel with
    lowerEnergySelection := { falseSelection with barrier := true } }
def lowerEnergyChanged :=
  { selectedModel with
    lowerEnergySelection := { falseSelection with energy := true } }
def lowerWaveChanged :=
  { selectedModel with
    lowerEnergySelection := { falseSelection with waveConfiguration := true } }
def lowerRateChanged :=
  { selectedModel with
    lowerEnergySelection := { falseSelection with decayRate := true } }
def lowerRegimeChanged :=
  { selectedModel with
    lowerEnergySelection := { falseSelection with regime := true } }
def higherSystemChanged :=
  { selectedModel with
    higherEnergySelection := { trueSelection with system := false } }
def higherStateChanged :=
  { selectedModel with
    higherEnergySelection := { trueSelection with interiorState := false } }
def higherChannelChanged :=
  { selectedModel with
    higherEnergySelection := { trueSelection with exteriorChannel := false } }
def higherBarrierChanged :=
  { selectedModel with
    higherEnergySelection := { trueSelection with barrier := false } }
def higherEnergyChanged :=
  { selectedModel with
    higherEnergySelection := { trueSelection with energy := false } }
def higherWaveChanged :=
  { selectedModel with
    higherEnergySelection := { trueSelection with waveConfiguration := false } }
def higherRateChanged :=
  { selectedModel with
    higherEnergySelection := { trueSelection with decayRate := false } }
def higherRegimeChanged :=
  { selectedModel with
    higherEnergySelection := { trueSelection with regime := false } }

theorem all_sixteen_selected_data_components_are_observable :
    selectedContext.SelectedFiniteBarrierDecaySemanticsAt selectedModel ∧
      selectedModel ≠ lowerSystemChanged ∧
      selectedModel ≠ lowerStateChanged ∧
      selectedModel ≠ lowerChannelChanged ∧
      selectedModel ≠ lowerBarrierChanged ∧
      selectedModel ≠ lowerEnergyChanged ∧
      selectedModel ≠ lowerWaveChanged ∧
      selectedModel ≠ lowerRateChanged ∧
      selectedModel ≠ lowerRegimeChanged ∧
      selectedModel ≠ higherSystemChanged ∧
      selectedModel ≠ higherStateChanged ∧
      selectedModel ≠ higherChannelChanged ∧
      selectedModel ≠ higherBarrierChanged ∧
      selectedModel ≠ higherEnergyChanged ∧
      selectedModel ≠ higherWaveChanged ∧
      selectedModel ≠ higherRateChanged ∧
      selectedModel ≠ higherRegimeChanged := by
  simp [lowerSystemChanged, lowerStateChanged, lowerChannelChanged,
    lowerBarrierChanged, lowerEnergyChanged, lowerWaveChanged,
    lowerRateChanged, lowerRegimeChanged, higherSystemChanged,
    higherStateChanged, higherChannelChanged, higherBarrierChanged,
    higherEnergyChanged, higherWaveChanged, higherRateChanged,
    higherRegimeChanged, selectedModel, falseSelection, trueSelection,
    selectedContext,
    SelectedFiniteBarrierDecaySemanticsAt, modelAt]

def setupRelationChanged :=
  { selectedModel with metastableInteriorStateAt := fun _ _ _ => False }
def channelRelationChanged :=
  { selectedModel with exteriorOutgoingChannelAt := fun _ _ _ => False }
def barrierRelationChanged :=
  { selectedModel with finiteBarrierSeparatesAt := fun _ _ _ _ _ => False }
def energyRelationChanged :=
  { selectedModel with selectedEnergyBelowBarrierAt := fun _ _ _ _ => False }
def classicalRelationChanged :=
  { selectedModel with classicalEscapeExcludedAt := fun _ _ _ _ _ _ => False }
def attenuationRelationChanged :=
  { selectedModel with waveAttenuatedInBarrierAt := fun _ _ _ _ _ _ _ => False }
def couplingRelationChanged :=
  { selectedModel with
    nonzeroInteriorExteriorCouplingAt := fun _ _ _ _ _ _ _ => False }
def probabilityRelationChanged :=
  { selectedModel with positiveEscapeProbabilityAt := fun _ _ _ _ _ _ _ => False }
def obtainedRelationChanged :=
  { selectedModel with
    decayRateObtainedFromBarrierCouplingAt := fun _ _ _ _ _ _ _ _ => False }
def positiveRateRelationChanged :=
  { selectedModel with positiveDecayRateAt := fun _ _ _ => False }
def spontaneousRelationChanged :=
  { selectedModel with spontaneousMetastableDecayAt := fun _ _ _ => False }
def comparableRelationChanged :=
  { selectedModel with comparableBarrierProfilesAt := fun _ _ _ _ _ => False }
def orderingRelationChanged :=
  { selectedModel with higherEnergyThan := fun _ _ => False }
def penetrationRelationChanged :=
  { selectedModel with
    greaterBarrierPenetrationAt := fun _ _ _ _ _ _ _ _ _ => False }
def fasterRelationChanged :=
  { selectedModel with fasterDecayRateThanAt := fun _ _ _ => False }
def trendRelationChanged :=
  { selectedModel with qualitativeEnergyRateTrendAt := fun _ _ _ _ _ _ _ => False }

theorem all_sixteen_relation_families_are_observable :
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      setupRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      channelRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      barrierRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      energyRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      classicalRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      attenuationRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      couplingRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      probabilityRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      obtainedRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      positiveRateRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      spontaneousRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      comparableRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      orderingRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      penetrationRelationChanged) ∧
    (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      fasterRelationChanged) ∧
    ¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
      trendRelationChanged := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg
      (fun model => model.metastableInteriorStateAt false false false) selected
    simp [setupRelationChanged, selectedModel, selectedContext, modelAt] at changed
  · intro selected
    have changed := congrArg
      (fun model => model.exteriorOutgoingChannelAt false false false) selected
    simp [channelRelationChanged, selectedModel, selectedContext, modelAt] at changed
  · intro selected
    have changed := congrArg
      (fun model => model.finiteBarrierSeparatesAt false false false false false)
      selected
    simp [barrierRelationChanged, selectedModel, selectedContext, modelAt] at changed
  · intro selected
    have changed := congrArg
      (fun model => model.selectedEnergyBelowBarrierAt false false false false)
      selected
    simp [energyRelationChanged, selectedModel, selectedContext, modelAt] at changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.classicalEscapeExcludedAt false false false false false false)
      selected
    simp [classicalRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.waveAttenuatedInBarrierAt false false false false false false false)
      selected
    simp [attenuationRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.nonzeroInteriorExteriorCouplingAt
          false false false false false false false) selected
    simp [couplingRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.positiveEscapeProbabilityAt false false false false false false false)
      selected
    simp [probabilityRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.decayRateObtainedFromBarrierCouplingAt
          false false false false false false false false) selected
    simp [obtainedRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model => model.positiveDecayRateAt false false false) selected
    simp [positiveRateRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model => model.spontaneousMetastableDecayAt false false false) selected
    simp [spontaneousRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.comparableBarrierProfilesAt false false true true true) selected
    simp [comparableRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model => model.higherEnergyThan true false) selected
    simp [orderingRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.greaterBarrierPenetrationAt
          true true true true false false false false true) selected
    simp [penetrationRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model => model.fasterDecayRateThanAt true false true) selected
    simp [fasterRelationChanged, selectedModel, selectedContext, modelAt]
      at changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.qualitativeEnergyRateTrendAt
          false false false true true true true) selected
    simp [trendRelationChanged, selectedModel, selectedContext, modelAt] at changed

theorem all_thirty_two_model_components_are_observable :
    (selectedContext.SelectedFiniteBarrierDecaySemanticsAt selectedModel ∧
      selectedModel ≠ lowerSystemChanged ∧
      selectedModel ≠ lowerStateChanged ∧
      selectedModel ≠ lowerChannelChanged ∧
      selectedModel ≠ lowerBarrierChanged ∧
      selectedModel ≠ lowerEnergyChanged ∧
      selectedModel ≠ lowerWaveChanged ∧
      selectedModel ≠ lowerRateChanged ∧
      selectedModel ≠ lowerRegimeChanged ∧
      selectedModel ≠ higherSystemChanged ∧
      selectedModel ≠ higherStateChanged ∧
      selectedModel ≠ higherChannelChanged ∧
      selectedModel ≠ higherBarrierChanged ∧
      selectedModel ≠ higherEnergyChanged ∧
      selectedModel ≠ higherWaveChanged ∧
      selectedModel ≠ higherRateChanged ∧
      selectedModel ≠ higherRegimeChanged) ∧
    ((¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        setupRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        channelRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        barrierRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        energyRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        classicalRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        attenuationRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        couplingRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        probabilityRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        obtainedRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        positiveRateRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        spontaneousRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        comparableRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        orderingRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        penetrationRelationChanged) ∧
      (¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        fasterRelationChanged) ∧
      ¬selectedContext.SelectedFiniteBarrierDecaySemanticsAt
        trendRelationChanged) :=
  ⟨all_sixteen_selected_data_components_are_observable,
    all_sixteen_relation_families_are_observable⟩

theorem selected_model_realizes_nonvacuous_finite_barrier_decay_comparison :
    selectedContext.EstablishedFiniteBarrierMetastableDecayComparisonAt
        selectedModel ∧
      selectedModel.NonvacuousFiniteBarrierMetastableDecayComparisonAt ∧
        selectedModel.lowerEnergySelection.system ≠
            selectedModel.higherEnergySelection.system ∧
          selectedModel.lowerEnergySelection.energy ≠
              selectedModel.higherEnergySelection.energy ∧
            selectedModel.lowerEnergySelection.waveConfiguration ≠
                selectedModel.higherEnergySelection.waveConfiguration ∧
              selectedModel.lowerEnergySelection.decayRate ≠
                selectedModel.higherEnergySelection.decayRate := by
  have established :
      selectedContext.EstablishedFiniteBarrierMetastableDecayComparisonAt
        selectedModel := by
    simp [EstablishedFiniteBarrierMetastableDecayComparisonAt,
      FiniteBarrierDecayComparisonModel.NonvacuousFiniteBarrierMetastableDecayComparisonAt,
      FiniteBarrierDecayComparisonModel.NonvacuousFiniteBarrierMetastableDecayAt,
      SelectedFiniteBarrierDecaySemanticsAt,
      selectedModel, falseSelection, trueSelection, selectedContext, modelAt]
  exact
    ⟨established,
      selectedContext
        |>.established_comparison_exhibits_nonvacuous_finite_barrier_decay
          established,
      by simp [selectedModel, falseSelection, trueSelection, selectedContext,
        modelAt],
      by simp [selectedModel, falseSelection, trueSelection, selectedContext,
        modelAt],
      by simp [selectedModel, falseSelection, trueSelection, selectedContext,
        modelAt],
      by simp [selectedModel, falseSelection, trueSelection, selectedContext,
        modelAt]⟩

theorem selected_model_realizes_nonvacuous_lower_finite_barrier_decay :
    selectedModel.NonvacuousFiniteBarrierMetastableDecayAt
      selectedModel.lowerEnergySelection :=
  selected_model_realizes_nonvacuous_finite_barrier_decay_comparison.2.1.1

inductive SelectedSingleDecayIndex where
  | system
  | state
  | channel
  | barrier
  | energy
  | wave
  | rate
  | regime
deriving DecidableEq, Repr

def mutateLowerSingleDecayIndex : SelectedSingleDecayIndex →
    FiniteBarrierDecayComparisonModel
      Bool Bool Bool Bool Bool Bool Bool Bool
  | .system => lowerSystemChanged
  | .state => lowerStateChanged
  | .channel => lowerChannelChanged
  | .barrier => lowerBarrierChanged
  | .energy => lowerEnergyChanged
  | .wave => lowerWaveChanged
  | .rate => lowerRateChanged
  | .regime => lowerRegimeChanged

inductive SingleDecayRelationFamily where
  | metastableSetup
  | outgoingChannel
  | finiteBarrier
  | energyBelowBarrier
  | classicalExclusion
  | attenuation
  | nonzeroCoupling
  | escapeProbability
  | rateExtraction
  | positiveRate
  | spontaneousDecay
deriving DecidableEq, Repr

def mutateSingleDecayRelationFamily : SingleDecayRelationFamily →
    FiniteBarrierDecayComparisonModel
      Bool Bool Bool Bool Bool Bool Bool Bool
  | .metastableSetup => setupRelationChanged
  | .outgoingChannel => channelRelationChanged
  | .finiteBarrier => barrierRelationChanged
  | .energyBelowBarrier => energyRelationChanged
  | .classicalExclusion => classicalRelationChanged
  | .attenuation => attenuationRelationChanged
  | .nonzeroCoupling => couplingRelationChanged
  | .escapeProbability => probabilityRelationChanged
  | .rateExtraction => obtainedRelationChanged
  | .positiveRate => positiveRateRelationChanged
  | .spontaneousDecay => spontaneousRelationChanged

theorem
    all_eight_selected_single_decay_indices_directly_change_nonvacuous_route
    (index : SelectedSingleDecayIndex) :
    selectedModel.NonvacuousFiniteBarrierMetastableDecayAt
        selectedModel.lowerEnergySelection ∧
      ¬(let model := mutateLowerSingleDecayIndex index
        model.NonvacuousFiniteBarrierMetastableDecayAt
          model.lowerEnergySelection) := by
  refine
    ⟨selected_model_realizes_nonvacuous_lower_finite_barrier_decay, ?_⟩
  cases index <;>
    simp [FiniteBarrierDecayComparisonModel.NonvacuousFiniteBarrierMetastableDecayAt,
      mutateLowerSingleDecayIndex, lowerSystemChanged, lowerStateChanged,
      lowerChannelChanged, lowerBarrierChanged, lowerEnergyChanged,
      lowerWaveChanged, lowerRateChanged, lowerRegimeChanged,
      selectedModel, falseSelection, trueSelection, selectedContext, modelAt]

theorem
    all_eleven_single_decay_relation_families_directly_change_nonvacuous_route
    (relation : SingleDecayRelationFamily) :
    selectedModel.NonvacuousFiniteBarrierMetastableDecayAt
        selectedModel.lowerEnergySelection ∧
      ¬(let model := mutateSingleDecayRelationFamily relation
        model.NonvacuousFiniteBarrierMetastableDecayAt
          model.lowerEnergySelection) := by
  refine
    ⟨selected_model_realizes_nonvacuous_lower_finite_barrier_decay, ?_⟩
  cases relation <;>
    simp [FiniteBarrierDecayComparisonModel.NonvacuousFiniteBarrierMetastableDecayAt,
      mutateSingleDecayRelationFamily, setupRelationChanged,
      channelRelationChanged, barrierRelationChanged, energyRelationChanged,
      classicalRelationChanged, attenuationRelationChanged,
      couplingRelationChanged, probabilityRelationChanged,
      obtainedRelationChanged, positiveRateRelationChanged,
      spontaneousRelationChanged, selectedModel, falseSelection,
      trueSelection, selectedContext, modelAt]

theorem
    all_nineteen_selected_single_decay_components_directly_change_nonvacuous_route :
    selectedModel.NonvacuousFiniteBarrierMetastableDecayAt
        selectedModel.lowerEnergySelection ∧
      (∀ index : SelectedSingleDecayIndex,
        ¬(let model := mutateLowerSingleDecayIndex index
          model.NonvacuousFiniteBarrierMetastableDecayAt
            model.lowerEnergySelection)) ∧
        ∀ relation : SingleDecayRelationFamily,
          ¬(let model := mutateSingleDecayRelationFamily relation
            model.NonvacuousFiniteBarrierMetastableDecayAt
              model.lowerEnergySelection) := by
  refine
    ⟨selected_model_realizes_nonvacuous_lower_finite_barrier_decay, ?_, ?_⟩
  · intro index
    exact
      (all_eight_selected_single_decay_indices_directly_change_nonvacuous_route
        index).2
  · intro relation
    exact
      (all_eleven_single_decay_relation_families_directly_change_nonvacuous_route
        relation).2

inductive SelectedDataComponent where
  | lowerSystem
  | lowerState
  | lowerChannel
  | lowerBarrier
  | lowerEnergy
  | lowerWave
  | lowerRate
  | lowerRegime
  | higherSystem
  | higherState
  | higherChannel
  | higherBarrier
  | higherEnergy
  | higherWave
  | higherRate
  | higherRegime
deriving DecidableEq, Repr

def mutateSelectedData : SelectedDataComponent →
    FiniteBarrierDecayComparisonModel
      Bool Bool Bool Bool Bool Bool Bool Bool
  | .lowerSystem => lowerSystemChanged
  | .lowerState => lowerStateChanged
  | .lowerChannel => lowerChannelChanged
  | .lowerBarrier => lowerBarrierChanged
  | .lowerEnergy => lowerEnergyChanged
  | .lowerWave => lowerWaveChanged
  | .lowerRate => lowerRateChanged
  | .lowerRegime => lowerRegimeChanged
  | .higherSystem => higherSystemChanged
  | .higherState => higherStateChanged
  | .higherChannel => higherChannelChanged
  | .higherBarrier => higherBarrierChanged
  | .higherEnergy => higherEnergyChanged
  | .higherWave => higherWaveChanged
  | .higherRate => higherRateChanged
  | .higherRegime => higherRegimeChanged

inductive RelationFamily where
  | metastableSetup
  | outgoingChannel
  | finiteBarrier
  | energyBelowBarrier
  | classicalExclusion
  | attenuation
  | nonzeroCoupling
  | escapeProbability
  | rateExtraction
  | positiveRate
  | spontaneousDecay
  | comparableProfiles
  | energyOrdering
  | penetrationOrdering
  | rateOrdering
  | qualitativeTrend
deriving DecidableEq, Repr

def mutateRelation : RelationFamily →
    FiniteBarrierDecayComparisonModel
      Bool Bool Bool Bool Bool Bool Bool Bool
  | .metastableSetup => setupRelationChanged
  | .outgoingChannel => channelRelationChanged
  | .finiteBarrier => barrierRelationChanged
  | .energyBelowBarrier => energyRelationChanged
  | .classicalExclusion => classicalRelationChanged
  | .attenuation => attenuationRelationChanged
  | .nonzeroCoupling => couplingRelationChanged
  | .escapeProbability => probabilityRelationChanged
  | .rateExtraction => obtainedRelationChanged
  | .positiveRate => positiveRateRelationChanged
  | .spontaneousDecay => spontaneousRelationChanged
  | .comparableProfiles => comparableRelationChanged
  | .energyOrdering => orderingRelationChanged
  | .penetrationOrdering => penetrationRelationChanged
  | .rateOrdering => fasterRelationChanged
  | .qualitativeTrend => trendRelationChanged

theorem all_sixteen_selected_data_components_change_route_used_semantics
    (component : SelectedDataComponent) :
    selectedModel.NonvacuousFiniteBarrierMetastableDecayComparisonAt ∧
      ¬ ((mutateSelectedData component)
        |>.NonvacuousFiniteBarrierMetastableDecayComparisonAt) := by
  refine
    ⟨selected_model_realizes_nonvacuous_finite_barrier_decay_comparison.2.1,
      ?_⟩
  cases component <;>
    simp [FiniteBarrierDecayComparisonModel.NonvacuousFiniteBarrierMetastableDecayComparisonAt,
      FiniteBarrierDecayComparisonModel.NonvacuousFiniteBarrierMetastableDecayAt,
      mutateSelectedData, lowerSystemChanged, lowerStateChanged,
      lowerChannelChanged, lowerBarrierChanged, lowerEnergyChanged,
      lowerWaveChanged, lowerRateChanged, lowerRegimeChanged,
      higherSystemChanged, higherStateChanged, higherChannelChanged,
      higherBarrierChanged, higherEnergyChanged, higherWaveChanged,
      higherRateChanged, higherRegimeChanged, selectedModel, falseSelection,
      trueSelection, selectedContext, modelAt]

theorem all_sixteen_relation_families_change_route_used_semantics
    (relation : RelationFamily) :
    selectedModel.NonvacuousFiniteBarrierMetastableDecayComparisonAt ∧
      ¬ ((mutateRelation relation)
        |>.NonvacuousFiniteBarrierMetastableDecayComparisonAt) := by
  refine
    ⟨selected_model_realizes_nonvacuous_finite_barrier_decay_comparison.2.1,
      ?_⟩
  cases relation <;>
    simp [FiniteBarrierDecayComparisonModel.NonvacuousFiniteBarrierMetastableDecayComparisonAt,
      FiniteBarrierDecayComparisonModel.NonvacuousFiniteBarrierMetastableDecayAt,
      mutateRelation, setupRelationChanged, channelRelationChanged,
      barrierRelationChanged, energyRelationChanged,
      classicalRelationChanged, attenuationRelationChanged,
      couplingRelationChanged, probabilityRelationChanged,
      obtainedRelationChanged, positiveRateRelationChanged,
      spontaneousRelationChanged, comparableRelationChanged,
      orderingRelationChanged, penetrationRelationChanged,
      fasterRelationChanged, trendRelationChanged, selectedModel,
      falseSelection, trueSelection, selectedContext, modelAt]

end ModelSensitivity

end FiniteBarrierMetastableDecayContext

end PhysicsLogic.Framework
