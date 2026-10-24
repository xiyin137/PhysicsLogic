/-!
# Deprecated Entropy, Equilibrium, and Arrow Extensions

This executable prototype formerly lived in the active entropy paradigm
module. Its combined microscopic-reversal, coarse-grained entropy,
equilibrium, typicality, attraction, and all-state entropy-information
contracts have no direct primary-paper realization. The source-tested
pointwise entropy-information and recurrence interfaces remain active in
`PhysicsLogic.Paradigm.EntropyAndIrreversibility`.

This file is outside the active Lean package and must not be imported by active
modules. The definitions are retained for historical comparison until
independent papers establish a narrower reusable contract.

Microscopic reversibility, coarse-grained entropy increase, recurrence,
stationarity, maximal entropy, typicality, and attraction are distinct
propositions. Entropy is indexed by both its physical notion and the chosen
coarse-graining.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.EntropyAndIrreversibility

universe uSystem uInformation uState uMacrostate uTime uEntropy uRegime

/-!
## Scoped entropy-as-information semantics

An information-theoretic interpretation needs more than two expressions with
the same numerical value.  A paper must identify which information
description is about which physical system, in which regime, and must supply
the quantitative bridge between the two entropy roles.  This small context is
independent of microscopic dynamics and does not require a global equality
for every state.
-/

structure EntropyInformationContext
    (System : Type uSystem) (InformationDescription : Type uInformation)
    (Entropy : Type uEntropy) (Regime : Type uRegime) where
  systemEntropy : System → Regime → Entropy
  informationEntropy : InformationDescription → Regime → Entropy
  describesSystemAt :
    InformationDescription → System → Regime → Prop

namespace EntropyInformationContext

variable
  {System : Type uSystem} {InformationDescription : Type uInformation}
  {Entropy : Type uEntropy} {Regime : Type uRegime}

def DescriptionPairAt
    (context :
      EntropyInformationContext
        System InformationDescription Entropy Regime)
    (system : System) (information : InformationDescription)
    (regime : Regime) : Prop :=
  context.describesSystemAt information system regime

def QuantitativeAgreementAt
    (context :
      EntropyInformationContext
        System InformationDescription Entropy Regime)
    (system : System) (information : InformationDescription)
    (regime : Regime) : Prop :=
  context.systemEntropy system regime =
    context.informationEntropy information regime

def QuantitativeBridgeAt
    (context :
      EntropyInformationContext
        System InformationDescription Entropy Regime)
    (system : System) (information : InformationDescription)
    (regime : Regime) : Prop :=
  context.DescriptionPairAt system information regime →
    context.QuantitativeAgreementAt system information regime

def EntropyAsInformationAt
    (context :
      EntropyInformationContext
        System InformationDescription Entropy Regime)
    (system : System) (information : InformationDescription)
    (regime : Regime) : Prop :=
  context.DescriptionPairAt system information regime ∧
    context.QuantitativeAgreementAt system information regime

theorem description_and_quantitative_bridge_establish_scoped_entropy_as_information
    (context :
      EntropyInformationContext
        System InformationDescription Entropy Regime)
    (system : System) (information : InformationDescription)
    (regime : Regime)
    (description : context.DescriptionPairAt system information regime)
    (bridge : context.QuantitativeBridgeAt system information regime) :
    context.EntropyAsInformationAt system information regime :=
  ⟨description, bridge description⟩

end EntropyInformationContext

/--
Minimal dynamics needed to state exact or neighborhood recurrence. This
interface is separate from entropy so papers such as Fermi-Pasta-Ulam can
formalize a modal return without importing an entropy interpretation they do
not supply.
-/
structure EvolutionReturnContext
    (State : Type uState) (Time : Type uTime) where
  evolves : Time → State → State → Prop
  positiveTime : Time → Prop

namespace EvolutionReturnContext

variable {State : Type uState} {Time : Type uTime}

def RecursAt
    (context : EvolutionReturnContext State Time)
    (time : Time) (state : State) : Prop :=
  context.positiveTime time ∧ context.evolves time state state

def NearRecursAt
    (context : EvolutionReturnContext State Time)
    (near : State → State → Prop) (time : Time) (state : State) : Prop :=
  context.positiveTime time ∧
    ∃ final,
      context.evolves time state final ∧ near state final

theorem exact_recurrence_is_near_recurrence_for_reflexive_neighborhood
    (context : EvolutionReturnContext State Time)
    (near : State → State → Prop)
    (reflexive : ∀ state, near state state)
    (time : Time) (state : State)
    (recurrence : context.RecursAt time state) :
    context.NearRecursAt near time state :=
  ⟨recurrence.1, ⟨state, recurrence.2, reflexive state⟩⟩

end EvolutionReturnContext

structure EntropyContext
    (State : Type uState) (Macrostate : Type uMacrostate)
    (Time : Type uTime) (Entropy : Type uEntropy) (Regime : Type uRegime) where
  evolves : Time → State → State → Prop
  reverseTime : Time → Time
  positiveTime : Time → Prop
  macroOf : State → Macrostate
  thermodynamicEntropy : Macrostate → Regime → Entropy
  informationEntropy : State → Regime → Entropy
  entropyLe : Entropy → Entropy → Prop
  entropyLt : Entropy → Entropy → Prop
  stationary : State → Regime → Prop
  equilibriumMacrostate : Macrostate → Regime → Prop
  typical : State → Regime → Prop
  attracts : State → State → Regime → Prop

variable
  {State : Type uState} {Macrostate : Type uMacrostate}
  {Time : Type uTime} {Entropy : Type uEntropy} {Regime : Type uRegime}

def EntropyContext.TimeReversalInvolutive
    (context : EntropyContext State Macrostate Time Entropy Regime) : Prop :=
  ∀ time, context.reverseTime (context.reverseTime time) = time

def EntropyContext.ReverseEvolutionAvailable
    (context : EntropyContext State Macrostate Time Entropy Regime) : Prop :=
  ∀ time initial final,
    context.evolves time initial final →
      context.evolves (context.reverseTime time) final initial

def EntropyContext.MicroscopicallyReversible
    (context : EntropyContext State Macrostate Time Entropy Regime) : Prop :=
  context.TimeReversalInvolutive ∧ context.ReverseEvolutionAvailable

def EntropyContext.CoarseGrainedEntropyNondecreasingAlong
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (time : Time) (initial final : State) (regime : Regime) : Prop :=
  context.evolves time initial final ∧
    context.entropyLe
      (context.thermodynamicEntropy (context.macroOf initial) regime)
      (context.thermodynamicEntropy (context.macroOf final) regime)

def EntropyContext.CoarseGrainedEntropyIncreasesAlong
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (time : Time) (initial final : State) (regime : Regime) : Prop :=
  context.evolves time initial final ∧
    context.entropyLt
      (context.thermodynamicEntropy (context.macroOf initial) regime)
      (context.thermodynamicEntropy (context.macroOf final) regime)

def EntropyContext.CoarseGrainedEntropyDecreasesAlong
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (time : Time) (initial final : State) (regime : Regime) : Prop :=
  context.evolves time initial final ∧
    context.entropyLt
      (context.thermodynamicEntropy (context.macroOf final) regime)
      (context.thermodynamicEntropy (context.macroOf initial) regime)

def EntropyContext.RecursAt
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (time : Time) (state : State) : Prop :=
  context.positiveTime time ∧ context.evolves time state state

def EntropyContext.toEvolutionReturnContext
    (context : EntropyContext State Macrostate Time Entropy Regime) :
    EvolutionReturnContext State Time where
  evolves := context.evolves
  positiveTime := context.positiveTime

/--
Return to a declared neighborhood of the initial state. The neighborhood is
external to the entropy context because its physical meaning may be a modal
energy tolerance, a phase-space metric ball, or an observational
indistinguishability relation.
-/
def EntropyContext.NearRecursAt
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (near : State → State → Prop) (time : Time) (state : State) : Prop :=
  context.toEvolutionReturnContext.NearRecursAt near time state

/--
The explicit bridge needed before a neighborhood return can be treated as a
return to the same coarse-grained entropy value.
-/
def EntropyContext.NearReturnPreservesCoarseEntropy
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (near : State → State → Prop) (regime : Regime) : Prop :=
  ∀ initial final,
    near initial final →
      context.thermodynamicEntropy (context.macroOf initial) regime =
        context.thermodynamicEntropy (context.macroOf final) regime

def EntropyContext.GloballyStrictCoarseGrainedIncrease
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (regime : Regime) : Prop :=
  ∀ time,
    context.positiveTime time →
      ∀ initial final,
        context.evolves time initial final →
          context.entropyLt
            (context.thermodynamicEntropy (context.macroOf initial) regime)
            (context.thermodynamicEntropy (context.macroOf final) regime)

def EntropyContext.MaximumEntropy
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (macrostate : Macrostate) (regime : Regime) : Prop :=
  ∀ candidate,
    context.entropyLe
      (context.thermodynamicEntropy candidate regime)
      (context.thermodynamicEntropy macrostate regime)

def EntropyContext.DynamicalEquilibrium
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (state : State) (regime : Regime) : Prop :=
  context.stationary state regime

def EntropyContext.TypicalEquilibrium
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (state : State) (regime : Regime) : Prop :=
  context.typical state regime ∧
    context.equilibriumMacrostate (context.macroOf state) regime

def EntropyContext.AttractingEquilibrium
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (state : State) (regime : Regime) : Prop :=
  context.stationary state regime ∧
    ∀ initial, context.attracts initial state regime

def EntropyContext.ThermodynamicInformationBridge
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (regime : Regime) : Prop :=
  ∀ state,
    context.thermodynamicEntropy (context.macroOf state) regime =
      context.informationEntropy state regime

theorem global_strict_entropy_increase_excludes_recurrence
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (regime : Regime)
    (irreflexive : ∀ entropy, ¬context.entropyLt entropy entropy)
    (strictIncrease : context.GloballyStrictCoarseGrainedIncrease regime)
    (time : Time) (state : State) :
    ¬context.RecursAt time state := by
  intro recurrence
  have increase :=
    strictIncrease time recurrence.1 state state recurrence.2
  exact
    irreflexive
      (context.thermodynamicEntropy (context.macroOf state) regime)
      increase

theorem global_strict_entropy_increase_excludes_entropy_preserving_near_recurrence
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (near : State → State → Prop) (regime : Regime)
    (irreflexive : ∀ entropy, ¬context.entropyLt entropy entropy)
    (preserves :
      context.NearReturnPreservesCoarseEntropy near regime)
    (strictIncrease : context.GloballyStrictCoarseGrainedIncrease regime)
    (time : Time) (state : State) :
    ¬context.NearRecursAt near time state := by
  intro recurrence
  rcases recurrence.2 with ⟨final, evolution, nearReturn⟩
  have increase :=
    strictIncrease time recurrence.1 state final evolution
  have sameEntropy := preserves state final nearReturn
  rw [← sameEntropy] at increase
  exact
    irreflexive
      (context.thermodynamicEntropy (context.macroOf state) regime)
      increase

theorem entropy_notions_agree_only_through_declared_bridge
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (state : State) (regime : Regime)
    (bridge : context.ThermodynamicInformationBridge regime) :
    context.thermodynamicEntropy (context.macroOf state) regime =
      context.informationEntropy state regime :=
  bridge state

theorem attracting_equilibrium_is_stationary
    (context : EntropyContext State Macrostate Time Entropy Regime)
    (state : State) (regime : Regime)
    (equilibrium : context.AttractingEquilibrium state regime) :
    context.DynamicalEquilibrium state regime :=
  equilibrium.1

namespace Countermodels

def descriptionWithoutAgreement :
    EntropyInformationContext Unit Unit Bool Unit where
  systemEntropy := fun _ _ => false
  informationEntropy := fun _ _ => true
  describesSystemAt := fun _ _ _ => True

theorem a_description_pair_does_not_supply_quantitative_entropy_agreement :
    descriptionWithoutAgreement.DescriptionPairAt () () () ∧
      ¬descriptionWithoutAgreement.QuantitativeAgreementAt () () () :=
  ⟨trivial, by
    simp [EntropyInformationContext.QuantitativeAgreementAt,
      descriptionWithoutAgreement]⟩

def agreementWithoutDescription :
    EntropyInformationContext Unit Unit Bool Unit where
  systemEntropy := fun _ _ => false
  informationEntropy := fun _ _ => false
  describesSystemAt := fun _ _ _ => False

theorem numerical_entropy_agreement_does_not_supply_an_information_interpretation :
    agreementWithoutDescription.QuantitativeAgreementAt () () () ∧
      ¬agreementWithoutDescription.EntropyAsInformationAt () () () := by
  constructor
  · rfl
  · intro interpretation
    exact interpretation.1

inductive TestState where
  | low
  | high
deriving DecidableEq

inductive TestMacrostate where
  | low
  | high
deriving DecidableEq

inductive TestTime where
  | forward
  | reverse
  | cycle
deriving DecidableEq

def entropyOrderLe (left right : Bool) : Prop :=
  left = false ∨ right = true

def entropyOrderLt (left right : Bool) : Prop :=
  left = false ∧ right = true

def recurrentModel :
    EntropyContext TestState TestMacrostate TestTime Bool Unit where
  evolves
    | .forward, initial, final =>
        initial = .low ∧ final = .high
    | .reverse, initial, final =>
        initial = .high ∧ final = .low
    | .cycle, initial, final =>
        initial = .low ∧ final = .low
  reverseTime
    | .forward => .reverse
    | .reverse => .forward
    | .cycle => .cycle
  positiveTime := fun _ => True
  macroOf
    | .low => .low
    | .high => .high
  thermodynamicEntropy
    | .low, _ => false
    | .high, _ => true
  informationEntropy
    | .low, _ => true
    | .high, _ => false
  entropyLe := entropyOrderLe
  entropyLt := entropyOrderLt
  stationary := fun state _ => state = .high
  equilibriumMacrostate := fun macrostate _ => macrostate = .high
  typical := fun state _ => state = .low
  attracts := fun _ _ _ => False

theorem recurrent_model_time_reversal_is_involutive :
    recurrentModel.TimeReversalInvolutive := by
  intro time
  cases time <;> rfl

theorem recurrent_model_has_reverse_evolution :
    recurrentModel.ReverseEvolutionAvailable := by
  intro time initial final evolution
  cases time <;> exact ⟨evolution.2, evolution.1⟩

theorem recurrent_model_is_microscopically_reversible :
    recurrentModel.MicroscopicallyReversible :=
  ⟨recurrent_model_time_reversal_is_involutive,
    recurrent_model_has_reverse_evolution⟩

def directedReverseEvolutionModel :
    EntropyContext Unit Unit Bool Unit Unit where
  evolves := fun _ _ _ => True
  reverseTime := fun _ => true
  positiveTime := fun _ => True
  macroOf := fun _ => ()
  thermodynamicEntropy := fun _ _ => ()
  informationEntropy := fun _ _ => ()
  entropyLe := fun _ _ => True
  entropyLt := fun _ _ => True
  stationary := fun _ _ => False
  equilibriumMacrostate := fun _ _ => False
  typical := fun _ _ => False
  attracts := fun _ _ _ => False

theorem reverse_evolution_availability_does_not_imply_involutive_time_reversal :
    directedReverseEvolutionModel.ReverseEvolutionAvailable ∧
      ¬directedReverseEvolutionModel.TimeReversalInvolutive := by
  constructor
  · intro time initial final evolution
    trivial
  · intro involutive
    have impossible := involutive false
    simp [directedReverseEvolutionModel] at impossible

theorem selected_forward_history_increases_entropy :
    recurrentModel.CoarseGrainedEntropyIncreasesAlong
      .forward .low .high () :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem selected_reverse_history_decreases_entropy :
    recurrentModel.CoarseGrainedEntropyDecreasesAlong
      .reverse .high .low () :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem recurrent_history_returns_to_initial_state :
    recurrentModel.RecursAt .cycle .low :=
  ⟨trivial, ⟨rfl, rfl⟩⟩

def sameMacrostateNeighborhood
    (initial final : TestState) : Prop :=
  recurrentModel.macroOf initial = recurrentModel.macroOf final

theorem exact_recurrence_realizes_near_recurrence :
    recurrentModel.NearRecursAt
      sameMacrostateNeighborhood .cycle .low := by
  exact ⟨trivial, ⟨.low, ⟨rfl, rfl⟩, rfl⟩⟩

theorem same_macrostate_neighborhood_preserves_coarse_entropy :
    recurrentModel.NearReturnPreservesCoarseEntropy
      sameMacrostateNeighborhood () := by
  intro initial final sameMacrostate
  rw [show recurrentModel.macroOf initial =
      recurrentModel.macroOf final from sameMacrostate]

theorem reversible_dynamics_allows_selected_entropy_increase_and_recurrence :
    recurrentModel.MicroscopicallyReversible ∧
      recurrentModel.CoarseGrainedEntropyIncreasesAlong
        .forward .low .high () ∧
      recurrentModel.RecursAt .cycle .low :=
  ⟨recurrent_model_is_microscopically_reversible,
    selected_forward_history_increases_entropy,
    recurrent_history_returns_to_initial_state⟩

theorem recurrence_blocks_global_strict_entropy_increase :
    ¬recurrentModel.GloballyStrictCoarseGrainedIncrease () := by
  intro global
  exact
    global_strict_entropy_increase_excludes_recurrence
      recurrentModel () (fun entropy strict => by
        exact Bool.noConfusion (strict.1.symm.trans strict.2))
      global .cycle .low recurrent_history_returns_to_initial_state

theorem entropy_preserving_near_recurrence_blocks_global_strict_increase :
    ¬recurrentModel.GloballyStrictCoarseGrainedIncrease () := by
  intro global
  exact
    global_strict_entropy_increase_excludes_entropy_preserving_near_recurrence
      recurrentModel sameMacrostateNeighborhood ()
      (fun entropy strict => by
        exact Bool.noConfusion (strict.1.symm.trans strict.2))
      same_macrostate_neighborhood_preserves_coarse_entropy
      global .cycle .low exact_recurrence_realizes_near_recurrence

theorem thermodynamic_and_information_entropy_need_not_agree :
    ¬recurrentModel.ThermodynamicInformationBridge () := by
  intro bridge
  have equality := bridge .low
  cases equality

def reversedCoarseGraining :
    EntropyContext TestState TestMacrostate TestTime Bool Unit :=
  { recurrentModel with
    macroOf := fun state =>
      match state with
      | .low => .high
      | .high => .low }

theorem one_microhistory_can_have_opposite_coarse_grained_arrows :
    recurrentModel.CoarseGrainedEntropyIncreasesAlong
        .forward .low .high () ∧
      reversedCoarseGraining.CoarseGrainedEntropyDecreasesAlong
        .forward .low .high () :=
  ⟨selected_forward_history_increases_entropy,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

def stationaryLowModel :
    EntropyContext TestState TestMacrostate TestTime Bool Unit :=
  { recurrentModel with
    stationary := fun state _ => state = .low
    equilibriumMacrostate := fun macrostate _ => macrostate = .low }

theorem stationary_state_need_not_have_maximal_entropy :
    stationaryLowModel.DynamicalEquilibrium .low () ∧
      ¬stationaryLowModel.MaximumEntropy .low () := by
  constructor
  · rfl
  · intro maximal
    have highBelowLow := maximal .high
    rcases highBelowLow with impossible | impossible
    · cases impossible
    · cases impossible

theorem maximum_entropy_state_need_not_be_attracting :
    recurrentModel.MaximumEntropy .high () ∧
      ¬recurrentModel.AttractingEquilibrium .high () := by
  constructor
  · intro candidate
    cases candidate
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro attracting
    exact attracting.2 .low

end Countermodels

end PhysicsLogic.Paradigm.EntropyAndIrreversibility
