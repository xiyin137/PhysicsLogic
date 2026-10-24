/-!
# Entropy Interpretation, Statistical Nondecrease, and Recurrence

Three narrow logical contracts are independently exercised by primary papers.
Jaynes 1957 and Bekenstein 1973 relate a selected information description to
a selected physical system and separately require quantitative entropy
agreement. Bekenstein 1973 and Hawking 1975 separately realize a statistically
scoped nonnegative entropy change for one admissible process with a defined
entropy account. Fermi-Pasta-Ulam 1955 and Zabusky-Kruskal 1965 use exact or
neighborhood return under a selected evolution without importing a
thermodynamic interpretation.

Microscopic reversibility, coarse-grained entropy monotonicity, equilibrium,
typicality, attraction, ensemble averaging, and pathwise universality are not
bundled here. The former combined prototype had no direct paper client and is
archived under `deprecated/paradigm-prototypes/` until independent papers
establish a narrower reusable contract.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.EntropyAndIrreversibility

universe
  uSystem uInformation uState uTime uEntropy uRegime
  uProcess uEntropyChange uScope

/-!
## Scoped entropy-as-information semantics

An information-theoretic interpretation needs more than two expressions with
the same numerical value. A paper must identify which information description
is about which physical system, in which regime, and supply the quantitative
bridge between the two entropy roles. This context is pointwise: it does not
assert an all-state identification.
-/

structure EntropyInformationContext
    (System : Type uSystem) (InformationDescription : Type uInformation)
    (Entropy : Type uEntropy) (Regime : Type uRegime) where
  systemEntropy : System -> Regime -> Entropy
  informationEntropy : InformationDescription -> Regime -> Entropy
  describesSystemAt :
    InformationDescription -> System -> Regime -> Prop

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
  context.DescriptionPairAt system information regime ->
    context.QuantitativeAgreementAt system information regime

def EntropyAsInformationAt
    (context :
      EntropyInformationContext
        System InformationDescription Entropy Regime)
    (system : System) (information : InformationDescription)
    (regime : Regime) : Prop :=
  context.DescriptionPairAt system information regime /\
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

theorem scoped_entropy_as_information_exposes_description_and_agreement
    (context :
      EntropyInformationContext
        System InformationDescription Entropy Regime)
    (system : System) (information : InformationDescription)
    (regime : Regime)
    (interpretation : context.EntropyAsInformationAt system information regime) :
    context.DescriptionPairAt system information regime /\
      context.QuantitativeAgreementAt system information regime :=
  interpretation

namespace Countermodels

inductive TestSystem where
  | selected
  | control
deriving DecidableEq

inductive TestInformationDescription where
  | selected
  | unrelated
  | control
deriving DecidableEq

inductive EntropyValue where
  | low
  | high
  | control
deriving DecidableEq

inductive InformationRegime where
  | selected
  | control
deriving DecidableEq

def descriptionWithoutAgreement :
    EntropyInformationContext
      TestSystem TestInformationDescription EntropyValue InformationRegime where
  systemEntropy
    | .selected, .selected => .low
    | .control, .control => .control
    | _, _ => .high
  informationEntropy
    | .selected, .selected => .high
    | .control, .control => .control
    | _, _ => .low
  describesSystemAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem entropy_information_roles_distinguish_systems_descriptions_and_values :
    descriptionWithoutAgreement.describesSystemAt
        .selected .selected .selected ∧
      ¬descriptionWithoutAgreement.describesSystemAt
        .unrelated .selected .selected ∧
      descriptionWithoutAgreement.systemEntropy .selected .selected = .low ∧
      descriptionWithoutAgreement.informationEntropy
        .selected .selected = .high ∧
      descriptionWithoutAgreement.describesSystemAt
        .control .control .control ∧
      descriptionWithoutAgreement.systemEntropy .control .control = .control ∧
      descriptionWithoutAgreement.informationEntropy
        .control .control = .control := by
  simp [descriptionWithoutAgreement]

theorem a_description_pair_does_not_supply_quantitative_entropy_agreement :
    descriptionWithoutAgreement.DescriptionPairAt
        .selected .selected .selected /\
      ¬descriptionWithoutAgreement.QuantitativeAgreementAt
        .selected .selected .selected :=
  ⟨trivial, by
    simp [EntropyInformationContext.QuantitativeAgreementAt,
      descriptionWithoutAgreement]⟩

def agreementWithoutDescription :
    EntropyInformationContext
      TestSystem TestInformationDescription EntropyValue InformationRegime where
  systemEntropy
    | .selected, .selected => .low
    | .control, .control => .control
    | _, _ => .high
  informationEntropy
    | .selected, .selected => .low
    | .control, .control => .control
    | _, _ => .high
  describesSystemAt
    | .control, .control, .control => True
    | _, _, _ => False

theorem uninterpreted_entropy_agreement_retains_interpreted_control :
    agreementWithoutDescription.QuantitativeAgreementAt
        .selected .selected .selected ∧
      ¬agreementWithoutDescription.DescriptionPairAt
        .selected .selected .selected ∧
      agreementWithoutDescription.EntropyAsInformationAt
        .control .control .control := by
  simp [EntropyInformationContext.QuantitativeAgreementAt,
    EntropyInformationContext.DescriptionPairAt,
    EntropyInformationContext.EntropyAsInformationAt,
    agreementWithoutDescription]

theorem numerical_entropy_agreement_does_not_supply_an_information_interpretation :
    agreementWithoutDescription.QuantitativeAgreementAt
        .selected .selected .selected /\
      ¬agreementWithoutDescription.EntropyAsInformationAt
        .selected .selected .selected := by
  constructor
  · rfl
  · intro interpretation
    exact interpretation.1

end Countermodels

end EntropyInformationContext

/-!
## Statistically scoped entropy nondecrease

A numerical sign is not by itself a physical second-law instance. The process
must be admissible, its entropy-change account must be defined, and the scope
must justify neglecting or otherwise controlling the statistical
qualifications under which the sign is asserted. This pointwise contract says
nothing about every trajectory or an ensemble average.
-/

structure StatisticalEntropyChangeContext
    (Process : Type uProcess) (EntropyChange : Type uEntropyChange)
    (Scope : Type uScope) where
  entropyChange : Process -> Scope -> EntropyChange
  nonnegativeChange : EntropyChange -> Prop
  admissibleEntropyProcessAt : Process -> Scope -> Prop
  entropyChangeDefinedAt : Process -> Scope -> Prop
  statisticalScopeAt : Process -> Scope -> Prop

namespace StatisticalEntropyChangeContext

variable
  {Process : Type uProcess} {EntropyChange : Type uEntropyChange}
  {Scope : Type uScope}

def EntropyChangeNonnegativeAt
    (context :
      StatisticalEntropyChangeContext Process EntropyChange Scope)
    (process : Process) (scope : Scope) : Prop :=
  context.nonnegativeChange (context.entropyChange process scope)

/--
One actual process realizes a statistically qualified second-law instance.
All clauses are direct facts; no implication can become true on an empty
antecedent.
-/
def NonvacuousStatisticalSecondLawAt
    (context :
      StatisticalEntropyChangeContext Process EntropyChange Scope)
    (process : Process) (scope : Scope) : Prop :=
  context.admissibleEntropyProcessAt process scope /\
    context.entropyChangeDefinedAt process scope /\
      context.statisticalScopeAt process scope /\
        context.EntropyChangeNonnegativeAt process scope

theorem admissibility_definition_statistical_scope_and_nonnegative_change_establish_second_law
    (context :
      StatisticalEntropyChangeContext Process EntropyChange Scope)
    (process : Process) (scope : Scope)
    (admissible : context.admissibleEntropyProcessAt process scope)
    (defined : context.entropyChangeDefinedAt process scope)
    (statistical : context.statisticalScopeAt process scope)
    (nonnegative : context.EntropyChangeNonnegativeAt process scope) :
    context.NonvacuousStatisticalSecondLawAt process scope :=
  ⟨admissible, defined, statistical, nonnegative⟩

theorem nonvacuous_statistical_second_law_exposes_every_clause
    (context :
      StatisticalEntropyChangeContext Process EntropyChange Scope)
    (process : Process) (scope : Scope)
    (law : context.NonvacuousStatisticalSecondLawAt process scope) :
    context.admissibleEntropyProcessAt process scope /\
      context.entropyChangeDefinedAt process scope /\
        context.statisticalScopeAt process scope /\
          context.EntropyChangeNonnegativeAt process scope :=
  law

namespace Countermodels

inductive TestProcess where
  | selected
  | control
deriving DecidableEq

inductive TestChange where
  | nonnegative
  | decrease
  | control
deriving DecidableEq

inductive TestScope where
  | selected
  | control
deriving DecidableEq

def numericalSignWithoutPhysicalScope :
    StatisticalEntropyChangeContext TestProcess TestChange TestScope where
  entropyChange
    | .selected, .selected => .nonnegative
    | .control, .control => .control
    | _, _ => .decrease
  nonnegativeChange
    | .nonnegative => True
    | .control => True
    | .decrease => False
  admissibleEntropyProcessAt
    | .control, .control => True
    | _, _ => False
  entropyChangeDefinedAt
    | .control, .control => True
    | _, _ => False
  statisticalScopeAt
    | .control, .control => True
    | _, _ => False

theorem ungrounded_entropy_sign_retains_a_physical_control_process :
    numericalSignWithoutPhysicalScope.EntropyChangeNonnegativeAt
        .selected .selected ∧
      ¬numericalSignWithoutPhysicalScope.admissibleEntropyProcessAt
        .selected .selected ∧
      numericalSignWithoutPhysicalScope.NonvacuousStatisticalSecondLawAt
        .control .control ∧
      numericalSignWithoutPhysicalScope.entropyChange
        .control .control = .control := by
  simp [StatisticalEntropyChangeContext.EntropyChangeNonnegativeAt,
    StatisticalEntropyChangeContext.NonvacuousStatisticalSecondLawAt,
    numericalSignWithoutPhysicalScope]

theorem a_nonnegative_number_does_not_supply_a_statistical_second_law :
    numericalSignWithoutPhysicalScope.EntropyChangeNonnegativeAt
        .selected .selected /\
      ¬numericalSignWithoutPhysicalScope.NonvacuousStatisticalSecondLawAt
        .selected .selected := by
  exact ⟨trivial, fun law => law.1⟩

def physicalAccountWithoutStatisticalScope :
    StatisticalEntropyChangeContext TestProcess TestChange TestScope where
  entropyChange
    | .selected, .selected => .nonnegative
    | .control, .control => .control
    | _, _ => .decrease
  nonnegativeChange
    | .nonnegative => True
    | .control => True
    | .decrease => False
  admissibleEntropyProcessAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  entropyChangeDefinedAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  statisticalScopeAt
    | .control, .control => True
    | _, _ => False

theorem missing_selected_statistical_scope_retains_control_second_law :
    physicalAccountWithoutStatisticalScope.admissibleEntropyProcessAt
        .selected .selected ∧
      physicalAccountWithoutStatisticalScope.entropyChangeDefinedAt
        .selected .selected ∧
      ¬physicalAccountWithoutStatisticalScope.statisticalScopeAt
        .selected .selected ∧
      physicalAccountWithoutStatisticalScope.NonvacuousStatisticalSecondLawAt
        .control .control := by
  simp [StatisticalEntropyChangeContext.NonvacuousStatisticalSecondLawAt,
    StatisticalEntropyChangeContext.EntropyChangeNonnegativeAt,
    physicalAccountWithoutStatisticalScope]

theorem an_admissible_defined_nondecreasing_process_needs_statistical_scope :
    physicalAccountWithoutStatisticalScope.admissibleEntropyProcessAt
        .selected .selected /\
      physicalAccountWithoutStatisticalScope.entropyChangeDefinedAt
        .selected .selected /\
        physicalAccountWithoutStatisticalScope.EntropyChangeNonnegativeAt
            .selected .selected /\
          ¬(physicalAccountWithoutStatisticalScope
            |>.NonvacuousStatisticalSecondLawAt .selected .selected) := by
  exact ⟨trivial, trivial, trivial, fun law => law.2.2.1⟩

def statisticallyScopedNegativeChange :
    StatisticalEntropyChangeContext TestProcess TestChange TestScope where
  entropyChange
    | .selected, .selected => .decrease
    | .control, .control => .control
    | _, _ => .nonnegative
  nonnegativeChange
    | .nonnegative => True
    | .control => True
    | .decrease => False
  admissibleEntropyProcessAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  entropyChangeDefinedAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  statisticalScopeAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False

theorem negative_selected_entropy_change_retains_positive_control_process :
    statisticallyScopedNegativeChange.entropyChange
        .selected .selected = .decrease ∧
      ¬statisticallyScopedNegativeChange.EntropyChangeNonnegativeAt
        .selected .selected ∧
      statisticallyScopedNegativeChange.NonvacuousStatisticalSecondLawAt
        .control .control ∧
      statisticallyScopedNegativeChange.entropyChange
        .control .control = .control := by
  simp [StatisticalEntropyChangeContext.NonvacuousStatisticalSecondLawAt,
    StatisticalEntropyChangeContext.EntropyChangeNonnegativeAt,
    statisticallyScopedNegativeChange]

theorem statistical_scope_and_defined_entropy_do_not_supply_nondecrease :
    statisticallyScopedNegativeChange.admissibleEntropyProcessAt
        .selected .selected /\
      statisticallyScopedNegativeChange.entropyChangeDefinedAt
        .selected .selected /\
        statisticallyScopedNegativeChange.statisticalScopeAt
            .selected .selected /\
          ¬statisticallyScopedNegativeChange.EntropyChangeNonnegativeAt
              .selected .selected /\
            ¬(statisticallyScopedNegativeChange
              |>.NonvacuousStatisticalSecondLawAt .selected .selected) := by
  refine ⟨trivial, trivial, trivial, ?_, ?_⟩
  · intro nonnegative
    exact nonnegative
  · intro law
    exact law.2.2.2

end Countermodels

end StatisticalEntropyChangeContext

/-!
## Exact and neighborhood return

This interface does not classify the return as thermodynamic recurrence,
ergodicity failure, or entropy preservation. Those readings require
paper-local predicates and bridges.
-/

structure EvolutionReturnContext
    (State : Type uState) (Time : Type uTime) where
  evolves : Time -> State -> State -> Prop
  positiveTime : Time -> Prop

namespace EvolutionReturnContext

variable {State : Type uState} {Time : Type uTime}

def RecursAt
    (context : EvolutionReturnContext State Time)
    (time : Time) (state : State) : Prop :=
  context.positiveTime time /\ context.evolves time state state

def NearRecursAt
    (context : EvolutionReturnContext State Time)
    (near : State -> State -> Prop) (time : Time) (state : State) : Prop :=
  context.positiveTime time /\
    ∃ final,
      context.evolves time state final /\ near state final

theorem exact_recurrence_is_near_recurrence_for_reflexive_neighborhood
    (context : EvolutionReturnContext State Time)
    (near : State -> State -> Prop)
    (reflexive : ∀ state, near state state)
    (time : Time) (state : State)
    (recurrence : context.RecursAt time state) :
    context.NearRecursAt near time state :=
  ⟨recurrence.1, ⟨state, recurrence.2, reflexive state⟩⟩

namespace Countermodels

inductive ReturnState where
  | initial
  | nearby
  | control
deriving DecidableEq

inductive ReturnTime where
  | selected
  | control
  | excluded
deriving DecidableEq

def nearOnlyEvolution : EvolutionReturnContext ReturnState ReturnTime where
  evolves
    | .selected, .initial, .nearby => True
    | .control, .control, .control => True
    | _, _, _ => False
  positiveTime
    | .selected => True
    | .control => True
    | .excluded => False

def selectedNeighborhood (source target : ReturnState) : Prop :=
  (source = .initial /\ target = .nearby) \/
    (source = .control /\ target = .control)

theorem recurrence_roles_distinguish_time_state_neighborhood_and_control :
    nearOnlyEvolution.positiveTime .selected ∧
      nearOnlyEvolution.positiveTime .control ∧
      ¬nearOnlyEvolution.positiveTime .excluded ∧
      nearOnlyEvolution.evolves .selected .initial .nearby ∧
      ¬nearOnlyEvolution.evolves .selected .initial .initial ∧
      selectedNeighborhood .initial .nearby ∧
      ¬selectedNeighborhood .initial .initial ∧
      nearOnlyEvolution.RecursAt .control .control := by
  simp [EvolutionReturnContext.RecursAt,
    nearOnlyEvolution, selectedNeighborhood]

theorem neighborhood_return_need_not_be_exact_state_recurrence :
    nearOnlyEvolution.NearRecursAt
        selectedNeighborhood .selected .initial /\
      ¬nearOnlyEvolution.RecursAt .selected .initial := by
  constructor
  · exact ⟨trivial, ⟨.nearby, trivial, Or.inl ⟨rfl, rfl⟩⟩⟩
  · intro recurrence
    exact recurrence.2

end Countermodels

end EvolutionReturnContext

end PhysicsLogic.Paradigm.EntropyAndIrreversibility
