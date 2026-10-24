import PhysicsLogic.Philosophy.Representation

/-!
# Large-Parameter Asymptotic Organization

A large parameter selects a family of descriptions. This module shares only
the nonvacuous setup and asymptotic-organization logic earned independently
by Stanley 1968 and 't Hooft 1974: the family must actually vary, the selected
observable sector must contain an observable valid in the regime, and
correction suppression must have an actual nonleading witness.

Convergence is deliberately absent. Stanley supplies a paper-local
free-energy convergence relation and an assembly calculation; 't Hooft
supplies a topological ordering but no convergence theorem for the summed
series. A generic prediction-limit relation would therefore overgeneralize
from one client.

This neutral core does not mention limiting descriptions, rescaled couplings,
diagrams, topology, or rank. Those belong to paper-local semantics or to the
specialized `LargeRankLimit` realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.LargeParameterLimit

open PhysicsLogic.Philosophy.Representation

universe uParameter uDescription uRegime uObservable uContribution

structure LargeParameterContext
    (Parameter : Type uParameter) (Description : Type uDescription)
    (Regime : Type uRegime) (Observable : Type uObservable) where
  family : Parameter -> Description
  observableIn : Observable -> Regime -> Prop

variable
  {Parameter : Type uParameter} {Description : Type uDescription}
  {Regime : Type uRegime} {Observable : Type uObservable}

/-- The declared family is not merely a constant relabeling. -/
def LargeParameterContext.FamilyVaries
    (context :
      LargeParameterContext Parameter Description Regime Observable) : Prop :=
  exists first second,
    context.family first ≠ context.family second

/-- The selected sector contains a genuine observable in the selected regime. -/
def LargeParameterContext.SectorNonemptyAt
    (context :
      LargeParameterContext Parameter Description Regime Observable)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  exists observable,
    sector observable /\ context.observableIn observable regime

def LargeParameterContext.LargeParameterSetupAt
    (context :
      LargeParameterContext Parameter Description Regime Observable)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  context.FamilyVaries /\ context.SectorNonemptyAt regime sector

/-!
## Asymptotic organization

A paper may identify a leading contribution and show that selected
nonleading contributions are suppressed without proving that the assembled
observable converges. The contribution vocabulary below retains exactly that
weaker result.
-/

structure AsymptoticContributionContext
    (Parameter : Type uParameter) (Description : Type uDescription)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Contribution : Type uContribution) where
  largeParameter :
    LargeParameterContext Parameter Description Regime Observable
  relevantAt : Contribution -> Regime -> Observable -> Prop
  leadingAt : Contribution -> Regime -> Observable -> Prop
  suppressedAtLargeParameter : Contribution -> Regime -> Observable -> Prop

variable {Contribution : Type uContribution}

/-- The selected sector contains an actual nonleading contribution. -/
def AsymptoticContributionContext.HasRelevantNonleadingContributionAt
    (context :
      AsymptoticContributionContext
        Parameter Description Regime Observable Contribution)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  exists contribution observable,
    sector observable /\
      context.largeParameter.observableIn observable regime /\
        context.relevantAt contribution regime observable /\
          ¬context.leadingAt contribution regime observable

/-- Every selected nonleading contribution has the declared suppression. -/
def AsymptoticContributionContext.NonleadingContributionsSuppressedAt
    (context :
      AsymptoticContributionContext
        Parameter Description Regime Observable Contribution)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  forall contribution observable,
    sector observable ->
      context.largeParameter.observableIn observable regime ->
        context.relevantAt contribution regime observable ->
          ¬context.leadingAt contribution regime observable ->
            context.suppressedAtLargeParameter contribution regime observable

/--
The nonvacuous large-parameter setup and correction suppression jointly give
an asymptotic organization claim, but not convergence of an assembled
observable.
-/
def AsymptoticContributionContext.AsymptoticallyOrganizedAt
    (context :
      AsymptoticContributionContext
        Parameter Description Regime Observable Contribution)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  context.largeParameter.LargeParameterSetupAt regime sector /\
    context.HasRelevantNonleadingContributionAt regime sector /\
      context.NonleadingContributionsSuppressedAt regime sector

theorem setup_witness_and_suppression_establish_asymptotic_organization
    (context :
      AsymptoticContributionContext
        Parameter Description Regime Observable Contribution)
    (regime : Regime) (sector : ObservableSector Observable)
    (setup : context.largeParameter.LargeParameterSetupAt regime sector)
    (witness : context.HasRelevantNonleadingContributionAt regime sector)
    (suppression :
      context.NonleadingContributionsSuppressedAt regime sector) :
    context.AsymptoticallyOrganizedAt regime sector :=
  ⟨setup, witness, suppression⟩

namespace Countermodels

inductive ParameterDescription where
  | first
  | asymptotic
  | control
deriving DecidableEq

inductive TestParameter where
  | lower
  | higher
  | control
deriving DecidableEq

inductive TestRegime where
  | selected
  | control
deriving DecidableEq

inductive TestObservable where
  | selected
  | excluded
  | control
deriving DecidableEq

inductive TestContribution where
  | leading
  | nonleading
  | control
deriving DecidableEq

def varyingLargeParameterFamily :
    LargeParameterContext TestParameter ParameterDescription
      TestRegime TestObservable where
  family
    | .lower => .first
    | .higher => .asymptotic
    | .control => .control
  observableIn
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False

def selectedSector (observable : TestObservable) : Prop :=
  observable = .selected

def controlSector (observable : TestObservable) : Prop :=
  observable = .control

theorem varying_family_and_nonempty_sector_form_nonvacuous_setup :
    varyingLargeParameterFamily.LargeParameterSetupAt
      .selected selectedSector :=
  ⟨⟨.lower, .higher, by decide⟩, ⟨.selected, rfl, trivial⟩⟩

def setupWithoutNonleadingContribution :
    AsymptoticContributionContext
      TestParameter ParameterDescription TestRegime TestObservable
        TestContribution where
  largeParameter := varyingLargeParameterFamily
  relevantAt
    | .leading, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  leadingAt
    | .leading, .selected, .selected => True
    | _, _, _ => False
  suppressedAtLargeParameter
    | .leading, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem universal_suppression_without_nonleading_witness_is_vacuous :
    setupWithoutNonleadingContribution.NonleadingContributionsSuppressedAt
        .selected selectedSector /\
      ¬setupWithoutNonleadingContribution.HasRelevantNonleadingContributionAt
          .selected selectedSector /\
        ¬setupWithoutNonleadingContribution.AsymptoticallyOrganizedAt
          .selected selectedSector := by
  have noWitness :
      ¬setupWithoutNonleadingContribution.HasRelevantNonleadingContributionAt
        .selected selectedSector := by
    intro witness
    obtain ⟨contribution, observable, selected, observableIn, relevant,
      notLeading⟩ := witness
    cases contribution <;> cases observable <;>
      simp_all [setupWithoutNonleadingContribution, selectedSector]
  refine ⟨?suppression, noWitness, ?_⟩
  · intro contribution observable selected observableIn relevant notLeading
    cases contribution <;> cases observable <;>
      simp_all [setupWithoutNonleadingContribution, selectedSector]
  · intro organization
    exact noWitness organization.2.1

theorem setup_without_nonleading_witness_does_not_establish_organization :
    setupWithoutNonleadingContribution.largeParameter.LargeParameterSetupAt
        .selected selectedSector /\
      ¬setupWithoutNonleadingContribution.AsymptoticallyOrganizedAt
          .selected selectedSector :=
  ⟨varying_family_and_nonempty_sector_form_nonvacuous_setup,
    universal_suppression_without_nonleading_witness_is_vacuous.2.2⟩

theorem large_parameter_roles_distinguish_families_observables_contributions_and_controls :
    varyingLargeParameterFamily.family .lower = .first /\
      varyingLargeParameterFamily.family .higher = .asymptotic /\
        varyingLargeParameterFamily.family .control = .control /\
          varyingLargeParameterFamily.observableIn .selected .selected /\
            ¬varyingLargeParameterFamily.observableIn
                .excluded .selected /\
              setupWithoutNonleadingContribution.relevantAt
                  .leading .selected .selected /\
                ¬setupWithoutNonleadingContribution.relevantAt
                    .nonleading .selected .selected /\
                  setupWithoutNonleadingContribution.AsymptoticallyOrganizedAt
                    .control controlSector := by
  refine ⟨rfl, rfl, rfl, trivial, id, trivial, id, ?_⟩
  refine ⟨⟨⟨.lower, .higher, by decide⟩,
    ⟨.control, rfl, trivial⟩⟩,
    ⟨.control, .control, rfl, trivial, trivial, id⟩, ?_⟩
  intro contribution observable selected observableIn relevant notLeading
  cases contribution <;> cases observable <;>
    simp_all [setupWithoutNonleadingContribution, controlSector]

end Countermodels

end PhysicsLogic.Paradigm.LargeParameterLimit
