import PhysicsLogic.Paradigm.LargeParameterLimit

/-!
# Large-Rank Limits and Topological Dominance

A large-rank trajectory includes what rescaled coupling is held fixed.
Topological dominance is scoped to selected observables and realizes the
neutral asymptotic-organization contract. The specialized conclusion retains
the fixed-coupling trajectory rather than projecting only the neutral result.
It does not by itself assert convergence of the summed expansion or exactness
at a chosen finite rank.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.LargeRankLimit

open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.LargeParameterLimit

universe
  uRank uDescription uCoupling uRegime uObservable uContribution

structure LargeRankContext
    (Rank : Type uRank) (Description : Type uDescription)
    (Coupling : Type uCoupling) (Regime : Type uRegime)
    (Observable : Type uObservable) (Contribution : Type uContribution) where
  family : Rank → Description
  rescaledCoupling : Rank → Coupling
  observableIn : Observable → Regime → Prop
  contributesTo :
    Contribution → Description → Observable → Prop
  leadingTopology : Contribution → Prop
  suppressedAtRank : Rank → Contribution → Observable → Prop

variable
  {Rank : Type uRank} {Description : Type uDescription}
  {Coupling : Type uCoupling} {Regime : Type uRegime}
  {Observable : Type uObservable} {Contribution : Type uContribution}

def LargeRankContext.toLargeParameterContext
    (context :
      LargeRankContext
        Rank Description Coupling Regime Observable Contribution) :
    LargeParameterContext Rank Description Regime Observable where
  family := context.family
  observableIn := context.observableIn

def LargeRankContext.toAsymptoticContributionContext
    (context :
      LargeRankContext
        Rank Description Coupling Regime Observable Contribution) :
    AsymptoticContributionContext
      Rank Description Regime Observable Contribution where
  largeParameter := context.toLargeParameterContext
  relevantAt := fun contribution _regime observable =>
    exists rank,
      context.contributesTo contribution (context.family rank) observable
  leadingAt := fun contribution _regime _observable =>
    context.leadingTopology contribution
  suppressedAtLargeParameter := fun contribution _regime observable =>
    forall rank,
      context.contributesTo contribution (context.family rank) observable ->
        context.suppressedAtRank rank contribution observable

def LargeRankContext.HoldsRescaledCouplingFixed
    (context :
      LargeRankContext
        Rank Description Coupling Regime Observable Contribution)
    (target : Coupling) : Prop :=
  ∀ rank, context.rescaledCoupling rank = target

def LargeRankContext.TopologicalDominanceInSector
    (context :
      LargeRankContext
        Rank Description Coupling Regime Observable Contribution)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  ∀ rank contribution observable,
    sector observable →
      context.observableIn observable regime →
        context.contributesTo
            contribution (context.family rank) observable →
          ¬context.leadingTopology contribution →
            context.suppressedAtRank rank contribution observable

/--
Large-rank asymptotic organization retains both the fixed-rescaled-coupling
trajectory and the neutral large-parameter organization result.
-/
def LargeRankContext.FixedCouplingAsymptoticallyOrganizedAt
    (context :
      LargeRankContext
        Rank Description Coupling Regime Observable Contribution)
    (target : Coupling) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  context.HoldsRescaledCouplingFixed target ∧
    (context.toAsymptoticContributionContext
      |>.AsymptoticallyOrganizedAt regime sector)

theorem topological_dominance_supplies_nonleading_suppression
    (context :
      LargeRankContext
        Rank Description Coupling Regime Observable Contribution)
    (regime : Regime) (sector : ObservableSector Observable)
    (dominance : context.TopologicalDominanceInSector regime sector) :
    context.toAsymptoticContributionContext
      |>.NonleadingContributionsSuppressedAt regime sector := by
  intro contribution observable selected observableIn relevant notLeading
  intro rank contributes
  exact
    dominance rank contribution observable selected observableIn contributes
      notLeading

theorem fixed_coupling_setup_witness_and_topological_dominance_establish_asymptotic_organization
    (context :
      LargeRankContext
        Rank Description Coupling Regime Observable Contribution)
    (target : Coupling)
    (regime : Regime) (sector : ObservableSector Observable)
    (fixed : context.HoldsRescaledCouplingFixed target)
    (setup : context.toLargeParameterContext.LargeParameterSetupAt regime sector)
    (witness :
      context.toAsymptoticContributionContext
        |>.HasRelevantNonleadingContributionAt regime sector)
    (dominance : context.TopologicalDominanceInSector regime sector) :
    context.FixedCouplingAsymptoticallyOrganizedAt
      target regime sector :=
  ⟨fixed,
    setup_witness_and_suppression_establish_asymptotic_organization
      context.toAsymptoticContributionContext regime sector setup witness
        (topological_dominance_supplies_nonleading_suppression
          context regime sector dominance)⟩

namespace Countermodels

inductive TestRank where
  | lower
  | higher
  | control
deriving DecidableEq

inductive RankDescription where
  | lower
  | higher
  | control
deriving DecidableEq

inductive RescaledCoupling where
  | weak
  | strong
  | control
deriving DecidableEq

inductive RankRegime where
  | asymptotic
  | control
deriving DecidableEq

inductive RankObservable where
  | selected
  | control
deriving DecidableEq

inductive DiagramTopology where
  | planar
  | nonplanar
  | control
deriving DecidableEq

def unfixedCouplingTrajectory :
    LargeRankContext
      TestRank RankDescription RescaledCoupling RankRegime
        RankObservable DiagramTopology where
  family
    | .lower => .lower
    | .higher => .higher
    | .control => .control
  rescaledCoupling
    | .lower => .weak
    | .higher => .strong
    | .control => .control
  observableIn
    | .selected, .asymptotic => True
    | .control, .control => True
    | _, _ => False
  contributesTo
    | .planar, .lower, .selected => True
    | .nonplanar, .lower, .selected => True
    | .nonplanar, .higher, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  leadingTopology
    | .planar => True
    | _ => False
  suppressedAtRank
    | .lower, .nonplanar, .selected => True
    | .higher, .nonplanar, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem large_rank_family_does_not_by_itself_fix_rescaled_coupling :
    ¬∃ target,
      unfixedCouplingTrajectory.HoldsRescaledCouplingFixed target := by
  intro fixed
  obtain ⟨target, holds⟩ := fixed
  have atLower := holds .lower
  have atHigher := holds .higher
  exact RescaledCoupling.noConfusion (atLower.trans atHigher.symm)

theorem unfixed_trajectory_has_generic_asymptotic_organization :
    unfixedCouplingTrajectory.toAsymptoticContributionContext
      |>.AsymptoticallyOrganizedAt
        .asymptotic (fun observable => observable = .selected) := by
  have setup :
      unfixedCouplingTrajectory.toLargeParameterContext
        |>.LargeParameterSetupAt
          .asymptotic (fun observable => observable = .selected) :=
    ⟨⟨.lower, .higher, by decide⟩,
      ⟨.selected, rfl, trivial⟩⟩
  have witness :
      unfixedCouplingTrajectory.toAsymptoticContributionContext
        |>.HasRelevantNonleadingContributionAt
          .asymptotic (fun observable => observable = .selected) := by
    exact ⟨.nonplanar, .selected, rfl, trivial, ⟨.lower, trivial⟩, id⟩
  have dominance :
      unfixedCouplingTrajectory.TopologicalDominanceInSector
        .asymptotic (fun observable => observable = .selected) := by
    intro rank contribution observable selected observableIn contributes
      nonleading
    cases rank <;> cases contribution <;> cases observable <;>
      simp [unfixedCouplingTrajectory]
        at selected observableIn contributes nonleading ⊢
  exact
    setup_witness_and_suppression_establish_asymptotic_organization
      unfixedCouplingTrajectory.toAsymptoticContributionContext
        .asymptotic (fun observable => observable = .selected)
          setup witness
          (topological_dominance_supplies_nonleading_suppression
            unfixedCouplingTrajectory .asymptotic
              (fun observable => observable = .selected) dominance)

theorem generic_organization_without_fixed_coupling_is_not_large_rank_organization :
    (unfixedCouplingTrajectory.toAsymptoticContributionContext
      |>.AsymptoticallyOrganizedAt
        .asymptotic (fun observable => observable = .selected)) ∧
      ¬∃ target,
        unfixedCouplingTrajectory.FixedCouplingAsymptoticallyOrganizedAt
          target .asymptotic
            (fun observable => observable = .selected) := by
  refine ⟨unfixed_trajectory_has_generic_asymptotic_organization, ?_⟩
  intro organized
  obtain ⟨target, fixed, generic⟩ := organized
  exact large_rank_family_does_not_by_itself_fix_rescaled_coupling
    ⟨target, fixed⟩

theorem large_rank_roles_distinguish_ranks_couplings_topologies_and_controls :
    unfixedCouplingTrajectory.family .lower = .lower ∧
      unfixedCouplingTrajectory.family .higher = .higher ∧
      unfixedCouplingTrajectory.rescaledCoupling .lower = .weak ∧
      unfixedCouplingTrajectory.rescaledCoupling .higher = .strong ∧
      unfixedCouplingTrajectory.observableIn .selected .asymptotic ∧
      ¬unfixedCouplingTrajectory.observableIn .control .asymptotic ∧
      unfixedCouplingTrajectory.leadingTopology .planar ∧
      ¬unfixedCouplingTrajectory.leadingTopology .nonplanar ∧
      unfixedCouplingTrajectory.contributesTo
        .nonplanar .lower .selected ∧
      unfixedCouplingTrajectory.suppressedAtRank
        .lower .nonplanar .selected ∧
      unfixedCouplingTrajectory.family .control = .control ∧
      unfixedCouplingTrajectory.rescaledCoupling .control = .control ∧
      unfixedCouplingTrajectory.observableIn .control .control ∧
      unfixedCouplingTrajectory.contributesTo
        .control .control .control ∧
      unfixedCouplingTrajectory.suppressedAtRank
        .control .control .control := by
  simp [unfixedCouplingTrajectory]

end Countermodels

end PhysicsLogic.Paradigm.LargeRankLimit
