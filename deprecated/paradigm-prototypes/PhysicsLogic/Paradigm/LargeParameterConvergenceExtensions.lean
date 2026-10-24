import PhysicsLogic.Philosophy.Representation

/-!
Archived large-parameter convergence extensions removed after a client and
primary-source audit. Stanley 1968 establishes value-level free-energy
convergence, but 't Hooft 1974 supplies only nonvacuous topological asymptotic
organization. The old generic convergence, assembly, and finite-parameter
exactness APIs are retained here as a self-contained executable prototype.

This archive intentionally preserves the old eventual exact-agreement
semantics. It must not be imported into the active paper-first lane.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.LargeParameterConvergenceExtensions

open PhysicsLogic.Philosophy.Representation

universe uParameter uDescription uRegime uObservable uValue uContribution
  uCoupling

structure LimitContext
    (Parameter : Type uParameter) (Description : Type uDescription)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  family : Parameter -> Description
  limitingDescription : Description
  predictions : PredictionContext Description Regime Observable Value
  eventually : (Parameter -> Prop) -> Prop

def LimitContext.ConvergesInSector
    {Parameter : Type uParameter} {Description : Type uDescription}
    {Regime : Type uRegime} {Observable : Type uObservable}
    {Value : Type uValue}
    (context :
      LimitContext Parameter Description Regime Observable Value)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  forall observable,
    sector observable ->
      context.predictions.observableIn observable regime ->
        context.eventually fun parameter =>
          forall value,
            context.predictions.predicts
                (context.family parameter) observable value <->
              context.predictions.predicts
                context.limitingDescription observable value

structure LargeParameterContext
    (Parameter : Type uParameter) (Description : Type uDescription)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  family : Parameter -> Description
  limitingDescription : Description
  predictions : PredictionContext Description Regime Observable Value
  eventuallyAtLargeParameter : (Parameter -> Prop) -> Prop

variable
  {Parameter : Type uParameter} {Description : Type uDescription}
  {Regime : Type uRegime} {Observable : Type uObservable}
  {Value : Type uValue} {Contribution : Type uContribution}
  {Coupling : Type uCoupling}

def LargeParameterContext.toLimitContext
    (context :
      LargeParameterContext Parameter Description Regime Observable Value) :
    LimitContext Parameter Description Regime Observable Value where
  family := context.family
  limitingDescription := context.limitingDescription
  predictions := context.predictions
  eventually := context.eventuallyAtLargeParameter

def LargeParameterContext.FamilyVaries
    (context :
      LargeParameterContext Parameter Description Regime Observable Value) :
    Prop :=
  exists first second, context.family first ≠ context.family second

def LargeParameterContext.SectorNonemptyAt
    (context :
      LargeParameterContext Parameter Description Regime Observable Value)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  exists observable,
    sector observable /\ context.predictions.observableIn observable regime

def LargeParameterContext.LargeParameterSetupAt
    (context :
      LargeParameterContext Parameter Description Regime Observable Value)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  context.FamilyVaries /\ context.SectorNonemptyAt regime sector

structure AsymptoticContributionContext
    (Parameter : Type uParameter) (Description : Type uDescription)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Contribution : Type uContribution) where
  largeParameter :
    LargeParameterContext Parameter Description Regime Observable Value
  relevantAt : Contribution -> Regime -> Observable -> Prop
  leadingAt : Contribution -> Regime -> Observable -> Prop
  suppressedAtLargeParameter : Contribution -> Regime -> Observable -> Prop

def AsymptoticContributionContext.AsymptoticallyOrganizedAt
    (context :
      AsymptoticContributionContext
        Parameter Description Regime Observable Value Contribution)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  context.largeParameter.LargeParameterSetupAt regime sector /\
    (exists contribution observable,
      sector observable /\
        context.largeParameter.predictions.observableIn observable regime /\
          context.relevantAt contribution regime observable /\
            ¬context.leadingAt contribution regime observable) /\
      (forall contribution observable,
        sector observable ->
          context.largeParameter.predictions.observableIn observable regime ->
            context.relevantAt contribution regime observable ->
              ¬context.leadingAt contribution regime observable ->
                context.suppressedAtLargeParameter
                  contribution regime observable)

def ConvergenceCalculationAt
    (context :
      LargeParameterContext Parameter Description Regime Observable Value)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  context.LargeParameterSetupAt regime sector ->
    context.toLimitContext.ConvergesInSector regime sector

def LargeParameterRouteAt
    (context :
      LargeParameterContext Parameter Description Regime Observable Value)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  context.LargeParameterSetupAt regime sector /\
    ConvergenceCalculationAt context regime sector

def EstablishedLargeParameterLimitAt
    (context :
      LargeParameterContext Parameter Description Regime Observable Value)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  LargeParameterRouteAt context regime sector /\
    context.toLimitContext.ConvergesInSector regime sector

theorem large_parameter_route_establishes_scoped_limit
    (context :
      LargeParameterContext Parameter Description Regime Observable Value)
    (regime : Regime) (sector : ObservableSector Observable)
    (route : LargeParameterRouteAt context regime sector) :
    EstablishedLargeParameterLimitAt context regime sector :=
  ⟨route, route.2 route.1⟩

def AssemblyConvergenceBridgeAt
    (context :
      AsymptoticContributionContext
        Parameter Description Regime Observable Value Contribution)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  context.AsymptoticallyOrganizedAt regime sector ->
    context.largeParameter.toLimitContext.ConvergesInSector regime sector

def EstablishedAsymptoticLimitAt
    (context :
      AsymptoticContributionContext
        Parameter Description Regime Observable Value Contribution)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  context.AsymptoticallyOrganizedAt regime sector /\
    EstablishedLargeParameterLimitAt
      context.largeParameter regime sector

theorem asymptotic_organization_and_assembly_bridge_establish_scoped_limit
    (context :
      AsymptoticContributionContext
        Parameter Description Regime Observable Value Contribution)
    (regime : Regime) (sector : ObservableSector Observable)
    (organization : context.AsymptoticallyOrganizedAt regime sector)
    (bridge : AssemblyConvergenceBridgeAt context regime sector) :
    EstablishedAsymptoticLimitAt context regime sector := by
  refine ⟨organization, ?_⟩
  apply large_parameter_route_establishes_scoped_limit
  exact ⟨organization.1, fun _setup => bridge organization⟩

def FiniteParameterAgreesWithLimitAt
    (context :
      LargeParameterContext Parameter Description Regime Observable Value)
    (parameter : Parameter) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  context.predictions.EmpiricallyEquivalent
    (context.family parameter) context.limitingDescription regime sector

structure LargeRankContext
    (Rank : Type uParameter) (Description : Type uDescription)
    (Coupling : Type uCoupling) (Regime : Type uRegime)
    (Observable : Type uObservable) (Value : Type uValue)
    (Contribution : Type uContribution) where
  family : Rank -> Description
  limitingDescription : Description
  rescaledCoupling : Rank -> Coupling
  predictions : PredictionContext Description Regime Observable Value
  eventually : (Rank -> Prop) -> Prop
  contributesTo : Contribution -> Description -> Observable -> Prop
  leadingTopology : Contribution -> Prop
  suppressedAtRank : Rank -> Contribution -> Observable -> Prop

def LargeRankContext.toLimitContext
    (context :
      LargeRankContext
        Parameter Description Coupling Regime Observable Value Contribution) :
    LimitContext Parameter Description Regime Observable Value where
  family := context.family
  limitingDescription := context.limitingDescription
  predictions := context.predictions
  eventually := context.eventually

def LargeRankContext.HoldsRescaledCouplingFixed
    (context :
      LargeRankContext
        Parameter Description Coupling Regime Observable Value Contribution)
    (target : Coupling) : Prop :=
  forall rank, context.rescaledCoupling rank = target

def LargeRankContext.TopologicalDominanceInSector
    (context :
      LargeRankContext
        Parameter Description Coupling Regime Observable Value Contribution)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  forall rank contribution observable,
    sector observable ->
      context.predictions.observableIn observable regime ->
        context.contributesTo contribution (context.family rank) observable ->
          ¬context.leadingTopology contribution ->
            context.suppressedAtRank rank contribution observable

def LargeRankControlBridge
    (context :
      LargeRankContext
        Parameter Description Coupling Regime Observable Value Contribution)
    (target : Coupling) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  context.HoldsRescaledCouplingFixed target ->
    context.TopologicalDominanceInSector regime sector ->
      context.toLimitContext.ConvergesInSector regime sector

def FiniteRankAgreesWithLimit
    (context :
      LargeRankContext
        Parameter Description Coupling Regime Observable Value Contribution)
    (rank : Parameter) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  context.predictions.EmpiricallyEquivalent
    (context.family rank) context.limitingDescription regime sector

theorem fixed_rescaled_coupling_and_topological_dominance_control_limit
    (context :
      LargeRankContext
        Parameter Description Coupling Regime Observable Value Contribution)
    (target : Coupling) (regime : Regime)
    (sector : ObservableSector Observable)
    (fixed : context.HoldsRescaledCouplingFixed target)
    (dominance : context.TopologicalDominanceInSector regime sector)
    (bridge : LargeRankControlBridge context target regime sector) :
    context.toLimitContext.ConvergesInSector regime sector :=
  bridge fixed dominance

namespace Countermodels

inductive ParameterDescription where
  | finite
  | asymptotic
  | limit
deriving DecidableEq

def controlledLargeParameterLimit :
    LargeParameterContext Bool ParameterDescription Unit Bool Bool where
  family
    | false => .finite
    | true => .asymptotic
  limitingDescription := .limit
  predictions :=
    { observableIn := fun _ _ => True
      predicts
        | .finite, _, value => value = false
        | .asymptotic, _, value => value = true
        | .limit, _, value => value = true }
  eventuallyAtLargeParameter := fun property => property true

theorem controlled_selected_sector_converges :
    controlledLargeParameterLimit.toLimitContext.ConvergesInSector
      () (fun observable => observable) := by
  intro observable selected _observableIn
  cases observable <;> simp_all [controlledLargeParameterLimit,
    LargeParameterContext.toLimitContext]

theorem controlled_route_establishes_selected_sector_limit :
    EstablishedLargeParameterLimitAt
      controlledLargeParameterLimit () (fun observable => observable) := by
  apply large_parameter_route_establishes_scoped_limit
  exact
    ⟨⟨⟨false, true, by decide⟩, ⟨true, rfl, trivial⟩⟩,
      fun _setup => controlled_selected_sector_converges⟩

theorem large_parameter_limit_need_not_be_exact_at_a_finite_parameter :
    EstablishedLargeParameterLimitAt
        controlledLargeParameterLimit () (fun observable => observable) /\
      ¬FiniteParameterAgreesWithLimitAt
        controlledLargeParameterLimit false ()
          (fun observable => observable) := by
  refine ⟨controlled_route_establishes_selected_sector_limit, ?_⟩
  intro agreement
  have atSelected := agreement true rfl trivial false
  simp [controlledLargeParameterLimit] at atSelected

inductive TestContribution where
  | leading
  | subleading
deriving DecidableEq

def controlledLargeRankLimit :
    LargeRankContext
      Bool ParameterDescription Unit Unit Unit Bool TestContribution where
  family
    | false => .finite
    | true => .asymptotic
  limitingDescription := .limit
  rescaledCoupling := fun _ => ()
  predictions :=
    { observableIn := fun _ _ => True
      predicts
        | .finite, _, value => value = false
        | .asymptotic, _, value => value = true
        | .limit, _, value => value = true }
  eventually := fun property => property true
  contributesTo := fun _ _ _ => True
  leadingTopology := fun contribution => contribution = .leading
  suppressedAtRank := fun _ contribution _ => contribution = .subleading

theorem rescaled_coupling_is_fixed :
    controlledLargeRankLimit.HoldsRescaledCouplingFixed () := by
  intro rank
  rfl

theorem subleading_topologies_are_suppressed :
    controlledLargeRankLimit.TopologicalDominanceInSector
      () (fun _ => True) := by
  intro rank contribution observable selected observableIn contributes
    notLeading
  cases contribution
  · exact False.elim (notLeading rfl)
  · rfl

theorem controlled_limit_bridge :
    LargeRankControlBridge
      controlledLargeRankLimit () () (fun _ => True) := by
  intro fixed dominance observable selected observableIn
  simp [LargeRankContext.toLimitContext, controlledLargeRankLimit]

theorem leading_large_rank_limit_need_not_be_exact_at_finite_rank :
    controlledLargeRankLimit.toLimitContext.ConvergesInSector
        () (fun _ => True) /\
      ¬FiniteRankAgreesWithLimit
        controlledLargeRankLimit false () (fun _ => True) := by
  constructor
  · exact
      fixed_rescaled_coupling_and_topological_dominance_control_limit
        controlledLargeRankLimit () () (fun _ => True)
          rescaled_coupling_is_fixed
          subleading_topologies_are_suppressed controlled_limit_bridge
  · intro finiteAgreement
    have disagreement := finiteAgreement () trivial trivial true
    simp [controlledLargeRankLimit] at disagreement

end Countermodels

end PhysicsLogic.Deprecated.LargeParameterConvergenceExtensions
