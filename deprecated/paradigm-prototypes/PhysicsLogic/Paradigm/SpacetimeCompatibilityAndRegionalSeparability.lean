import PhysicsLogic.Paradigm.CausalLocality

/-!
# Deprecated Spacetime Compatibility and Regional Separability Prototypes

These two signatures distinguish algebraic compatibility and regional state
separability from propagation and signalling. Neither signature had a paper
or framework client. The paper-backed active contracts remain exact causal
propagation from Minkowski 1908 and common-description obstruction from
Seiberg-Witten 1994. Compatibility and separability should return only after
primary-paper formalizations earn their precise shared semantics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.CausalLocality

universe uRegion uObservable uGlobal uLocal

structure SpacetimeCompatibilityContext
    (Region : Type uRegion) (Observable : Type uObservable) where
  spacelike : Region → Region → Prop
  localizedIn : Observable → Region → Prop
  compatible : Observable → Observable → Prop

variable {Region : Type uRegion} {Observable : Type uObservable}

def SpacetimeCompatibilityContext.SpacelikeCompatible
    (context : SpacetimeCompatibilityContext Region Observable) : Prop :=
  ∀ leftRegion rightRegion leftObservable rightObservable,
    context.spacelike leftRegion rightRegion →
      context.localizedIn leftObservable leftRegion →
        context.localizedIn rightObservable rightRegion →
          context.compatible leftObservable rightObservable

structure RegionalStateContext
    (GlobalState : Type uGlobal) (LocalState : Type uLocal)
    (Region : Type uRegion) where
  localPart : GlobalState → Region → LocalState

variable {GlobalState : Type uGlobal} {LocalState : Type uLocal}

def RegionalStateContext.RegionallySeparable
    (context : RegionalStateContext GlobalState LocalState Region) : Prop :=
  ∀ left right,
    (∀ region, context.localPart left region = context.localPart right region) →
      left = right

namespace Countermodels

def quietCompatibility :
    SpacetimeCompatibilityContext TestRegion Unit where
  spacelike := fun source target => source ≠ target
  localizedIn := fun _ _ => True
  compatible := fun _ _ => True

theorem quiet_spacetime_is_spacelike_compatible :
    quietCompatibility.SpacelikeCompatible := by
  intro leftRegion rightRegion leftObservable rightObservable
    spacelike leftLocalized rightLocalized
  trivial

theorem spacelike_compatibility_does_not_imply_bell_factorization :
    quietCompatibility.SpacelikeCompatible ∧
      ¬PhysicsLogic.Paradigm.Locality.Countermodels.prBox.FactorizesAt () :=
  ⟨quiet_spacetime_is_spacelike_compatible,
    PhysicsLogic.Paradigm.Locality.Countermodels.no_signalling_does_not_imply_factorization.2⟩

inductive TestGlobalState where
  | first
  | second
deriving DecidableEq

def nonseparableState :
    RegionalStateContext TestGlobalState Unit TestRegion where
  localPart := fun _ _ => ()

theorem global_state_is_not_regionally_separable :
    ¬nonseparableState.RegionallySeparable := by
  intro separable
  have equality :=
    separable .first .second (fun region => rfl)
  cases equality

theorem nonseparability_does_not_imply_superluminal_signalling :
    ¬nonseparableState.RegionallySeparable ∧
      quietPropagation.NoSuperluminalSignalling :=
  ⟨global_state_is_not_regionally_separable,
    quiet_spacetime_has_no_superluminal_signalling⟩

end Countermodels

end PhysicsLogic.Paradigm.CausalLocality
