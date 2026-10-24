/-!
# Deprecated Horizon-Observation Prototype

This abstraction was removed from the active `CosmologicalInference` module
because no archived primary paper directly realized its contract: two
globally distinct cosmological worlds, a bounded accessible-region predicate,
and exact agreement on every accessible prediction. Friedmann 1922 states a
different and narrower claim, namely that the world alternatives developed in
the paper are not uniquely selected by existing knowledge.

The prototype is retained only as historical source material. It must not be
imported by the active library unless independent primary papers first earn
the abstraction.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.Paradigm.HorizonObservation

universe uWorld uRegion uDatum

structure HorizonObservationContext
    (World : Type uWorld) (Region : Type uRegion)
    (Datum : Type uDatum) where
  accessible : Region → Prop
  predicts : World → Region → Datum → Prop
  physicallyEquivalent : World → World → Prop

variable
  {World : Type uWorld} {Region : Type uRegion} {Datum : Type uDatum}

def HorizonObservationContext.AccessiblePredictionAgreementLaw
    (context : HorizonObservationContext World Region Datum)
    (left right : World) : Prop :=
  ∀ region,
    context.accessible region →
      ∀ datum,
        context.predicts left region datum ↔
          context.predicts right region datum

def HorizonObservationContext.ObservationallyEquivalent
    (context : HorizonObservationContext World Region Datum)
    (left right : World) : Prop :=
  (∃ region datum,
    context.accessible region ∧
      context.predicts left region datum ∧
        context.predicts right region datum) ∧
    context.AccessiblePredictionAgreementLaw left right

def HorizonObservationContext.AccessibleDataIdentifyPhysicalWorld
    (context : HorizonObservationContext World Region Datum) : Prop :=
  ∀ left right,
    context.ObservationallyEquivalent left right →
      context.physicallyEquivalent left right

theorem accessible_indistinguishability_blocks_global_identification
    (context : HorizonObservationContext World Region Datum)
    (left right : World)
    (indistinguishable : context.ObservationallyEquivalent left right)
    (physicallyDistinct : ¬context.physicallyEquivalent left right) :
    ¬context.AccessibleDataIdentifyPhysicalWorld := by
  intro identifies
  exact physicallyDistinct (identifies left right indistinguishable)

namespace Countermodels

inductive GlobalWorld where
  | first
  | second
deriving DecidableEq

inductive CosmologicalRegion where
  | visible
  | beyondHorizon
deriving DecidableEq

def horizonLimitedObservation :
    HorizonObservationContext GlobalWorld CosmologicalRegion Bool where
  accessible
    | .visible => True
    | .beyondHorizon => False
  predicts
    | .first, _, datum => datum = false
    | .second, .visible, datum => datum = false
    | .second, .beyondHorizon, datum => datum = true
  physicallyEquivalent := fun left right => left = right

theorem worlds_agree_on_every_accessible_region :
    horizonLimitedObservation.ObservationallyEquivalent
      .first .second := by
  constructor
  · exact ⟨.visible, false, trivial, rfl, rfl⟩
  · intro region accessible datum
    cases region with
    | visible => simp [horizonLimitedObservation]
    | beyondHorizon => exact False.elim accessible

def noAccessibleObservation :
    HorizonObservationContext Unit Unit Unit where
  accessible := fun _ => False
  predicts := fun _ _ _ => True
  physicallyEquivalent := fun _ _ => True

theorem empty_accessible_agreement_law_is_not_observational_equivalence :
    noAccessibleObservation.AccessiblePredictionAgreementLaw () () ∧
      ¬noAccessibleObservation.ObservationallyEquivalent () () := by
  constructor
  · intro region accessible
    exact False.elim accessible
  · intro equivalent
    obtain ⟨region, datum, accessible, leftPrediction, rightPrediction⟩ :=
      equivalent.1
    exact accessible

theorem bounded_observation_does_not_identify_global_cosmology :
    horizonLimitedObservation.ObservationallyEquivalent .first .second ∧
      ¬horizonLimitedObservation.physicallyEquivalent .first .second ∧
      ¬horizonLimitedObservation.AccessibleDataIdentifyPhysicalWorld := by
  have distinct :
      ¬horizonLimitedObservation.physicallyEquivalent .first .second := by
    intro equality
    cases equality
  exact
    ⟨worlds_agree_on_every_accessible_region, distinct,
      accessible_indistinguishability_blocks_global_identification
        horizonLimitedObservation .first .second
          worlds_agree_on_every_accessible_region distinct⟩

end Countermodels

end PhysicsLogic.Deprecated.Paradigm.HorizonObservation
