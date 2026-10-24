import PhysicsLogic.Paradigm.CausalLocality

/-!
# Deprecated Charge-Sector Locality

The generic common-local-description obstruction had only one primary-paper
client, Seiberg-Witten 1994. That paper now proves its monopole/dyon result
directly from its charge semantics and mutual-locality premise. This neutral
wrapper is preserved until an independent paper requires the same inference.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.CausalLocality

universe uSector uDescription

structure SectorLocalityContext
    (Sector : Type uSector) (Description : Type uDescription) where
  mutuallyLocal : Sector -> Sector -> Prop
  jointlyDescribes : Description -> Sector -> Sector -> Prop

variable {Sector : Type uSector} {Description : Type uDescription}

def SectorLocalityContext.MutualNonlocalityObstructsCommonDescription
    (context : SectorLocalityContext Sector Description) : Prop :=
  forall left right,
    ¬context.mutuallyLocal left right ->
      ¬exists description, context.jointlyDescribes description left right

theorem mutual_nonlocality_excludes_common_description_through_bridge
    (context : SectorLocalityContext Sector Description)
    (obstruction : context.MutualNonlocalityObstructsCommonDescription)
    (left right : Sector)
    (nonlocal : ¬context.mutuallyLocal left right) :
    ¬exists description, context.jointlyDescribes description left right :=
  obstruction left right nonlocal

namespace Countermodels

inductive TestSector where
  | electric
  | magnetic
deriving DecidableEq

def mutuallyNonlocalSectors :
    SectorLocalityContext TestSector Unit where
  mutuallyLocal := fun left right => left = right
  jointlyDescribes := fun _ left right => left = right

theorem sector_obstruction :
    mutuallyNonlocalSectors.MutualNonlocalityObstructsCommonDescription := by
  intro left right nonlocal common
  obtain ⟨description, jointlyDescribed⟩ := common
  exact nonlocal jointlyDescribed

theorem electric_and_magnetic_sectors_have_no_common_description :
    ¬exists description,
      mutuallyNonlocalSectors.jointlyDescribes
        description .electric .magnetic :=
  sector_obstruction .electric .magnetic (by
    intro equality
    cases equality)

theorem local_description_obstruction_does_not_imply_spacetime_signalling :
    (¬exists description,
        mutuallyNonlocalSectors.jointlyDescribes
          description .electric .magnetic) ∧
      quietPropagation.NoSuperluminalSignalling :=
  ⟨electric_and_magnetic_sectors_have_no_common_description,
    quiet_spacetime_has_no_superluminal_signalling⟩

end Countermodels

end PhysicsLogic.Paradigm.CausalLocality
