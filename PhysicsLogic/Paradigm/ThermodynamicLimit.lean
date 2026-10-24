/-!
# Thermodynamic Limits and Phase Boundaries

Regularity at every finite stage is not the same proposition as regularity of
the limiting description.  Exceptional mathematical points, such as
finite-volume partition-function zeros, acquire physical significance only
through an explicit bridge to singular limiting behavior.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ThermodynamicLimit

universe u v w x y

structure PhaseLimitContext
    (Size : Type u) (Description : Type v)
    (Control : Type w) (Region : Type x) where
  finiteDescription : Size → Description
  limitingDescription : Description
  regularAt : Description → Control → Prop
  singularAt : Description → Control → Prop
  exceptionalAt : Size → Control → Prop
  contains : Region → Control → Prop
  eventually : (Size → Prop) → Prop

def PhaseLimitContext.FiniteStagesRegularAt
    {Size : Type u} {Description : Type v}
    {Control : Type w} {Region : Type x}
    (context : PhaseLimitContext Size Description Control Region)
    (control : Control) : Prop :=
  ∀ size, context.regularAt (context.finiteDescription size) control

def PhaseLimitContext.SingularityAppearsOnlyInLimit
    {Size : Type u} {Description : Type v}
    {Control : Type w} {Region : Type x}
    (context : PhaseLimitContext Size Description Control Region)
    (control : Control) : Prop :=
  context.FiniteStagesRegularAt control ∧
    context.singularAt context.limitingDescription control

def PhaseLimitContext.ContainingRegionScopeInhabitedAt
    {Size : Type u} {Description : Type v}
    {Control : Type w} {Region : Type x}
    (context : PhaseLimitContext Size Description Control Region)
    (control : Control) : Prop :=
  ∃ region, context.contains region control

/--
Every declared region containing the selected control eventually contains a
finite-stage exceptional point. This universal law can hold vacuously when the
context supplies no such region, so it is not by itself accumulation. An
actual exceptional-point witness is required in every inhabited region: an
unconstrained or improper eventuality relation cannot manufacture zeros.
-/
def PhaseLimitContext.ExceptionalPointsAccumulateInEveryContainingRegionAt
    {Size : Type u} {Description : Type v}
    {Control : Type w} {Region : Type x}
    (context : PhaseLimitContext Size Description Control Region)
    (control : Control) : Prop :=
  ∀ region,
    context.contains region control →
      (context.eventually fun size =>
        ∃ exceptional,
          context.exceptionalAt size exceptional ∧
            context.contains region exceptional) ∧
        ∃ size exceptional,
          context.exceptionalAt size exceptional ∧
            context.contains region exceptional

/--
Exceptional points accumulate at a control only when the context has an
actual region containing that control and the eventual exceptional-point law
holds in every such region.
-/
def PhaseLimitContext.ExceptionalPointsAccumulateAt
    {Size : Type u} {Description : Type v}
    {Control : Type w} {Region : Type x}
    (context : PhaseLimitContext Size Description Control Region)
    (control : Control) : Prop :=
  context.ContainingRegionScopeInhabitedAt control ∧
    context.ExceptionalPointsAccumulateInEveryContainingRegionAt control

theorem exceptional_point_accumulation_has_containing_region
    {Size : Type u} {Description : Type v}
    {Control : Type w} {Region : Type x}
    (context : PhaseLimitContext Size Description Control Region)
    (control : Control)
    (accumulation : context.ExceptionalPointsAccumulateAt control) :
    context.ContainingRegionScopeInhabitedAt control :=
  accumulation.1

theorem exceptional_point_accumulation_covers_every_containing_region
    {Size : Type u} {Description : Type v}
    {Control : Type w} {Region : Type x}
    (context : PhaseLimitContext Size Description Control Region)
    (control : Control)
    (accumulation : context.ExceptionalPointsAccumulateAt control) :
    context.ExceptionalPointsAccumulateInEveryContainingRegionAt control :=
  accumulation.2

/--
Genuine accumulation supplies an actual finite-stage exceptional point in an
actual neighborhood of the selected physical control.
-/
theorem exceptional_point_accumulation_exhibits_finite_exceptional_point
    {Size : Type u} {Description : Type v}
    {Control : Type w} {Region : Type x}
    (context : PhaseLimitContext Size Description Control Region)
    (control : Control)
    (accumulation : context.ExceptionalPointsAccumulateAt control) :
    ∃ region size exceptional,
      context.contains region control ∧
        context.exceptionalAt size exceptional ∧
          context.contains region exceptional := by
  obtain ⟨region, contains⟩ := accumulation.1
  obtain ⟨size, exceptional, exceptionalPoint, inRegion⟩ :=
    (accumulation.2 region contains).2
  exact ⟨region, size, exceptional, contains, exceptionalPoint, inRegion⟩

/--
This bridge is a physical interpretation of the limiting mathematical
structure.  It is not built into exceptional-point accumulation.
-/
def PhaseLimitContext.AccumulationSignalsSingularity
    {Size : Type u} {Description : Type v}
    {Control : Type w} {Region : Type x}
    (context : PhaseLimitContext Size Description Control Region) : Prop :=
  ∀ control,
    context.ExceptionalPointsAccumulateAt control →
      context.singularAt context.limitingDescription control

theorem accumulated_exceptional_points_yield_a_phase_boundary
    {Size : Type u} {Description : Type v}
    {Control : Type w} {Region : Type x}
    (context : PhaseLimitContext Size Description Control Region)
    (control : Control)
    (accumulation : context.ExceptionalPointsAccumulateAt control)
    (bridge : context.AccumulationSignalsSingularity) :
    context.singularAt context.limitingDescription control :=
  bridge control accumulation

/-!
## Uniform finite-volume transfer

Not every thermodynamic-limit argument creates a singularity. A second common
pattern proves a property uniformly for an admissible family of finite-volume
descriptions and transfers it to a selected limiting description. The family
must be nonempty, the limit relation must be stated, and preservation of the
property is a separate bridge.
-/

structure FiniteVolumeLimitContext
    (Volume : Type u) (Description : Type v) (Property : Type y) where
  finiteDescription : Volume → Description
  limitingDescription : Description
  volumeAdmissible : Volume → Prop
  finiteFamilyAdmissibleFor :
    (Volume → Description) → Property → Prop
  finiteHasPropertyAt : Description → Property → Prop
  limitHasPropertyAt : Description → Property → Prop
  uniformInVolume : (Volume → Description) → Property → Prop
  thermodynamicLimitOf :
    Description → (Volume → Description) → Prop

def FiniteVolumeLimitContext.NonemptyFiniteFamily
    {Volume : Type u} {Description : Type v} {Property : Type y}
    (context : FiniteVolumeLimitContext Volume Description Property) : Prop :=
  ∃ volume, context.volumeAdmissible volume

def FiniteVolumeLimitContext.EveryFiniteVolumeHasPropertyAt
    {Volume : Type u} {Description : Type v} {Property : Type y}
    (context : FiniteVolumeLimitContext Volume Description Property)
    (property : Property) : Prop :=
  ∀ volume,
    context.volumeAdmissible volume →
      context.finiteHasPropertyAt
        (context.finiteDescription volume) property

def FiniteVolumeLimitContext.ThermodynamicTransferSetupAt
    {Volume : Type u} {Description : Type v} {Property : Type y}
    (context : FiniteVolumeLimitContext Volume Description Property)
    (property : Property) : Prop :=
  context.NonemptyFiniteFamily ∧
    context.finiteFamilyAdmissibleFor context.finiteDescription property ∧
      context.EveryFiniteVolumeHasPropertyAt property ∧
        context.uniformInVolume context.finiteDescription property ∧
          context.thermodynamicLimitOf
            context.limitingDescription context.finiteDescription

/--
Uniform finite-volume control does not itself prove that the property is
closed under the selected thermodynamic limit. That closure is this bridge.
-/
def FiniteVolumeLimitContext.UniformPropertyTransferBridge
    {Volume : Type u} {Description : Type v} {Property : Type y}
    (context : FiniteVolumeLimitContext Volume Description Property) : Prop :=
  ∀ property,
    context.ThermodynamicTransferSetupAt property →
      context.limitHasPropertyAt context.limitingDescription property

def FiniteVolumeLimitContext.EstablishedThermodynamicPropertyAt
    {Volume : Type u} {Description : Type v} {Property : Type y}
    (context : FiniteVolumeLimitContext Volume Description Property)
    (property : Property) : Prop :=
  context.ThermodynamicTransferSetupAt property ∧
    context.limitHasPropertyAt context.limitingDescription property

def FiniteVolumeLimitContext.DirectInfinitePropertyAt
    {Volume : Type u} {Description : Type v} {Property : Type y}
    (context : FiniteVolumeLimitContext Volume Description Property)
    (property : Property) : Prop :=
  context.limitHasPropertyAt context.limitingDescription property

theorem uniform_finite_volume_property_transfers_through_limit_bridge
    {Volume : Type u} {Description : Type v} {Property : Type y}
    (context : FiniteVolumeLimitContext Volume Description Property)
    (property : Property)
    (setup : context.ThermodynamicTransferSetupAt property)
    (bridge : context.UniformPropertyTransferBridge) :
    context.EstablishedThermodynamicPropertyAt property :=
  ⟨setup, bridge property setup⟩

namespace Countermodels

inductive Volume where
  | small
  | large
deriving DecidableEq

inductive Description where
  | finiteSmall
  | finiteLarge
  | limit
  | independentInfinite
deriving DecidableEq

inductive Control where
  | critical
  | offCritical
deriving DecidableEq

inductive Region where
  | criticalNeighborhood
  | offCriticalNeighborhood
deriving DecidableEq

inductive PhysicalProperty where
  | boundedCorrelation
  | spontaneousMagnetization
deriving DecidableEq

def finiteDescriptionAt : Volume → Description
  | .small => .finiteSmall
  | .large => .finiteLarge

def containsControl (region : Region) (control : Control) : Prop :=
  (region = .criticalNeighborhood /\ control = .critical) \/
    (region = .offCriticalNeighborhood /\ control = .offCritical)

def exceptionalAtVolume (volume : Volume) (control : Control) : Prop :=
  volume = .large /\ control = .critical

def finiteDescriptionRegular (description : Description) : Prop :=
  description = .finiteSmall \/ description = .finiteLarge

def singularLimit :
    PhaseLimitContext Volume Description Control Region where
  finiteDescription := finiteDescriptionAt
  limitingDescription := .limit
  regularAt := fun description _ =>
    finiteDescriptionRegular description
  singularAt := fun description control =>
    description = .limit /\ control = .critical
  exceptionalAt := exceptionalAtVolume
  contains := containsControl
  eventually := fun property => property .large

theorem finite_volume_phase_model_distinguishes_sizes_controls_and_regions :
    singularLimit.finiteDescription .small = .finiteSmall /\
      singularLimit.finiteDescription .large = .finiteLarge /\
        singularLimit.regularAt .finiteSmall .critical /\
          singularLimit.regularAt .finiteLarge .critical /\
            singularLimit.singularAt .limit .critical /\
              Not (singularLimit.singularAt .limit .offCritical) /\
                singularLimit.contains .criticalNeighborhood .critical /\
                  Not (singularLimit.contains
                    .offCriticalNeighborhood .critical) /\
                    singularLimit.exceptionalAt .large .critical /\
                      Not (singularLimit.exceptionalAt
                        .small .critical) := by
  simp [singularLimit, finiteDescriptionAt, finiteDescriptionRegular,
    containsControl, exceptionalAtVolume]

theorem every_finite_stage_is_regular :
    singularLimit.FiniteStagesRegularAt .critical := by
  intro size
  cases size <;> simp [singularLimit, finiteDescriptionAt,
    finiteDescriptionRegular]

theorem limiting_description_is_singular :
    singularLimit.singularAt
      singularLimit.limitingDescription .critical :=
  ⟨rfl, rfl⟩

theorem finite_regularity_does_not_imply_limit_regularity :
    singularLimit.SingularityAppearsOnlyInLimit .critical :=
  ⟨every_finite_stage_is_regular, limiting_description_is_singular⟩

def uninterpretedAccumulation :
    PhaseLimitContext Volume Description Control Region where
  finiteDescription := finiteDescriptionAt
  limitingDescription := .limit
  regularAt := fun description _ =>
    finiteDescriptionRegular description
  singularAt := fun description control =>
    description = .independentInfinite /\ control = .offCritical
  exceptionalAt := exceptionalAtVolume
  contains := containsControl
  eventually := fun property => property .large

theorem exceptional_points_accumulate :
    uninterpretedAccumulation.ExceptionalPointsAccumulateAt .critical := by
  refine
    ⟨⟨.criticalNeighborhood, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  intro region contains
  rcases contains with ⟨regionCritical, _⟩ | ⟨_, controlOffCritical⟩
  · subst region
    exact
      ⟨⟨.critical, ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩,
        ⟨.large, .critical, ⟨rfl, rfl⟩,
          Or.inl ⟨rfl, rfl⟩⟩⟩
  · cases controlOffCritical

theorem accumulation_without_bridge_is_not_a_phase_boundary :
    uninterpretedAccumulation.ExceptionalPointsAccumulateAt .critical ∧
      ¬uninterpretedAccumulation.singularAt
        uninterpretedAccumulation.limitingDescription .critical :=
  ⟨exceptional_points_accumulate, by simp [uninterpretedAccumulation]⟩

def noContainingRegions :
    PhaseLimitContext Volume Description Control Region where
  finiteDescription := finiteDescriptionAt
  limitingDescription := .limit
  regularAt := fun description _ =>
    finiteDescriptionRegular description
  singularAt := fun description control =>
    description = .limit /\ control = .offCritical
  exceptionalAt
    | .large, .offCritical => True
    | _, _ => False
  contains
    | .offCriticalNeighborhood, .offCritical => True
    | _, _ => False
  eventually := fun property => property .large

theorem universal_accumulation_law_is_vacuous_without_containing_region :
    noContainingRegions.ExceptionalPointsAccumulateInEveryContainingRegionAt
      .critical := by
  intro region contains
  cases region <;> exact False.elim contains

theorem universal_accumulation_without_region_is_not_accumulation :
    noContainingRegions.ExceptionalPointsAccumulateInEveryContainingRegionAt
        .critical ∧
      ¬noContainingRegions.ContainingRegionScopeInhabitedAt .critical ∧
        ¬noContainingRegions.ExceptionalPointsAccumulateAt .critical := by
  refine
    ⟨universal_accumulation_law_is_vacuous_without_containing_region,
      ?_, ?_⟩
  · intro inhabited
    rcases inhabited with ⟨region, contains⟩
    cases region <;> exact contains
  · intro accumulation
    rcases accumulation.1 with ⟨region, contains⟩
    cases region <;> exact contains

theorem missing_selected_region_retains_accumulating_control_region :
    ¬noContainingRegions.ContainingRegionScopeInhabitedAt .critical ∧
      noContainingRegions.ContainingRegionScopeInhabitedAt .offCritical ∧
      noContainingRegions.ExceptionalPointsAccumulateAt .offCritical ∧
      noContainingRegions.exceptionalAt .large .offCritical ∧
      ¬noContainingRegions.exceptionalAt .small .offCritical := by
  refine ⟨?_, ⟨.offCriticalNeighborhood, trivial⟩, ?_, trivial, id⟩
  · intro inhabited
    obtain ⟨region, contains⟩ := inhabited
    cases region <;> exact contains
  · refine ⟨⟨.offCriticalNeighborhood, trivial⟩, ?_⟩
    intro region contains
    cases region with
    | criticalNeighborhood => exact False.elim contains
    | offCriticalNeighborhood =>
      exact ⟨⟨.offCritical, trivial, trivial⟩,
        ⟨.large, .offCritical, trivial, trivial⟩⟩

/--
The selected physical family has no exceptional point, although an improper
eventuality predicate declares every property eventual. A distinct control
neighborhood still contains a genuine finite-stage exceptional point.
-/
def improperEventualityWithoutSelectedZeros :
    PhaseLimitContext Volume Description Control Region where
  finiteDescription := finiteDescriptionAt
  limitingDescription := .limit
  regularAt := fun description _ =>
    finiteDescriptionRegular description
  singularAt := fun description control =>
    description = .limit ∧ control = .offCritical
  exceptionalAt
    | .large, .offCritical => True
    | _, _ => False
  contains := containsControl
  eventually := fun _ => True

theorem improper_eventuality_cannot_create_nonexistent_partition_zeros :
    (improperEventualityWithoutSelectedZeros
        |>.ContainingRegionScopeInhabitedAt .critical) ∧
      improperEventualityWithoutSelectedZeros.eventually
          (fun size =>
            ∃ exceptional,
              improperEventualityWithoutSelectedZeros.exceptionalAt
                  size exceptional ∧
                improperEventualityWithoutSelectedZeros.contains
                  .criticalNeighborhood exceptional) ∧
        ¬(improperEventualityWithoutSelectedZeros
          |>.ExceptionalPointsAccumulateAt .critical) ∧
          (improperEventualityWithoutSelectedZeros
            |>.ExceptionalPointsAccumulateAt .offCritical) := by
  refine ⟨⟨.criticalNeighborhood, Or.inl ⟨rfl, rfl⟩⟩, trivial, ?_, ?_⟩
  · intro accumulation
    obtain ⟨size, exceptional, exceptionalAt, contained⟩ :=
      (accumulation.2 .criticalNeighborhood
        (Or.inl ⟨rfl, rfl⟩)).2
    cases size <;> cases exceptional <;>
      simp [improperEventualityWithoutSelectedZeros, containsControl] at exceptionalAt contained
  · refine ⟨⟨.offCriticalNeighborhood, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    intro region contains
    rcases contains with ⟨_, impossible⟩ | ⟨sameRegion, _⟩
    · cases impossible
    · subst region
      exact
        ⟨trivial, ⟨.large, .offCritical, trivial,
          Or.inr ⟨rfl, rfl⟩⟩⟩

def emptyFiniteFamily :
    FiniteVolumeLimitContext Volume Description PhysicalProperty where
  finiteDescription := finiteDescriptionAt
  limitingDescription := .limit
  volumeAdmissible := fun _ => False
  finiteFamilyAdmissibleFor := fun _ property =>
    property = .boundedCorrelation
  finiteHasPropertyAt := fun description property =>
    finiteDescriptionRegular description /\
      property = .boundedCorrelation
  limitHasPropertyAt := fun description property =>
    description = .independentInfinite /\
      property = .spontaneousMagnetization
  uniformInVolume := fun _ property =>
    property = .boundedCorrelation
  thermodynamicLimitOf := fun description _ =>
    description = .limit

theorem empty_family_makes_finite_property_vacuous_but_not_transferable :
    emptyFiniteFamily.EveryFiniteVolumeHasPropertyAt
        .boundedCorrelation ∧
      ¬emptyFiniteFamily.NonemptyFiniteFamily ∧
        ¬emptyFiniteFamily.ThermodynamicTransferSetupAt
          .boundedCorrelation := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ admissible
    exact False.elim admissible
  · intro nonempty
    rcases nonempty with ⟨_, admissible⟩
    exact admissible
  · intro setup
    rcases setup.1 with ⟨_, admissible⟩
    exact admissible

def unbridgedUniformFamily :
    FiniteVolumeLimitContext Volume Description PhysicalProperty where
  finiteDescription := finiteDescriptionAt
  limitingDescription := .limit
  volumeAdmissible := fun volume =>
    volume = .small \/ volume = .large
  finiteFamilyAdmissibleFor := fun _ property =>
    property = .boundedCorrelation
  finiteHasPropertyAt := fun description property =>
    finiteDescriptionRegular description /\
      property = .boundedCorrelation
  limitHasPropertyAt := fun description property =>
    description = .limit /\
      property = .spontaneousMagnetization
  uniformInVolume := fun _ property =>
    property = .boundedCorrelation
  thermodynamicLimitOf := fun description _ =>
    description = .limit

theorem finite_volume_family_distinguishes_sizes_and_limit_properties :
    unbridgedUniformFamily.volumeAdmissible .small /\
      unbridgedUniformFamily.volumeAdmissible .large /\
        unbridgedUniformFamily.finiteHasPropertyAt
            .finiteSmall .boundedCorrelation /\
          unbridgedUniformFamily.finiteHasPropertyAt
              .finiteLarge .boundedCorrelation /\
            Not (unbridgedUniformFamily.limitHasPropertyAt
              .limit .boundedCorrelation) /\
              unbridgedUniformFamily.limitHasPropertyAt
                .limit .spontaneousMagnetization := by
  simp [unbridgedUniformFamily, finiteDescriptionRegular]

theorem empty_selected_finite_family_retains_inhabited_volume_control :
    emptyFiniteFamily.finiteDescription .small = .finiteSmall ∧
      emptyFiniteFamily.finiteDescription .large = .finiteLarge ∧
      ¬emptyFiniteFamily.volumeAdmissible .small ∧
      ¬emptyFiniteFamily.volumeAdmissible .large ∧
      unbridgedUniformFamily.NonemptyFiniteFamily ∧
      unbridgedUniformFamily.volumeAdmissible .small ∧
      unbridgedUniformFamily.volumeAdmissible .large := by
  refine ⟨rfl, rfl, id, id, ⟨.small, Or.inl rfl⟩, ?_, ?_⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem uniform_finite_family_and_limit_relation_need_preservation_bridge :
    unbridgedUniformFamily.ThermodynamicTransferSetupAt
        .boundedCorrelation ∧
      ¬unbridgedUniformFamily.DirectInfinitePropertyAt
          .boundedCorrelation ∧
        ¬unbridgedUniformFamily.UniformPropertyTransferBridge := by
  have setup :
      unbridgedUniformFamily.ThermodynamicTransferSetupAt
        .boundedCorrelation := by
    refine ⟨⟨.small, Or.inl rfl⟩, rfl, ?_, rfl, rfl⟩
    intro volume _admissible
    cases volume
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr rfl, rfl⟩
  refine ⟨setup, ?_, ?_⟩
  · intro property
    exact PhysicalProperty.noConfusion property.2
  · intro bridge
    have impossible := bridge .boundedCorrelation setup
    exact PhysicalProperty.noConfusion impossible.2

def directInfiniteWithoutFiniteRoute :
    FiniteVolumeLimitContext Volume Description PhysicalProperty where
  finiteDescription := finiteDescriptionAt
  limitingDescription := .independentInfinite
  volumeAdmissible := fun volume => volume = .large
  finiteFamilyAdmissibleFor := fun _ property =>
    property = .boundedCorrelation
  finiteHasPropertyAt := fun description property =>
    finiteDescriptionRegular description /\
      property = .boundedCorrelation
  limitHasPropertyAt := fun description property =>
    description = .independentInfinite /\
      property = .spontaneousMagnetization
  uniformInVolume := fun _ property =>
    property = .boundedCorrelation
  thermodynamicLimitOf := fun description _ =>
    description = .limit

theorem direct_infinite_property_retains_a_distinct_finite_volume :
    directInfiniteWithoutFiniteRoute.volumeAdmissible .large /\
      directInfiniteWithoutFiniteRoute.DirectInfinitePropertyAt
          .spontaneousMagnetization /\
        Not (directInfiniteWithoutFiniteRoute.finiteFamilyAdmissibleFor
          directInfiniteWithoutFiniteRoute.finiteDescription
            .spontaneousMagnetization) := by
  simp [directInfiniteWithoutFiniteRoute,
    FiniteVolumeLimitContext.DirectInfinitePropertyAt]

theorem direct_infinite_property_does_not_reconstruct_finite_volume_route :
    directInfiniteWithoutFiniteRoute.DirectInfinitePropertyAt
        .spontaneousMagnetization ∧
      ¬directInfiniteWithoutFiniteRoute.ThermodynamicTransferSetupAt
        .spontaneousMagnetization := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro setup
  exact PhysicalProperty.noConfusion setup.2.1

end Countermodels

end PhysicsLogic.Paradigm.ThermodynamicLimit
