import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ThermodynamicLimit
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Partition Zeros and Physical Phase Boundaries

Lee and Yang 1952 and Biskup-Borgs-Chayes-Kotecky 2004 independently use a
common, narrow inference. A selected family of finite equilibrium descriptions
is defined and regular at a selected physical control. One paper-local
calculation sends a physical phase boundary to accumulation of finite-volume
partition zeros. A second sends that accumulation to a singular limiting
description. A separate physical bridge interprets the singularity as a phase
boundary.

The proof-free model retains the selected control and region, both finite and
limiting descriptions, and all eight relation families used by this inference.
Exact model retention is required before route applicability or theory/world
grounding. Lee-Yang's polynomial and circle theorems and Ising/lattice-gas
dictionary remain paper-local. BBCKK's contours, cluster expansion, metastable
free energies, torus phase sum, imported zero theorem, and applications also
remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Paradigm.ThermodynamicLimit
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uSize uDescription uControl uRegion uTheory uWorld uDerivation

/--
Proof-free ordinary structure for explaining the partition-zero signature of
an actual phase boundary. It retains the finite regular family, physical
control, and phase-boundary relation, but no paper-local derivation,
zero-accumulation, or limiting-singularity output.
-/
structure PartitionZeroBoundaryConstraint
    (Size : Type uSize)
    (Description : Type uDescription)
    (Control : Type uControl)
    (Region : Type uRegion) where
  selectedControl : Control
  selectedRegion : Region
  finiteDescription : Size -> Description
  physicalControl : Control -> Prop
  finitePartitionDefinedAt : Size -> Control -> Prop
  regularAt : Description -> Control -> Prop
  contains : Region -> Control -> Prop
  phaseBoundaryAt : Control -> Prop

/--
Source-sensitive refinement pairing the exact ordinary boundary constraint
with one typed paper-local derivation and its proposition-valued realization
relation.
-/
structure PartitionZeroBoundaryDerivationConstraint
    (Size : Type uSize)
    (Description : Type uDescription)
    (Control : Type uControl)
    (Region : Type uRegion)
    (Derivation : Type uDerivation) where
  boundaryConstraint :
    PartitionZeroBoundaryConstraint Size Description Control Region
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The accumulated finite-volume zeros and singular limiting description kept
distinct from the physical boundary and paper-local derivation that explain
them.
-/
structure PartitionZeroAccumulationSingularityPhenomenon
    (Size : Type uSize)
    (Description : Type uDescription)
    (Control : Type uControl)
    (Region : Type uRegion) where
  selectedControl : Control
  selectedRegion : Region
  limitingDescription : Description
  finitePartitionZeroAt : Size -> Control -> Prop
  contains : Region -> Control -> Prop
  eventually : (Size -> Prop) -> Prop
  singularAt : Description -> Control -> Prop

structure PartitionZeroPhaseBoundaryContext
    (Size : Type uSize)
    (Description : Type uDescription)
    (Control : Type uControl)
    (Region : Type uRegion) where
  selectedControl : Control
  selectedRegion : Region
  finiteDescription : Size -> Description
  limitingDescription : Description
  physicalControl : Control -> Prop
  finitePartitionDefinedAt : Size -> Control -> Prop
  regularAt : Description -> Control -> Prop
  singularAt : Description -> Control -> Prop
  finitePartitionZeroAt : Size -> Control -> Prop
  contains : Region -> Control -> Prop
  eventually : (Size -> Prop) -> Prop
  phaseBoundaryAt : Control -> Prop

/-!
The selected model contains physical data and proposition-valued relations but
no proofs. Changing any relation used by the route changes the model itself.
-/
structure PartitionZeroPhaseBoundaryCalculationModel
    (Size : Type uSize)
    (Description : Type uDescription)
    (Control : Type uControl)
    (Region : Type uRegion) where
  selectedControl : Control
  selectedRegion : Region
  finiteDescription : Size -> Description
  limitingDescription : Description
  physicalControl : Control -> Prop
  finitePartitionDefinedAt : Size -> Control -> Prop
  regularAt : Description -> Control -> Prop
  singularAt : Description -> Control -> Prop
  finitePartitionZeroAt : Size -> Control -> Prop
  contains : Region -> Control -> Prop
  eventually : (Size -> Prop) -> Prop
  phaseBoundaryAt : Control -> Prop

namespace PartitionZeroPhaseBoundaryCalculationModel

variable
  {Size : Type uSize}
  {Description : Type uDescription}
  {Control : Type uControl}
  {Region : Type uRegion}

/-- The thermodynamic-limit data retained directly by one proof-free model. -/
def phaseLimitContext
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) :
    PhaseLimitContext Size Description Control Region where
  finiteDescription := model.finiteDescription
  limitingDescription := model.limitingDescription
  regularAt := model.regularAt
  singularAt := model.singularAt
  exceptionalAt := model.finitePartitionZeroAt
  contains := model.contains
  eventually := model.eventually

/-- Finite partition zeros accumulate at the model's selected control. -/
def ZerosAccumulateAtSelectedControl
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  model.phaseLimitContext.ExceptionalPointsAccumulateAt
    model.selectedControl

/--
The complete realized partition-zero phase-boundary result at one proof-free
model.

The shared route proves a correspondence conditionally, so this direct
proposition includes an actual selected phase boundary as well as the
accumulating zeros and limiting singularity it forces. It retains all four
selected data and all eight route-used relation families. It does not claim
that every system has a phase boundary, prove a partition-function zero
theorem, identify phases, or import Lee-Yang's circle theorem or BBCKK's
contour expansion.
-/
def NonvacuousPartitionZeroPhaseBoundaryAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  Nonempty Size ∧
    model.physicalControl model.selectedControl ∧
      model.contains model.selectedRegion model.selectedControl ∧
        (∀ size,
          model.finitePartitionDefinedAt size model.selectedControl ∧
            model.regularAt
              (model.finiteDescription size) model.selectedControl) ∧
          model.phaseBoundaryAt model.selectedControl ∧
            model.ZerosAccumulateAtSelectedControl ∧
              model.singularAt
                model.limitingDescription model.selectedControl

/-- The ordinary source-side boundary constraint selected by one exact model. -/
def selectedPartitionZeroBoundaryConstraint
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) :
    PartitionZeroBoundaryConstraint
      Size Description Control Region where
  selectedControl := model.selectedControl
  selectedRegion := model.selectedRegion
  finiteDescription := model.finiteDescription
  physicalControl := model.physicalControl
  finitePartitionDefinedAt := model.finitePartitionDefinedAt
  regularAt := model.regularAt
  contains := model.contains
  phaseBoundaryAt := model.phaseBoundaryAt

/-- The source-sensitive boundary constraint selected by one exact model. -/
def selectedPartitionZeroBoundaryDerivationConstraint
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    PartitionZeroBoundaryDerivationConstraint
      Size Description Control Region Derivation where
  boundaryConstraint := model.selectedPartitionZeroBoundaryConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The output-side accumulation and singularity selected by one model. -/
def selectedPartitionZeroAccumulationSingularityPhenomenon
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) :
    PartitionZeroAccumulationSingularityPhenomenon
      Size Description Control Region where
  selectedControl := model.selectedControl
  selectedRegion := model.selectedRegion
  limitingDescription := model.limitingDescription
  finitePartitionZeroAt := model.finitePartitionZeroAt
  contains := model.contains
  eventually := model.eventually
  singularAt := model.singularAt

/-- Direct occurrence of accumulated zeros and the limiting singularity. -/
def SelectedPartitionZeroAccumulationSingularityPhenomenonAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  model.ZerosAccumulateAtSelectedControl ∧
    model.singularAt model.limitingDescription model.selectedControl

theorem nonvacuous_partition_zero_phase_boundary_has_actual_finite_stage
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (direct : model.NonvacuousPartitionZeroPhaseBoundaryAt) :
    ∃ size,
      model.finitePartitionDefinedAt size model.selectedControl ∧
        model.regularAt
          (model.finiteDescription size) model.selectedControl := by
  rcases direct.1 with ⟨size⟩
  exact ⟨size, direct.2.2.2.1 size⟩

theorem zero_accumulation_exhibits_actual_finite_partition_zero
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (accumulation : model.ZerosAccumulateAtSelectedControl) :
    ∃ size zero, model.finitePartitionZeroAt size zero := by
  obtain ⟨_region, size, zero, _containsControl, partitionZero,
    _containsZero⟩ :=
    exceptional_point_accumulation_exhibits_finite_exceptional_point
      model.phaseLimitContext model.selectedControl accumulation
  exact ⟨size, zero, partitionZero⟩

end PartitionZeroPhaseBoundaryCalculationModel

structure PartitionZeroPhaseBoundaryTheory
    (Theory : Type uTheory)
    (Size : Type uSize)
    (Description : Type uDescription)
    (Control : Type uControl)
    (Region : Type uRegion) where
  theory : Theory
  model :
    PartitionZeroPhaseBoundaryCalculationModel
      Size Description Control Region

structure PartitionZeroPhaseBoundaryWorld
    (World : Type uWorld)
    (Size : Type uSize)
    (Description : Type uDescription)
    (Control : Type uControl)
    (Region : Type uRegion) where
  world : World
  model :
    PartitionZeroPhaseBoundaryCalculationModel
      Size Description Control Region

inductive PartitionZeroPhaseBoundaryClaim where
  | selectedPartitionZeroSemantics
  | finiteFamilySetup
  | selectedPhysicalControl
  | selectedRegionContainsControl
  | everyFinitePartitionDefined
  | everyFiniteDescriptionRegular
  | boundaryToAccumulationCalculation
  | accumulationToSingularityCalculation
  | singularityToBoundaryBridge
  | partitionZeroRouteApplicable
  | phaseBoundary
  | zeroAccumulation
  | limitingSingularity
  | boundaryZeroCorrespondence
  | establishedPartitionZeroPhaseBoundary
deriving DecidableEq, Repr

structure PartitionZeroPhaseBoundaryInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Size : Type uSize)
    (Description : Type uDescription)
    (Control : Type uControl)
    (Region : Type uRegion) where
  theoryUsesPartitionZeroModel :
    Theory ->
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region ->
      Prop
  partitionZeroModelRepresentsWorld :
    PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region ->
      World -> Prop
  theoryClaim :
    Theory ->
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region ->
      PartitionZeroPhaseBoundaryClaim -> Prop
  physicalClaim :
    World ->
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region ->
      PartitionZeroPhaseBoundaryClaim -> Prop

def partitionZeroPhaseBoundaryTheoryAt
    {Theory : Type uTheory}
    {Size : Type uSize}
    {Description : Type uDescription}
    {Control : Type uControl}
    {Region : Type uRegion}
    (theory : Theory)
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) :
    PartitionZeroPhaseBoundaryTheory
      Theory Size Description Control Region :=
  ⟨theory, model⟩

def partitionZeroPhaseBoundaryWorldAt
    {World : Type uWorld}
    {Size : Type uSize}
    {Description : Type uDescription}
    {Control : Type uControl}
    {Region : Type uRegion}
    (world : World)
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) :
    PartitionZeroPhaseBoundaryWorld
      World Size Description Control Region :=
  ⟨world, model⟩

namespace PartitionZeroPhaseBoundaryContext

variable
  {Size : Type uSize}
  {Description : Type uDescription}
  {Control : Type uControl}
  {Region : Type uRegion}
  (context :
    PartitionZeroPhaseBoundaryContext
      Size Description Control Region)

def calculationModelAt
    (selectedControl : Control)
    (selectedRegion : Region)
    (finiteDescription : Size -> Description)
    (limitingDescription : Description) :
    PartitionZeroPhaseBoundaryCalculationModel
      Size Description Control Region where
  selectedControl := selectedControl
  selectedRegion := selectedRegion
  finiteDescription := finiteDescription
  limitingDescription := limitingDescription
  physicalControl := context.physicalControl
  finitePartitionDefinedAt := context.finitePartitionDefinedAt
  regularAt := context.regularAt
  singularAt := context.singularAt
  finitePartitionZeroAt := context.finitePartitionZeroAt
  contains := context.contains
  eventually := context.eventually
  phaseBoundaryAt := context.phaseBoundaryAt

def modelAt
    (selectedControl : Control)
    (selectedRegion : Region)
    (finiteDescription : Size -> Description)
    (limitingDescription : Description) :
    PartitionZeroPhaseBoundaryCalculationModel
      Size Description Control Region :=
  context.calculationModelAt
    selectedControl selectedRegion finiteDescription limitingDescription

def SelectedPartitionZeroPhaseBoundarySemanticsAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  model =
    context.calculationModelAt
      context.selectedControl context.selectedRegion
        context.finiteDescription context.limitingDescription

def phaseLimitContextAt
    (_context :
      PartitionZeroPhaseBoundaryContext
        Size Description Control Region)
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) :
    PhaseLimitContext Size Description Control Region :=
  model.phaseLimitContext

/-! Context-indexed compatibility proposition for paper-local setup proofs. -/
def FinitePartitionFamilySetupAt : Prop :=
  Nonempty Size ∧
    context.physicalControl context.selectedControl ∧
      context.contains context.selectedRegion context.selectedControl ∧
        ∀ size,
          context.finitePartitionDefinedAt size context.selectedControl ∧
            context.regularAt
              (context.finiteDescription size) context.selectedControl

def FinitePartitionFamilyDataAt
    (_context :
      PartitionZeroPhaseBoundaryContext
        Size Description Control Region)
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  Nonempty Size ∧
    model.physicalControl model.selectedControl ∧
      model.contains model.selectedRegion model.selectedControl ∧
        ∀ size,
          model.finitePartitionDefinedAt size model.selectedControl ∧
            model.regularAt
              (model.finiteDescription size) model.selectedControl

def SelectedFinitePartitionFamilySetupAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  context.SelectedPartitionZeroPhaseBoundarySemanticsAt model ∧
    context.FinitePartitionFamilyDataAt model

theorem selected_semantics_and_context_finite_family_establish_model_setup
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (selected :
      context.SelectedPartitionZeroPhaseBoundarySemanticsAt model)
    (setup : context.FinitePartitionFamilySetupAt) :
    context.SelectedFinitePartitionFamilySetupAt model := by
  refine ⟨selected, ?_⟩
  rw [selected]
  simpa [FinitePartitionFamilyDataAt, FinitePartitionFamilySetupAt,
    calculationModelAt] using setup

theorem selected_model_setup_exposes_context_finite_family
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (setup : context.SelectedFinitePartitionFamilySetupAt model) :
    context.FinitePartitionFamilySetupAt := by
  rcases setup with ⟨selected, data⟩
  rw [selected] at data
  simpa [FinitePartitionFamilyDataAt, FinitePartitionFamilySetupAt,
    calculationModelAt] using data

theorem finite_partition_family_data_has_containing_region_scope
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (data : context.FinitePartitionFamilyDataAt model) :
    (context.phaseLimitContextAt model).ContainingRegionScopeInhabitedAt
      model.selectedControl :=
  ⟨model.selectedRegion, data.2.2.1⟩

theorem selected_finite_partition_family_setup_has_containing_region_scope
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (setup : context.SelectedFinitePartitionFamilySetupAt model) :
    (context.phaseLimitContextAt model).ContainingRegionScopeInhabitedAt
      model.selectedControl :=
  context.finite_partition_family_data_has_containing_region_scope setup.2

def ZerosAccumulateAtSelectedControl
    (_context :
      PartitionZeroPhaseBoundaryContext
        Size Description Control Region)
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  model.ZerosAccumulateAtSelectedControl

def BoundaryToZeroAccumulationCalculationAt
    (_context :
      PartitionZeroPhaseBoundaryContext
        Size Description Control Region)
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  _context.FinitePartitionFamilyDataAt model ->
    model.phaseBoundaryAt model.selectedControl ->
      _context.ZerosAccumulateAtSelectedControl model

def ZeroAccumulationToSingularityCalculationAt
    (_context :
      PartitionZeroPhaseBoundaryContext
        Size Description Control Region)
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  _context.FinitePartitionFamilyDataAt model ->
    _context.ZerosAccumulateAtSelectedControl model ->
      model.singularAt model.limitingDescription model.selectedControl

def SingularityToPhaseBoundaryBridgeAt
    (_context :
      PartitionZeroPhaseBoundaryContext
        Size Description Control Region)
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  _context.FinitePartitionFamilyDataAt model ->
    model.singularAt model.limitingDescription model.selectedControl ->
      model.phaseBoundaryAt model.selectedControl

/--
The one-way route used to explain the partition-zero signature of an already
supplied physical boundary. It deliberately excludes the converse
singularity-to-boundary interpretation bridge.
-/
def PartitionZeroAccumulationRouteApplicableAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  context.SelectedFinitePartitionFamilySetupAt model ∧
    context.BoundaryToZeroAccumulationCalculationAt model ∧
      context.ZeroAccumulationToSingularityCalculationAt model

def PartitionZeroPhaseBoundaryRouteApplicableAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  context.SelectedFinitePartitionFamilySetupAt model ∧
    context.BoundaryToZeroAccumulationCalculationAt model ∧
      context.ZeroAccumulationToSingularityCalculationAt model ∧
        context.SingularityToPhaseBoundaryBridgeAt model

/-- The full correspondence route contains the one-way accumulation route. -/
theorem full_correspondence_route_exposes_accumulation_route
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (applicable :
      context.PartitionZeroPhaseBoundaryRouteApplicableAt model) :
    context.PartitionZeroAccumulationRouteApplicableAt model :=
  ⟨applicable.1, applicable.2.1, applicable.2.2.1⟩

/-!
The structural explanation is intentionally one-way. A physical phase
boundary and the accumulation route explain why finite partition zeros
accumulate and why the limiting description is singular. The source-sensitive
refinement additionally retains one independently realized paper-local
derivation. The converse singularity-to-boundary interpretation remains
outside both explanations and inside the broader correspondence route.
-/
def toStructuralExplanationContext
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) :
    StructuralExplanationContext
      (PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
      (PartitionZeroBoundaryConstraint
        Size Description Control Region)
      (PartitionZeroAccumulationSingularityPhenomenon
        Size Description Control Region)
      Control where
  satisfies := fun candidate constraint control =>
    candidate = model ∧
      constraint = model.selectedPartitionZeroBoundaryConstraint ∧
        control = model.selectedControl ∧
          context.SelectedPartitionZeroPhaseBoundarySemanticsAt candidate ∧
            context.PartitionZeroAccumulationRouteApplicableAt candidate ∧
              candidate.phaseBoundaryAt candidate.selectedControl
  phenomenonObtains := fun candidate phenomenon control =>
    candidate = model ∧
      phenomenon =
          model.selectedPartitionZeroAccumulationSingularityPhenomenon ∧
        control = model.selectedControl ∧
          candidate.SelectedPartitionZeroAccumulationSingularityPhenomenonAt

/-- The selected boundary and one-way route explain the zero signature. -/
def DirectStructuralPartitionZeroAccumulationExplanationAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedPartitionZeroAccumulationSingularityPhenomenon
        model.selectedControl

def toSourceSensitiveStructuralExplanationContext
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
      (PartitionZeroBoundaryDerivationConstraint
        Size Description Control Region Derivation)
      (PartitionZeroAccumulationSingularityPhenomenon
        Size Description Control Region)
      Control where
  satisfies := fun candidate constraint control =>
    candidate = model ∧
      constraint =
          model.selectedPartitionZeroBoundaryDerivationConstraint
            sourceDerivation derivationObtains ∧
        control = model.selectedControl ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedPartitionZeroBoundaryConstraint control
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The selected physical boundary, paper derivation, and one-way route
source-sensitively explain accumulated zeros and limiting singularity.
-/
def DirectSourceStructuralPartitionZeroAccumulationExplanationAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedPartitionZeroAccumulationSingularityPhenomenon
        model.selectedControl

def EstablishedPartitionZeroPhaseBoundaryAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  context.SelectedPartitionZeroPhaseBoundarySemanticsAt model ∧
    model.NonvacuousPartitionZeroPhaseBoundaryAt

def claimHoldsAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) :
    PartitionZeroPhaseBoundaryClaim -> Prop
  | .selectedPartitionZeroSemantics =>
      context.SelectedPartitionZeroPhaseBoundarySemanticsAt model
  | .finiteFamilySetup =>
      context.SelectedFinitePartitionFamilySetupAt model
  | .selectedPhysicalControl =>
      model.physicalControl model.selectedControl
  | .selectedRegionContainsControl =>
      model.contains model.selectedRegion model.selectedControl
  | .everyFinitePartitionDefined =>
      ∀ size, model.finitePartitionDefinedAt size model.selectedControl
  | .everyFiniteDescriptionRegular =>
      ∀ size,
        model.regularAt (model.finiteDescription size) model.selectedControl
  | .boundaryToAccumulationCalculation =>
      context.BoundaryToZeroAccumulationCalculationAt model
  | .accumulationToSingularityCalculation =>
      context.ZeroAccumulationToSingularityCalculationAt model
  | .singularityToBoundaryBridge =>
      context.SingularityToPhaseBoundaryBridgeAt model
  | .partitionZeroRouteApplicable =>
      context.PartitionZeroPhaseBoundaryRouteApplicableAt model
  | .phaseBoundary =>
      model.phaseBoundaryAt model.selectedControl
  | .zeroAccumulation =>
      context.ZerosAccumulateAtSelectedControl model
  | .limitingSingularity =>
      model.singularAt model.limitingDescription model.selectedControl
  | .boundaryZeroCorrespondence =>
      model.phaseBoundaryAt model.selectedControl ↔
        context.ZerosAccumulateAtSelectedControl model
  | .establishedPartitionZeroPhaseBoundary =>
      context.EstablishedPartitionZeroPhaseBoundaryAt model

def PartitionZeroPhaseBoundaryClaimHoldsAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
    (claim : PartitionZeroPhaseBoundaryClaim) : Prop :=
  context.claimHoldsAt model claim

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PartitionZeroPhaseBoundaryInterpretation
        Theory World Size Description Control Region) :
    TheoryModelContext
      (PartitionZeroPhaseBoundaryWorld
        World Size Description Control Region)
      (PartitionZeroPhaseBoundaryTheory
        Theory Size Description Control Region)
      (PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
      PartitionZeroPhaseBoundaryClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedFinitePartitionFamilySetupAt model ∧
        interpretation.theoryUsesPartitionZeroModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.SelectedFinitePartitionFamilySetupAt model ∧
        interpretation.partitionZeroModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedPartitionZeroPhaseBoundarySemanticsAt model ∧
      context.claimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesPartitionZeroModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.partitionZeroModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PartitionZeroPhaseBoundaryInterpretation
        Theory World Size Description Control Region)
    (theory : Theory)
    (world : World)
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (partitionZeroPhaseBoundaryTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (partitionZeroPhaseBoundaryWorldAt world model) ()

/-!
Ground the exact selected finite partition family without assuming a physical
boundary, accumulated zeros, limiting singularity, calculation route, or
completed result.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PartitionZeroPhaseBoundaryInterpretation
        Theory World Size Description Control Region)
    {theory : Theory}
    {world : World}
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (selectedSetup : context.SelectedFinitePartitionFamilySetupAt model)
    (theoryUse :
      interpretation.theoryUsesPartitionZeroModel theory model)
    (worldRepresentation :
      interpretation.partitionZeroModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.claimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (partitionZeroPhaseBoundaryTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (partitionZeroPhaseBoundaryWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_finite_family_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PartitionZeroPhaseBoundaryInterpretation
        Theory World Size Description Control Region}
    {theory : Theory}
    {world : World}
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedFinitePartitionFamilySetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedPartitionZeroPhaseBoundaryAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PartitionZeroPhaseBoundaryInterpretation
        Theory World Size Description Control Region)
    (theory : Theory)
    (world : World)
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region) : Prop :=
  context.EstablishedPartitionZeroPhaseBoundaryAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculations_and_bridge_make_route_applicable
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (setup : context.SelectedFinitePartitionFamilySetupAt model)
    (boundaryToAccumulation :
      context.BoundaryToZeroAccumulationCalculationAt model)
    (accumulationToSingularity :
      context.ZeroAccumulationToSingularityCalculationAt model)
    (singularityToBoundary :
      context.SingularityToPhaseBoundaryBridgeAt model) :
    context.PartitionZeroPhaseBoundaryRouteApplicableAt model :=
  ⟨setup, boundaryToAccumulation, accumulationToSingularity,
    singularityToBoundary⟩

/-- Build the one-way accumulation route without the converse bridge. -/
theorem setup_and_calculations_make_accumulation_route_applicable
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (setup : context.SelectedFinitePartitionFamilySetupAt model)
    (boundaryToAccumulation :
      context.BoundaryToZeroAccumulationCalculationAt model)
    (accumulationToSingularity :
      context.ZeroAccumulationToSingularityCalculationAt model) :
    context.PartitionZeroAccumulationRouteApplicableAt model :=
  ⟨setup, boundaryToAccumulation, accumulationToSingularity⟩

/--
An actual boundary and the one-way route directly exhibit accumulated zeros
and the limiting singularity without passing through an established endpoint.
-/
theorem
    accumulation_route_and_boundary_exhibit_partition_zero_phenomenon
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (applicable :
      context.PartitionZeroAccumulationRouteApplicableAt model)
    (boundary : model.phaseBoundaryAt model.selectedControl) :
    model.SelectedPartitionZeroAccumulationSingularityPhenomenonAt := by
  have accumulation := applicable.2.1 applicable.1.2 boundary
  have singularity := applicable.2.2 applicable.1.2 accumulation
  exact ⟨accumulation, singularity⟩

theorem
    accumulation_route_and_boundary_realize_structural_partition_zero_accumulation_explanation
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
    (applicable :
      context.PartitionZeroAccumulationRouteApplicableAt model)
    (boundary : model.phaseBoundaryAt model.selectedControl) :
    context.DirectStructuralPartitionZeroAccumulationExplanationAt model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedPartitionZeroBoundaryConstraint
      model.selectedPartitionZeroAccumulationSingularityPhenomenon
      model.selectedControl
  · exact
      ⟨rfl, rfl, rfl, applicable.1.1, applicable, boundary⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedControl,
        _candidateSemantics, candidateRoute,
          candidateBoundary⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.accumulation_route_and_boundary_exhibit_partition_zero_phenomenon
            candidateRoute candidateBoundary⟩

/--
An independently realized paper-local derivation, an actual physical
boundary, and the one-way route yield source-sensitive explanation. Neither
the established correspondence, its direct nonvacuous endpoint, nor ordinary
explanation is an input.
-/
theorem
    source_derivation_accumulation_route_and_boundary_realize_source_structural_partition_zero_accumulation_explanation
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.PartitionZeroAccumulationRouteApplicableAt model)
    (boundary : model.phaseBoundaryAt model.selectedControl) :
    context.DirectSourceStructuralPartitionZeroAccumulationExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedPartitionZeroBoundaryDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedPartitionZeroAccumulationSingularityPhenomenon
      model.selectedControl
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable.1.1, applicable, boundary⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceControl, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryControl,
          _candidateSemantics, candidateRoute, candidateBoundary⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.accumulation_route_and_boundary_exhibit_partition_zero_phenomenon
            candidateRoute candidateBoundary⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_partition_zero_accumulation_explanation_exposes_derivation
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralPartitionZeroAccumulationExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance retains the ordinary explanation. -/
theorem
    source_structural_partition_zero_accumulation_explanation_entails_ordinary_explanation
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralPartitionZeroAccumulationExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralPartitionZeroAccumulationExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedPartitionZeroBoundaryConstraint
      model.selectedPartitionZeroAccumulationSingularityPhenomenon
      model.selectedControl
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨rfl, _constraint, _control, _semantics, candidateRoute,
        candidateBoundary⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.accumulation_route_and_boundary_exhibit_partition_zero_phenomenon
            candidateRoute candidateBoundary⟩

/-- Structural explanation entails accumulation and limiting singularity. -/
theorem
    structural_explanation_entails_partition_zero_accumulation_and_singularity
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
    (explanation :
      context.DirectStructuralPartitionZeroAccumulationExplanationAt
        model) :
    model.SelectedPartitionZeroAccumulationSingularityPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedPartitionZeroAccumulationSingularityPhenomenon
        model.selectedControl explanation
  exact obtains.2.2.2

/-- Direct selected physical outputs establish the output-led result. -/
theorem selected_setup_and_outputs_establish_partition_zero_phase_boundary
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (setup : context.SelectedFinitePartitionFamilySetupAt model)
    (boundary : model.phaseBoundaryAt model.selectedControl)
    (accumulation : context.ZerosAccumulateAtSelectedControl model)
    (singularity :
      model.singularAt model.limitingDescription model.selectedControl) :
    context.EstablishedPartitionZeroPhaseBoundaryAt model :=
  ⟨setup.1,
    setup.2.1, setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2,
      boundary, accumulation, singularity⟩

theorem applicable_route_establishes_boundary_zero_correspondence
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (applicable :
      context.PartitionZeroPhaseBoundaryRouteApplicableAt model)
    (boundary : model.phaseBoundaryAt model.selectedControl) :
    context.EstablishedPartitionZeroPhaseBoundaryAt model := by
  have accumulation := applicable.2.1 applicable.1.2 boundary
  have singularity := applicable.2.2.1 applicable.1.2 accumulation
  exact
    context.selected_setup_and_outputs_establish_partition_zero_phase_boundary
      applicable.1 boundary accumulation singularity

theorem setup_calculations_and_bridge_establish_correspondence
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (setup : context.SelectedFinitePartitionFamilySetupAt model)
    (boundaryToAccumulation :
      context.BoundaryToZeroAccumulationCalculationAt model)
    (accumulationToSingularity :
      context.ZeroAccumulationToSingularityCalculationAt model)
    (singularityToBoundary :
      context.SingularityToPhaseBoundaryBridgeAt model)
    (boundary : model.phaseBoundaryAt model.selectedControl) :
    context.EstablishedPartitionZeroPhaseBoundaryAt model :=
  context.applicable_route_establishes_boundary_zero_correspondence
    (context.setup_calculations_and_bridge_make_route_applicable
      setup boundaryToAccumulation accumulationToSingularity
        singularityToBoundary)
    boundary

theorem established_partition_zero_phase_boundary_iff_selected_and_nonvacuous
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region} :
    context.EstablishedPartitionZeroPhaseBoundaryAt model ↔
      context.SelectedPartitionZeroPhaseBoundarySemanticsAt model ∧
        model.NonvacuousPartitionZeroPhaseBoundaryAt :=
  Iff.rfl

theorem
    established_correspondence_and_boundary_exhibit_nonvacuous_partition_zero_phase_boundary
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model) :
    model.NonvacuousPartitionZeroPhaseBoundaryAt :=
  established.2

theorem established_correspondence_exposes_selected_semantics
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model) :
    context.SelectedPartitionZeroPhaseBoundarySemanticsAt model :=
  established.1

theorem established_correspondence_exposes_complete_setup
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model) :
    context.SelectedFinitePartitionFamilySetupAt model :=
  ⟨established.1,
    established.2.1, established.2.2.1, established.2.2.2.1,
      established.2.2.2.2.1⟩

theorem established_correspondence_exposes_boundary_localization
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model) :
    context.BoundaryToZeroAccumulationCalculationAt model := by
  intro _data _boundary
  exact established.2.2.2.2.2.2.1

theorem established_correspondence_exposes_accumulation_singularity_calculation
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model) :
    context.ZeroAccumulationToSingularityCalculationAt model := by
  intro _data _accumulation
  exact established.2.2.2.2.2.2.2

theorem established_correspondence_exposes_physical_interpretation_bridge
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model) :
    context.SingularityToPhaseBoundaryBridgeAt model := by
  intro _data _singularity
  exact established.2.2.2.2.2.1

theorem established_correspondence_exposes_complete_route
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model) :
    context.PartitionZeroPhaseBoundaryRouteApplicableAt model :=
  ⟨context.established_correspondence_exposes_complete_setup established,
    context.established_correspondence_exposes_boundary_localization established,
    context.established_correspondence_exposes_accumulation_singularity_calculation
      established,
    context.established_correspondence_exposes_physical_interpretation_bridge
      established⟩

theorem established_correspondence_exposes_boundary_iff_zero_accumulation
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model) :
    model.phaseBoundaryAt model.selectedControl ↔
      context.ZerosAccumulateAtSelectedControl model :=
  ⟨fun _boundary => established.2.2.2.2.2.2.1,
    fun _accumulation => established.2.2.2.2.2.1⟩

theorem established_boundary_forces_zero_accumulation
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model)
    (boundary : model.phaseBoundaryAt model.selectedControl) :
    context.ZerosAccumulateAtSelectedControl model :=
  (context.established_correspondence_exposes_boundary_iff_zero_accumulation
    established).1 boundary

theorem established_accumulation_forces_limiting_singularity
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model)
    (_accumulation : context.ZerosAccumulateAtSelectedControl model) :
    model.singularAt model.limitingDescription model.selectedControl :=
  established.2.2.2.2.2.2.2

theorem established_accumulation_forces_physical_phase_boundary
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model)
    (accumulation : context.ZerosAccumulateAtSelectedControl model) :
    model.phaseBoundaryAt model.selectedControl :=
  (context.established_correspondence_exposes_boundary_iff_zero_accumulation
    established).2 accumulation

theorem established_correspondence_realizes_every_shared_claim
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region)
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  have setup :=
    context.established_correspondence_exposes_complete_setup established
  have data := setup.2
  intro claim
  cases claim with
  | selectedPartitionZeroSemantics => exact setup.1
  | finiteFamilySetup => exact setup
  | selectedPhysicalControl => exact data.2.1
  | selectedRegionContainsControl => exact data.2.2.1
  | everyFinitePartitionDefined =>
      intro size
      exact (data.2.2.2 size).1
  | everyFiniteDescriptionRegular =>
      intro size
      exact (data.2.2.2 size).2
  | boundaryToAccumulationCalculation =>
      exact context.established_correspondence_exposes_boundary_localization
        established
  | accumulationToSingularityCalculation =>
      exact
        context.established_correspondence_exposes_accumulation_singularity_calculation
          established
  | singularityToBoundaryBridge =>
      exact
        context.established_correspondence_exposes_physical_interpretation_bridge
          established
  | partitionZeroRouteApplicable =>
      exact context.established_correspondence_exposes_complete_route established
  | phaseBoundary => exact established.2.2.2.2.2.1
  | zeroAccumulation => exact established.2.2.2.2.2.2.1
  | limitingSingularity => exact established.2.2.2.2.2.2.2
  | boundaryZeroCorrespondence =>
      exact
        context.established_correspondence_exposes_boundary_iff_zero_accumulation
          established
  | establishedPartitionZeroPhaseBoundary => exact established

theorem established_correspondence_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PartitionZeroPhaseBoundaryInterpretation
        Theory World Size Description Control Region)
    {theory : Theory}
    {world : World}
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (established : context.EstablishedPartitionZeroPhaseBoundaryAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedPartitionZeroPhaseBoundaryAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_correspondence_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PartitionZeroPhaseBoundaryInterpretation
        Theory World Size Description Control Region}
    {theory : Theory}
    {world : World}
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (grounded :
      context.TheoryModelGroundedPartitionZeroPhaseBoundaryAt
        interpretation theory world model) :
    context.PartitionZeroPhaseBoundaryRouteApplicableAt model :=
  context.established_correspondence_exposes_complete_route grounded.1

theorem grounded_correspondence_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PartitionZeroPhaseBoundaryInterpretation
        Theory World Size Description Control Region}
    {theory : Theory}
    {world : World}
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (grounded :
      context.TheoryModelGroundedPartitionZeroPhaseBoundaryAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_correspondence_transfers_all_shared_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PartitionZeroPhaseBoundaryInterpretation
        Theory World Size Description Control Region)
    {theory : Theory}
    {world : World}
    {model :
      PartitionZeroPhaseBoundaryCalculationModel
        Size Description Control Region}
    (grounded :
      context.TheoryModelGroundedPartitionZeroPhaseBoundaryAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (partitionZeroPhaseBoundaryTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (partitionZeroPhaseBoundaryWorldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_correspondence_exposes_selected_semantics grounded.1,
      context.established_correspondence_realizes_every_shared_claim
        model grounded.1 claim⟩
  exact ⟨grounded.2.1.2 claim modelClaim, grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def boundaryWithoutAccumulatingZeros :
    PartitionZeroPhaseBoundaryContext Unit Unit Unit Unit where
  selectedControl := ()
  selectedRegion := ()
  finiteDescription := fun _ => ()
  limitingDescription := ()
  physicalControl := fun _ => True
  finitePartitionDefinedAt := fun _ _ => True
  regularAt := fun _ _ => True
  singularAt := fun _ _ => True
  finitePartitionZeroAt := fun _ _ => False
  contains := fun _ _ => True
  eventually := fun property => property ()
  phaseBoundaryAt := fun _ => True

def boundaryWithoutAccumulatingZerosModel :=
  boundaryWithoutAccumulatingZeros.modelAt () () (fun _ => ()) ()

theorem physical_boundary_does_not_by_itself_supply_zero_accumulation :
    boundaryWithoutAccumulatingZeros.SelectedFinitePartitionFamilySetupAt
        boundaryWithoutAccumulatingZerosModel ∧
      boundaryWithoutAccumulatingZerosModel.phaseBoundaryAt
        boundaryWithoutAccumulatingZerosModel.selectedControl ∧
      ¬boundaryWithoutAccumulatingZeros.ZerosAccumulateAtSelectedControl
        boundaryWithoutAccumulatingZerosModel ∧
      ¬boundaryWithoutAccumulatingZeros.BoundaryToZeroAccumulationCalculationAt
        boundaryWithoutAccumulatingZerosModel := by
  refine ⟨⟨rfl, ?_⟩, trivial, ?_, ?_⟩
  · refine ⟨⟨()⟩, ?_⟩
    simp [boundaryWithoutAccumulatingZerosModel,
      modelAt, calculationModelAt, boundaryWithoutAccumulatingZeros]
  · intro accumulation
    obtain ⟨_size, _exceptional, zero, _contained⟩ :=
      (accumulation.2 () trivial).2
    exact zero
  · intro calculation
    have data :
        boundaryWithoutAccumulatingZeros.FinitePartitionFamilyDataAt
          boundaryWithoutAccumulatingZerosModel := by
      refine ⟨⟨()⟩, ?_⟩
      simp [boundaryWithoutAccumulatingZerosModel, modelAt,
          calculationModelAt, boundaryWithoutAccumulatingZeros]
    have accumulation := calculation data trivial
    obtain ⟨_size, _exceptional, zero, _contained⟩ :=
      (accumulation.2 () trivial).2
    exact zero

def accumulatingZerosWithoutSingularity :
    PartitionZeroPhaseBoundaryContext Unit Unit Unit Unit where
  selectedControl := ()
  selectedRegion := ()
  finiteDescription := fun _ => ()
  limitingDescription := ()
  physicalControl := fun _ => True
  finitePartitionDefinedAt := fun _ _ => True
  regularAt := fun _ _ => True
  singularAt := fun _ _ => False
  finitePartitionZeroAt := fun _ _ => True
  contains := fun _ _ => True
  eventually := fun property => property ()
  phaseBoundaryAt := fun _ => False

def accumulatingZerosWithoutSingularityModel :=
  accumulatingZerosWithoutSingularity.modelAt () () (fun _ => ()) ()

theorem accumulating_zeros_do_not_by_themselves_supply_a_phase_boundary :
    accumulatingZerosWithoutSingularity.SelectedFinitePartitionFamilySetupAt
        accumulatingZerosWithoutSingularityModel ∧
      accumulatingZerosWithoutSingularity.ZerosAccumulateAtSelectedControl
        accumulatingZerosWithoutSingularityModel ∧
      ¬accumulatingZerosWithoutSingularityModel.singularAt
        accumulatingZerosWithoutSingularityModel.limitingDescription
        accumulatingZerosWithoutSingularityModel.selectedControl ∧
      ¬accumulatingZerosWithoutSingularityModel.phaseBoundaryAt
        accumulatingZerosWithoutSingularityModel.selectedControl := by
  refine ⟨⟨rfl, ?_⟩, ?_, id, id⟩
  · refine ⟨⟨()⟩, ?_⟩
    simp [accumulatingZerosWithoutSingularityModel, modelAt,
      calculationModelAt, accumulatingZerosWithoutSingularity]
  · refine ⟨⟨(), trivial⟩, ?_⟩
    intro region _contains
    exact ⟨⟨(), trivial, trivial⟩, ⟨(), (), trivial, trivial⟩⟩

def vacuousRoutesWithoutFiniteFamily :
    PartitionZeroPhaseBoundaryContext Unit Unit Unit Unit where
  selectedControl := ()
  selectedRegion := ()
  finiteDescription := fun _ => ()
  limitingDescription := ()
  physicalControl := fun _ => False
  finitePartitionDefinedAt := fun _ _ => False
  regularAt := fun _ _ => False
  singularAt := fun _ _ => False
  finitePartitionZeroAt := fun _ _ => False
  contains := fun _ _ => False
  eventually := fun _ => False
  phaseBoundaryAt := fun _ => False

def vacuousRoutesWithoutFiniteFamilyModel :=
  vacuousRoutesWithoutFiniteFamily.modelAt () () (fun _ => ()) ()

def emptySizeFamilyContext :
    PartitionZeroPhaseBoundaryContext Empty Unit Unit Unit where
  selectedControl := ()
  selectedRegion := ()
  finiteDescription := fun size => nomatch size
  limitingDescription := ()
  physicalControl := fun _ => True
  finitePartitionDefinedAt := fun size _ => nomatch size
  regularAt := fun _ _ => True
  singularAt := fun _ _ => True
  finitePartitionZeroAt := fun size _ => nomatch size
  contains := fun _ _ => True
  eventually := fun _ => True
  phaseBoundaryAt := fun _ => True

def emptySizeFamilyModel :=
  emptySizeFamilyContext.modelAt () () (fun size => nomatch size) ()

theorem
    empty_size_family_makes_universal_finite_stage_law_vacuous_but_not_setup :
    (∀ size : Empty,
      emptySizeFamilyModel.finitePartitionDefinedAt
          size emptySizeFamilyModel.selectedControl ∧
        emptySizeFamilyModel.regularAt
          (emptySizeFamilyModel.finiteDescription size)
            emptySizeFamilyModel.selectedControl) ∧
      ¬emptySizeFamilyContext.FinitePartitionFamilySetupAt ∧
        ¬emptySizeFamilyModel.NonvacuousPartitionZeroPhaseBoundaryAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro size
    exact nomatch size
  · intro setup
    rcases setup.1 with ⟨size⟩
    exact nomatch size
  · intro direct
    rcases direct.1 with ⟨size⟩
    exact nomatch size

theorem implication_valued_routes_without_setup_are_not_applicable :
    vacuousRoutesWithoutFiniteFamily.BoundaryToZeroAccumulationCalculationAt
        vacuousRoutesWithoutFiniteFamilyModel ∧
      vacuousRoutesWithoutFiniteFamily.ZeroAccumulationToSingularityCalculationAt
        vacuousRoutesWithoutFiniteFamilyModel ∧
      vacuousRoutesWithoutFiniteFamily.SingularityToPhaseBoundaryBridgeAt
        vacuousRoutesWithoutFiniteFamilyModel ∧
      ¬vacuousRoutesWithoutFiniteFamily.SelectedFinitePartitionFamilySetupAt
        vacuousRoutesWithoutFiniteFamilyModel ∧
      ¬vacuousRoutesWithoutFiniteFamily.PartitionZeroPhaseBoundaryRouteApplicableAt
        vacuousRoutesWithoutFiniteFamilyModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro data
    exact False.elim data.2.1
  · intro data
    exact False.elim data.2.1
  · intro data
    exact False.elim data.2.1
  · intro setup
    exact setup.2.2.1
  · intro applicable
    exact applicable.1.2.2.1

theorem
    implication_valued_routes_without_setup_do_not_exhibit_nonvacuous_partition_zero_phase_boundary :
    vacuousRoutesWithoutFiniteFamily.BoundaryToZeroAccumulationCalculationAt
        vacuousRoutesWithoutFiniteFamilyModel ∧
      vacuousRoutesWithoutFiniteFamily.ZeroAccumulationToSingularityCalculationAt
        vacuousRoutesWithoutFiniteFamilyModel ∧
      vacuousRoutesWithoutFiniteFamily.SingularityToPhaseBoundaryBridgeAt
        vacuousRoutesWithoutFiniteFamilyModel ∧
      ¬vacuousRoutesWithoutFiniteFamilyModel.NonvacuousPartitionZeroPhaseBoundaryAt := by
  refine
    ⟨implication_valued_routes_without_setup_are_not_applicable.1,
      implication_valued_routes_without_setup_are_not_applicable.2.1,
      implication_valued_routes_without_setup_are_not_applicable.2.2.1,
      ?_⟩
  intro direct
  simpa [
    PartitionZeroPhaseBoundaryCalculationModel.NonvacuousPartitionZeroPhaseBoundaryAt,
    vacuousRoutesWithoutFiniteFamilyModel, vacuousRoutesWithoutFiniteFamily,
    modelAt, calculationModelAt] using direct.2.1

def completeCorrespondence :
    PartitionZeroPhaseBoundaryContext Unit Unit Unit Unit where
  selectedControl := ()
  selectedRegion := ()
  finiteDescription := fun _ => ()
  limitingDescription := ()
  physicalControl := fun _ => True
  finitePartitionDefinedAt := fun _ _ => True
  regularAt := fun _ _ => True
  singularAt := fun _ _ => True
  finitePartitionZeroAt := fun _ _ => True
  contains := fun _ _ => True
  eventually := fun property => property ()
  phaseBoundaryAt := fun _ => True

def completeCorrespondenceModel :=
  completeCorrespondence.modelAt () () (fun _ => ()) ()

theorem complete_correspondence_is_established :
    completeCorrespondence.EstablishedPartitionZeroPhaseBoundaryAt
      completeCorrespondenceModel := by
  apply completeCorrespondence
    |>.applicable_route_establishes_boundary_zero_correspondence
  refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨⟨()⟩, ?_⟩
    simp [completeCorrespondenceModel,
      modelAt, calculationModelAt, completeCorrespondence]
  · intro data _boundary
    refine
      ⟨completeCorrespondence
          |>.finite_partition_family_data_has_containing_region_scope data,
        ?_⟩
    intro region _contains
    exact ⟨⟨(), trivial, trivial⟩, ⟨(), (), trivial, trivial⟩⟩
  · intro _data _accumulation
    trivial
  · intro _data _singularity
    trivial
  · trivial

inductive TestTheory where
  | selected
deriving DecidableEq, Repr

inductive TestWorld where
  | selected
deriving DecidableEq, Repr

def theoryRejectsCorrespondence :
    PartitionZeroPhaseBoundaryInterpretation
      TestTheory TestWorld Unit Unit Unit Unit where
  theoryUsesPartitionZeroModel := fun _ _ => True
  partitionZeroModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .boundaryZeroCorrespondence
  physicalClaim := fun _ _ _ => True

theorem completed_correspondence_does_not_supply_theory_model_grounding :
    completeCorrespondence.EstablishedPartitionZeroPhaseBoundaryAt
        completeCorrespondenceModel ∧
      ¬completeCorrespondence.TheoryModelGroundingAt
        theoryRejectsCorrespondence .selected .selected
          completeCorrespondenceModel := by
  refine ⟨complete_correspondence_is_established, ?_⟩
  intro grounding
  have transferred := grounding.1.2
    PartitionZeroPhaseBoundaryClaim.boundaryZeroCorrespondence
    ⟨rfl,
      completeCorrespondence
        |>.established_correspondence_exposes_boundary_iff_zero_accumulation
          complete_correspondence_is_established⟩
  exact transferred.2 rfl

def allClaimsDeclaredTrue :
    PartitionZeroPhaseBoundaryInterpretation
      TestTheory TestWorld Unit Unit Unit Unit where
  theoryUsesPartitionZeroModel := fun _ _ => True
  partitionZeroModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem absent_finite_partition_family_cannot_supply_theory_model_grounding :
    ¬vacuousRoutesWithoutFiniteFamily.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected
        vacuousRoutesWithoutFiniteFamilyModel := by
  intro grounding
  have selectedSetup :=
    vacuousRoutesWithoutFiniteFamily
      |>.theory_model_grounding_exposes_selected_finite_family_setup grounding
  exact
    implication_valued_routes_without_setup_are_not_applicable.2.2.2.1
      selectedSetup

def selectedModelGroundingWithoutPartitionZeroRoute :
    boundaryWithoutAccumulatingZeros.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected
        boundaryWithoutAccumulatingZerosModel := by
  apply boundaryWithoutAccumulatingZeros.theory_model_inputs_establish_grounding
    allClaimsDeclaredTrue
  · exact physical_boundary_does_not_by_itself_supply_zero_accumulation.1
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_partition_zero_route :
    boundaryWithoutAccumulatingZeros.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          boundaryWithoutAccumulatingZerosModel ∧
      ¬boundaryWithoutAccumulatingZeros.PartitionZeroPhaseBoundaryRouteApplicableAt
        boundaryWithoutAccumulatingZerosModel :=
  ⟨selectedModelGroundingWithoutPartitionZeroRoute,
    fun route =>
      physical_boundary_does_not_by_itself_supply_zero_accumulation.2.2.2
        route.2.1⟩

theorem theory_and_world_claims_do_not_reconstruct_partition_zero_route :
    (∀ claim,
      (boundaryWithoutAccumulatingZeros.toTheoryModelContext
        allClaimsDeclaredTrue).theoryEntails
          (partitionZeroPhaseBoundaryTheoryAt
            TestTheory.selected boundaryWithoutAccumulatingZerosModel)
          claim () ∧
        (boundaryWithoutAccumulatingZeros.toTheoryModelContext
          allClaimsDeclaredTrue).trueIn
            (partitionZeroPhaseBoundaryWorldAt
              TestWorld.selected boundaryWithoutAccumulatingZerosModel)
            claim ()) ∧
      ¬boundaryWithoutAccumulatingZeros.EstablishedPartitionZeroPhaseBoundaryAt
        boundaryWithoutAccumulatingZerosModel := by
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact physical_boundary_does_not_by_itself_supply_zero_accumulation.2.2.1
      established.2.2.2.2.2.2.1

/-!
## Nonvacuous finite semantics and exhaustive sensitivity

The selected finite model has two size stages. Both finite descriptions are
regular and have a partition zero at the selected physical control in the
selected containing region. Eventuality requires the exceptional-point
property at both stages, the limiting description is distinct and singular,
and the selected control is a phase boundary. Thus the sensitivity audit is
performed on a realized correspondence rather than a false-everywhere model.
-/
def selectedPartitionZeroSemanticsContext :
    PartitionZeroPhaseBoundaryContext Bool Bool Bool Bool where
  selectedControl := false
  selectedRegion := false
  finiteDescription := fun _ => false
  limitingDescription := true
  physicalControl := fun control => control = false
  finitePartitionDefinedAt := fun _ control => control = false
  regularAt := fun description control =>
    description = false ∧ control = false
  singularAt := fun description control =>
    description = true ∧ control = false
  finitePartitionZeroAt := fun _ control => control = false
  contains := fun region control => region = false ∧ control = false
  eventually := fun property => property false ∧ property true
  phaseBoundaryAt := fun control => control = false

def selectedPartitionZeroSemanticsModel :=
  selectedPartitionZeroSemanticsContext.modelAt
    false false (fun _ => false) true

def changedSelectedControlModel :=
  { selectedPartitionZeroSemanticsModel with selectedControl := true }

def changedSelectedRegionModel :=
  { selectedPartitionZeroSemanticsModel with selectedRegion := true }

def changedFiniteDescriptionModel :=
  { selectedPartitionZeroSemanticsModel with
      finiteDescription := fun _ => true }

def changedLimitingDescriptionModel :=
  { selectedPartitionZeroSemanticsModel with limitingDescription := false }

def changedPhysicalControlModel :=
  { selectedPartitionZeroSemanticsModel with
      physicalControl := fun _ => False }

def changedFinitePartitionDefinedModel :=
  { selectedPartitionZeroSemanticsModel with
      finitePartitionDefinedAt := fun _ _ => False }

def changedRegularityModel :=
  { selectedPartitionZeroSemanticsModel with
      regularAt := fun _ _ => False }

def changedSingularityModel :=
  { selectedPartitionZeroSemanticsModel with
      singularAt := fun _ _ => False }

def changedFinitePartitionZeroModel :=
  { selectedPartitionZeroSemanticsModel with
      finitePartitionZeroAt := fun _ _ => False }

def changedContainmentModel :=
  { selectedPartitionZeroSemanticsModel with
      contains := fun _ _ => False }

def changedEventuallyModel :=
  { selectedPartitionZeroSemanticsModel with
      eventually := fun _ => False }

def changedPhaseBoundaryModel :=
  { selectedPartitionZeroSemanticsModel with
      phaseBoundaryAt := fun _ => False }

/-- The selected finite model realizes the full partition-zero route. -/
theorem selected_semantics_model_has_nonvacuous_partition_zero_route :
    (selectedPartitionZeroSemanticsContext
      |>.EstablishedPartitionZeroPhaseBoundaryAt
        selectedPartitionZeroSemanticsModel) ∧
      selectedPartitionZeroSemanticsModel.phaseBoundaryAt
        selectedPartitionZeroSemanticsModel.selectedControl ∧
      (selectedPartitionZeroSemanticsContext
        |>.ZerosAccumulateAtSelectedControl
          selectedPartitionZeroSemanticsModel) ∧
      selectedPartitionZeroSemanticsModel.singularAt
        selectedPartitionZeroSemanticsModel.limitingDescription
        selectedPartitionZeroSemanticsModel.selectedControl := by
  have established :
      selectedPartitionZeroSemanticsContext
        |>.EstablishedPartitionZeroPhaseBoundaryAt
          selectedPartitionZeroSemanticsModel := by
    apply selectedPartitionZeroSemanticsContext
      |>.applicable_route_establishes_boundary_zero_correspondence
    refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_⟩
    · refine ⟨⟨false⟩, ?_⟩
      simp [selectedPartitionZeroSemanticsModel,
          selectedPartitionZeroSemanticsContext, modelAt,
          calculationModelAt]
    · intro _setup _boundary
      simp [ZerosAccumulateAtSelectedControl,
        PartitionZeroPhaseBoundaryCalculationModel.ZerosAccumulateAtSelectedControl,
        PartitionZeroPhaseBoundaryCalculationModel.phaseLimitContext,
        PhaseLimitContext.ExceptionalPointsAccumulateAt,
        PhaseLimitContext.ContainingRegionScopeInhabitedAt,
        PhaseLimitContext.ExceptionalPointsAccumulateInEveryContainingRegionAt,
        selectedPartitionZeroSemanticsModel,
        selectedPartitionZeroSemanticsContext, modelAt,
        calculationModelAt]
    · intro _setup _accumulation
      simp [selectedPartitionZeroSemanticsModel,
        selectedPartitionZeroSemanticsContext, modelAt,
        calculationModelAt]
    · intro _setup _singularity
      simp [selectedPartitionZeroSemanticsModel,
        selectedPartitionZeroSemanticsContext, modelAt,
        calculationModelAt]
    · simp [selectedPartitionZeroSemanticsModel,
        selectedPartitionZeroSemanticsContext, modelAt,
        calculationModelAt]
  have boundary :
      selectedPartitionZeroSemanticsModel.phaseBoundaryAt
        selectedPartitionZeroSemanticsModel.selectedControl := by
    simp [selectedPartitionZeroSemanticsModel,
      selectedPartitionZeroSemanticsContext, modelAt,
      calculationModelAt]
  have accumulation := established.2.2.2.2.2.2.1
  exact
    ⟨established, boundary, accumulation,
      established.2.2.2.2.2.2.2⟩

theorem
    selected_semantics_model_exhibits_nonvacuous_partition_zero_phase_boundary :
    selectedPartitionZeroSemanticsModel
      |>.NonvacuousPartitionZeroPhaseBoundaryAt :=
  selectedPartitionZeroSemanticsContext
    |>.established_correspondence_and_boundary_exhibit_nonvacuous_partition_zero_phase_boundary
      selected_semantics_model_has_nonvacuous_partition_zero_route.1

theorem selected_semantics_model_accumulation_route_is_applicable :
    selectedPartitionZeroSemanticsContext
      |>.PartitionZeroAccumulationRouteApplicableAt
        selectedPartitionZeroSemanticsModel := by
  have established :=
    selected_semantics_model_has_nonvacuous_partition_zero_route.1
  have fullRoute :=
    selectedPartitionZeroSemanticsContext
      |>.established_correspondence_exposes_complete_route established
  exact
    selectedPartitionZeroSemanticsContext
      |>.full_correspondence_route_exposes_accumulation_route fullRoute

theorem
    selected_semantics_model_realizes_ordinary_structural_partition_zero_accumulation_explanation :
    selectedPartitionZeroSemanticsContext
      |>.DirectStructuralPartitionZeroAccumulationExplanationAt
        selectedPartitionZeroSemanticsModel :=
  selectedPartitionZeroSemanticsContext
    |>.accumulation_route_and_boundary_realize_structural_partition_zero_accumulation_explanation
      selectedPartitionZeroSemanticsModel
      selected_semantics_model_accumulation_route_is_applicable
      selected_semantics_model_has_nonvacuous_partition_zero_route.2.1

def absentPartitionZeroBoundaryDerivation : Unit -> Prop :=
  fun _ => False

/--
The completed correspondence and ordinary one-way explanation do not
reconstruct a missing paper-local derivation. The zero pattern cannot identify
which physical argument produced it.
-/
theorem
    completed_partition_zero_boundary_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    (selectedPartitionZeroSemanticsContext
      |>.EstablishedPartitionZeroPhaseBoundaryAt
        selectedPartitionZeroSemanticsModel) ∧
      (selectedPartitionZeroSemanticsContext
        |>.DirectStructuralPartitionZeroAccumulationExplanationAt
          selectedPartitionZeroSemanticsModel) ∧
        ¬(selectedPartitionZeroSemanticsContext
          |>.DirectSourceStructuralPartitionZeroAccumulationExplanationAt
            selectedPartitionZeroSemanticsModel ()
              absentPartitionZeroBoundaryDerivation) := by
  refine
    ⟨selected_semantics_model_has_nonvacuous_partition_zero_route.1,
      selected_semantics_model_realizes_ordinary_structural_partition_zero_accumulation_explanation,
      ?_⟩
  intro sourceExplanation
  exact
    selectedPartitionZeroSemanticsContext
      |>.source_structural_partition_zero_accumulation_explanation_exposes_derivation
        selectedPartitionZeroSemanticsModel sourceExplanation

/-- Every selected index changes a predicate consumed by the route. -/
theorem all_four_selected_partition_zero_indices_are_semantically_active :
    (selectedPartitionZeroSemanticsModel.physicalControl
        selectedPartitionZeroSemanticsModel.selectedControl ∧
      ¬changedSelectedControlModel.physicalControl
        changedSelectedControlModel.selectedControl) ∧
    (selectedPartitionZeroSemanticsModel.contains
        selectedPartitionZeroSemanticsModel.selectedRegion
        selectedPartitionZeroSemanticsModel.selectedControl ∧
      ¬changedSelectedRegionModel.contains
        changedSelectedRegionModel.selectedRegion
        changedSelectedRegionModel.selectedControl) ∧
    (selectedPartitionZeroSemanticsModel.regularAt
        (selectedPartitionZeroSemanticsModel.finiteDescription false)
        selectedPartitionZeroSemanticsModel.selectedControl ∧
      ¬changedFiniteDescriptionModel.regularAt
        (changedFiniteDescriptionModel.finiteDescription false)
        changedFiniteDescriptionModel.selectedControl) ∧
    (selectedPartitionZeroSemanticsModel.singularAt
        selectedPartitionZeroSemanticsModel.limitingDescription
        selectedPartitionZeroSemanticsModel.selectedControl ∧
      ¬changedLimitingDescriptionModel.singularAt
        changedLimitingDescriptionModel.limitingDescription
        changedLimitingDescriptionModel.selectedControl) := by
  simp [selectedPartitionZeroSemanticsModel,
    selectedPartitionZeroSemanticsContext, changedSelectedControlModel,
    changedSelectedRegionModel, changedFiniteDescriptionModel,
    changedLimitingDescriptionModel, modelAt, calculationModelAt]

theorem
    all_four_selected_partition_zero_indices_directly_change_nonvacuous_phase_boundary :
    selectedPartitionZeroSemanticsModel.NonvacuousPartitionZeroPhaseBoundaryAt ∧
      (¬changedSelectedControlModel.NonvacuousPartitionZeroPhaseBoundaryAt) ∧
      (¬changedSelectedRegionModel.NonvacuousPartitionZeroPhaseBoundaryAt) ∧
      (¬changedFiniteDescriptionModel.NonvacuousPartitionZeroPhaseBoundaryAt) ∧
      ¬changedLimitingDescriptionModel.NonvacuousPartitionZeroPhaseBoundaryAt := by
  simpa [
    PartitionZeroPhaseBoundaryCalculationModel.NonvacuousPartitionZeroPhaseBoundaryAt,
    PartitionZeroPhaseBoundaryCalculationModel.ZerosAccumulateAtSelectedControl,
    PartitionZeroPhaseBoundaryCalculationModel.phaseLimitContext,
    PhaseLimitContext.ExceptionalPointsAccumulateAt,
    PhaseLimitContext.ContainingRegionScopeInhabitedAt,
    PhaseLimitContext.ExceptionalPointsAccumulateInEveryContainingRegionAt,
    selectedPartitionZeroSemanticsModel,
    selectedPartitionZeroSemanticsContext, changedSelectedControlModel,
    changedSelectedRegionModel, changedFiniteDescriptionModel,
    changedLimitingDescriptionModel, modelAt, calculationModelAt]
    using (show Nonempty Bool from ⟨false⟩)

/-- Every retained relation changes a selected route truth value. -/
theorem all_eight_partition_zero_relation_families_change_selected_route_semantics :
    (selectedPartitionZeroSemanticsModel.physicalControl false ∧
      ¬changedPhysicalControlModel.physicalControl false) ∧
    (selectedPartitionZeroSemanticsModel.finitePartitionDefinedAt false false ∧
      ¬changedFinitePartitionDefinedModel.finitePartitionDefinedAt
        false false) ∧
    (selectedPartitionZeroSemanticsModel.regularAt false false ∧
      ¬changedRegularityModel.regularAt false false) ∧
    (selectedPartitionZeroSemanticsModel.singularAt true false ∧
      ¬changedSingularityModel.singularAt true false) ∧
    (selectedPartitionZeroSemanticsModel.finitePartitionZeroAt false false ∧
      ¬changedFinitePartitionZeroModel.finitePartitionZeroAt false false) ∧
    (selectedPartitionZeroSemanticsModel.contains false false ∧
      ¬changedContainmentModel.contains false false) ∧
    (selectedPartitionZeroSemanticsModel.eventually (fun size =>
        ∃ exceptional,
          selectedPartitionZeroSemanticsModel.finitePartitionZeroAt
              size exceptional ∧
            selectedPartitionZeroSemanticsModel.contains false exceptional) ∧
      ¬changedEventuallyModel.eventually (fun size =>
        ∃ exceptional,
          selectedPartitionZeroSemanticsModel.finitePartitionZeroAt
              size exceptional ∧
            selectedPartitionZeroSemanticsModel.contains false exceptional)) ∧
    (selectedPartitionZeroSemanticsModel.phaseBoundaryAt false ∧
      ¬changedPhaseBoundaryModel.phaseBoundaryAt false) := by
  simp [selectedPartitionZeroSemanticsModel,
    selectedPartitionZeroSemanticsContext, changedPhysicalControlModel,
    changedFinitePartitionDefinedModel, changedRegularityModel,
    changedSingularityModel, changedFinitePartitionZeroModel,
    changedContainmentModel, changedEventuallyModel,
    changedPhaseBoundaryModel, modelAt, calculationModelAt]

theorem
    all_eight_partition_zero_relation_families_directly_change_nonvacuous_phase_boundary :
    selectedPartitionZeroSemanticsModel.NonvacuousPartitionZeroPhaseBoundaryAt ∧
      (¬changedPhysicalControlModel.NonvacuousPartitionZeroPhaseBoundaryAt) ∧
      (¬changedFinitePartitionDefinedModel.NonvacuousPartitionZeroPhaseBoundaryAt) ∧
      (¬changedRegularityModel.NonvacuousPartitionZeroPhaseBoundaryAt) ∧
      (¬changedSingularityModel.NonvacuousPartitionZeroPhaseBoundaryAt) ∧
      (¬changedFinitePartitionZeroModel.NonvacuousPartitionZeroPhaseBoundaryAt) ∧
      (¬changedContainmentModel.NonvacuousPartitionZeroPhaseBoundaryAt) ∧
      (¬changedEventuallyModel.NonvacuousPartitionZeroPhaseBoundaryAt) ∧
      ¬changedPhaseBoundaryModel.NonvacuousPartitionZeroPhaseBoundaryAt := by
  simpa [
    PartitionZeroPhaseBoundaryCalculationModel.NonvacuousPartitionZeroPhaseBoundaryAt,
    PartitionZeroPhaseBoundaryCalculationModel.ZerosAccumulateAtSelectedControl,
    PartitionZeroPhaseBoundaryCalculationModel.phaseLimitContext,
    PhaseLimitContext.ExceptionalPointsAccumulateAt,
    PhaseLimitContext.ContainingRegionScopeInhabitedAt,
    PhaseLimitContext.ExceptionalPointsAccumulateInEveryContainingRegionAt,
    selectedPartitionZeroSemanticsModel,
    selectedPartitionZeroSemanticsContext, changedPhysicalControlModel,
    changedFinitePartitionDefinedModel, changedRegularityModel,
    changedSingularityModel, changedFinitePartitionZeroModel,
    changedContainmentModel, changedEventuallyModel,
    changedPhaseBoundaryModel, modelAt, calculationModelAt]
    using (show Nonempty Bool from ⟨false⟩)

theorem selected_partition_zero_indices_and_relations_are_not_semantically_inert :
    (¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedSelectedControlModel) ∧
      ¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedSelectedRegionModel) ∧
      ¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedFiniteDescriptionModel) ∧
      ¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedLimitingDescriptionModel)) ∧
    (¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedPhysicalControlModel) ∧
      ¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedFinitePartitionDefinedModel) ∧
      ¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedRegularityModel) ∧
      ¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedSingularityModel) ∧
      ¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedFinitePartitionZeroModel) ∧
      ¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedContainmentModel) ∧
      ¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedEventuallyModel) ∧
      ¬(selectedPartitionZeroSemanticsContext
        |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
          changedPhaseBoundaryModel)) := by
  constructor
  · constructor
    · intro retained
      have h := congrArg (fun model => model.selectedControl) retained
      simp [selectedPartitionZeroSemanticsModel, changedSelectedControlModel,
        selectedPartitionZeroSemanticsContext, modelAt,
        calculationModelAt] at h
    · constructor
      · intro retained
        have h := congrArg (fun model => model.selectedRegion) retained
        simp [selectedPartitionZeroSemanticsModel, changedSelectedRegionModel,
          selectedPartitionZeroSemanticsContext, modelAt,
          calculationModelAt] at h
      · constructor
        · intro retained
          have h := congrArg
            (fun model => model.finiteDescription false) retained
          simp [selectedPartitionZeroSemanticsModel,
            changedFiniteDescriptionModel,
            selectedPartitionZeroSemanticsContext, modelAt,
            calculationModelAt] at h
        · intro retained
          have h := congrArg (fun model => model.limitingDescription) retained
          simp [selectedPartitionZeroSemanticsModel,
            changedLimitingDescriptionModel,
            selectedPartitionZeroSemanticsContext, modelAt,
            calculationModelAt] at h
  · constructor
    · intro retained
      have h := congrArg
        (fun model => model.physicalControl false) retained
      simp [selectedPartitionZeroSemanticsModel, changedPhysicalControlModel,
        selectedPartitionZeroSemanticsContext, modelAt,
        calculationModelAt] at h
    · constructor
      · intro retained
        have h := congrArg
          (fun model => model.finitePartitionDefinedAt false false) retained
        simp [selectedPartitionZeroSemanticsModel,
          changedFinitePartitionDefinedModel,
          selectedPartitionZeroSemanticsContext, modelAt,
          calculationModelAt] at h
      · constructor
        · intro retained
          have h := congrArg
            (fun model => model.regularAt false false) retained
          simp [selectedPartitionZeroSemanticsModel, changedRegularityModel,
            selectedPartitionZeroSemanticsContext, modelAt,
            calculationModelAt] at h
        · constructor
          · intro retained
            have h := congrArg
              (fun model => model.singularAt true false) retained
            simp [selectedPartitionZeroSemanticsModel, changedSingularityModel,
              selectedPartitionZeroSemanticsContext, modelAt,
              calculationModelAt] at h
          · constructor
            · intro retained
              have h := congrArg
                (fun model => model.finitePartitionZeroAt false false) retained
              simp [selectedPartitionZeroSemanticsModel,
                changedFinitePartitionZeroModel,
                selectedPartitionZeroSemanticsContext, modelAt,
                calculationModelAt] at h
            · constructor
              · intro retained
                have h := congrArg
                  (fun model => model.contains false false) retained
                simp [selectedPartitionZeroSemanticsModel,
                  changedContainmentModel,
                  selectedPartitionZeroSemanticsContext, modelAt,
                  calculationModelAt] at h
              · constructor
                · intro retained
                  have h := congrArg
                    (fun model => model.eventually (fun _ => True)) retained
                  simp [selectedPartitionZeroSemanticsModel,
                    changedEventuallyModel,
                    selectedPartitionZeroSemanticsContext, modelAt,
                    calculationModelAt] at h
                · intro retained
                  have h := congrArg
                    (fun model => model.phaseBoundaryAt false) retained
                  simp [selectedPartitionZeroSemanticsModel,
                    changedPhaseBoundaryModel,
                    selectedPartitionZeroSemanticsContext, modelAt,
                    calculationModelAt] at h

inductive PhysicalPartitionSize where
  | latticeGasFiniteVolume
  | torusFiniteVolume
deriving DecidableEq

inductive PhysicalPartitionDescription where
  | finiteLatticeGasPartition
  | finiteTorusPhaseSum
  | latticeGasThermodynamicLimit
  | contourCoexistenceThermodynamicLimit
deriving DecidableEq

inductive PhysicalPartitionControl where
  | positiveActivityTransition
  | positiveActivityAnalytic
  | complexCoexistenceActivity
  | upperComplexFiniteZero
  | lowerComplexFiniteZero
deriving DecidableEq

inductive PhysicalPartitionRegion where
  | leeYangActivityNeighborhood
  | leeYangAnalyticNeighborhood
  | contourCoexistenceNeighborhood
deriving DecidableEq

def physicalFinitePartitionDescription :
    PhysicalPartitionSize → PhysicalPartitionDescription
  | .latticeGasFiniteVolume => .finiteLatticeGasPartition
  | .torusFiniteVolume => .finiteTorusPhaseSum

def physicalLeeYangBoundaryContext :
    PartitionZeroPhaseBoundaryContext
      PhysicalPartitionSize PhysicalPartitionDescription
      PhysicalPartitionControl PhysicalPartitionRegion where
  selectedControl := .positiveActivityTransition
  selectedRegion := .leeYangActivityNeighborhood
  finiteDescription := physicalFinitePartitionDescription
  limitingDescription := .latticeGasThermodynamicLimit
  physicalControl := fun control =>
    match control with
    | .positiveActivityTransition => True
    | .positiveActivityAnalytic => True
    | .complexCoexistenceActivity => True
    | .upperComplexFiniteZero => False
    | .lowerComplexFiniteZero => False
  finitePartitionDefinedAt := fun _ _ => True
  regularAt := fun description _control =>
    match description with
    | .finiteLatticeGasPartition => True
    | .finiteTorusPhaseSum => True
    | _ => False
  singularAt := fun description control =>
    match description, control with
    | .latticeGasThermodynamicLimit, .positiveActivityTransition => True
    | .contourCoexistenceThermodynamicLimit,
        .complexCoexistenceActivity => True
    | _, _ => False
  finitePartitionZeroAt := fun _ control =>
    match control with
    | .positiveActivityTransition => False
    | .positiveActivityAnalytic => False
    | .complexCoexistenceActivity => False
    | .upperComplexFiniteZero => True
    | .lowerComplexFiniteZero => True
  contains := fun region control =>
    match region, control with
    | .leeYangActivityNeighborhood, .positiveActivityTransition => True
    | .leeYangActivityNeighborhood, .upperComplexFiniteZero => True
    | .leeYangActivityNeighborhood, .lowerComplexFiniteZero => True
    | .leeYangAnalyticNeighborhood, .positiveActivityAnalytic => True
    | .contourCoexistenceNeighborhood, .complexCoexistenceActivity => True
    | .contourCoexistenceNeighborhood, .upperComplexFiniteZero => True
    | .contourCoexistenceNeighborhood, .lowerComplexFiniteZero => True
    | _, _ => False
  eventually := fun property =>
    property .latticeGasFiniteVolume ∧ property .torusFiniteVolume
  phaseBoundaryAt := fun control =>
    match control with
    | .positiveActivityTransition => True
    | .positiveActivityAnalytic => False
    | .complexCoexistenceActivity => True
    | .upperComplexFiniteZero => False
    | .lowerComplexFiniteZero => False

def physicalLeeYangBoundaryModel :=
  physicalLeeYangBoundaryContext.modelAt
    .positiveActivityTransition .leeYangActivityNeighborhood
      physicalFinitePartitionDescription .latticeGasThermodynamicLimit

def physicalPhaseBoundaryWithoutFiniteZerosContext :=
  { physicalLeeYangBoundaryContext with
    finitePartitionZeroAt := fun _ _ => False }

def physicalPhaseBoundaryWithoutFiniteZerosModel :=
  physicalPhaseBoundaryWithoutFiniteZerosContext.modelAt
    .positiveActivityTransition .leeYangActivityNeighborhood
      physicalFinitePartitionDescription .latticeGasThermodynamicLimit

def physicalPartitionZerosWithoutSingularityContext :=
  { physicalLeeYangBoundaryContext with
    singularAt := fun description control =>
      match description, control with
      | .contourCoexistenceThermodynamicLimit,
          .complexCoexistenceActivity => True
      | _, _ => False }

def physicalPartitionZerosWithoutSingularityModel :=
  physicalPartitionZerosWithoutSingularityContext.modelAt
    .positiveActivityTransition .leeYangActivityNeighborhood
      physicalFinitePartitionDescription .latticeGasThermodynamicLimit

def contourCoexistenceBoundaryControlContext :
    PartitionZeroPhaseBoundaryContext
      PhysicalPartitionSize PhysicalPartitionDescription
      PhysicalPartitionControl PhysicalPartitionRegion :=
  { physicalLeeYangBoundaryContext with
    selectedControl := .complexCoexistenceActivity
    selectedRegion := .contourCoexistenceNeighborhood
    limitingDescription := .contourCoexistenceThermodynamicLimit }

def contourCoexistenceBoundaryControlModel :=
  contourCoexistenceBoundaryControlContext.modelAt
    .complexCoexistenceActivity .contourCoexistenceNeighborhood
      physicalFinitePartitionDescription
        .contourCoexistenceThermodynamicLimit

theorem
    partition_zeros_distinguish_finite_volumes_controls_accumulation_singularity_and_coexistence :
    physicalLeeYangBoundaryModel.selectedControl ≠
        contourCoexistenceBoundaryControlModel.selectedControl ∧
      physicalLeeYangBoundaryModel.selectedRegion ≠
          contourCoexistenceBoundaryControlModel.selectedRegion ∧
        physicalLeeYangBoundaryModel.limitingDescription ≠
            contourCoexistenceBoundaryControlModel.limitingDescription ∧
          physicalLeeYangBoundaryModel.phaseBoundaryAt
              .positiveActivityTransition ∧
            ¬physicalLeeYangBoundaryModel.finitePartitionZeroAt
                .latticeGasFiniteVolume .positiveActivityTransition ∧
              physicalLeeYangBoundaryModel.finitePartitionZeroAt
                  .latticeGasFiniteVolume .upperComplexFiniteZero ∧
                physicalLeeYangBoundaryModel.finitePartitionZeroAt
                    .latticeGasFiniteVolume .lowerComplexFiniteZero ∧
                  physicalPhaseBoundaryWithoutFiniteZerosModel.phaseBoundaryAt
                      .positiveActivityTransition ∧
                    ¬physicalPhaseBoundaryWithoutFiniteZerosModel.finitePartitionZeroAt
                        .latticeGasFiniteVolume .upperComplexFiniteZero ∧
                      physicalPartitionZerosWithoutSingularityModel.finitePartitionZeroAt
                          .latticeGasFiniteVolume .upperComplexFiniteZero ∧
                        ¬physicalPartitionZerosWithoutSingularityModel.singularAt
                            .latticeGasThermodynamicLimit
                              .positiveActivityTransition ∧
                          ¬physicalPartitionZerosWithoutSingularityModel.NonvacuousPartitionZeroPhaseBoundaryAt ∧
                            physicalLeeYangBoundaryContext.EstablishedPartitionZeroPhaseBoundaryAt
                                physicalLeeYangBoundaryModel ∧
                              contourCoexistenceBoundaryControlContext.EstablishedPartitionZeroPhaseBoundaryAt
                                  contourCoexistenceBoundaryControlModel := by
  have leeAccumulation :
      physicalLeeYangBoundaryModel.ZerosAccumulateAtSelectedControl := by
    refine ⟨⟨.leeYangActivityNeighborhood, trivial⟩, ?_⟩
    intro region contained
    cases region with
    | leeYangActivityNeighborhood =>
        exact
          ⟨⟨⟨.upperComplexFiniteZero, trivial, trivial⟩,
              ⟨.upperComplexFiniteZero, trivial, trivial⟩⟩,
            ⟨.latticeGasFiniteVolume, .upperComplexFiniteZero,
              trivial, trivial⟩⟩
    | leeYangAnalyticNeighborhood =>
        exact False.elim contained
    | contourCoexistenceNeighborhood =>
        exact False.elim contained
  have coexistenceAccumulation :
      contourCoexistenceBoundaryControlModel.ZerosAccumulateAtSelectedControl := by
    refine ⟨⟨.contourCoexistenceNeighborhood, trivial⟩, ?_⟩
    intro region contained
    cases region with
    | leeYangActivityNeighborhood =>
        exact False.elim contained
    | leeYangAnalyticNeighborhood =>
        exact False.elim contained
    | contourCoexistenceNeighborhood =>
        exact
          ⟨⟨⟨.upperComplexFiniteZero, trivial, trivial⟩,
              ⟨.upperComplexFiniteZero, trivial, trivial⟩⟩,
            ⟨.torusFiniteVolume, .upperComplexFiniteZero,
              trivial, trivial⟩⟩
  have leeEstablished :
      physicalLeeYangBoundaryContext.EstablishedPartitionZeroPhaseBoundaryAt
        physicalLeeYangBoundaryModel := by
    refine ⟨rfl, ⟨⟨.latticeGasFiniteVolume⟩,
      trivial, trivial, ?_, trivial, leeAccumulation, trivial⟩⟩
    intro size
    cases size <;> exact ⟨trivial, trivial⟩
  have coexistenceEstablished :
      contourCoexistenceBoundaryControlContext.EstablishedPartitionZeroPhaseBoundaryAt
        contourCoexistenceBoundaryControlModel := by
    refine ⟨rfl, ⟨⟨.torusFiniteVolume⟩,
      trivial, trivial, ?_, trivial, coexistenceAccumulation, trivial⟩⟩
    intro size
    cases size <;> exact ⟨trivial, trivial⟩
  simpa [physicalLeeYangBoundaryModel,
    contourCoexistenceBoundaryControlModel,
    physicalPhaseBoundaryWithoutFiniteZerosModel,
    physicalPartitionZerosWithoutSingularityModel,
    physicalLeeYangBoundaryContext,
    physicalPhaseBoundaryWithoutFiniteZerosContext,
    physicalPartitionZerosWithoutSingularityContext,
    contourCoexistenceBoundaryControlContext,
    PartitionZeroPhaseBoundaryCalculationModel.NonvacuousPartitionZeroPhaseBoundaryAt,
    modelAt, calculationModelAt] using
    ⟨leeEstablished, coexistenceEstablished⟩

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalPartitionZeroSource where
  | yangLee1952HardCoreGasAndFerromagneticCircle
  | biskupBorgsChayesKotecky2004LowTemperatureContours
deriving DecidableEq, Repr

inductive PhysicalPartitionZeroDerivation where
  | positiveCoefficientPolynomialAndFerromagneticCircle
  | assumptionCContourExpansionAndImportedZeroTheorem
deriving DecidableEq, Repr

inductive PhysicalPartitionSystem where
  | finiteHardCoreContinuumGas
  | ferromagneticLatticeGasIsing
  | oneDimensionalFerromagneticChain
  | twoDimensionalFerromagneticLattice
  | lowTemperaturePeriodicIsingTorus
  | symmetryBrokenPerturbedIsingTorus
  | threePhaseBlumeCapelTorus
deriving DecidableEq, Repr

inductive PhysicalPartitionRootRole where
  | positivePhysicalActivity
  | upperConjugateComplexRoot
  | lowerConjugateComplexRoot
  | twoPhaseInterferenceEquationPoint
  | threePhaseMultiplePoint
deriving DecidableEq, Repr

inductive PhysicalPartitionZeroGeometry where
  | positiveRealAxisExcludedAtFiniteVolume
  | ferromagneticUnitCircle
  | oneDimensionalUnitCircleArcGap
  | lowTemperatureTwoPhaseCoexistenceCurve
  | symmetryBrokenOffCircleCoexistenceRoots
  | blumeCapelBifurcatingZeroCurves
deriving DecidableEq, Repr

inductive PhysicalPartitionZeroScopeClaim where
  | positiveFiniteVolumeActivityZeroExcluded
  | finiteHardCorePolynomialHasPositiveCoefficients
  | zeroFreeComplexRegionGivesAnalyticThermodynamicLimit
  | ferromagneticCircleLocation
  | oneDimensionalUnitCircleGapWithoutTransition
  | twoDimensionalNonzeroZeroDensityAndMagnetizationJump
  | lowTemperatureAssumptionCContourControl
  | periodicTorusPhaseSumWithNonzeroRemainder
  | importedTwoPhaseZeroLocalization
  | stablePhaseMultiplicityMinusOneBound
  | symmetryConditionalExactUnitCircle
  | blumeCapelThreePhaseBifurcation
  | circleLocationAloneForcesPhaseTransition
  | antiferromagneticCircleConclusion
  | exactFiniteFieldTwoDimensionalIsingSolution
  | phaseSumAloneLocatesActualZeros
  | exponentialPrecisionAtMultiplePoints
  | exactCircleForSymmetryBrokenPerturbation
  | arbitraryBoundaryConditionsControlled
  | allTemperaturePottsZerosControlled
deriving DecidableEq, Repr

structure PhysicalSourcePartitionZeroReadout where
  source : PhysicalPartitionZeroSource
  derivation : PhysicalPartitionZeroDerivation
  model :
    PartitionZeroPhaseBoundaryCalculationModel
      PhysicalPartitionSize PhysicalPartitionDescription
        PhysicalPartitionControl PhysicalPartitionRegion
  selectedSystem : PhysicalPartitionSystem
  comparisonSystem : PhysicalPartitionSystem
  oneDimensionalSystem : PhysicalPartitionSystem
  twoDimensionalSystem : PhysicalPartitionSystem
  threePhaseSystem : PhysicalPartitionSystem
  selectedRoot : PhysicalPartitionRootRole
  comparisonRoot : PhysicalPartitionRootRole
  selectedGeometry : PhysicalPartitionZeroGeometry
  comparisonGeometry : PhysicalPartitionZeroGeometry
  spatialDimensionValue : Nat
  finiteVolumeValue : Nat
  largerFiniteVolumeValue : Nat
  maximumOccupationValue : Nat
  finitePolynomialCoefficients : List Real
  constantCoefficientValue : Real
  linearCoefficientValue : Real
  highestCoefficientValue : Real
  positivePhysicalActivityValue : Real
  positiveAnalyticActivityValue : Real
  finitePositivePartitionValue : Real
  upperRootRealValue : Real
  upperRootImaginaryValue : Real
  lowerRootRealValue : Real
  lowerRootImaginaryValue : Real
  largerVolumeUpperRootRealValue : Real
  largerVolumeUpperRootImaginaryValue : Real
  oneDimensionalRootImaginaryGapValue : Real
  normalizedTwoDimensionalRootDensityValue : Real
  gasDensityValue : Real
  liquidDensityValue : Real
  gasPressureValue : Real
  liquidPressureValue : Real
  spontaneousMagnetizationJumpValue : Real
  surfaceToVolumeRatioValue : Real
  ferromagneticInteractionValue : Real
  antiferromagneticInteractionValue : Real
  hardCoreDiameterValue : Real
  interactionRangeValue : Real
  potentialLowerBoundValue : Real
  torusSideLengthValue : Nat
  torusVolumeValue : Nat
  minimumTheoremBTorusSideLengthValue : Nat
  theoremBKappaValue : Real
  almostStablePhaseWidthValue : Real
  selectedAlmostStablePhaseSubsetCountValue : Nat
  includedAlmostStablePhaseCountValue : Nat
  firstGroundStateMultiplicityValue : Nat
  secondGroundStateMultiplicityValue : Nat
  contourSuppressionParameterValue : Real
  minimumContourSuppressionParameterValue : Real
  logarithmicDerivativeSeparationValue : Real
  minimumLogarithmicDerivativeSeparationValue : Real
  contourBoundarySizeValue : Nat
  contourWeightMagnitudeValue : Real
  peierlsSuppressionUpperBoundValue : Real
  finitePhaseWeightSuppressionExponentValue : Real
  finitePhaseWeightCorrectionValue : Real
  finitePhaseWeightCorrectionUpperBoundValue : Real
  firstGroundStateWeightMagnitudeValue : Real
  secondGroundStateWeightMagnitudeValue : Real
  firstFinitePhaseContributionValue : Real
  secondFinitePhaseContributionValue : Real
  phaseSumWithoutRemainderValue : Real
  phaseSumRemainderValue : Real
  phaseSumRemainderUpperBoundValue : Real
  phaseSumRemainderSuppressionExponentValue : Real
  partitionValueAtInterferenceEquationValue : Real
  phaseSumDerivativeErrorValue : Real
  phaseSumDerivativeErrorUpperBoundValue : Real
  argumentDifferenceInPiUnitsValue : Real
  oddInterferenceIndexValue : Nat
  coexistenceDistanceValue : Real
  inverseVolumeScaleValue : Real
  actualZeroEquationDisplacementValue : Real
  twoPhaseExponentialErrorBoundValue : Real
  multiplePointErrorBoundValue : Real
  selectedStablePhaseCountValue : Nat
  multiplePointStablePhaseCountValue : Nat
  twoPhaseZeroMultiplicityValue : Nat
  maximumMultiplePointZeroMultiplicityValue : Nat
  blumeCapelZeroCurveCountValue : Nat
  perturbedRootSquaredModulusValue : Real
  finiteHardCoreOccupancyRetained : Bool
  finitePolynomialCoefficientsPositive : Bool
  finitePhysicalPartitionZeroClaimed : Bool
  positiveRealControlOnlyPhysical : Bool
  complexConjugateRootPairRetained : Bool
  thermodynamicLimitRequired : Bool
  uniformComplexRootFreeRegionRequired : Bool
  rootFreeRegionUniformInVolume : Bool
  derivativeLimitInterchangeRequiresTheorem : Bool
  pressureContinuousAtCoexistence : Bool
  densityDiscontinuousAtCoexistence : Bool
  ferromagneticInteractionRequired : Bool
  antiferromagneticCircleConclusionClaimed : Bool
  isingLatticeGasDictionaryRetained : Bool
  unitCircleRootLocationRetained : Bool
  circleLocationAloneImpliesTransition : Bool
  oneDimensionalPositiveRootGapRetained : Bool
  oneDimensionalFiniteTemperatureTransitionClaimed : Bool
  twoDimensionalSpontaneousMagnetizationRetained : Bool
  finiteFieldTwoDimensionalSolutionEstablished : Bool
  finiteSpinSpaceRetained : Bool
  finiteInteractionRangeRetained : Bool
  translationInvariantInteractionRetained : Bool
  periodicTorusBoundaryRequired : Bool
  lowTemperatureRequired : Bool
  dimensionAtLeastTwoRequired : Bool
  holomorphicLocalWeightRetained : Bool
  groundStateWeightDerivativeBoundsRetained : Bool
  peierlsContourSuppressionRetained : Bool
  pairwiseLogDerivativeSeparationRetained : Bool
  multiplePointStrictConvexityRetained : Bool
  clusterExpansionConvergenceRetained : Bool
  finitePhaseWeightConvergenceRetained : Bool
  phaseSumDerivativeControlRetained : Bool
  selectedControlInAlmostStableSubsetDomain : Bool
  excludedPhaseClosureDisjoint : Bool
  allTorusSizesControlledClaimed : Bool
  allComplexControlsControlledClaimed : Bool
  importedPreviousZeroTheoremRequired : Bool
  phaseSumAloneLocatesActualZeros : Bool
  twoPhaseEqualMagnitudeRetained : Bool
  twoPhaseOddInterferenceRetained : Bool
  twoPhaseExponentialAccuracyRetained : Bool
  multiplePointSameExponentialAccuracyClaimed : Bool
  zeroMultiplicityStableCountMinusOneRetained : Bool
  exactCircleRequiresIsingSymmetry : Bool
  perturbedIsingExactCircleClaimed : Bool
  blumeCapelThreePhaseBifurcationRetained : Bool
  arbitraryBoundaryConditionsControlled : Bool
  allTemperaturePottsZerosControlled : Bool

noncomputable section

def physicalYangLee1952PartitionZeroReadout :
    PhysicalSourcePartitionZeroReadout where
  source := .yangLee1952HardCoreGasAndFerromagneticCircle
  derivation := .positiveCoefficientPolynomialAndFerromagneticCircle
  model := physicalLeeYangBoundaryModel
  selectedSystem := .finiteHardCoreContinuumGas
  comparisonSystem := .ferromagneticLatticeGasIsing
  oneDimensionalSystem := .oneDimensionalFerromagneticChain
  twoDimensionalSystem := .twoDimensionalFerromagneticLattice
  threePhaseSystem := .threePhaseBlumeCapelTorus
  selectedRoot := .upperConjugateComplexRoot
  comparisonRoot := .lowerConjugateComplexRoot
  selectedGeometry := .ferromagneticUnitCircle
  comparisonGeometry := .oneDimensionalUnitCircleArcGap
  spatialDimensionValue := 2
  finiteVolumeValue := 10
  largerFiniteVolumeValue := 100
  maximumOccupationValue := 10
  finitePolynomialCoefficients := [1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  constantCoefficientValue := 1
  linearCoefficientValue := 2
  highestCoefficientValue := 1
  positivePhysicalActivityValue := 1
  positiveAnalyticActivityValue := 1 / 2
  finitePositivePartitionValue := 12
  upperRootRealValue := 3 / 5
  upperRootImaginaryValue := 4 / 5
  lowerRootRealValue := 3 / 5
  lowerRootImaginaryValue := -(4 / 5)
  largerVolumeUpperRootRealValue := 24 / 25
  largerVolumeUpperRootImaginaryValue := 7 / 25
  oneDimensionalRootImaginaryGapValue := 1 / 5
  normalizedTwoDimensionalRootDensityValue := 1 / 2
  gasDensityValue := 1 / 4
  liquidDensityValue := 3 / 4
  gasPressureValue := 3 / 2
  liquidPressureValue := 3 / 2
  spontaneousMagnetizationJumpValue := 1
  surfaceToVolumeRatioValue := 1 / 10
  ferromagneticInteractionValue := 1
  antiferromagneticInteractionValue := -1
  hardCoreDiameterValue := 1
  interactionRangeValue := 2
  potentialLowerBoundValue := -1
  torusSideLengthValue := 10
  torusVolumeValue := 100
  minimumTheoremBTorusSideLengthValue := 0
  theoremBKappaValue := 0
  almostStablePhaseWidthValue := 0
  selectedAlmostStablePhaseSubsetCountValue := 0
  includedAlmostStablePhaseCountValue := 0
  firstGroundStateMultiplicityValue := 1
  secondGroundStateMultiplicityValue := 1
  contourSuppressionParameterValue := 16
  minimumContourSuppressionParameterValue := 16
  logarithmicDerivativeSeparationValue := 2
  minimumLogarithmicDerivativeSeparationValue := 1
  contourBoundarySizeValue := 2
  contourWeightMagnitudeValue := 1 / 10000
  peierlsSuppressionUpperBoundValue := 1 / 100
  finitePhaseWeightSuppressionExponentValue := 20
  finitePhaseWeightCorrectionValue := 1 / 10000
  finitePhaseWeightCorrectionUpperBoundValue := 1 / 100
  firstGroundStateWeightMagnitudeValue := 1
  secondGroundStateWeightMagnitudeValue := 1
  firstFinitePhaseContributionValue := 1
  secondFinitePhaseContributionValue := -1
  phaseSumWithoutRemainderValue := 0
  phaseSumRemainderValue := 1 / 10000
  phaseSumRemainderUpperBoundValue := 1 / 100
  phaseSumRemainderSuppressionExponentValue := 10
  partitionValueAtInterferenceEquationValue := 1 / 10000
  phaseSumDerivativeErrorValue := 1 / 10000
  phaseSumDerivativeErrorUpperBoundValue := 1 / 100
  argumentDifferenceInPiUnitsValue := 1 / 100
  oddInterferenceIndexValue := 1
  coexistenceDistanceValue := 1 / 100
  inverseVolumeScaleValue := 1 / 100
  actualZeroEquationDisplacementValue := 1 / 10000
  twoPhaseExponentialErrorBoundValue := 1 / 1000
  multiplePointErrorBoundValue := 1 / 100
  selectedStablePhaseCountValue := 2
  multiplePointStablePhaseCountValue := 3
  twoPhaseZeroMultiplicityValue := 1
  maximumMultiplePointZeroMultiplicityValue := 2
  blumeCapelZeroCurveCountValue := 2
  perturbedRootSquaredModulusValue := 101 / 100
  finiteHardCoreOccupancyRetained := true
  finitePolynomialCoefficientsPositive := true
  finitePhysicalPartitionZeroClaimed := false
  positiveRealControlOnlyPhysical := true
  complexConjugateRootPairRetained := true
  thermodynamicLimitRequired := true
  uniformComplexRootFreeRegionRequired := true
  rootFreeRegionUniformInVolume := true
  derivativeLimitInterchangeRequiresTheorem := true
  pressureContinuousAtCoexistence := true
  densityDiscontinuousAtCoexistence := true
  ferromagneticInteractionRequired := true
  antiferromagneticCircleConclusionClaimed := false
  isingLatticeGasDictionaryRetained := true
  unitCircleRootLocationRetained := true
  circleLocationAloneImpliesTransition := false
  oneDimensionalPositiveRootGapRetained := true
  oneDimensionalFiniteTemperatureTransitionClaimed := false
  twoDimensionalSpontaneousMagnetizationRetained := true
  finiteFieldTwoDimensionalSolutionEstablished := false
  finiteSpinSpaceRetained := false
  finiteInteractionRangeRetained := false
  translationInvariantInteractionRetained := false
  periodicTorusBoundaryRequired := false
  lowTemperatureRequired := false
  dimensionAtLeastTwoRequired := false
  holomorphicLocalWeightRetained := false
  groundStateWeightDerivativeBoundsRetained := false
  peierlsContourSuppressionRetained := false
  pairwiseLogDerivativeSeparationRetained := false
  multiplePointStrictConvexityRetained := false
  clusterExpansionConvergenceRetained := false
  finitePhaseWeightConvergenceRetained := false
  phaseSumDerivativeControlRetained := false
  selectedControlInAlmostStableSubsetDomain := false
  excludedPhaseClosureDisjoint := false
  allTorusSizesControlledClaimed := false
  allComplexControlsControlledClaimed := false
  importedPreviousZeroTheoremRequired := false
  phaseSumAloneLocatesActualZeros := false
  twoPhaseEqualMagnitudeRetained := false
  twoPhaseOddInterferenceRetained := false
  twoPhaseExponentialAccuracyRetained := false
  multiplePointSameExponentialAccuracyClaimed := false
  zeroMultiplicityStableCountMinusOneRetained := false
  exactCircleRequiresIsingSymmetry := false
  perturbedIsingExactCircleClaimed := false
  blumeCapelThreePhaseBifurcationRetained := false
  arbitraryBoundaryConditionsControlled := false
  allTemperaturePottsZerosControlled := false

def physicalBBCKK2004ContourPartitionZeroReadout :
    PhysicalSourcePartitionZeroReadout :=
  { physicalYangLee1952PartitionZeroReadout with
      source := .biskupBorgsChayesKotecky2004LowTemperatureContours
      derivation := .assumptionCContourExpansionAndImportedZeroTheorem
      model := contourCoexistenceBoundaryControlModel
      selectedSystem := .lowTemperaturePeriodicIsingTorus
      comparisonSystem := .symmetryBrokenPerturbedIsingTorus
      selectedRoot := .twoPhaseInterferenceEquationPoint
      comparisonRoot := .threePhaseMultiplePoint
      selectedGeometry := .lowTemperatureTwoPhaseCoexistenceCurve
      comparisonGeometry := .blumeCapelBifurcatingZeroCurves
      minimumTheoremBTorusSideLengthValue := 5
      theoremBKappaValue := 4
      almostStablePhaseWidthValue := 2 / 5
      selectedAlmostStablePhaseSubsetCountValue := 2
      includedAlmostStablePhaseCountValue := 2
      finiteSpinSpaceRetained := true
      finiteInteractionRangeRetained := true
      translationInvariantInteractionRetained := true
      periodicTorusBoundaryRequired := true
      lowTemperatureRequired := true
      dimensionAtLeastTwoRequired := true
      holomorphicLocalWeightRetained := true
      groundStateWeightDerivativeBoundsRetained := true
      peierlsContourSuppressionRetained := true
      pairwiseLogDerivativeSeparationRetained := true
      multiplePointStrictConvexityRetained := true
      clusterExpansionConvergenceRetained := true
      finitePhaseWeightConvergenceRetained := true
      phaseSumDerivativeControlRetained := true
      selectedControlInAlmostStableSubsetDomain := true
      excludedPhaseClosureDisjoint := true
      importedPreviousZeroTheoremRequired := true
      twoPhaseEqualMagnitudeRetained := true
      twoPhaseOddInterferenceRetained := true
      twoPhaseExponentialAccuracyRetained := true
      zeroMultiplicityStableCountMinusOneRetained := true
      exactCircleRequiresIsingSymmetry := true
      blumeCapelThreePhaseBifurcationRetained := true }

def UniformFinitePartitionZeroFreeAt
    (model :
      PartitionZeroPhaseBoundaryCalculationModel
        PhysicalPartitionSize PhysicalPartitionDescription
          PhysicalPartitionControl PhysicalPartitionRegion)
    (region : PhysicalPartitionRegion) : Prop :=
  ∀ size control,
    model.contains region control → ¬model.finitePartitionZeroAt size control

def PhysicalYangLeePositiveFinitePolynomialAt
    (readout : PhysicalSourcePartitionZeroReadout) : Prop :=
  readout.model.NonvacuousPartitionZeroPhaseBoundaryAt ∧
    readout.source = .yangLee1952HardCoreGasAndFerromagneticCircle ∧
      readout.derivation = .positiveCoefficientPolynomialAndFerromagneticCircle ∧
        readout.selectedSystem = .finiteHardCoreContinuumGas ∧
          0 < readout.hardCoreDiameterValue ∧
            readout.hardCoreDiameterValue < readout.interactionRangeValue ∧
              readout.potentialLowerBoundValue < 0 ∧
                0 < readout.maximumOccupationValue ∧
                  readout.maximumOccupationValue = readout.finiteVolumeValue ∧
                    readout.finitePolynomialCoefficients.length =
                        readout.maximumOccupationValue + 1 ∧
                      (∀ coefficient ∈ readout.finitePolynomialCoefficients,
                        0 < coefficient) ∧
                        readout.finitePolynomialCoefficients[0]? =
                            some readout.constantCoefficientValue ∧
                          readout.finitePolynomialCoefficients[1]? =
                              some readout.linearCoefficientValue ∧
                            readout.finitePolynomialCoefficients[readout.maximumOccupationValue]? =
                                  some readout.highestCoefficientValue ∧
                              0 < readout.constantCoefficientValue ∧
                                0 < readout.linearCoefficientValue ∧
                                  0 < readout.highestCoefficientValue ∧
                                    0 < readout.positivePhysicalActivityValue ∧
                                      readout.finitePositivePartitionValue =
                                          (readout.finitePolynomialCoefficients.zipIdx.map
                                            fun coefficient =>
                                              coefficient.1 *
                                                readout.positivePhysicalActivityValue ^
                                                  coefficient.2).sum ∧
                                        0 < readout.finitePositivePartitionValue ∧
                                          readout.model.physicalControl
                                              .positiveActivityTransition ∧
                                            ¬readout.model.physicalControl
                                                .upperComplexFiniteZero ∧
                                              ¬readout.model.finitePartitionZeroAt
                                                  .latticeGasFiniteVolume
                                                    .positiveActivityTransition ∧
                                                readout.model.finitePartitionZeroAt
                                                    .latticeGasFiniteVolume
                                                      .upperComplexFiniteZero ∧
                                                  readout.model.finitePartitionZeroAt
                                                      .latticeGasFiniteVolume
                                                        .lowerComplexFiniteZero ∧
                                                    readout.finiteHardCoreOccupancyRetained =
                                                        true ∧
                                                      readout.finitePolynomialCoefficientsPositive =
                                                          true ∧
                                                        readout.finitePhysicalPartitionZeroClaimed =
                                                            false ∧
                                                          readout.positiveRealControlOnlyPhysical =
                                                            true

def PhysicalYangLeeFerromagneticCircleAndPinchingAt
    (readout : PhysicalSourcePartitionZeroReadout) : Prop :=
  PhysicalYangLeePositiveFinitePolynomialAt readout ∧
    readout.comparisonSystem = .ferromagneticLatticeGasIsing ∧
      readout.selectedRoot = .upperConjugateComplexRoot ∧
        readout.comparisonRoot = .lowerConjugateComplexRoot ∧
          readout.selectedGeometry = .ferromagneticUnitCircle ∧
            0 < readout.ferromagneticInteractionValue ∧
              readout.antiferromagneticInteractionValue < 0 ∧
                readout.upperRootRealValue = readout.lowerRootRealValue ∧
                  readout.upperRootImaginaryValue =
                      -readout.lowerRootImaginaryValue ∧
                    0 < readout.upperRootImaginaryValue ∧
                      readout.upperRootRealValue ^ 2 +
                          readout.upperRootImaginaryValue ^ 2 = 1 ∧
                        readout.lowerRootRealValue ^ 2 +
                            readout.lowerRootImaginaryValue ^ 2 = 1 ∧
                          readout.largerVolumeUpperRootRealValue ^ 2 +
                              readout.largerVolumeUpperRootImaginaryValue ^ 2 = 1 ∧
                            0 < readout.largerVolumeUpperRootImaginaryValue ∧
                              readout.largerVolumeUpperRootImaginaryValue <
                                  readout.upperRootImaginaryValue ∧
                                readout.finiteVolumeValue <
                                    readout.largerFiniteVolumeValue ∧
                                  readout.complexConjugateRootPairRetained = true ∧
                                    readout.ferromagneticInteractionRequired = true ∧
                                      readout.antiferromagneticCircleConclusionClaimed =
                                          false ∧
                                        readout.isingLatticeGasDictionaryRetained =
                                            true ∧
                                          readout.unitCircleRootLocationRetained =
                                              true ∧
                                            readout.circleLocationAloneImpliesTransition =
                                              false

def PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
    (readout : PhysicalSourcePartitionZeroReadout) : Prop :=
  PhysicalYangLeeFerromagneticCircleAndPinchingAt readout ∧
    readout.oneDimensionalSystem = .oneDimensionalFerromagneticChain ∧
      readout.twoDimensionalSystem = .twoDimensionalFerromagneticLattice ∧
        readout.comparisonGeometry = .oneDimensionalUnitCircleArcGap ∧
          0 < readout.positiveAnalyticActivityValue ∧
            readout.positiveAnalyticActivityValue <
                readout.positivePhysicalActivityValue ∧
              readout.model.physicalControl .positiveActivityAnalytic ∧
                ¬readout.model.finitePartitionZeroAt
                    .latticeGasFiniteVolume .positiveActivityAnalytic ∧
                  ¬readout.model.phaseBoundaryAt .positiveActivityAnalytic ∧
                    readout.model.contains .leeYangAnalyticNeighborhood
                        .positiveActivityAnalytic ∧
                      ¬readout.model.contains .leeYangAnalyticNeighborhood
                          .upperComplexFiniteZero ∧
                        UniformFinitePartitionZeroFreeAt readout.model
                            .leeYangAnalyticNeighborhood ∧
                          0 < readout.oneDimensionalRootImaginaryGapValue ∧
                            readout.oneDimensionalRootImaginaryGapValue <
                                readout.upperRootImaginaryValue ∧
                              0 < readout.normalizedTwoDimensionalRootDensityValue ∧
                                readout.gasDensityValue < readout.liquidDensityValue ∧
                                  readout.liquidDensityValue - readout.gasDensityValue =
                                      readout.normalizedTwoDimensionalRootDensityValue ∧
                                    readout.spontaneousMagnetizationJumpValue =
                                        2 * readout.normalizedTwoDimensionalRootDensityValue ∧
                                      readout.gasPressureValue =
                                          readout.liquidPressureValue ∧
                                        0 < readout.surfaceToVolumeRatioValue ∧
                                          readout.thermodynamicLimitRequired =
                                              true ∧
                                            readout.uniformComplexRootFreeRegionRequired =
                                                true ∧
                                              readout.rootFreeRegionUniformInVolume =
                                                  true ∧
                                                readout.derivativeLimitInterchangeRequiresTheorem =
                                                    true ∧
                                                  readout.pressureContinuousAtCoexistence =
                                                      true ∧
                                                    readout.densityDiscontinuousAtCoexistence =
                                                        true ∧
                                                      readout.oneDimensionalPositiveRootGapRetained =
                                                          true ∧
                                                        readout.oneDimensionalFiniteTemperatureTransitionClaimed =
                                                            false ∧
                                                          readout.twoDimensionalSpontaneousMagnetizationRetained =
                                                              true ∧
                                                            readout.finiteFieldTwoDimensionalSolutionEstablished =
                                                              false

def PhysicalBBCKKAssumptionCContourControlAt
    (readout : PhysicalSourcePartitionZeroReadout) : Prop :=
  readout.model.NonvacuousPartitionZeroPhaseBoundaryAt ∧
    readout.source = .biskupBorgsChayesKotecky2004LowTemperatureContours ∧
      readout.derivation = .assumptionCContourExpansionAndImportedZeroTheorem ∧
        readout.selectedSystem = .lowTemperaturePeriodicIsingTorus ∧
          2 ≤ readout.spatialDimensionValue ∧
            0 < readout.torusSideLengthValue ∧
              readout.torusVolumeValue =
                  readout.torusSideLengthValue ^ readout.spatialDimensionValue ∧
                0 < readout.minimumContourSuppressionParameterValue ∧
                  readout.minimumContourSuppressionParameterValue ≤
                      readout.contourSuppressionParameterValue ∧
                    0 < readout.minimumLogarithmicDerivativeSeparationValue ∧
                      readout.minimumLogarithmicDerivativeSeparationValue ≤
                          readout.logarithmicDerivativeSeparationValue ∧
                        0 < readout.contourBoundarySizeValue ∧
                          0 < readout.contourWeightMagnitudeValue ∧
                            readout.contourWeightMagnitudeValue ≤
                                readout.peierlsSuppressionUpperBoundValue ∧
                              0 < readout.firstGroundStateMultiplicityValue ∧
                                0 < readout.secondGroundStateMultiplicityValue ∧
                                  readout.model.physicalControl
                                      .complexCoexistenceActivity ∧
                                    ¬readout.model.physicalControl
                                        .upperComplexFiniteZero ∧
                                      ¬readout.model.finitePartitionZeroAt
                                          .torusFiniteVolume
                                            .complexCoexistenceActivity ∧
                                        readout.model.finitePartitionZeroAt
                                            .torusFiniteVolume
                                              .upperComplexFiniteZero ∧
                                          readout.finiteSpinSpaceRetained = true ∧
                                            readout.finiteInteractionRangeRetained =
                                                true ∧
                                              readout.translationInvariantInteractionRetained =
                                                  true ∧
                                                readout.periodicTorusBoundaryRequired =
                                                    true ∧
                                                  readout.lowTemperatureRequired =
                                                      true ∧
                                                    readout.dimensionAtLeastTwoRequired =
                                                        true ∧
                                                      readout.holomorphicLocalWeightRetained =
                                                          true ∧
                                                        readout.groundStateWeightDerivativeBoundsRetained =
                                                            true ∧
                                                          readout.peierlsContourSuppressionRetained =
                                                              true ∧
                                                            readout.pairwiseLogDerivativeSeparationRetained =
                                                                true ∧
                                                              readout.multiplePointStrictConvexityRetained =
                                                                  true ∧
                                                                readout.clusterExpansionConvergenceRetained =
                                                                  true

def PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
    (readout : PhysicalSourcePartitionZeroReadout) : Prop :=
  PhysicalBBCKKAssumptionCContourControlAt readout ∧
    0 < readout.minimumTheoremBTorusSideLengthValue ∧
      readout.minimumTheoremBTorusSideLengthValue ≤
          readout.torusSideLengthValue ∧
        readout.theoremBKappaValue =
            readout.contourSuppressionParameterValue / 4 ∧
          0 < readout.almostStablePhaseWidthValue ∧
            readout.almostStablePhaseWidthValue *
                (readout.torusSideLengthValue : Real) =
              readout.theoremBKappaValue ∧
              0 < readout.selectedAlmostStablePhaseSubsetCountValue ∧
                readout.selectedAlmostStablePhaseSubsetCountValue =
                    readout.selectedStablePhaseCountValue ∧
                  readout.includedAlmostStablePhaseCountValue =
                      readout.selectedAlmostStablePhaseSubsetCountValue ∧
                    readout.selectedControlInAlmostStableSubsetDomain = true ∧
                      readout.excludedPhaseClosureDisjoint = true ∧
                        readout.allTorusSizesControlledClaimed = false ∧
                          readout.allComplexControlsControlledClaimed = false ∧
                            0 < readout.firstGroundStateWeightMagnitudeValue ∧
                              readout.firstGroundStateWeightMagnitudeValue =
                                  readout.secondGroundStateWeightMagnitudeValue ∧
                                0 < readout.finitePhaseWeightCorrectionValue ∧
                                  readout.finitePhaseWeightSuppressionExponentValue =
                                      readout.contourSuppressionParameterValue *
                                        (readout.torusSideLengthValue : Real) / 8 ∧
                                    readout.finitePhaseWeightCorrectionValue ≤
                                        readout.finitePhaseWeightCorrectionUpperBoundValue ∧
                                      readout.phaseSumRemainderSuppressionExponentValue =
                                          readout.contourSuppressionParameterValue *
                                            (readout.torusSideLengthValue : Real) / 16 ∧
                                        readout.phaseSumRemainderSuppressionExponentValue <
                                            readout.finitePhaseWeightSuppressionExponentValue ∧
                                          readout.phaseSumWithoutRemainderValue =
                                              readout.firstFinitePhaseContributionValue +
                                                readout.secondFinitePhaseContributionValue ∧
                                            readout.phaseSumWithoutRemainderValue = 0 ∧
                                              0 < readout.phaseSumRemainderValue ∧
                                                readout.phaseSumRemainderValue ≤
                                                    readout.phaseSumRemainderUpperBoundValue ∧
                                                  readout.partitionValueAtInterferenceEquationValue =
                                                      readout.phaseSumWithoutRemainderValue +
                                                        readout.phaseSumRemainderValue ∧
                                                    readout.partitionValueAtInterferenceEquationValue ≠ 0 ∧
                                                      0 < readout.phaseSumDerivativeErrorValue ∧
                                                        readout.phaseSumDerivativeErrorValue ≤
                                                            readout.phaseSumDerivativeErrorUpperBoundValue ∧
                                                          readout.finitePhaseWeightConvergenceRetained =
                                                              true ∧
                                                            readout.phaseSumDerivativeControlRetained =
                                                                true ∧
                                                              readout.importedPreviousZeroTheoremRequired =
                                                                  true ∧
                                                                readout.phaseSumAloneLocatesActualZeros = false

def PhysicalBBCKKTwoPhaseInterferenceAndZeroLocalizationAt
    (readout : PhysicalSourcePartitionZeroReadout) : Prop :=
  PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt readout ∧
    readout.selectedRoot = .twoPhaseInterferenceEquationPoint ∧
      readout.selectedGeometry = .lowTemperatureTwoPhaseCoexistenceCurve ∧
        readout.selectedStablePhaseCountValue = 2 ∧
          readout.twoPhaseZeroMultiplicityValue = 1 ∧
            readout.firstGroundStateWeightMagnitudeValue =
                readout.secondGroundStateWeightMagnitudeValue ∧
              (readout.torusVolumeValue : Real) *
                  readout.argumentDifferenceInPiUnitsValue =
                    (readout.oddInterferenceIndexValue : Real) ∧
                readout.oddInterferenceIndexValue % 2 = 1 ∧
                  0 < readout.inverseVolumeScaleValue ∧
                    readout.inverseVolumeScaleValue *
                        (readout.torusVolumeValue : Real) = 1 ∧
                      0 < readout.coexistenceDistanceValue ∧
                        readout.coexistenceDistanceValue ≤
                            readout.inverseVolumeScaleValue ∧
                          0 < readout.actualZeroEquationDisplacementValue ∧
                            readout.actualZeroEquationDisplacementValue ≤
                                readout.twoPhaseExponentialErrorBoundValue ∧
                              readout.twoPhaseExponentialErrorBoundValue <
                                  readout.inverseVolumeScaleValue ∧
                                readout.twoPhaseEqualMagnitudeRetained = true ∧
                                  readout.twoPhaseOddInterferenceRetained =
                                      true ∧
                                    readout.twoPhaseExponentialAccuracyRetained =
                                      true

def PhysicalBBCKKMultiplePointSymmetryAndScopeAt
    (readout : PhysicalSourcePartitionZeroReadout) : Prop :=
  PhysicalBBCKKTwoPhaseInterferenceAndZeroLocalizationAt readout ∧
    readout.comparisonSystem = .symmetryBrokenPerturbedIsingTorus ∧
      readout.threePhaseSystem = .threePhaseBlumeCapelTorus ∧
        readout.comparisonRoot = .threePhaseMultiplePoint ∧
          readout.comparisonGeometry = .blumeCapelBifurcatingZeroCurves ∧
            readout.multiplePointStablePhaseCountValue = 3 ∧
              readout.maximumMultiplePointZeroMultiplicityValue + 1 =
                  readout.multiplePointStablePhaseCountValue ∧
                readout.blumeCapelZeroCurveCountValue + 1 =
                    readout.multiplePointStablePhaseCountValue ∧
                  readout.twoPhaseExponentialErrorBoundValue <
                      readout.multiplePointErrorBoundValue ∧
                    readout.perturbedRootSquaredModulusValue ≠ 1 ∧
                      readout.multiplePointSameExponentialAccuracyClaimed =
                          false ∧
                        readout.zeroMultiplicityStableCountMinusOneRetained =
                            true ∧
                          readout.exactCircleRequiresIsingSymmetry = true ∧
                            readout.perturbedIsingExactCircleClaimed = false ∧
                              readout.blumeCapelThreePhaseBifurcationRetained =
                                  true ∧
                                readout.arbitraryBoundaryConditionsControlled =
                                    false ∧
                                  readout.allTemperaturePottsZerosControlled =
                                    false

def physicalYangLeePositiveCoefficientErasedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      constantCoefficientValue := 0 }

def physicalYangLeeFinitePhysicalRootClaimedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      finitePhysicalPartitionZeroClaimed := true }

def physicalYangLeeComplexRootDeclaredPhysicalControl :=
  { physicalYangLee1952PartitionZeroReadout with
      positiveRealControlOnlyPhysical := false }

def physicalYangLeeConjugateRootCollapsedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      lowerRootImaginaryValue := 4 / 5 }

def physicalYangLeeUnitCircleErasedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      upperRootRealValue := 1 / 2 }

def physicalYangLeeLargerVolumeRootDoesNotApproachControl :=
  { physicalYangLee1952PartitionZeroReadout with
      largerVolumeUpperRootImaginaryValue := 9 / 10 }

def physicalYangLeeFerromagneticSignErasedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      ferromagneticInteractionValue := -1 }

def physicalYangLeeAntiferromagneticCircleClaimedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      antiferromagneticCircleConclusionClaimed := true }

def physicalYangLeeCircleAloneImpliesTransitionControl :=
  { physicalYangLee1952PartitionZeroReadout with
      circleLocationAloneImpliesTransition := true }

def physicalYangLeeOneDimensionalGapErasedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      oneDimensionalRootImaginaryGapValue := 0 }

def physicalYangLeeOneDimensionalTransitionClaimedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      oneDimensionalFiniteTemperatureTransitionClaimed := true }

def physicalYangLeeTwoDimensionalRootDensityErasedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      normalizedTwoDimensionalRootDensityValue := 0 }

def physicalYangLeeDiscontinuousPressureClaimedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      liquidPressureValue := 2 }

def physicalYangLeeAnalyticSegmentAtTransitionCollapsedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      positiveAnalyticActivityValue := 1 }

def physicalYangLeeDerivativeLimitExchangeUncontrolledControl :=
  { physicalYangLee1952PartitionZeroReadout with
      derivativeLimitInterchangeRequiresTheorem := false }

def physicalYangLeeFullFiniteFieldSolutionClaimedControl :=
  { physicalYangLee1952PartitionZeroReadout with
      finiteFieldTwoDimensionalSolutionEstablished := true }

def physicalBBCKKDimensionOneClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      spatialDimensionValue := 1 }

def physicalBBCKKNonperiodicBoundaryClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      periodicTorusBoundaryRequired := false }

def physicalBBCKKHighTemperatureClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      contourSuppressionParameterValue := 4 }

def physicalBBCKKHolomorphicWeightErasedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      holomorphicLocalWeightRetained := false }

def physicalBBCKKPeierlsSuppressionErasedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      contourWeightMagnitudeValue := 1 / 10 }

def physicalBBCKKPairwiseNondegeneracyErasedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      logarithmicDerivativeSeparationValue := 1 / 2 }

def physicalBBCKKMultiplePointConvexityErasedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      multiplePointStrictConvexityRetained := false }

def physicalBBCKKBelowTheoremBMinimumSizeControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      minimumTheoremBTorusSideLengthValue := 11 }

def physicalBBCKKAlmostStableWidthCollapsedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      almostStablePhaseWidthValue := 0 }

def physicalBBCKKAlmostStablePhaseSubsetCollapsedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      includedAlmostStablePhaseCountValue := 1 }

def physicalBBCKKAlmostStableDomainErasedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      selectedControlInAlmostStableSubsetDomain := false }

def physicalBBCKKExcludedPhaseClosureClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      excludedPhaseClosureDisjoint := false }

def physicalBBCKKAllTorusSizesControlledClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      allTorusSizesControlledClaimed := true }

def physicalBBCKKAllComplexControlsControlledClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      allComplexControlsControlledClaimed := true }

def physicalBBCKKImportedPreviousTheoremErasedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      importedPreviousZeroTheoremRequired := false }

def physicalBBCKKPhaseSumRemainderErasedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      phaseSumRemainderValue := 0 }

def physicalBBCKKFiniteWeightExponentCollapsedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      finitePhaseWeightSuppressionExponentValue := 10 }

def physicalBBCKKRemainderExponentCollapsedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      phaseSumRemainderSuppressionExponentValue := 20 }

def physicalBBCKKPhaseSumAloneLocatesZerosClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      phaseSumAloneLocatesActualZeros := true }

def physicalBBCKKPhaseSumDerivativeControlErasedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      phaseSumDerivativeControlRetained := false }

def physicalBBCKKEvenInterferenceClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      oddInterferenceIndexValue := 2 }

def physicalBBCKKInverseVolumeScaleCollapsedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      inverseVolumeScaleValue := 1 / 10 }

def physicalBBCKKTwoPhaseExponentialErrorErasedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      actualZeroEquationDisplacementValue := 1 / 10 }

def physicalBBCKKMultiplicityStableCountClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      maximumMultiplePointZeroMultiplicityValue := 3 }

def physicalBBCKKMultiplePointExponentialPrecisionClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      multiplePointSameExponentialAccuracyClaimed := true }

def physicalBBCKKPerturbedExactCircleClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      perturbedIsingExactCircleClaimed := true }

def physicalBBCKKBlumeCapelZeroCurveCollapsedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      blumeCapelZeroCurveCountValue := 1 }

def physicalBBCKKArbitraryBoundaryClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      arbitraryBoundaryConditionsControlled := true }

def physicalBBCKKAllTemperaturePottsClaimedControl :=
  { physicalBBCKK2004ContourPartitionZeroReadout with
      allTemperaturePottsZerosControlled := true }

def physicalPartitionZeroPossibility :
    PossibilityStatusContext
      PhysicalPartitionZeroScopeClaim PhysicalPartitionZeroSource where
  consideredPossibleAt claim source :=
    match claim, source with
    | .circleLocationAloneForcesPhaseTransition,
        .yangLee1952HardCoreGasAndFerromagneticCircle => True
    | .antiferromagneticCircleConclusion,
        .yangLee1952HardCoreGasAndFerromagneticCircle => True
    | .exactFiniteFieldTwoDimensionalIsingSolution,
        .yangLee1952HardCoreGasAndFerromagneticCircle => True
    | .phaseSumAloneLocatesActualZeros,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | .exponentialPrecisionAtMultiplePoints,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | .exactCircleForSymmetryBrokenPerturbation,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | .arbitraryBoundaryConditionsControlled,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | .allTemperaturePottsZerosControlled,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | _, _ => False

def physicalPartitionZeroEstablishment :
    EstablishmentStatusContext
      PhysicalPartitionZeroScopeClaim PhysicalPartitionZeroSource where
  establishedAt claim source :=
    match claim, source with
    | .positiveFiniteVolumeActivityZeroExcluded,
        .yangLee1952HardCoreGasAndFerromagneticCircle => True
    | .finiteHardCorePolynomialHasPositiveCoefficients,
        .yangLee1952HardCoreGasAndFerromagneticCircle => True
    | .zeroFreeComplexRegionGivesAnalyticThermodynamicLimit,
        .yangLee1952HardCoreGasAndFerromagneticCircle => True
    | .ferromagneticCircleLocation,
        .yangLee1952HardCoreGasAndFerromagneticCircle => True
    | .oneDimensionalUnitCircleGapWithoutTransition,
        .yangLee1952HardCoreGasAndFerromagneticCircle => True
    | .twoDimensionalNonzeroZeroDensityAndMagnetizationJump,
        .yangLee1952HardCoreGasAndFerromagneticCircle => True
    | .lowTemperatureAssumptionCContourControl,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | .periodicTorusPhaseSumWithNonzeroRemainder,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | .importedTwoPhaseZeroLocalization,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | .stablePhaseMultiplicityMinusOneBound,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | .symmetryConditionalExactUnitCircle,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | .blumeCapelThreePhaseBifurcation,
        .biskupBorgsChayesKotecky2004LowTemperatureContours => True
    | _, _ => False

theorem physical_yang_lee_analytic_region_is_uniformly_zero_free :
    UniformFinitePartitionZeroFreeAt
      physicalLeeYangBoundaryModel .leeYangAnalyticNeighborhood := by
  intro size control contained zero
  cases size <;> cases control <;>
    simp [physicalLeeYangBoundaryModel, physicalLeeYangBoundaryContext,
      modelAt, calculationModelAt] at contained zero

theorem physical_yang_lee_positive_finite_polynomial_is_nonvacuous :
    PhysicalYangLeePositiveFinitePolynomialAt
        physicalYangLee1952PartitionZeroReadout ∧
      physicalYangLee1952PartitionZeroReadout.finitePositivePartitionValue =
        12 := by
  obtain ⟨_controls, _regions, _limits, _boundary, _positiveZeroExcluded,
      _upperRoot, _lowerRoot, _boundaryWithoutZeros, _noUpperRoot,
      _zeroWithoutSingularity, _noSingularity, _noBoundary,
      leeEstablished, _contourEstablished⟩ :=
    partition_zeros_distinguish_finite_volumes_controls_accumulation_singularity_and_coexistence
  refine ⟨⟨leeEstablished.2, ?_⟩, ?_⟩
  · norm_num [physicalYangLee1952PartitionZeroReadout,
      physicalLeeYangBoundaryModel, physicalLeeYangBoundaryContext,
      modelAt, calculationModelAt]
  · norm_num [physicalYangLee1952PartitionZeroReadout]

theorem
    physical_yang_lee_ferromagnetic_circle_and_conjugate_pinching_are_nonvacuous :
    PhysicalYangLeeFerromagneticCircleAndPinchingAt
        physicalYangLee1952PartitionZeroReadout ∧
      physicalYangLee1952PartitionZeroReadout.upperRootImaginaryValue =
        (4 / 5 : Real) := by
  refine
    ⟨⟨physical_yang_lee_positive_finite_polynomial_is_nonvacuous.1, ?_⟩,
      ?_⟩
  · norm_num [physicalYangLee1952PartitionZeroReadout,
      physicalLeeYangBoundaryModel, physicalLeeYangBoundaryContext,
      modelAt, calculationModelAt]
    rfl
  · norm_num [physicalYangLee1952PartitionZeroReadout]

theorem
    physical_yang_lee_dimensional_density_and_analyticity_are_nonvacuous :
    PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
        physicalYangLee1952PartitionZeroReadout ∧
      physicalYangLee1952PartitionZeroReadout.normalizedTwoDimensionalRootDensityValue =
        (1 / 2 : Real) := by
  refine
    ⟨⟨physical_yang_lee_ferromagnetic_circle_and_conjugate_pinching_are_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalYangLee1952PartitionZeroReadout,
      physicalLeeYangBoundaryModel, physicalLeeYangBoundaryContext,
      modelAt, calculationModelAt]
    exact ⟨physical_yang_lee_analytic_region_is_uniformly_zero_free, rfl⟩
  · norm_num [physicalYangLee1952PartitionZeroReadout]

theorem physical_bbckk_assumption_c_contour_control_is_nonvacuous :
    PhysicalBBCKKAssumptionCContourControlAt
        physicalBBCKK2004ContourPartitionZeroReadout ∧
      physicalBBCKK2004ContourPartitionZeroReadout.torusVolumeValue = 100 := by
  obtain ⟨_controls, _regions, _limits, _boundary, _positiveZeroExcluded,
      _upperRoot, _lowerRoot, _boundaryWithoutZeros, _noUpperRoot,
      _zeroWithoutSingularity, _noSingularity, _noBoundary,
      _leeEstablished, contourEstablished⟩ :=
    partition_zeros_distinguish_finite_volumes_controls_accumulation_singularity_and_coexistence
  refine ⟨⟨contourEstablished.2, ?_⟩, ?_⟩
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout,
      contourCoexistenceBoundaryControlModel,
      contourCoexistenceBoundaryControlContext,
      physicalLeeYangBoundaryContext, modelAt, calculationModelAt]
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]

theorem
    physical_bbckk_periodic_phase_sum_and_imported_theorem_are_nonvacuous :
    PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
        physicalBBCKK2004ContourPartitionZeroReadout ∧
      physicalBBCKK2004ContourPartitionZeroReadout.phaseSumRemainderValue =
        (1 / 10000 : Real) := by
  refine
    ⟨⟨physical_bbckk_assumption_c_contour_control_is_nonvacuous.1, ?_⟩,
      ?_⟩
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]

theorem
    physical_bbckk_two_phase_interference_and_zero_localization_are_nonvacuous :
    PhysicalBBCKKTwoPhaseInterferenceAndZeroLocalizationAt
        physicalBBCKK2004ContourPartitionZeroReadout ∧
      physicalBBCKK2004ContourPartitionZeroReadout.actualZeroEquationDisplacementValue =
        (1 / 10000 : Real) := by
  refine
    ⟨⟨physical_bbckk_periodic_phase_sum_and_imported_theorem_are_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]
    rfl
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]

theorem physical_bbckk_multiple_point_symmetry_and_scope_are_nonvacuous :
    PhysicalBBCKKMultiplePointSymmetryAndScopeAt
        physicalBBCKK2004ContourPartitionZeroReadout ∧
      physicalBBCKK2004ContourPartitionZeroReadout.maximumMultiplePointZeroMultiplicityValue =
        2 := by
  refine
    ⟨⟨physical_bbckk_two_phase_interference_and_zero_localization_are_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_positive_finite_polynomial_requires_positive_coefficients :
    ¬PhysicalYangLeePositiveFinitePolynomialAt
      physicalYangLeePositiveCoefficientErasedControl := by
  norm_num [PhysicalYangLeePositiveFinitePolynomialAt,
    physicalYangLeePositiveCoefficientErasedControl,
    physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_positive_physical_activity_has_no_finite_partition_zero :
    ¬physicalLeeYangBoundaryModel.finitePartitionZeroAt
          .latticeGasFiniteVolume .positiveActivityTransition ∧
      physicalLeeYangBoundaryModel.finitePartitionZeroAt
          .latticeGasFiniteVolume .upperComplexFiniteZero ∧
        ¬PhysicalYangLeePositiveFinitePolynomialAt
          physicalYangLeeFinitePhysicalRootClaimedControl := by
  norm_num [PhysicalYangLeePositiveFinitePolynomialAt,
    physicalYangLeeFinitePhysicalRootClaimedControl,
    physicalYangLee1952PartitionZeroReadout,
    physicalLeeYangBoundaryModel, physicalLeeYangBoundaryContext,
    modelAt, calculationModelAt]

theorem yang_lee_complex_roots_are_not_positive_real_physical_controls :
    ¬physicalLeeYangBoundaryModel.physicalControl .upperComplexFiniteZero ∧
      ¬PhysicalYangLeePositiveFinitePolynomialAt
        physicalYangLeeComplexRootDeclaredPhysicalControl := by
  norm_num [PhysicalYangLeePositiveFinitePolynomialAt,
    physicalYangLeeComplexRootDeclaredPhysicalControl,
    physicalYangLee1952PartitionZeroReadout,
    physicalLeeYangBoundaryModel, physicalLeeYangBoundaryContext,
    modelAt, calculationModelAt]

theorem yang_lee_circle_roots_must_form_distinct_complex_conjugate_pairs :
    ¬PhysicalYangLeeFerromagneticCircleAndPinchingAt
      physicalYangLeeConjugateRootCollapsedControl := by
  norm_num [PhysicalYangLeeFerromagneticCircleAndPinchingAt,
    physicalYangLeeConjugateRootCollapsedControl,
    physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_ferromagnetic_roots_retain_the_unit_circle :
    ¬PhysicalYangLeeFerromagneticCircleAndPinchingAt
      physicalYangLeeUnitCircleErasedControl := by
  norm_num [PhysicalYangLeeFerromagneticCircleAndPinchingAt,
    physicalYangLeeUnitCircleErasedControl,
    physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_pinch_requires_volume_dependent_approach_to_real_activity :
    ¬PhysicalYangLeeFerromagneticCircleAndPinchingAt
      physicalYangLeeLargerVolumeRootDoesNotApproachControl := by
  norm_num [PhysicalYangLeeFerromagneticCircleAndPinchingAt,
    physicalYangLeeLargerVolumeRootDoesNotApproachControl,
    physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_circle_theorem_requires_ferromagnetic_interaction_sign :
    ¬PhysicalYangLeeFerromagneticCircleAndPinchingAt
          physicalYangLeeFerromagneticSignErasedControl ∧
      ¬PhysicalYangLeeFerromagneticCircleAndPinchingAt
        physicalYangLeeAntiferromagneticCircleClaimedControl := by
  norm_num [PhysicalYangLeeFerromagneticCircleAndPinchingAt,
    physicalYangLeeFerromagneticSignErasedControl,
    physicalYangLeeAntiferromagneticCircleClaimedControl,
    physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_unit_circle_location_alone_does_not_force_transition :
    ¬PhysicalYangLeeFerromagneticCircleAndPinchingAt
      physicalYangLeeCircleAloneImpliesTransitionControl := by
  norm_num [PhysicalYangLeeFerromagneticCircleAndPinchingAt,
    physicalYangLeeCircleAloneImpliesTransitionControl,
    physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_one_dimensional_arc_gap_prevents_finite_temperature_transition :
    ¬PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
          physicalYangLeeOneDimensionalGapErasedControl ∧
      ¬PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
        physicalYangLeeOneDimensionalTransitionClaimedControl := by
  norm_num [PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt,
    physicalYangLeeOneDimensionalGapErasedControl,
    physicalYangLeeOneDimensionalTransitionClaimedControl,
    physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_two_dimensional_density_jump_requires_nonzero_root_density :
    physicalYangLee1952PartitionZeroReadout.gasPressureValue =
          physicalYangLee1952PartitionZeroReadout.liquidPressureValue ∧
      physicalYangLee1952PartitionZeroReadout.gasDensityValue <
          physicalYangLee1952PartitionZeroReadout.liquidDensityValue ∧
        ¬PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
          physicalYangLeeTwoDimensionalRootDensityErasedControl := by
  norm_num [PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt,
    physicalYangLeeTwoDimensionalRootDensityErasedControl,
    physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_first_order_transition_keeps_pressure_continuous :
    ¬PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
      physicalYangLeeDiscontinuousPressureClaimedControl := by
  norm_num [PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt,
    physicalYangLeeDiscontinuousPressureClaimedControl,
    physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_uniform_zero_free_segment_is_distinct_from_transition_point :
    physicalYangLee1952PartitionZeroReadout.positiveAnalyticActivityValue <
          physicalYangLee1952PartitionZeroReadout.positivePhysicalActivityValue ∧
      physicalLeeYangBoundaryModel.physicalControl .positiveActivityAnalytic ∧
        ¬physicalLeeYangBoundaryModel.finitePartitionZeroAt
            .latticeGasFiniteVolume .positiveActivityAnalytic ∧
          ¬physicalLeeYangBoundaryModel.phaseBoundaryAt .positiveActivityAnalytic ∧
            ¬physicalLeeYangBoundaryModel.contains .leeYangAnalyticNeighborhood
                .upperComplexFiniteZero ∧
              ¬PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
                physicalYangLeeAnalyticSegmentAtTransitionCollapsedControl := by
  norm_num [PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt,
    physicalYangLeeAnalyticSegmentAtTransitionCollapsedControl,
    physicalYangLee1952PartitionZeroReadout,
    physicalLeeYangBoundaryModel, physicalLeeYangBoundaryContext,
    modelAt, calculationModelAt]

theorem yang_lee_analytic_derivative_exchange_needs_uniform_zero_free_region :
    ¬PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
      physicalYangLeeDerivativeLimitExchangeUncontrolledControl := by
  norm_num [PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt,
    physicalYangLeeDerivativeLimitExchangeUncontrolledControl,
    physicalYangLee1952PartitionZeroReadout]

theorem yang_lee_zero_field_results_do_not_solve_full_finite_field_model :
    ¬PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
      physicalYangLeeFullFiniteFieldSolutionClaimedControl := by
  norm_num [PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt,
    physicalYangLeeFullFiniteFieldSolutionClaimedControl,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_contour_theorem_requires_dimension_at_least_two :
    ¬PhysicalBBCKKAssumptionCContourControlAt
      physicalBBCKKDimensionOneClaimedControl := by
  norm_num [PhysicalBBCKKAssumptionCContourControlAt,
    physicalBBCKKDimensionOneClaimedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_contour_theorem_requires_periodic_low_temperature_tori :
    ¬PhysicalBBCKKAssumptionCContourControlAt
          physicalBBCKKNonperiodicBoundaryClaimedControl ∧
      ¬PhysicalBBCKKAssumptionCContourControlAt
        physicalBBCKKHighTemperatureClaimedControl := by
  norm_num [PhysicalBBCKKAssumptionCContourControlAt,
    physicalBBCKKNonperiodicBoundaryClaimedControl,
    physicalBBCKKHighTemperatureClaimedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_assumption_c_requires_holomorphy_peierls_and_nondegeneracy :
    ¬PhysicalBBCKKAssumptionCContourControlAt
          physicalBBCKKHolomorphicWeightErasedControl ∧
      ¬PhysicalBBCKKAssumptionCContourControlAt
          physicalBBCKKPeierlsSuppressionErasedControl ∧
        ¬PhysicalBBCKKAssumptionCContourControlAt
          physicalBBCKKPairwiseNondegeneracyErasedControl := by
  norm_num [PhysicalBBCKKAssumptionCContourControlAt,
    physicalBBCKKHolomorphicWeightErasedControl,
    physicalBBCKKPeierlsSuppressionErasedControl,
    physicalBBCKKPairwiseNondegeneracyErasedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_multiple_phase_points_require_strict_convexity :
    ¬PhysicalBBCKKAssumptionCContourControlAt
      physicalBBCKKMultiplePointConvexityErasedControl := by
  norm_num [PhysicalBBCKKAssumptionCContourControlAt,
    physicalBBCKKMultiplePointConvexityErasedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_phase_sum_requires_original_size_width_subset_and_domain_scope :
    PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
        physicalBBCKK2004ContourPartitionZeroReadout ∧
      ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
          physicalBBCKKBelowTheoremBMinimumSizeControl ∧
        ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
            physicalBBCKKAlmostStableWidthCollapsedControl ∧
          ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
              physicalBBCKKAlmostStablePhaseSubsetCollapsedControl ∧
            ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
                physicalBBCKKAlmostStableDomainErasedControl ∧
              ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
                  physicalBBCKKExcludedPhaseClosureClaimedControl ∧
                ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
                    physicalBBCKKAllTorusSizesControlledClaimedControl ∧
                  ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
                    physicalBBCKKAllComplexControlsControlledClaimedControl := by
  refine
    ⟨physical_bbckk_periodic_phase_sum_and_imported_theorem_are_nonvacuous.1,
      ?_⟩
  norm_num [PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt,
    physicalBBCKKBelowTheoremBMinimumSizeControl,
    physicalBBCKKAlmostStableWidthCollapsedControl,
    physicalBBCKKAlmostStablePhaseSubsetCollapsedControl,
    physicalBBCKKAlmostStableDomainErasedControl,
    physicalBBCKKExcludedPhaseClosureClaimedControl,
    physicalBBCKKAllTorusSizesControlledClaimedControl,
    physicalBBCKKAllComplexControlsControlledClaimedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_zero_localization_requires_imported_previous_theorem :
    ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
      physicalBBCKKImportedPreviousTheoremErasedControl := by
  norm_num [PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt,
    physicalBBCKKImportedPreviousTheoremErasedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_phase_sum_keeps_nonzero_controlled_remainder :
    physicalBBCKK2004ContourPartitionZeroReadout.partitionValueAtInterferenceEquationValue ≠
          0 ∧
      ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
        physicalBBCKKPhaseSumRemainderErasedControl := by
  norm_num [PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt,
    physicalBBCKKPhaseSumRemainderErasedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_phase_weight_and_remainder_keep_distinct_source_exponents :
    physicalBBCKK2004ContourPartitionZeroReadout.finitePhaseWeightSuppressionExponentValue =
          (20 : Real) ∧
      physicalBBCKK2004ContourPartitionZeroReadout.phaseSumRemainderSuppressionExponentValue =
          (10 : Real) ∧
        ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
            physicalBBCKKFiniteWeightExponentCollapsedControl ∧
          ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
            physicalBBCKKRemainderExponentCollapsedControl := by
  norm_num [PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt,
    physicalBBCKKFiniteWeightExponentCollapsedControl,
    physicalBBCKKRemainderExponentCollapsedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_phase_sum_alone_does_not_locate_actual_partition_zeros :
    ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
      physicalBBCKKPhaseSumAloneLocatesZerosClaimedControl := by
  norm_num [PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt,
    physicalBBCKKPhaseSumAloneLocatesZerosClaimedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_periodic_phase_sum_requires_controlled_derivatives :
    ¬PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt
      physicalBBCKKPhaseSumDerivativeControlErasedControl := by
  norm_num [PhysicalBBCKKPeriodicPhaseSumAndImportedTheoremAt,
    physicalBBCKKPhaseSumDerivativeControlErasedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_two_phase_roots_require_odd_destructive_interference :
    ¬PhysicalBBCKKTwoPhaseInterferenceAndZeroLocalizationAt
      physicalBBCKKEvenInterferenceClaimedControl := by
  norm_num [PhysicalBBCKKTwoPhaseInterferenceAndZeroLocalizationAt,
    physicalBBCKKEvenInterferenceClaimedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_coexistence_spacing_has_inverse_volume_scale :
    physicalBBCKK2004ContourPartitionZeroReadout.inverseVolumeScaleValue =
          (1 / 100 : Real) ∧
      ¬PhysicalBBCKKTwoPhaseInterferenceAndZeroLocalizationAt
        physicalBBCKKInverseVolumeScaleCollapsedControl := by
  constructor
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]
  · intro retained
    rcases retained with
      ⟨_phaseSum, _root, _geometry, _phaseCount, _multiplicity,
        _magnitudes, _interference, _odd, _positiveScale, scale, _rest⟩
    norm_num [physicalBBCKKInverseVolumeScaleCollapsedControl,
      physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout] at scale
    exact (by norm_num : (10 : Real) ≠ 1) scale

theorem bbckk_two_phase_localization_requires_exponentially_small_error :
    ¬PhysicalBBCKKTwoPhaseInterferenceAndZeroLocalizationAt
      physicalBBCKKTwoPhaseExponentialErrorErasedControl := by
  norm_num [PhysicalBBCKKTwoPhaseInterferenceAndZeroLocalizationAt,
    physicalBBCKKTwoPhaseExponentialErrorErasedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_multiple_point_zero_multiplicity_is_stable_phase_count_minus_one :
    physicalBBCKK2004ContourPartitionZeroReadout.maximumMultiplePointZeroMultiplicityValue =
          2 ∧
      physicalBBCKK2004ContourPartitionZeroReadout.multiplePointStablePhaseCountValue =
          3 ∧
        ¬PhysicalBBCKKMultiplePointSymmetryAndScopeAt
          physicalBBCKKMultiplicityStableCountClaimedControl := by
  norm_num [PhysicalBBCKKMultiplePointSymmetryAndScopeAt,
    physicalBBCKKMultiplicityStableCountClaimedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_multiple_point_errors_are_weaker_than_two_phase_errors :
    physicalBBCKK2004ContourPartitionZeroReadout.twoPhaseExponentialErrorBoundValue <
          physicalBBCKK2004ContourPartitionZeroReadout.multiplePointErrorBoundValue ∧
      ¬PhysicalBBCKKMultiplePointSymmetryAndScopeAt
        physicalBBCKKMultiplePointExponentialPrecisionClaimedControl := by
  norm_num [PhysicalBBCKKMultiplePointSymmetryAndScopeAt,
    physicalBBCKKMultiplePointExponentialPrecisionClaimedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_exact_unit_circle_requires_unbroken_plus_minus_symmetry :
    physicalBBCKK2004ContourPartitionZeroReadout.perturbedRootSquaredModulusValue ≠
          1 ∧
      ¬PhysicalBBCKKMultiplePointSymmetryAndScopeAt
        physicalBBCKKPerturbedExactCircleClaimedControl := by
  norm_num [PhysicalBBCKKMultiplePointSymmetryAndScopeAt,
    physicalBBCKKPerturbedExactCircleClaimedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_three_phase_blume_capel_point_has_two_bifurcating_zero_curves :
    physicalBBCKK2004ContourPartitionZeroReadout.blumeCapelZeroCurveCountValue =
          2 ∧
      ¬PhysicalBBCKKMultiplePointSymmetryAndScopeAt
        physicalBBCKKBlumeCapelZeroCurveCollapsedControl := by
  norm_num [PhysicalBBCKKMultiplePointSymmetryAndScopeAt,
    physicalBBCKKBlumeCapelZeroCurveCollapsedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem bbckk_low_temperature_torus_results_do_not_cover_all_boundaries_or_temperatures :
    ¬PhysicalBBCKKMultiplePointSymmetryAndScopeAt
          physicalBBCKKArbitraryBoundaryClaimedControl ∧
      ¬PhysicalBBCKKMultiplePointSymmetryAndScopeAt
        physicalBBCKKAllTemperaturePottsClaimedControl := by
  norm_num [PhysicalBBCKKMultiplePointSymmetryAndScopeAt,
    physicalBBCKKArbitraryBoundaryClaimedControl,
    physicalBBCKKAllTemperaturePottsClaimedControl,
    physicalBBCKK2004ContourPartitionZeroReadout,
    physicalYangLee1952PartitionZeroReadout]

theorem partition_zero_sources_keep_distinct_polynomial_and_contour_derivations :
    PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
        physicalYangLee1952PartitionZeroReadout ∧
      PhysicalBBCKKMultiplePointSymmetryAndScopeAt
          physicalBBCKK2004ContourPartitionZeroReadout ∧
        physicalYangLee1952PartitionZeroReadout.source ≠
            physicalBBCKK2004ContourPartitionZeroReadout.source ∧
          physicalYangLee1952PartitionZeroReadout.derivation ≠
              physicalBBCKK2004ContourPartitionZeroReadout.derivation ∧
            physicalYangLee1952PartitionZeroReadout.selectedSystem ≠
              physicalBBCKK2004ContourPartitionZeroReadout.selectedSystem := by
  refine
    ⟨physical_yang_lee_dimensional_density_and_analyticity_are_nonvacuous.1,
      physical_bbckk_multiple_point_symmetry_and_scope_are_nonvacuous.1,
      ?_, ?_, ?_⟩
  all_goals
    simp [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]

theorem partition_zero_source_overclaims_remain_epistemically_open :
    physicalPartitionZeroPossibility.TentativeAt
        physicalPartitionZeroEstablishment
          .circleLocationAloneForcesPhaseTransition
            .yangLee1952HardCoreGasAndFerromagneticCircle ∧
      physicalPartitionZeroPossibility.TentativeAt
          physicalPartitionZeroEstablishment .antiferromagneticCircleConclusion
            .yangLee1952HardCoreGasAndFerromagneticCircle ∧
        physicalPartitionZeroPossibility.TentativeAt
            physicalPartitionZeroEstablishment
              .exactFiniteFieldTwoDimensionalIsingSolution
                .yangLee1952HardCoreGasAndFerromagneticCircle ∧
          physicalPartitionZeroPossibility.TentativeAt
              physicalPartitionZeroEstablishment .phaseSumAloneLocatesActualZeros
                .biskupBorgsChayesKotecky2004LowTemperatureContours ∧
            physicalPartitionZeroPossibility.TentativeAt
                physicalPartitionZeroEstablishment
                  .exponentialPrecisionAtMultiplePoints
                    .biskupBorgsChayesKotecky2004LowTemperatureContours ∧
              physicalPartitionZeroPossibility.TentativeAt
                  physicalPartitionZeroEstablishment
                    .exactCircleForSymmetryBrokenPerturbation
                      .biskupBorgsChayesKotecky2004LowTemperatureContours ∧
                physicalPartitionZeroPossibility.TentativeAt
                    physicalPartitionZeroEstablishment
                      .arbitraryBoundaryConditionsControlled
                        .biskupBorgsChayesKotecky2004LowTemperatureContours ∧
                  physicalPartitionZeroPossibility.TentativeAt
                      physicalPartitionZeroEstablishment
                        .allTemperaturePottsZerosControlled
                          .biskupBorgsChayesKotecky2004LowTemperatureContours := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalPartitionZeroPossibility, physicalPartitionZeroEstablishment]

theorem
    partition_zero_sources_distinguish_positive_activity_circle_density_contours_interference_and_scope :
    PhysicalYangLeeDimensionalRootDensityAndAnalyticityAt
        physicalYangLee1952PartitionZeroReadout ∧
      PhysicalBBCKKMultiplePointSymmetryAndScopeAt
          physicalBBCKK2004ContourPartitionZeroReadout ∧
        ¬physicalLeeYangBoundaryModel.finitePartitionZeroAt
            .latticeGasFiniteVolume .positiveActivityTransition ∧
          physicalLeeYangBoundaryModel.finitePartitionZeroAt
              .latticeGasFiniteVolume .upperComplexFiniteZero ∧
            physicalYangLee1952PartitionZeroReadout.gasPressureValue =
                physicalYangLee1952PartitionZeroReadout.liquidPressureValue ∧
              physicalYangLee1952PartitionZeroReadout.gasDensityValue <
                  physicalYangLee1952PartitionZeroReadout.liquidDensityValue ∧
                physicalBBCKK2004ContourPartitionZeroReadout.partitionValueAtInterferenceEquationValue ≠
                    0 ∧
                  physicalBBCKK2004ContourPartitionZeroReadout.maximumMultiplePointZeroMultiplicityValue +
                        1 =
                      physicalBBCKK2004ContourPartitionZeroReadout.multiplePointStablePhaseCountValue ∧
                    ¬physicalPartitionZeroEstablishment.establishedAt
                        .allTemperaturePottsZerosControlled
                          .biskupBorgsChayesKotecky2004LowTemperatureContours := by
  refine
    ⟨physical_yang_lee_dimensional_density_and_analyticity_are_nonvacuous.1,
      physical_bbckk_multiple_point_symmetry_and_scope_are_nonvacuous.1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [physicalLeeYangBoundaryModel, physicalLeeYangBoundaryContext,
      modelAt, calculationModelAt]
  · simp [physicalLeeYangBoundaryModel, physicalLeeYangBoundaryContext,
      modelAt, calculationModelAt]
  · norm_num [physicalYangLee1952PartitionZeroReadout]
  · norm_num [physicalYangLee1952PartitionZeroReadout]
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]
  · norm_num [physicalBBCKK2004ContourPartitionZeroReadout,
      physicalYangLee1952PartitionZeroReadout]
  · simp [physicalPartitionZeroEstablishment]

end

end Countermodels

end PartitionZeroPhaseBoundaryContext

end PhysicsLogic.Framework
