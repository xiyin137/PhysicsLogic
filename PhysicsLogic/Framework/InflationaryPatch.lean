import PhysicsLogic.Philosophy.Explanation
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes

/-!
# Inflationary Patch Expansion

Guth 1981 and Albrecht-Steinhardt 1982 independently use the same narrow
cosmological inference. A selected model and mechanism are applicable to an
initial condition, a selected region is initially homogeneous, accelerated
expansion makes it cover the observed region, and paper-local bridges identify
that route with production of selected homogeneity and flatness targets.

The proof-free calculation model retains the exact proposition-valued
relations that give the selected model, mechanism, region, and targets their
paper-local meaning. Changing those relations therefore changes the model
rather than silently changing an external interpretation of the same labels.

This module does not define scalar fields, effective potentials, bubbles,
phase transitions, Friedmann equations, reheating, monopoles, or domain
walls. Those meanings and all calculations remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uModel uInitial uTarget uMechanism uRegion uTheory uWorld uDerivation

/--
The selected inflationary-patch calculation is proof-free data. Besides its
physical indices, it retains exactly the proposition-valued relations used by
the shared route.
-/
structure InflationaryPatchCalculationModel
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Target : Type uTarget)
    (Mechanism : Type uMechanism)
    (Region : Type uRegion) where
  model : Model
  initial : InitialCondition
  region : Region
  mechanism : Mechanism
  homogeneityTarget : Target
  flatnessTarget : Target
  admissible : Model → InitialCondition → Prop
  mechanismApplies : Mechanism → Model → InitialCondition → Prop
  mechanismProduces :
    Mechanism → Model → InitialCondition → Target → Prop
  patchInitiallyHomogeneous : Region → InitialCondition → Prop
  acceleratedExpansion : Region → InitialCondition → Prop
  patchCoversObservedRegion : Region → InitialCondition → Prop

/--
Proof-free constraint selecting one exact inflationary-patch calculation.
It stores no applicability, target-distinctness, expansion, coverage, or
produced-target proof.
-/
structure InflationaryPatchConstraint
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Target : Type uTarget)
    (Mechanism : Type uMechanism)
    (Region : Type uRegion) where
  calculation :
    InflationaryPatchCalculationModel
      Model InitialCondition Target Mechanism Region

/--
Source-sensitive constraint pairing the selected patch calculation with one
typed paper-local derivation and its proposition-valued realization relation.
It contains no proof that the derivation or patch route obtains.
-/
structure InflationaryPatchDerivationConstraint
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Target : Type uTarget)
    (Mechanism : Type uMechanism)
    (Region : Type uRegion)
    (Derivation : Type uDerivation) where
  patchConstraint :
    InflationaryPatchConstraint
      Model InitialCondition Target Mechanism Region
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The situated expanded-patch phenomenon explained by the shared route. It
retains the selected physical indices while keeping expansion calculations,
coverage, and target-transfer derivations outside the phenomenon data.
-/
structure InflationaryPatchPhenomenon
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Target : Type uTarget)
    (Mechanism : Type uMechanism)
    (Region : Type uRegion) where
  model : Model
  initial : InitialCondition
  region : Region
  mechanism : Mechanism
  homogeneityTarget : Target
  flatnessTarget : Target

/-- The cosmological theory using the patch calculation remains distinct. -/
structure InflationaryPatchTheory
    (Theory : Type uTheory)
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Target : Type uTarget)
    (Mechanism : Type uMechanism)
    (Region : Type uRegion) where
  theory : Theory
  calculation :
    InflationaryPatchCalculationModel
      Model InitialCondition Target Mechanism Region

/-- The represented physical cosmology remains distinct from model and theory. -/
structure InflationaryPatchWorld
    (World : Type uWorld)
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Target : Type uTarget)
    (Mechanism : Type uMechanism)
    (Region : Type uRegion) where
  world : World
  calculation :
    InflationaryPatchCalculationModel
      Model InitialCondition Target Mechanism Region

/--
The retained claims expose the complete narrow route. Transition completion,
reheating, defect dilution, and global viability are not constructors.
-/
inductive InflationaryPatchClaim where
  | selectedInflationaryPatchData
  | selectedModelAdmissible
  | selectedMechanismApplies
  | patchInitiallyHomogeneous
  | acceleratedExpansion
  | patchCoversObservedRegion
  | homogeneityTransferBridge
  | flatnessTransferBridge
  | homogeneityProduced
  | flatnessProduced
  | distinctTargets
  | nonvacuousInflationaryPatch

/--
Paper-local meanings for a patch calculation, its containing theory, and the
physical cosmology it represents.
-/
structure InflationaryPatchInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Target : Type uTarget)
    (Mechanism : Type uMechanism)
    (Region : Type uRegion) where
  theoryUsesInflationaryPatchModel :
    Theory →
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region →
      Prop
  inflationaryPatchModelRepresentsWorld :
    InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region →
      World → Prop
  theoryClaim :
    Theory →
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region →
      InflationaryPatchClaim → Prop
  physicalClaim :
    World →
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region →
      InflationaryPatchClaim → Prop

def inflationaryPatchTheoryAt
    {Theory : Type uTheory}
    {Model : Type uModel}
    {InitialCondition : Type uInitial}
    {Target : Type uTarget}
    {Mechanism : Type uMechanism}
    {Region : Type uRegion}
    (theory : Theory)
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) :
    InflationaryPatchTheory
      Theory Model InitialCondition Target Mechanism Region :=
  ⟨theory, calculation⟩

def inflationaryPatchWorldAt
    {World : Type uWorld}
    {Model : Type uModel}
    {InitialCondition : Type uInitial}
    {Target : Type uTarget}
    {Mechanism : Type uMechanism}
    {Region : Type uRegion}
    (world : World)
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) :
    InflationaryPatchWorld
      World Model InitialCondition Target Mechanism Region :=
  ⟨world, calculation⟩

structure InflationaryPatchContext
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Target : Type uTarget)
    (Mechanism : Type uMechanism)
    (Region : Type uRegion) where
  solution :
    Explanation.MechanismSolutionContext
      Model InitialCondition Target Mechanism
  selectedModel : Model
  selectedInitial : InitialCondition
  selectedRegion : Region
  selectedMechanism : Mechanism
  homogeneityTarget : Target
  flatnessTarget : Target
  patchInitiallyHomogeneous :
    Region → InitialCondition → Prop
  acceleratedExpansion : Region → InitialCondition → Prop
  patchCoversObservedRegion :
    Region → InitialCondition → Prop

namespace InflationaryPatchCalculationModel

variable
  {Model : Type uModel}
  {InitialCondition : Type uInitial}
  {Target : Type uTarget}
  {Mechanism : Type uMechanism}
  {Region : Type uRegion}

/-- The exact proof-free constraint selected by this calculation. -/
def selectedInflationaryPatchConstraint
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) :
    InflationaryPatchConstraint
      Model InitialCondition Target Mechanism Region where
  calculation := calculation

/-- The selected source-sensitive version of the patch constraint. -/
def selectedInflationaryPatchDerivationConstraint
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    InflationaryPatchDerivationConstraint
      Model InitialCondition Target Mechanism Region Derivation where
  patchConstraint := calculation.selectedInflationaryPatchConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact situated expanded patch selected by this calculation. -/
def selectedInflationaryPatchPhenomenon
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) :
    InflationaryPatchPhenomenon
      Model InitialCondition Target Mechanism Region where
  model := calculation.model
  initial := calculation.initial
  region := calculation.region
  mechanism := calculation.mechanism
  homogeneityTarget := calculation.homogeneityTarget
  flatnessTarget := calculation.flatnessTarget

def Setup
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  calculation.admissible calculation.model calculation.initial ∧
    calculation.mechanismApplies
      calculation.mechanism calculation.model calculation.initial ∧
    calculation.patchInitiallyHomogeneous
      calculation.region calculation.initial ∧
    calculation.acceleratedExpansion
      calculation.region calculation.initial ∧
    calculation.patchCoversObservedRegion
      calculation.region calculation.initial

def HomogeneityTransferBridge
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  calculation.admissible calculation.model calculation.initial →
    calculation.mechanismApplies
        calculation.mechanism calculation.model calculation.initial →
      calculation.patchInitiallyHomogeneous
          calculation.region calculation.initial →
        calculation.acceleratedExpansion
            calculation.region calculation.initial →
          calculation.patchCoversObservedRegion
              calculation.region calculation.initial →
            calculation.mechanismProduces
              calculation.mechanism calculation.model calculation.initial
                calculation.homogeneityTarget

def FlatnessTransferBridge
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  calculation.admissible calculation.model calculation.initial →
    calculation.mechanismApplies
        calculation.mechanism calculation.model calculation.initial →
      calculation.acceleratedExpansion
          calculation.region calculation.initial →
        calculation.mechanismProduces
          calculation.mechanism calculation.model calculation.initial
            calculation.flatnessTarget

/--
Direct physical content of one inflationary-patch route. Unlike the
context-selected established proposition, this endpoint drops exact record
equality and requires one actual setup, both produced targets, and the fact
that homogeneity and flatness are distinct targets. The implication-valued
transfer bridges are reconstructed from these direct outputs.
-/
def NonvacuousInflationaryPatchAt
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  calculation.admissible calculation.model calculation.initial ∧
    calculation.mechanismApplies
        calculation.mechanism calculation.model calculation.initial ∧
      calculation.patchInitiallyHomogeneous
          calculation.region calculation.initial ∧
        calculation.acceleratedExpansion
            calculation.region calculation.initial ∧
          calculation.patchCoversObservedRegion
              calculation.region calculation.initial ∧
            calculation.mechanismProduces
                calculation.mechanism calculation.model
                  calculation.initial calculation.homogeneityTarget ∧
              calculation.mechanismProduces
                  calculation.mechanism calculation.model
                    calculation.initial calculation.flatnessTarget ∧
                calculation.homogeneityTarget ≠
                  calculation.flatnessTarget

end InflationaryPatchCalculationModel

namespace InflationaryPatchContext

variable
  {Model : Type uModel}
  {InitialCondition : Type uInitial}
  {Target : Type uTarget}
  {Mechanism : Type uMechanism}
  {Region : Type uRegion}

def calculationModelAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (initial : InitialCondition)
    (region : Region) :
    InflationaryPatchCalculationModel
      Model InitialCondition Target Mechanism Region where
  model := context.selectedModel
  initial := initial
  region := region
  mechanism := context.selectedMechanism
  homogeneityTarget := context.homogeneityTarget
  flatnessTarget := context.flatnessTarget
  admissible := context.solution.admissible
  mechanismApplies := context.solution.mechanismApplies
  mechanismProduces := context.solution.mechanismProduces
  patchInitiallyHomogeneous := context.patchInitiallyHomogeneous
  acceleratedExpansion := context.acceleratedExpansion
  patchCoversObservedRegion := context.patchCoversObservedRegion

/-- The unique patch calculation selected by the context. -/
def selectedCalculation
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region) :
    InflationaryPatchCalculationModel
      Model InitialCondition Target Mechanism Region :=
  context.calculationModelAt context.selectedInitial context.selectedRegion

/--
The selected model is exactly the context's proof-free physical data at its
declared initial condition and region.
-/
def SelectedInflationaryPatchDataAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  calculation = context.selectedCalculation

/-- The two paper-independent targets selected by the patch route. -/
def SelectedTargets
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (target : Target) : Prop :=
  target = context.homogeneityTarget ∨
    target = context.flatnessTarget

/--
The pre-output physical boundary used for theory/model/world grounding. It
fixes the exact selected calculation, an admissible model and applicable
mechanism, one initially homogeneous patch, and two distinct target roles.
Expansion, observed-region coverage, transfer bridges, and produced targets
remain outside this setup.
-/
def SelectedInflationaryPatchSetupAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  context.SelectedInflationaryPatchDataAt calculation ∧
    calculation.admissible calculation.model calculation.initial ∧
      calculation.mechanismApplies
          calculation.mechanism calculation.model calculation.initial ∧
        calculation.patchInitiallyHomogeneous
            calculation.region calculation.initial ∧
          calculation.homogeneityTarget ≠ calculation.flatnessTarget

def InflationaryPatchSetupAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  context.SelectedInflationaryPatchDataAt calculation ∧
    calculation.Setup

def PatchExpansionRouteApplicableAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  context.InflationaryPatchSetupAt calculation ∧
    calculation.HomogeneityTransferBridge ∧
      calculation.FlatnessTransferBridge

def EstablishedInflationaryPatchAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  context.SelectedInflationaryPatchSetupAt calculation ∧
    calculation.acceleratedExpansion
        calculation.region calculation.initial ∧
      calculation.patchCoversObservedRegion
          calculation.region calculation.initial ∧
        calculation.mechanismProduces
            calculation.mechanism calculation.model calculation.initial
              calculation.homogeneityTarget ∧
        calculation.mechanismProduces
            calculation.mechanism calculation.model calculation.initial
              calculation.flatnessTarget

/-!
The ordinary structural projection records the exact selected patch route
and distinct target roles while forgetting which paper supplied them. The
source-sensitive projection additionally retains one typed paper-local
derivation. Both explain the situated expanded-patch phenomenon and stop
before bubbles, reheating, monopoles, domain walls, or global viability.
-/
def toStructuralExplanationContext
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (model :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) :
    StructuralExplanationContext
      (InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region)
      (InflationaryPatchConstraint
        Model InitialCondition Target Mechanism Region)
      (InflationaryPatchPhenomenon
        Model InitialCondition Target Mechanism Region)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedInflationaryPatchConstraint ∧
        regime = () ∧
          context.PatchExpansionRouteApplicableAt candidate ∧
            candidate.homogeneityTarget ≠ candidate.flatnessTarget
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedInflationaryPatchPhenomenon ∧
        regime = () ∧
          candidate.NonvacuousInflationaryPatchAt

def DirectStructuralInflationaryPatchExplanationAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (model :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedInflationaryPatchPhenomenon ()

def toSourceSensitiveStructuralExplanationContext
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (model :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region)
      (InflationaryPatchDerivationConstraint
        Model InitialCondition Target Mechanism Region Derivation)
      (InflationaryPatchPhenomenon
        Model InitialCondition Target Mechanism Region)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedInflationaryPatchDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedInflationaryPatchConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

def DirectSourceStructuralInflationaryPatchExplanationAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (model :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedInflationaryPatchPhenomenon ()

theorem established_inflationary_patch_iff_selected_setup_and_outputs
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region} :
    context.EstablishedInflationaryPatchAt calculation ↔
      context.SelectedInflationaryPatchSetupAt calculation ∧
        calculation.acceleratedExpansion
            calculation.region calculation.initial ∧
          calculation.patchCoversObservedRegion
              calculation.region calculation.initial ∧
            calculation.mechanismProduces
                calculation.mechanism calculation.model calculation.initial
                  calculation.homogeneityTarget ∧
              calculation.mechanismProduces
                calculation.mechanism calculation.model calculation.initial
                  calculation.flatnessTarget := by
  rfl

def InflationaryPatchClaimHoldsAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region)
    (claim : InflationaryPatchClaim) : Prop :=
  match claim with
  | .selectedInflationaryPatchData =>
      context.SelectedInflationaryPatchDataAt calculation
  | .selectedModelAdmissible =>
      calculation.admissible calculation.model calculation.initial
  | .selectedMechanismApplies =>
      calculation.mechanismApplies
        calculation.mechanism calculation.model calculation.initial
  | .patchInitiallyHomogeneous =>
      calculation.patchInitiallyHomogeneous
        calculation.region calculation.initial
  | .acceleratedExpansion =>
      calculation.acceleratedExpansion
        calculation.region calculation.initial
  | .patchCoversObservedRegion =>
      calculation.patchCoversObservedRegion
        calculation.region calculation.initial
  | .homogeneityTransferBridge =>
      calculation.HomogeneityTransferBridge
  | .flatnessTransferBridge =>
      calculation.FlatnessTransferBridge
  | .homogeneityProduced =>
      calculation.mechanismProduces
        calculation.mechanism calculation.model calculation.initial
          calculation.homogeneityTarget
  | .flatnessProduced =>
      calculation.mechanismProduces
        calculation.mechanism calculation.model calculation.initial
          calculation.flatnessTarget
  | .distinctTargets =>
      calculation.homogeneityTarget ≠ calculation.flatnessTarget
  | .nonvacuousInflationaryPatch =>
      calculation.NonvacuousInflationaryPatchAt

/--
Interpret a selected patch calculation without identifying it with its
containing cosmological theory or represented physical region. Model and
world membership retain the exact selected calculation and explicit
paper-local bridges without assuming the expansion route.
-/
def toTheoryModelContext
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      InflationaryPatchInterpretation
        Theory World Model InitialCondition Target Mechanism Region) :
    TheoryModelContext
      (InflationaryPatchWorld
        World Model InitialCondition Target Mechanism Region)
      (InflationaryPatchTheory
        Theory Model InitialCondition Target Mechanism Region)
      (InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region)
      InflationaryPatchClaim
      Unit where
  modelOf calculation theory :=
    calculation = theory.calculation ∧
      context.SelectedInflationaryPatchSetupAt calculation ∧
        interpretation.theoryUsesInflationaryPatchModel
          theory.theory calculation
  represents calculation world _scope :=
    calculation = world.calculation ∧
      context.SelectedInflationaryPatchSetupAt calculation ∧
        interpretation.inflationaryPatchModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedInflationaryPatchDataAt calculation ∧
      context.InflationaryPatchClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesInflationaryPatchModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.inflationaryPatchModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      InflationaryPatchInterpretation
        Theory World Model InitialCondition Target Mechanism Region)
    (theory : Theory)
    (world : World)
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        calculation
        (inflationaryPatchTheoryAt theory calculation)
        ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        calculation
        (inflationaryPatchWorldAt world calculation)
        ())

def TheoryModelGroundedInflationaryPatchAt
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      InflationaryPatchInterpretation
        Theory World Model InitialCondition Target Mechanism Region)
    (theory : Theory)
    (world : World)
    (calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region) : Prop :=
  context.EstablishedInflationaryPatchAt calculation ∧
    context.TheoryModelGroundingAt
      interpretation theory world calculation

theorem setup_and_bridges_make_patch_route_applicable
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (selected :
      context.SelectedInflationaryPatchDataAt calculation)
    (setup : calculation.Setup)
    (homogeneityBridge : calculation.HomogeneityTransferBridge)
    (flatnessBridge : calculation.FlatnessTransferBridge) :
    context.PatchExpansionRouteApplicableAt calculation :=
  ⟨⟨selected, setup⟩, homogeneityBridge, flatnessBridge⟩

/--
The raw applicable route plus distinct target roles directly realizes the
complete expanded-patch phenomenon without passing through an established
wrapper.
-/
theorem
    applicable_patch_route_and_distinct_targets_establish_nonvacuous_inflationary_patch
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (applicable :
      context.PatchExpansionRouteApplicableAt calculation)
    (distinctTargets :
      calculation.homogeneityTarget ≠ calculation.flatnessTarget) :
    calculation.NonvacuousInflationaryPatchAt := by
  rcases applicable with
    ⟨⟨_selected, admissible, applies, homogeneous, expansion, coverage⟩,
      homogeneityBridge, flatnessBridge⟩
  exact
    ⟨admissible, applies, homogeneous, expansion, coverage,
      homogeneityBridge admissible applies homogeneous expansion coverage,
      flatnessBridge admissible applies expansion, distinctTargets⟩

/-- The raw selected patch route structurally explains its two-target result. -/
theorem
    applicable_patch_route_and_distinct_targets_realize_structural_inflationary_patch_explanation
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {model :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (applicable :
      context.PatchExpansionRouteApplicableAt model)
    (distinctTargets :
      model.homogeneityTarget ≠ model.flatnessTarget) :
    context.DirectStructuralInflationaryPatchExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedInflationaryPatchConstraint
      model.selectedInflationaryPatchPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable, distinctTargets⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, candidateRoute, candidateDistinct⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_patch_route_and_distinct_targets_establish_nonvacuous_inflationary_patch
            candidateRoute candidateDistinct⟩

/--
A realized paper derivation, the raw route, and distinct target roles explain
the selected patch without consuming the established endpoint or ordinary
explanation.
-/
theorem
    source_derivation_route_and_distinct_targets_realize_source_structural_inflationary_patch_explanation
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {model :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.PatchExpansionRouteApplicableAt model)
    (distinctTargets :
      model.homogeneityTarget ≠ model.flatnessTarget) :
    context.DirectSourceStructuralInflationaryPatchExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedInflationaryPatchDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedInflationaryPatchPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable, distinctTargets⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateRoute, candidateDistinct⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_patch_route_and_distinct_targets_establish_nonvacuous_inflationary_patch
            candidateRoute candidateDistinct⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_inflationary_patch_explanation_exposes_derivation
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {model :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralInflationaryPatchExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary patch explanation. -/
theorem
    source_structural_inflationary_patch_explanation_entails_ordinary_explanation
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {model :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralInflationaryPatchExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralInflationaryPatchExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context
      |>.applicable_patch_route_and_distinct_targets_realize_structural_inflationary_patch_explanation
        ordinarySatisfies.2.2.2.1 ordinarySatisfies.2.2.2.2

/-- Structural explanation entails the direct situated patch phenomenon. -/
theorem
    structural_inflationary_patch_explanation_entails_nonvacuous_patch
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {model :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (explanation :
      context.DirectStructuralInflationaryPatchExplanationAt model) :
    model.NonvacuousInflationaryPatchAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedInflationaryPatchPhenomenon () explanation
  exact obtains.2.2.2

theorem applicable_patch_route_establishes_both_targets
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (applicable :
      context.PatchExpansionRouteApplicableAt calculation)
    (distinctTargets :
      calculation.homogeneityTarget ≠ calculation.flatnessTarget) :
    context.EstablishedInflationaryPatchAt calculation := by
  rcases applicable with
    ⟨selectedSetup, homogeneityBridge, flatnessBridge⟩
  rcases selectedSetup with
    ⟨selected, admissible, applies, homogeneous, expansion, coverage⟩
  exact
    ⟨⟨selected, admissible, applies, homogeneous, distinctTargets⟩,
      expansion, coverage,
      homogeneityBridge admissible applies homogeneous expansion coverage,
      flatnessBridge admissible applies expansion⟩

theorem established_patch_reconstructs_complete_route
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    context.PatchExpansionRouteApplicableAt calculation :=
  ⟨⟨established.1.1,
      established.1.2.1,
      established.1.2.2.1,
      established.1.2.2.2.1,
      established.2.1,
      established.2.2.1⟩,
    (fun _admissible _applies _homogeneous _expansion _coverage =>
      established.2.2.2.1),
    (fun _admissible _applies _expansion => established.2.2.2.2)⟩

/-- The output-led established result projects to direct physical content. -/
theorem
    established_patch_exhibits_nonvacuous_inflationary_patch
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    calculation.NonvacuousInflationaryPatchAt :=
  ⟨established.1.2.1,
    established.1.2.2.1,
    established.1.2.2.2.1,
    established.2.1,
    established.2.2.1,
    established.2.2.2.1,
    established.2.2.2.2,
    established.1.2.2.2.2⟩

/-- The direct endpoint exposes the two physically separate targets. -/
theorem nonvacuous_patch_exposes_distinct_targets
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (nonvacuous : calculation.NonvacuousInflationaryPatchAt) :
    calculation.homogeneityTarget ≠ calculation.flatnessTarget :=
  nonvacuous.2.2.2.2.2.2.2

theorem established_patch_realizes_every_shared_claim
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    ∀ claim,
      context.InflationaryPatchClaimHoldsAt calculation claim := by
  intro claim
  cases claim with
  | selectedInflationaryPatchData => exact established.1.1
  | selectedModelAdmissible => exact established.1.2.1
  | selectedMechanismApplies => exact established.1.2.2.1
  | patchInitiallyHomogeneous => exact established.1.2.2.2.1
  | acceleratedExpansion => exact established.2.1
  | patchCoversObservedRegion => exact established.2.2.1
  | homogeneityTransferBridge =>
      exact (context.established_patch_reconstructs_complete_route established).2.1
  | flatnessTransferBridge =>
      exact (context.established_patch_reconstructs_complete_route established).2.2
  | homogeneityProduced => exact established.2.2.2.1
  | flatnessProduced => exact established.2.2.2.2
  | distinctTargets => exact established.1.2.2.2.2
  | nonvacuousInflationaryPatch =>
      exact
        context
          |>.established_patch_exhibits_nonvacuous_inflationary_patch
            established

/--
Ground an exactly selected, physically admissible patch setup through explicit
paper-local theory and world bridges. No accelerated-expansion, coverage,
transfer-bridge, or produced-target premise is used.
-/
theorem theory_model_inputs_establish_grounding
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      InflationaryPatchInterpretation
        Theory World Model InitialCondition Target Mechanism Region)
    {theory : Theory}
    {world : World}
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (setup :
      context.SelectedInflationaryPatchSetupAt calculation)
    (theoryUse :
      interpretation.theoryUsesInflationaryPatchModel theory calculation)
    (worldRepresentation :
      interpretation.inflationaryPatchModelRepresentsWorld
        calculation world)
    (theoryTransfer :
      ∀ claim,
        context.InflationaryPatchClaimHoldsAt calculation claim →
          interpretation.theoryClaim theory calculation claim)
    (worldTransfer :
      ∀ claim,
        context.InflationaryPatchClaimHoldsAt calculation claim →
          interpretation.physicalClaim world calculation claim) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        calculation (inflationaryPatchTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation (inflationaryPatchWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim conclusion
      exact ⟨theoryUse, theoryTransfer claim conclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim conclusion
      exact ⟨worldRepresentation, worldTransfer claim conclusion.2⟩

theorem theory_model_grounding_exposes_selected_inflationary_patch_setup
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      InflationaryPatchInterpretation
        Theory World Model InitialCondition Target Mechanism Region)
    {theory : Theory}
    {world : World}
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.SelectedInflationaryPatchSetupAt calculation :=
  grounding.1.1.2.1

theorem established_patch_and_grounding_establish_grounded_patch
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      InflationaryPatchInterpretation
        Theory World Model InitialCondition Target Mechanism Region)
    {theory : Theory}
    {world : World}
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.TheoryModelGroundedInflationaryPatchAt
      interpretation theory world calculation :=
  ⟨established, grounding⟩

theorem grounded_patch_exposes_complete_technical_route
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      InflationaryPatchInterpretation
        Theory World Model InitialCondition Target Mechanism Region}
    {theory : Theory}
    {world : World}
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (grounded :
      context.TheoryModelGroundedInflationaryPatchAt
        interpretation theory world calculation) :
    context.PatchExpansionRouteApplicableAt calculation :=
  context.established_patch_reconstructs_complete_route grounded.1

theorem grounded_patch_exposes_theory_and_world_bridges
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      InflationaryPatchInterpretation
        Theory World Model InitialCondition Target Mechanism Region}
    {theory : Theory}
    {world : World}
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (grounded :
      context.TheoryModelGroundedInflationaryPatchAt
        interpretation theory world calculation) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation :=
  grounded.2

theorem grounded_patch_transfers_all_patch_claims_to_theory_and_world
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      InflationaryPatchInterpretation
        Theory World Model InitialCondition Target Mechanism Region}
    {theory : Theory}
    {world : World}
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (grounded :
      context.TheoryModelGroundedInflationaryPatchAt
        interpretation theory world calculation) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
          |>.theoryEntails
            (inflationaryPatchTheoryAt theory calculation) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (inflationaryPatchWorldAt world calculation) claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails calculation claim () :=
    ⟨grounded.1.1.1,
      context.established_patch_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        calculation (inflationaryPatchTheoryAt theory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        calculation (inflationaryPatchWorldAt world calculation)
        claim () modelConclusion grounded.2.2⟩

theorem established_patch_exposes_selected_inflationary_patch_data
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    context.SelectedInflationaryPatchDataAt calculation :=
  established.1.1

theorem established_patch_exposes_model_and_mechanism_scope
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    calculation.admissible calculation.model calculation.initial ∧
      calculation.mechanismApplies
        calculation.mechanism calculation.model calculation.initial :=
  ⟨established.1.2.1, established.1.2.2.1⟩

theorem established_patch_exposes_complete_setup
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    context.InflationaryPatchSetupAt calculation :=
  (context.established_patch_reconstructs_complete_route established).1

theorem established_patch_exposes_homogeneity_transfer
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    calculation.HomogeneityTransferBridge :=
  (context.established_patch_reconstructs_complete_route established).2.1

theorem established_patch_exposes_flatness_transfer
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    calculation.FlatnessTransferBridge :=
  (context.established_patch_reconstructs_complete_route established).2.2

theorem established_patch_exposes_expansion_and_coverage
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    calculation.patchInitiallyHomogeneous
        calculation.region calculation.initial ∧
      calculation.acceleratedExpansion
          calculation.region calculation.initial ∧
        calculation.patchCoversObservedRegion
          calculation.region calculation.initial :=
  ⟨established.1.2.2.2.1, established.2.1, established.2.2.1⟩

theorem established_patch_produces_homogeneity_and_flatness
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    calculation.mechanismProduces
        calculation.mechanism calculation.model calculation.initial
          calculation.homogeneityTarget ∧
      calculation.mechanismProduces
        calculation.mechanism calculation.model calculation.initial
          calculation.flatnessTarget :=
  ⟨established.2.2.2.1, established.2.2.2.2⟩

/--
An established patch is a nonvacuous explanatory solution at its selected
initial condition. This theorem is intentionally scoped: one successful patch
does not establish the global `MechanismSolutionContext.Solves` proposition.
-/
theorem established_patch_realizes_scoped_solution
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    context.solution.SolvesAt
      context.selectedMechanism context.selectedModel
        context.selectedInitial context.SelectedTargets := by
  have selected := established.1.1
  subst calculation
  refine
    ⟨established.1.2.1, established.1.2.2.1,
      ⟨context.homogeneityTarget, Or.inl rfl⟩, ?_⟩
  intro target selectedTarget
  rcases selectedTarget with rfl | rfl
  · exact established.2.2.2.1
  · exact established.2.2.2.2

theorem established_patch_exposes_complete_route
    (context :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    {calculation :
      InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region}
    (established :
      context.EstablishedInflationaryPatchAt calculation) :
    context.PatchExpansionRouteApplicableAt calculation :=
  context.established_patch_reconstructs_complete_route established

namespace Countermodels

def homogeneousWithoutExpansion :
    InflationaryPatchContext Unit Unit Unit Unit Unit where
  solution :=
    { admissible := fun _ _ => True
      mechanismApplies := fun _ _ _ => True
      mechanismProduces := fun _ _ _ _ => False }
  selectedModel := ()
  selectedInitial := ()
  selectedRegion := ()
  selectedMechanism := ()
  homogeneityTarget := ()
  flatnessTarget := ()
  patchInitiallyHomogeneous := fun _ _ => True
  acceleratedExpansion := fun _ _ => False
  patchCoversObservedRegion := fun _ _ => False

def homogeneousWithoutExpansionModel :
    InflationaryPatchCalculationModel Unit Unit Unit Unit Unit :=
  homogeneousWithoutExpansion.calculationModelAt () ()

theorem homogeneous_patch_does_not_supply_accelerated_expansion :
    homogeneousWithoutExpansionModel.patchInitiallyHomogeneous
        homogeneousWithoutExpansionModel.region
          homogeneousWithoutExpansionModel.initial ∧
      ¬homogeneousWithoutExpansionModel.acceleratedExpansion
        homogeneousWithoutExpansionModel.region
          homogeneousWithoutExpansionModel.initial :=
  ⟨trivial, id⟩

def expansionWithoutCoverage :
    InflationaryPatchContext Unit Unit Unit Unit Unit where
  solution := homogeneousWithoutExpansion.solution
  selectedModel := ()
  selectedInitial := ()
  selectedRegion := ()
  selectedMechanism := ()
  homogeneityTarget := ()
  flatnessTarget := ()
  patchInitiallyHomogeneous := fun _ _ => True
  acceleratedExpansion := fun _ _ => True
  patchCoversObservedRegion := fun _ _ => False

def expansionWithoutCoverageModel :
    InflationaryPatchCalculationModel Unit Unit Unit Unit Unit :=
  expansionWithoutCoverage.calculationModelAt () ()

theorem accelerated_expansion_does_not_supply_observed_region_coverage :
    expansionWithoutCoverageModel.acceleratedExpansion
        expansionWithoutCoverageModel.region
          expansionWithoutCoverageModel.initial ∧
      ¬expansionWithoutCoverageModel.patchCoversObservedRegion
        expansionWithoutCoverageModel.region
          expansionWithoutCoverageModel.initial :=
  ⟨trivial, id⟩

def coverageWithoutHomogeneityBridge :
    InflationaryPatchContext Unit Unit Unit Unit Unit where
  solution := homogeneousWithoutExpansion.solution
  selectedModel := ()
  selectedInitial := ()
  selectedRegion := ()
  selectedMechanism := ()
  homogeneityTarget := ()
  flatnessTarget := ()
  patchInitiallyHomogeneous := fun _ _ => True
  acceleratedExpansion := fun _ _ => True
  patchCoversObservedRegion := fun _ _ => True

def coverageWithoutHomogeneityBridgeModel :
    InflationaryPatchCalculationModel Unit Unit Unit Unit Unit :=
  coverageWithoutHomogeneityBridge.calculationModelAt () ()

theorem coverage_does_not_by_itself_produce_homogeneity :
    coverageWithoutHomogeneityBridgeModel.patchInitiallyHomogeneous
        coverageWithoutHomogeneityBridgeModel.region
          coverageWithoutHomogeneityBridgeModel.initial ∧
      coverageWithoutHomogeneityBridgeModel.acceleratedExpansion
        coverageWithoutHomogeneityBridgeModel.region
          coverageWithoutHomogeneityBridgeModel.initial ∧
      coverageWithoutHomogeneityBridgeModel.patchCoversObservedRegion
        coverageWithoutHomogeneityBridgeModel.region
          coverageWithoutHomogeneityBridgeModel.initial ∧
      ¬coverageWithoutHomogeneityBridgeModel.mechanismProduces
        coverageWithoutHomogeneityBridgeModel.mechanism
          coverageWithoutHomogeneityBridgeModel.model
            coverageWithoutHomogeneityBridgeModel.initial
              coverageWithoutHomogeneityBridgeModel.homogeneityTarget :=
  ⟨trivial, trivial, trivial, id⟩

def outputsWithoutAdmissibility :
    InflationaryPatchContext Unit Unit Bool Unit Unit where
  solution :=
    { admissible := fun _ _ => False
      mechanismApplies := fun _ _ _ => True
      mechanismProduces := fun _ _ _ _ => True }
  selectedModel := ()
  selectedInitial := ()
  selectedRegion := ()
  selectedMechanism := ()
  homogeneityTarget := true
  flatnessTarget := false
  patchInitiallyHomogeneous := fun _ _ => True
  acceleratedExpansion := fun _ _ => True
  patchCoversObservedRegion := fun _ _ => True

def outputsWithoutAdmissibilityModel :
    InflationaryPatchCalculationModel Unit Unit Bool Unit Unit :=
  outputsWithoutAdmissibility.calculationModelAt () ()

theorem patch_outputs_without_admissibility_do_not_establish_route :
    outputsWithoutAdmissibilityModel.patchInitiallyHomogeneous () () ∧
      outputsWithoutAdmissibilityModel.acceleratedExpansion () () ∧
      outputsWithoutAdmissibilityModel.patchCoversObservedRegion () () ∧
      outputsWithoutAdmissibilityModel.mechanismProduces () () () true ∧
      outputsWithoutAdmissibilityModel.mechanismProduces () () () false ∧
      ¬outputsWithoutAdmissibility.PatchExpansionRouteApplicableAt
        outputsWithoutAdmissibilityModel ∧
      ¬outputsWithoutAdmissibility.EstablishedInflationaryPatchAt
        outputsWithoutAdmissibilityModel := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_⟩
  · intro applicable
    exact applicable.1.2.1
  · intro established
    exact established.1.2.1

def outputsWithoutMechanismApplicability :
    InflationaryPatchContext Unit Unit Bool Unit Unit where
  solution :=
    { admissible := fun _ _ => True
      mechanismApplies := fun _ _ _ => False
      mechanismProduces := fun _ _ _ _ => True }
  selectedModel := ()
  selectedInitial := ()
  selectedRegion := ()
  selectedMechanism := ()
  homogeneityTarget := true
  flatnessTarget := false
  patchInitiallyHomogeneous := fun _ _ => True
  acceleratedExpansion := fun _ _ => True
  patchCoversObservedRegion := fun _ _ => True

def outputsWithoutMechanismApplicabilityModel :
    InflationaryPatchCalculationModel Unit Unit Bool Unit Unit :=
  outputsWithoutMechanismApplicability.calculationModelAt () ()

theorem patch_outputs_without_mechanism_applicability_do_not_establish_route :
    outputsWithoutMechanismApplicabilityModel.admissible () () ∧
      outputsWithoutMechanismApplicabilityModel.patchInitiallyHomogeneous
        () () ∧
      outputsWithoutMechanismApplicabilityModel.acceleratedExpansion () () ∧
      outputsWithoutMechanismApplicabilityModel.patchCoversObservedRegion
        () () ∧
      outputsWithoutMechanismApplicabilityModel.mechanismProduces
        () () () true ∧
      outputsWithoutMechanismApplicabilityModel.mechanismProduces
        () () () false ∧
      ¬(outputsWithoutMechanismApplicability
        |>.PatchExpansionRouteApplicableAt
          outputsWithoutMechanismApplicabilityModel) ∧
      ¬(outputsWithoutMechanismApplicability
        |>.EstablishedInflationaryPatchAt
          outputsWithoutMechanismApplicabilityModel) := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_, ?_⟩
  · intro applicable
    exact applicable.1.2.2.1
  · intro established
    exact established.1.2.2.1

inductive TwoInitials where
  | selected
  | other
deriving DecidableEq

def oneInitialSuccess :
    InflationaryPatchContext
      Unit TwoInitials Bool Unit Unit where
  solution :=
    { admissible := fun _ _ => True
      mechanismApplies := fun _ _ _ => True
      mechanismProduces :=
        fun _ _ initial _ => initial = .selected }
  selectedModel := ()
  selectedInitial := .selected
  selectedRegion := ()
  selectedMechanism := ()
  homogeneityTarget := true
  flatnessTarget := false
  patchInitiallyHomogeneous := fun _ initial => initial = .selected
  acceleratedExpansion := fun _ initial => initial = .selected
  patchCoversObservedRegion := fun _ initial => initial = .selected

def oneInitialSuccessModel :
    InflationaryPatchCalculationModel
      Unit TwoInitials Bool Unit Unit :=
  oneInitialSuccess.selectedCalculation

theorem one_patch_success_does_not_establish_global_solution :
    oneInitialSuccess.EstablishedInflationaryPatchAt
        oneInitialSuccessModel ∧
      ¬oneInitialSuccess.solution.Solves
        () () (fun _ => True) := by
  constructor
  · have applicable :
        oneInitialSuccess.PatchExpansionRouteApplicableAt
          oneInitialSuccessModel :=
      ⟨⟨rfl, trivial, trivial, rfl, rfl, rfl⟩,
        (fun _ _ _ _ _ => rfl), (fun _ _ _ => rfl)⟩
    exact
      oneInitialSuccess.applicable_patch_route_establishes_both_targets
        applicable (by decide)
  · intro solves
    have produced :=
      solves .other trivial trivial true trivial
    cases produced

theorem one_patch_success_route :
    oneInitialSuccess.PatchExpansionRouteApplicableAt
      oneInitialSuccessModel :=
  oneInitialSuccess
    |>.established_patch_reconstructs_complete_route
      one_patch_success_does_not_establish_global_solution.1

theorem one_patch_success_realizes_ordinary_structural_explanation :
    oneInitialSuccess.DirectStructuralInflationaryPatchExplanationAt
      oneInitialSuccessModel :=
  oneInitialSuccess
    |>.applicable_patch_route_and_distinct_targets_realize_structural_inflationary_patch_explanation
      one_patch_success_route (by decide)

def absentInflationaryPatchDerivation : Unit → Prop :=
  fun _ => False

/--
A completed two-target patch route and ordinary explanation do not manufacture
a paper-local inflationary derivation.
-/
theorem
    completed_patch_and_ordinary_explanation_without_source_derivation_have_no_source_inflationary_patch_explanation :
    oneInitialSuccess.EstablishedInflationaryPatchAt
        oneInitialSuccessModel ∧
      oneInitialSuccess.DirectStructuralInflationaryPatchExplanationAt
          oneInitialSuccessModel ∧
        ¬(oneInitialSuccess
          |>.DirectSourceStructuralInflationaryPatchExplanationAt
            oneInitialSuccessModel () absentInflationaryPatchDerivation) := by
  refine
    ⟨one_patch_success_does_not_establish_global_solution.1,
      one_patch_success_realizes_ordinary_structural_explanation, ?_⟩
  intro sourceExplanation
  exact
    oneInitialSuccess
      |>.source_structural_inflationary_patch_explanation_exposes_derivation
        sourceExplanation

theorem one_patch_success_realizes_scoped_but_not_global_solution :
    oneInitialSuccess.solution.SolvesAt
        () () .selected oneInitialSuccess.SelectedTargets ∧
      ¬oneInitialSuccess.solution.Solves
        () () oneInitialSuccess.SelectedTargets := by
  constructor
  · exact
      oneInitialSuccess.established_patch_realizes_scoped_solution
        one_patch_success_does_not_establish_global_solution.1
  · intro global
    have produced :=
      global .other trivial trivial true (Or.inl rfl)
    cases produced

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def allPatchClaimsExceptPhysicalFlatness :
    InflationaryPatchInterpretation
      TestTheory TestWorld Unit TwoInitials Bool Unit Unit where
  theoryUsesInflationaryPatchModel := fun _ _ => True
  inflationaryPatchModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .flatnessProduced => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_patch_does_not_supply_theory_model_grounding :
    oneInitialSuccess.EstablishedInflationaryPatchAt
        oneInitialSuccessModel ∧
      ¬oneInitialSuccess.TheoryModelGroundingAt
        allPatchClaimsExceptPhysicalFlatness
          TestTheory.selected TestWorld.selected
            oneInitialSuccessModel := by
  refine
    ⟨one_patch_success_does_not_establish_global_solution.1, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      InflationaryPatchClaim.flatnessProduced
      ⟨one_patch_success_does_not_establish_global_solution.1.1.1,
        one_patch_success_does_not_establish_global_solution.1.2.2.2.2⟩
  exact transferred.2

def allPatchClaimsDeclaredTrue :
    InflationaryPatchInterpretation
      TestTheory TestWorld Unit Unit Bool Unit Unit where
  theoryUsesInflationaryPatchModel := fun _ _ => True
  inflationaryPatchModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedSetupWithoutExpansion :
    InflationaryPatchContext Unit Unit Bool Unit Unit where
  solution :=
    { admissible := fun _ _ => True
      mechanismApplies := fun _ _ _ => True
      mechanismProduces := fun _ _ _ _ => False }
  selectedModel := ()
  selectedInitial := ()
  selectedRegion := ()
  selectedMechanism := ()
  homogeneityTarget := true
  flatnessTarget := false
  patchInitiallyHomogeneous := fun _ _ => True
  acceleratedExpansion := fun _ _ => False
  patchCoversObservedRegion := fun _ _ => False

def selectedSetupWithoutExpansionModel :
    InflationaryPatchCalculationModel Unit Unit Bool Unit Unit :=
  selectedSetupWithoutExpansion.selectedCalculation

def selectedPatchGroundingWithoutExpansionRoute :
    selectedSetupWithoutExpansion.TheoryModelGroundingAt
      allPatchClaimsDeclaredTrue
        TestTheory.selected TestWorld.selected
          selectedSetupWithoutExpansionModel := by
  apply
    selectedSetupWithoutExpansion.theory_model_inputs_establish_grounding
      allPatchClaimsDeclaredTrue
  · exact
      ⟨rfl, trivial, trivial, trivial, by decide⟩
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_patch_route :
    selectedSetupWithoutExpansion.TheoryModelGroundingAt
        allPatchClaimsDeclaredTrue
          TestTheory.selected TestWorld.selected
            selectedSetupWithoutExpansionModel ∧
      ¬selectedSetupWithoutExpansion.PatchExpansionRouteApplicableAt
        selectedSetupWithoutExpansionModel := by
  refine ⟨selectedPatchGroundingWithoutExpansionRoute, ?_⟩
  intro route
  exact route.1.2.2.2.2.1

theorem outputs_without_selected_patch_setup_cannot_ground :
    outputsWithoutAdmissibilityModel.acceleratedExpansion () () ∧
      outputsWithoutAdmissibilityModel.patchCoversObservedRegion () () ∧
        outputsWithoutAdmissibilityModel.mechanismProduces () () () true ∧
          outputsWithoutAdmissibilityModel.mechanismProduces () () () false ∧
            ¬outputsWithoutAdmissibility.TheoryModelGroundingAt
              allPatchClaimsDeclaredTrue
                TestTheory.selected TestWorld.selected
                  outputsWithoutAdmissibilityModel := by
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  intro grounding
  exact
    (outputsWithoutAdmissibility
      |>.theory_model_grounding_exposes_selected_inflationary_patch_setup
        allPatchClaimsDeclaredTrue grounding).2.1

theorem theory_and_world_patch_claims_do_not_reconstruct_patch_route :
    let calculation := outputsWithoutAdmissibilityModel
    let semantic :=
      outputsWithoutAdmissibility.toTheoryModelContext
        allPatchClaimsDeclaredTrue
    let theory :=
      inflationaryPatchTheoryAt TestTheory.selected calculation
    let world :=
      inflationaryPatchWorldAt TestWorld.selected calculation
    (∀ claim,
      semantic.theoryEntails theory claim () ∧
        semantic.trueIn world claim ()) ∧
      ¬outputsWithoutAdmissibility.EstablishedInflationaryPatchAt
        calculation := by
  dsimp
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · exact
      patch_outputs_without_admissibility_do_not_establish_route.2.2.2.2.2.2

/--
If the two selected targets are collapsed into one token, all implication-
valued route data can still hold. The output-led established result and direct
endpoint both reject that collapse.
-/
def coincidentTargetPatch :
    InflationaryPatchContext Unit Unit Unit Unit Unit where
  solution :=
    { admissible := fun _ _ => True
      mechanismApplies := fun _ _ _ => True
      mechanismProduces := fun _ _ _ _ => True }
  selectedModel := ()
  selectedInitial := ()
  selectedRegion := ()
  selectedMechanism := ()
  homogeneityTarget := ()
  flatnessTarget := ()
  patchInitiallyHomogeneous := fun _ _ => True
  acceleratedExpansion := fun _ _ => True
  patchCoversObservedRegion := fun _ _ => True

def coincidentTargetPatchModel :
    InflationaryPatchCalculationModel Unit Unit Unit Unit Unit :=
  coincidentTargetPatch.selectedCalculation

theorem
    coincident_targets_can_make_route_applicable_but_not_establish_patch :
    coincidentTargetPatch.PatchExpansionRouteApplicableAt
        coincidentTargetPatchModel ∧
      ¬coincidentTargetPatch.EstablishedInflationaryPatchAt
          coincidentTargetPatchModel ∧
        ¬coincidentTargetPatchModel.NonvacuousInflationaryPatchAt := by
  refine ⟨?_, ?_, ?_⟩
  · apply coincidentTargetPatch.setup_and_bridges_make_patch_route_applicable
    · rfl
    · simp [InflationaryPatchCalculationModel.Setup,
        coincidentTargetPatchModel, coincidentTargetPatch,
        selectedCalculation, calculationModelAt]
    · intro _admissible _applies _homogeneous _expansion _coverage
      trivial
    · intro _admissible _applies _expansion
      trivial
  · intro established
    exact established.1.2.2.2.2 rfl
  · intro nonvacuous
    exact (nonvacuous_patch_exposes_distinct_targets nonvacuous) rfl

/--
The two implication-valued transfer bridges can both hold when admissibility
is false. They do not satisfy the direct endpoint, which requires the actual
selected setup before using either bridge.
-/
theorem
    implication_valued_bridges_without_setup_are_not_directly_nonvacuous :
    outputsWithoutAdmissibilityModel.HomogeneityTransferBridge ∧
      outputsWithoutAdmissibilityModel.FlatnessTransferBridge ∧
        ¬outputsWithoutAdmissibilityModel.NonvacuousInflationaryPatchAt := by
  constructor
  · intro admissible _applies _homogeneous _expansion _coverage
    simp [outputsWithoutAdmissibilityModel, outputsWithoutAdmissibility,
      calculationModelAt] at admissible
  constructor
  · intro admissible _applies _expansion
    simp [outputsWithoutAdmissibilityModel, outputsWithoutAdmissibility,
      calculationModelAt] at admissible
  · intro nonvacuous
    simpa [outputsWithoutAdmissibilityModel, outputsWithoutAdmissibility,
      selectedCalculation, calculationModelAt] using nonvacuous.1

inductive PatchTarget where
  | homogeneity
  | flatness
  | unselected
deriving DecidableEq

/-!
The finite audit model below mirrors the source-level role separation. One
admissible model and mechanism act on one prepared local region; the two
distinct selected targets are exactly the homogeneity and flatness outcomes.
Every route relation is true only on its selected physical inputs.
-/
def selectedDataContext :
    InflationaryPatchContext Bool Bool PatchTarget Bool Bool where
  solution :=
    { admissible := fun model initial =>
        model = true ∧ initial = true
      mechanismApplies := fun mechanism model initial =>
        mechanism = true ∧ model = true ∧ initial = true
      mechanismProduces := fun mechanism model initial target =>
        mechanism = true ∧ model = true ∧ initial = true ∧
          target ≠ .unselected }
  selectedModel := true
  selectedInitial := true
  selectedRegion := true
  selectedMechanism := true
  homogeneityTarget := .homogeneity
  flatnessTarget := .flatness
  patchInitiallyHomogeneous := fun region initial =>
    region = true ∧ initial = true
  acceleratedExpansion := fun region initial =>
    region = true ∧ initial = true
  patchCoversObservedRegion := fun region initial =>
    region = true ∧ initial = true

def selectedDataCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  selectedDataContext.selectedCalculation

def changedModelCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with model := false }

def changedInitialCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with initial := false }

def changedRegionCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with region := false }

def changedMechanismCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with mechanism := false }

def changedHomogeneityTargetCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with homogeneityTarget := .unselected }

def changedFlatnessTargetCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with flatnessTarget := .unselected }

def changedAdmissibilityCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with admissible := fun _ _ => False }

def changedMechanismApplicabilityCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with
      mechanismApplies := fun _ _ _ => False }

def changedProductionCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with
      mechanismProduces := fun _ _ _ _ => False }

def changedHomogeneityCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with
      patchInitiallyHomogeneous := fun _ _ => False }

def changedExpansionCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with
      acceleratedExpansion := fun _ _ => False }

def changedCoverageCalculation :
    InflationaryPatchCalculationModel
      Bool Bool PatchTarget Bool Bool :=
  { selectedDataCalculation with
      patchCoversObservedRegion := fun _ _ => False }

theorem selected_semantics_model_establishes_inflationary_patch :
    selectedDataContext.EstablishedInflationaryPatchAt
        selectedDataCalculation := by
  have distinct :
      selectedDataCalculation.homogeneityTarget ≠
        selectedDataCalculation.flatnessTarget := by
    simp [selectedDataCalculation, selectedDataContext,
      selectedCalculation, calculationModelAt]
  apply applicable_patch_route_establishes_both_targets
  · apply setup_and_bridges_make_patch_route_applicable
    · rfl
    · simp [InflationaryPatchCalculationModel.Setup,
        selectedDataCalculation, selectedDataContext, selectedCalculation,
        calculationModelAt]
    · intro _admissible _applies _homogeneous _expansion _coverage
      simp [selectedDataCalculation, selectedDataContext,
        selectedCalculation, calculationModelAt]
    · intro _admissible _applies _expansion
      simp [selectedDataCalculation, selectedDataContext,
        selectedCalculation, calculationModelAt]
  · exact distinct

/--
The finite audit model realizes the direct two-target endpoint rather than
merely satisfying exact selected-record equality.
-/
theorem selected_semantics_model_realizes_nonvacuous_inflationary_patch :
    selectedDataCalculation.NonvacuousInflationaryPatchAt :=
  selectedDataContext
    |>.established_patch_exhibits_nonvacuous_inflationary_patch
      selected_semantics_model_establishes_inflationary_patch

/--
Each selected physical index is needed by the direct endpoint itself. This
rules out treating a changed model, initial condition, region, mechanism, or
target as harmless merely because exact record equality already notices it.
-/
theorem all_six_selected_patch_indices_directly_change_nonvacuous_patch :
    selectedDataCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedModelCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedInitialCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedRegionCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedMechanismCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedHomogeneityTargetCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedFlatnessTargetCalculation.NonvacuousInflationaryPatchAt := by
  refine
    ⟨selected_semantics_model_realizes_nonvacuous_inflationary_patch,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [InflationaryPatchCalculationModel.NonvacuousInflationaryPatchAt,
      changedModelCalculation, changedInitialCalculation,
      changedRegionCalculation, changedMechanismCalculation,
      changedHomogeneityTargetCalculation, changedFlatnessTargetCalculation,
      selectedDataCalculation, selectedDataContext, selectedCalculation,
      calculationModelAt]

/--
Each proposition-valued relation family is also needed by the direct
endpoint. In particular, implication-valued bridges do not hide a false setup
or a false produced target.
-/
theorem all_six_patch_relation_families_directly_change_nonvacuous_patch :
    selectedDataCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedAdmissibilityCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedMechanismApplicabilityCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedProductionCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedHomogeneityCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedExpansionCalculation.NonvacuousInflationaryPatchAt ∧
      ¬changedCoverageCalculation.NonvacuousInflationaryPatchAt := by
  refine
    ⟨selected_semantics_model_realizes_nonvacuous_inflationary_patch,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [InflationaryPatchCalculationModel.NonvacuousInflationaryPatchAt,
      changedAdmissibilityCalculation,
      changedMechanismApplicabilityCalculation,
      changedProductionCalculation, changedHomogeneityCalculation,
      changedExpansionCalculation, changedCoverageCalculation,
      selectedDataCalculation, selectedDataContext, selectedCalculation,
      calculationModelAt]

theorem all_six_selected_patch_indices_are_semantically_active :
    let selected := selectedDataCalculation
    selected.admissible selected.model selected.initial ∧
      ¬changedModelCalculation.admissible
        changedModelCalculation.model changedModelCalculation.initial ∧
      selected.admissible selected.model selected.initial ∧
      ¬changedInitialCalculation.admissible
        changedInitialCalculation.model changedInitialCalculation.initial ∧
      selected.patchInitiallyHomogeneous selected.region selected.initial ∧
      ¬changedRegionCalculation.patchInitiallyHomogeneous
        changedRegionCalculation.region changedRegionCalculation.initial ∧
      selected.mechanismApplies
        selected.mechanism selected.model selected.initial ∧
      ¬changedMechanismCalculation.mechanismApplies
        changedMechanismCalculation.mechanism
          changedMechanismCalculation.model
            changedMechanismCalculation.initial ∧
      selected.mechanismProduces
        selected.mechanism selected.model selected.initial
          selected.homogeneityTarget ∧
      ¬changedHomogeneityTargetCalculation.mechanismProduces
        changedHomogeneityTargetCalculation.mechanism
          changedHomogeneityTargetCalculation.model
            changedHomogeneityTargetCalculation.initial
              changedHomogeneityTargetCalculation.homogeneityTarget ∧
      selected.mechanismProduces
        selected.mechanism selected.model selected.initial
          selected.flatnessTarget ∧
      ¬changedFlatnessTargetCalculation.mechanismProduces
        changedFlatnessTargetCalculation.mechanism
          changedFlatnessTargetCalculation.model
            changedFlatnessTargetCalculation.initial
              changedFlatnessTargetCalculation.flatnessTarget := by
  dsimp
  simp [selectedDataCalculation, changedModelCalculation,
    changedInitialCalculation, changedRegionCalculation,
    changedMechanismCalculation, changedHomogeneityTargetCalculation,
    changedFlatnessTargetCalculation, selectedDataContext,
    selectedCalculation, calculationModelAt]

theorem all_six_patch_relation_families_change_selected_route_semantics :
    let selected := selectedDataCalculation
    selected.admissible true true ∧
      ¬changedAdmissibilityCalculation.admissible true true ∧
      selected.mechanismApplies true true true ∧
      ¬changedMechanismApplicabilityCalculation.mechanismApplies
        true true true ∧
      selected.mechanismProduces true true true .homogeneity ∧
      selected.mechanismProduces true true true .flatness ∧
      ¬changedProductionCalculation.mechanismProduces
        true true true .homogeneity ∧
      ¬changedProductionCalculation.mechanismProduces
        true true true .flatness ∧
      selected.patchInitiallyHomogeneous true true ∧
      ¬changedHomogeneityCalculation.patchInitiallyHomogeneous true true ∧
      selected.acceleratedExpansion true true ∧
      ¬changedExpansionCalculation.acceleratedExpansion true true ∧
      selected.patchCoversObservedRegion true true ∧
      ¬changedCoverageCalculation.patchCoversObservedRegion true true := by
  dsimp
  simp [selectedDataCalculation, changedAdmissibilityCalculation,
    changedMechanismApplicabilityCalculation, changedProductionCalculation,
    changedHomogeneityCalculation, changedExpansionCalculation,
    changedCoverageCalculation, selectedDataContext, selectedCalculation,
    calculationModelAt]

theorem selected_patch_indices_and_relations_are_not_semantically_inert :
    selectedDataContext.SelectedInflationaryPatchDataAt
        selectedDataCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedModelCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedInitialCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedRegionCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedMechanismCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedHomogeneityTargetCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedFlatnessTargetCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedAdmissibilityCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedMechanismApplicabilityCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedProductionCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedHomogeneityCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedExpansionCalculation ∧
      ¬selectedDataContext.SelectedInflationaryPatchDataAt
        changedCoverageCalculation := by
  refine
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.model) selected
    simp [changedModelCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.initial) selected
    simp [changedInitialCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.region) selected
    simp [changedRegionCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.mechanism) selected
    simp [changedMechanismCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.homogeneityTarget) selected
    simp [changedHomogeneityTargetCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.flatnessTarget) selected
    simp [changedFlatnessTargetCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at changed
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.admissible) selected)
          true)
        true
    simp [changedAdmissibilityCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg (fun model => model.mechanismApplies) selected)
            true)
          true)
        true
    simp [changedMechanismApplicabilityCalculation,
      selectedDataCalculation, selectedDataContext, selectedCalculation,
      calculationModelAt]
      at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg (fun model => model.mechanismProduces) selected)
              true)
            true)
          true)
        PatchTarget.homogeneity
    simp [changedProductionCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg
            (fun model => model.patchInitiallyHomogeneous)
            selected)
          true)
        true
    simp [changedHomogeneityCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.acceleratedExpansion) selected)
          true)
        true
    simp [changedExpansionCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg
            (fun model => model.patchCoversObservedRegion)
            selected)
          true)
        true
    simp [changedCoverageCalculation, selectedDataCalculation,
      selectedDataContext, selectedCalculation, calculationModelAt] at atFalse

inductive PhysicalInflationModel where
  | supercooledFirstOrderFalseVacuumCosmology
  | radiativelyInducedThermalFluctuationCosmology
deriving DecidableEq, Repr

inductive PhysicalInflationInitial where
  | stronglySupercooledMetastableFalseVacuum
  | nearColemanWeinbergThermalFluctuation
deriving DecidableEq, Repr

inductive PhysicalInflationTarget where
  | observedHorizonHomogeneity
  | observedSpatialFlatness
  | suppressedMagneticMonopoleAbundance
  | postTransitionThermalEntropy
deriving DecidableEq, Repr

inductive PhysicalInflationMechanism where
  | slowFirstOrderFalseVacuumBubbleExpansion
  | nearFlatThermalFluctuationRegionExpansion
deriving DecidableEq, Repr

inductive PhysicalInflationRegion where
  | initiallyHomogeneousFalseVacuumPatch
  | approximatelyConstantThermalFluctuationRegion
  | underexpandedThermalFluctuationRegion
deriving DecidableEq, Repr

inductive PhysicalInflationPhase where
  | metastableSymmetricFalseVacuum
  | radiativelyFlattenedBrokenPhase
deriving DecidableEq, Repr

inductive PhysicalInflationTransitionOutcome where
  | disconnectedFirstOrderBubbleClusters
  | approximatelyHomogeneousFluctuationRegionReplacement
deriving DecidableEq, Repr

inductive PhysicalInflationDeferredObligation where
  | originalSharpNucleationTrigger
  | originalGravitationalParticleProduction
  | fluctuationCurvatureCorrections
  | fluctuationThermalEquilibration
  | fluctuationBaryogenesis
deriving DecidableEq, Repr

inductive PhysicalInflationObligationStatus where
  | notApplicable
  | deferred
  | established
deriving DecidableEq, Repr

def physicalInflationInitialRegionRadiusUnitsAt :
    PhysicalInflationRegion → Nat
  | .initiallyHomogeneousFalseVacuumPatch => 1
  | .approximatelyConstantThermalFluctuationRegion => 1
  | .underexpandedThermalFluctuationRegion => 1

def physicalInflationExpandedRegionRadiusUnitsAt :
    PhysicalInflationRegion → Nat
  | .initiallyHomogeneousFalseVacuumPatch => 100
  | .approximatelyConstantThermalFluctuationRegion => 1000
  | .underexpandedThermalFluctuationRegion => 5

def physicalInflationObservedRegionRadiusThreshold : Nat := 10

def physicalInflationRegionCoversObservationAt
    (region : PhysicalInflationRegion) : Prop :=
  physicalInflationObservedRegionRadiusThreshold ≤
    physicalInflationExpandedRegionRadiusUnitsAt region

def physicalInflationTransitionOutcomeAt :
    PhysicalInflationModel → PhysicalInflationMechanism →
      PhysicalInflationTransitionOutcome → Prop
  | .supercooledFirstOrderFalseVacuumCosmology,
      .slowFirstOrderFalseVacuumBubbleExpansion,
      .disconnectedFirstOrderBubbleClusters => True
  | .radiativelyInducedThermalFluctuationCosmology,
      .slowFirstOrderFalseVacuumBubbleExpansion,
      .disconnectedFirstOrderBubbleClusters => True
  | .radiativelyInducedThermalFluctuationCosmology,
      .nearFlatThermalFluctuationRegionExpansion,
      .approximatelyHomogeneousFluctuationRegionReplacement => True
  | _, _, _ => False

def physicalInflationObligationStatusAt :
    PhysicalInflationModel → PhysicalInflationDeferredObligation →
      PhysicalInflationObligationStatus
  | .supercooledFirstOrderFalseVacuumCosmology,
      .originalSharpNucleationTrigger => .deferred
  | .supercooledFirstOrderFalseVacuumCosmology,
      .originalGravitationalParticleProduction => .deferred
  | .radiativelyInducedThermalFluctuationCosmology,
      .fluctuationCurvatureCorrections => .deferred
  | .radiativelyInducedThermalFluctuationCosmology,
      .fluctuationThermalEquilibration => .deferred
  | .radiativelyInducedThermalFluctuationCosmology,
      .fluctuationBaryogenesis => .deferred
  | _, _ => .notApplicable

def physicalInflationPostTransitionAccountingCompleteAt
    (model : PhysicalInflationModel) : Prop :=
  ∀ obligation,
    physicalInflationObligationStatusAt model obligation ≠ .deferred

def physicalGuthFalseVacuumPatchContext :
    InflationaryPatchContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion where
  solution :=
    { admissible := fun model initial =>
        match model, initial with
        | .supercooledFirstOrderFalseVacuumCosmology,
            .stronglySupercooledMetastableFalseVacuum => True
        | .radiativelyInducedThermalFluctuationCosmology,
            .nearColemanWeinbergThermalFluctuation => True
        | _, _ => False
      mechanismApplies := fun mechanism model initial =>
        match mechanism, model, initial with
        | .slowFirstOrderFalseVacuumBubbleExpansion,
            .supercooledFirstOrderFalseVacuumCosmology,
            .stronglySupercooledMetastableFalseVacuum => True
        | .nearFlatThermalFluctuationRegionExpansion,
            .radiativelyInducedThermalFluctuationCosmology,
            .nearColemanWeinbergThermalFluctuation => True
        | _, _, _ => False
      mechanismProduces := fun mechanism model initial target =>
        match mechanism, model, initial, target with
        | .slowFirstOrderFalseVacuumBubbleExpansion,
            .supercooledFirstOrderFalseVacuumCosmology,
            .stronglySupercooledMetastableFalseVacuum,
            .observedHorizonHomogeneity => True
        | .slowFirstOrderFalseVacuumBubbleExpansion,
            .supercooledFirstOrderFalseVacuumCosmology,
            .stronglySupercooledMetastableFalseVacuum,
            .observedSpatialFlatness => True
        | .nearFlatThermalFluctuationRegionExpansion,
            .radiativelyInducedThermalFluctuationCosmology,
            .nearColemanWeinbergThermalFluctuation,
            .observedHorizonHomogeneity => True
        | .nearFlatThermalFluctuationRegionExpansion,
            .radiativelyInducedThermalFluctuationCosmology,
            .nearColemanWeinbergThermalFluctuation,
            .observedSpatialFlatness => True
        | _, _, _, _ => False }
  selectedModel := .supercooledFirstOrderFalseVacuumCosmology
  selectedInitial := .stronglySupercooledMetastableFalseVacuum
  selectedRegion := .initiallyHomogeneousFalseVacuumPatch
  selectedMechanism := .slowFirstOrderFalseVacuumBubbleExpansion
  homogeneityTarget := .observedHorizonHomogeneity
  flatnessTarget := .observedSpatialFlatness
  patchInitiallyHomogeneous := fun region initial =>
    match region, initial with
    | .initiallyHomogeneousFalseVacuumPatch,
        .stronglySupercooledMetastableFalseVacuum => True
    | .approximatelyConstantThermalFluctuationRegion,
        .nearColemanWeinbergThermalFluctuation => True
    | .underexpandedThermalFluctuationRegion,
        .nearColemanWeinbergThermalFluctuation => True
    | _, _ => False
  acceleratedExpansion := fun region initial =>
    match region, initial with
    | .initiallyHomogeneousFalseVacuumPatch,
        .stronglySupercooledMetastableFalseVacuum => True
    | .approximatelyConstantThermalFluctuationRegion,
        .nearColemanWeinbergThermalFluctuation => True
    | .underexpandedThermalFluctuationRegion,
        .nearColemanWeinbergThermalFluctuation => True
    | _, _ => False
  patchCoversObservedRegion := fun region initial =>
    match region, initial with
    | .initiallyHomogeneousFalseVacuumPatch,
        .stronglySupercooledMetastableFalseVacuum =>
          physicalInflationRegionCoversObservationAt region
    | .approximatelyConstantThermalFluctuationRegion,
        .nearColemanWeinbergThermalFluctuation =>
          physicalInflationRegionCoversObservationAt region
    | .underexpandedThermalFluctuationRegion,
        .nearColemanWeinbergThermalFluctuation =>
          physicalInflationRegionCoversObservationAt region
    | _, _ => False

def physicalGuthFalseVacuumPatchModel :=
  physicalGuthFalseVacuumPatchContext.selectedCalculation

def physicalFalseVacuumPatchWithoutExpansionContext :
    InflationaryPatchContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion :=
  { physicalGuthFalseVacuumPatchContext with
    acceleratedExpansion := fun region initial =>
      match region, initial with
      | .approximatelyConstantThermalFluctuationRegion,
          .nearColemanWeinbergThermalFluctuation => True
      | _, _ => False }

def physicalFalseVacuumPatchWithoutExpansionModel :=
  physicalFalseVacuumPatchWithoutExpansionContext.selectedCalculation

def physicalFalseVacuumPatchWithoutHomogeneityTransferContext :
    InflationaryPatchContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion :=
  { physicalGuthFalseVacuumPatchContext with
    solution :=
      { physicalGuthFalseVacuumPatchContext.solution with
        mechanismProduces := fun mechanism model initial target =>
          match mechanism, model, initial, target with
          | .slowFirstOrderFalseVacuumBubbleExpansion,
              .supercooledFirstOrderFalseVacuumCosmology,
              .stronglySupercooledMetastableFalseVacuum,
              .observedSpatialFlatness => True
          | .nearFlatThermalFluctuationRegionExpansion,
              .radiativelyInducedThermalFluctuationCosmology,
              .nearColemanWeinbergThermalFluctuation,
              .observedHorizonHomogeneity => True
          | .nearFlatThermalFluctuationRegionExpansion,
              .radiativelyInducedThermalFluctuationCosmology,
              .nearColemanWeinbergThermalFluctuation,
              .observedSpatialFlatness => True
          | _, _, _, _ => False } }

def physicalFalseVacuumPatchWithoutHomogeneityTransferModel :=
  physicalFalseVacuumPatchWithoutHomogeneityTransferContext.selectedCalculation

def physicalFalseVacuumPatchWithoutFlatnessTransferContext :
    InflationaryPatchContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion :=
  { physicalGuthFalseVacuumPatchContext with
    solution :=
      { physicalGuthFalseVacuumPatchContext.solution with
        mechanismProduces := fun mechanism model initial target =>
          match mechanism, model, initial, target with
          | .slowFirstOrderFalseVacuumBubbleExpansion,
              .supercooledFirstOrderFalseVacuumCosmology,
              .stronglySupercooledMetastableFalseVacuum,
              .observedHorizonHomogeneity => True
          | .nearFlatThermalFluctuationRegionExpansion,
              .radiativelyInducedThermalFluctuationCosmology,
              .nearColemanWeinbergThermalFluctuation,
              .observedHorizonHomogeneity => True
          | .nearFlatThermalFluctuationRegionExpansion,
              .radiativelyInducedThermalFluctuationCosmology,
              .nearColemanWeinbergThermalFluctuation,
              .observedSpatialFlatness => True
          | _, _, _, _ => False } }

def physicalFalseVacuumPatchWithoutFlatnessTransferModel :=
  physicalFalseVacuumPatchWithoutFlatnessTransferContext.selectedCalculation

def physicalAlbrechtSteinhardtFluctuationPatchContext :
    InflationaryPatchContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion :=
  { physicalGuthFalseVacuumPatchContext with
    selectedModel := .radiativelyInducedThermalFluctuationCosmology
    selectedInitial := .nearColemanWeinbergThermalFluctuation
    selectedRegion := .approximatelyConstantThermalFluctuationRegion
    selectedMechanism := .nearFlatThermalFluctuationRegionExpansion }

def physicalAlbrechtSteinhardtFluctuationPatchModel :=
  physicalAlbrechtSteinhardtFluctuationPatchContext.selectedCalculation

def physicalFluctuationPatchWithoutFlatPotentialContext :
    InflationaryPatchContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion :=
  { physicalAlbrechtSteinhardtFluctuationPatchContext with
    solution :=
      { physicalAlbrechtSteinhardtFluctuationPatchContext.solution with
        mechanismApplies := fun mechanism model initial =>
          match mechanism, model, initial with
          | .slowFirstOrderFalseVacuumBubbleExpansion,
              .supercooledFirstOrderFalseVacuumCosmology,
              .stronglySupercooledMetastableFalseVacuum => True
          | _, _, _ => False } }

def physicalFluctuationPatchWithoutFlatPotentialModel :=
  physicalFluctuationPatchWithoutFlatPotentialContext.selectedCalculation

def physicalFluctuationPatchWithoutObservedCoverageContext :
    InflationaryPatchContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion :=
  { physicalAlbrechtSteinhardtFluctuationPatchContext with
    selectedRegion := .underexpandedThermalFluctuationRegion }

def physicalFluctuationPatchWithoutObservedCoverageModel :=
  physicalFluctuationPatchWithoutObservedCoverageContext.selectedCalculation

def physicalFluctuationPatchWithFirstOrderBubbleMechanismContext :
    InflationaryPatchContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion :=
  { physicalAlbrechtSteinhardtFluctuationPatchContext with
    selectedMechanism := .slowFirstOrderFalseVacuumBubbleExpansion }

def physicalFluctuationPatchWithFirstOrderBubbleMechanismModel :=
  physicalFluctuationPatchWithFirstOrderBubbleMechanismContext.selectedCalculation

def physicalFluctuationPatchWithCoincidentTargetsContext :
    InflationaryPatchContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion :=
  { physicalAlbrechtSteinhardtFluctuationPatchContext with
    flatnessTarget := .observedHorizonHomogeneity }

def physicalFluctuationPatchWithCoincidentTargetsModel :=
  physicalFluctuationPatchWithCoincidentTargetsContext.selectedCalculation

theorem
    inflationary_patches_distinguish_false_vacua_fluctuation_regions_exit_failure_and_deferred_physics :
    physicalGuthFalseVacuumPatchModel.model ≠
        physicalAlbrechtSteinhardtFluctuationPatchModel.model ∧
      physicalGuthFalseVacuumPatchModel.initial ≠
          physicalAlbrechtSteinhardtFluctuationPatchModel.initial ∧
        physicalGuthFalseVacuumPatchModel.region ≠
            physicalAlbrechtSteinhardtFluctuationPatchModel.region ∧
          physicalGuthFalseVacuumPatchModel.mechanism ≠
              physicalAlbrechtSteinhardtFluctuationPatchModel.mechanism ∧
            physicalGuthFalseVacuumPatchModel.homogeneityTarget =
                physicalAlbrechtSteinhardtFluctuationPatchModel.homogeneityTarget ∧
              physicalGuthFalseVacuumPatchModel.flatnessTarget =
                  physicalAlbrechtSteinhardtFluctuationPatchModel.flatnessTarget ∧
                physicalInflationInitialRegionRadiusUnitsAt
                    .approximatelyConstantThermalFluctuationRegion = 1 ∧
                  physicalInflationExpandedRegionRadiusUnitsAt
                      .approximatelyConstantThermalFluctuationRegion = 1000 ∧
                    physicalInflationRegionCoversObservationAt
                        .approximatelyConstantThermalFluctuationRegion ∧
                      ¬physicalInflationRegionCoversObservationAt
                          .underexpandedThermalFluctuationRegion ∧
                        ¬physicalFalseVacuumPatchWithoutExpansionModel.NonvacuousInflationaryPatchAt ∧
                          ¬physicalFalseVacuumPatchWithoutHomogeneityTransferModel.NonvacuousInflationaryPatchAt ∧
                            ¬physicalFalseVacuumPatchWithoutFlatnessTransferModel.NonvacuousInflationaryPatchAt ∧
                              ¬physicalFluctuationPatchWithoutFlatPotentialModel.NonvacuousInflationaryPatchAt ∧
                                ¬physicalFluctuationPatchWithoutObservedCoverageModel.NonvacuousInflationaryPatchAt ∧
                                  ¬physicalFluctuationPatchWithFirstOrderBubbleMechanismModel.NonvacuousInflationaryPatchAt ∧
                                    ¬physicalFluctuationPatchWithCoincidentTargetsModel.NonvacuousInflationaryPatchAt ∧
                                      physicalInflationTransitionOutcomeAt
                                          .supercooledFirstOrderFalseVacuumCosmology
                                            .slowFirstOrderFalseVacuumBubbleExpansion
                                              .disconnectedFirstOrderBubbleClusters ∧
                                        ¬physicalInflationTransitionOutcomeAt
                                            .supercooledFirstOrderFalseVacuumCosmology
                                              .slowFirstOrderFalseVacuumBubbleExpansion
                                                .approximatelyHomogeneousFluctuationRegionReplacement ∧
                                          physicalInflationTransitionOutcomeAt
                                              .radiativelyInducedThermalFluctuationCosmology
                                                .nearFlatThermalFluctuationRegionExpansion
                                                  .approximatelyHomogeneousFluctuationRegionReplacement ∧
                                            physicalInflationObligationStatusAt
                                                .supercooledFirstOrderFalseVacuumCosmology
                                                  .originalSharpNucleationTrigger = .deferred ∧
                                              physicalInflationObligationStatusAt
                                                  .supercooledFirstOrderFalseVacuumCosmology
                                                    .originalGravitationalParticleProduction = .deferred ∧
                                                physicalInflationObligationStatusAt
                                                    .radiativelyInducedThermalFluctuationCosmology
                                                      .fluctuationCurvatureCorrections = .deferred ∧
                                                  physicalInflationObligationStatusAt
                                                      .radiativelyInducedThermalFluctuationCosmology
                                                        .fluctuationThermalEquilibration = .deferred ∧
                                                    physicalInflationObligationStatusAt
                                                        .radiativelyInducedThermalFluctuationCosmology
                                                          .fluctuationBaryogenesis = .deferred ∧
                                                      ¬physicalInflationPostTransitionAccountingCompleteAt
                                                          .supercooledFirstOrderFalseVacuumCosmology ∧
                                                        ¬physicalInflationPostTransitionAccountingCompleteAt
                                                            .radiativelyInducedThermalFluctuationCosmology ∧
                                                          physicalGuthFalseVacuumPatchContext.EstablishedInflationaryPatchAt
                                                              physicalGuthFalseVacuumPatchModel ∧
                                                            physicalAlbrechtSteinhardtFluctuationPatchContext.EstablishedInflationaryPatchAt
                                                              physicalAlbrechtSteinhardtFluctuationPatchModel := by
  simp [physicalGuthFalseVacuumPatchModel,
    physicalGuthFalseVacuumPatchContext,
    physicalAlbrechtSteinhardtFluctuationPatchModel,
    physicalAlbrechtSteinhardtFluctuationPatchContext,
    physicalFalseVacuumPatchWithoutExpansionModel,
    physicalFalseVacuumPatchWithoutExpansionContext,
    physicalFalseVacuumPatchWithoutHomogeneityTransferModel,
    physicalFalseVacuumPatchWithoutHomogeneityTransferContext,
    physicalFalseVacuumPatchWithoutFlatnessTransferModel,
    physicalFalseVacuumPatchWithoutFlatnessTransferContext,
    physicalFluctuationPatchWithoutFlatPotentialModel,
    physicalFluctuationPatchWithoutFlatPotentialContext,
    physicalFluctuationPatchWithoutObservedCoverageModel,
    physicalFluctuationPatchWithoutObservedCoverageContext,
    physicalFluctuationPatchWithFirstOrderBubbleMechanismModel,
    physicalFluctuationPatchWithFirstOrderBubbleMechanismContext,
    physicalFluctuationPatchWithCoincidentTargetsModel,
    physicalFluctuationPatchWithCoincidentTargetsContext,
    physicalInflationInitialRegionRadiusUnitsAt,
    physicalInflationExpandedRegionRadiusUnitsAt,
    physicalInflationObservedRegionRadiusThreshold,
    physicalInflationRegionCoversObservationAt,
    physicalInflationTransitionOutcomeAt,
    physicalInflationObligationStatusAt,
    physicalInflationPostTransitionAccountingCompleteAt,
    InflationaryPatchCalculationModel.NonvacuousInflationaryPatchAt,
    EstablishedInflationaryPatchAt,
    SelectedInflationaryPatchSetupAt, SelectedInflationaryPatchDataAt,
    selectedCalculation, calculationModelAt]
  exact
    ⟨⟨.originalSharpNucleationTrigger, rfl⟩,
      ⟨.fluctuationCurvatureCorrections, rfl⟩⟩

end Countermodels

end InflationaryPatchContext

end PhysicsLogic.Framework
