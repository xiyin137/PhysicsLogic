import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.Linarith

/-!
# Stability of Trapped Surfaces

Penrose 1965 and Hawking 1965 independently use the same narrow robustness
inference.  A reference configuration contains a closed trapped surface in a
selected time direction.  A target configuration is a controlled departure
from the reference, and a paper-local stability calculation shows that a
selected target surface remains closed and trapped.

Penrose controls departures from a spherical collapse reference. Hawking
uses a finite positive convergence margin and a perturbation small relative
to that margin. Their common component geometry below computes expansion
from actual normal-area variations and controls both families at every point.
Ambient Lorentzian geometry, chart compatibility, metric-to-expansion error
estimates, geodesic focusing, and spacetime incompleteness remain separate.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

/-! ## Common normal-area geometry

The two source papers independently need a compact two-surface, actual null
normal directions, and the first variation of the same local area field.
These are component readouts, not a construction of their ambient spacetimes
or an identification of local frames across manifold charts.
-/

namespace NullSurfaceGeometry

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Manifold

abbrev SurfaceCoordinate := EuclideanSpace Real (Fin 2)

abbrev NormalCoordinate := Fin 4 -> Real

abbrev RoundPoint := Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1

abbrev nullFrameMetric (left right : NormalCoordinate) : Real :=
  left 0 * right 1 + left 1 * right 0 - left 2 * right 2 - left 3 * right 3

structure NullSurfaceReadout where
  Point : Type
  topology : TopologicalSpace Point
  charts : @ChartedSpace SurfaceCoordinate inferInstance Point topology
  frameAt : Point -> NormalCoordinate ≃ₗ[Real] NormalCoordinate
  futureTimeAt : Point -> NormalCoordinate
  tangentAt : Point -> Fin 2 -> NormalCoordinate
  normalAt : Point -> Bool -> NormalCoordinate
  initialParameter : Real
  areaNearAt : Point -> NormalCoordinate -> Real
  normalFlowAt : Point -> Bool -> Real -> NormalCoordinate

inductive TimeOrientation
  | future
  | past
  deriving DecidableEq

@[simp] def HasTimeOrientation : TimeOrientation -> Real -> Prop
  | .future, scalar => 0 < scalar
  | .past, scalar => scalar < 0

namespace NullSurfaceReadout

abbrev metricAt (data : NullSurfaceReadout) (point : data.Point)
    (left right : NormalCoordinate) : Real :=
  nullFrameMetric (data.frameAt point left) (data.frameAt point right)

def ClosedSurfaceDomainAt (data : NullSurfaceReadout) : Prop :=
  letI := data.topology
  letI := data.charts
  Nonempty data.Point ∧ CompactSpace data.Point ∧ T2Space data.Point ∧
    IsManifold (𝓡 2) 1 data.Point

abbrev initialAreaAt (data : NullSurfaceReadout) (point : data.Point) : Real :=
  data.areaNearAt point 0

abbrev areaAt (data : NullSurfaceReadout) (point : data.Point) (family : Bool) (parameter : Real) : Real :=
  data.areaNearAt point (data.normalFlowAt point family parameter)

abbrev InitialNormalAreaAt (data : NullSurfaceReadout) (point : data.Point) : Prop :=
  0 < data.initialAreaAt point ∧
    DifferentiableAt Real (data.areaNearAt point) 0 ∧
      ∀ family,
        data.normalFlowAt point family data.initialParameter = 0 ∧
          HasDerivAt (data.normalFlowAt point family) (data.normalAt point family) data.initialParameter

def RegularGeometryAt (data : NullSurfaceReadout) (orientation : TimeOrientation) : Prop :=
  data.ClosedSurfaceDomainAt ∧
    ∀ point,
      0 < data.metricAt point (data.futureTimeAt point) (data.futureTimeAt point) ∧
      (∀ first second : Real, (first, second) ≠ (0, 0) ->
        data.metricAt point
          (first • data.tangentAt point 0 + second • data.tangentAt point 1)
          (first • data.tangentAt point 0 + second • data.tangentAt point 1) < 0) ∧
      0 < data.metricAt point (data.normalAt point false) (data.normalAt point true) ∧
      (∀ family,
        data.metricAt point (data.normalAt point family) (data.normalAt point family) = 0 ∧
        HasTimeOrientation orientation (data.metricAt point (data.futureTimeAt point) (data.normalAt point family)) ∧
          ∀ tangent, data.metricAt point (data.normalAt point family) (data.tangentAt point tangent) = 0) ∧
      data.InitialNormalAreaAt point

abbrev expansionAt (data : NullSurfaceReadout) (point : data.Point) (family : Bool) : Real :=
  deriv (data.areaAt point family) data.initialParameter / data.initialAreaAt point

abbrev convergenceAt (data : NullSurfaceReadout) (point : data.Point) (family : Bool) : Real :=
  -data.expansionAt point family / 2

def BothFamiliesContractAt (data : NullSurfaceReadout) : Prop :=
  ∀ point family, data.expansionAt point family < 0

def ContinuousInitialConvergenceAt (data : NullSurfaceReadout) : Prop :=
  letI := data.topology
  ∀ family : Bool, Continuous (fun point => data.convergenceAt point family)

def UniformInitialConvergenceMarginAt (data : NullSurfaceReadout) : Prop :=
  ∃ margin : Real, 0 < margin ∧ ∀ point family, margin ≤ data.convergenceAt point family

def NonvacuousOrientedTrappingAt (data : NullSurfaceReadout) (orientation : TimeOrientation) : Prop :=
  data.RegularGeometryAt orientation ∧ data.BothFamiliesContractAt

def ClosedSpacelikeDomainAt (data : NullSurfaceReadout) : Prop :=
  data.ClosedSurfaceDomainAt ∧
    ∀ point, ∀ first second : Real, (first, second) ≠ (0, 0) ->
      data.metricAt point
        (first • data.tangentAt point 0 + second • data.tangentAt point 1)
        (first • data.tangentAt point 0 + second • data.tangentAt point 1) < 0

theorem regular_normal_geometry_has_a_closed_spacelike_domain
    (data : NullSurfaceReadout) (orientation : TimeOrientation)
    (regular : data.RegularGeometryAt orientation) : data.ClosedSpacelikeDomainAt :=
  ⟨regular.1, fun point => (regular.2 point).2.1⟩

theorem the_area_profile_derivative_uses_its_actual_normal
    (data : NullSurfaceReadout) (orientation : TimeOrientation) (regular : data.RegularGeometryAt orientation)
    (point : data.Point) (family : Bool) :
    HasDerivAt (data.areaAt point family)
      ((fderiv Real (data.areaNearAt point) 0) (data.normalAt point family))
      data.initialParameter := by
  have initial := ((regular.2 point).2.2.2.2.2.2 family).1
  have flow := ((regular.2 point).2.2.2.2.2.2 family).2
  have area := (regular.2 point).2.2.2.2.2.1
  have atStart : DifferentiableAt Real (data.areaNearAt point)
      (data.normalFlowAt point family data.initialParameter) := by simpa [initial] using area
  simpa [areaAt, initial] using atStart.hasFDerivAt.comp_hasDerivAt data.initialParameter flow

theorem oriented_trapping_has_positive_convergence
    (data : NullSurfaceReadout) (orientation : TimeOrientation)
    (trapped : data.NonvacuousOrientedTrappingAt orientation)
    (point : data.Point) (family : Bool) : 0 < data.convergenceAt point family := by
  unfold convergenceAt
  exact div_pos (neg_pos.mpr (trapped.2 point family)) (by norm_num)

theorem compact_continuous_trapping_has_a_uniform_convergence_margin
    (data : NullSurfaceReadout) (orientation : TimeOrientation)
    (trapped : data.NonvacuousOrientedTrappingAt orientation)
    (continuous : ContinuousInitialConvergenceAt data) :
    UniformInitialConvergenceMarginAt data := by
  letI := data.topology
  letI : CompactSpace data.Point := trapped.1.1.2.1
  have minimum (family : Bool) : ∃ margin : Real, 0 < margin ∧
      ∀ point : data.Point, margin ≤ data.convergenceAt point family := by
    obtain ⟨margin, positive, lower⟩ := isCompact_univ.exists_forall_le'
      (continuous family).continuousOn
      (fun point (_mem : point ∈ (Set.univ : Set data.Point)) =>
        data.oriented_trapping_has_positive_convergence orientation trapped point family)
    exact ⟨margin, positive, fun point => lower point (Set.mem_univ _)⟩
  obtain ⟨first, firstPositive, firstBound⟩ := minimum false
  obtain ⟨second, secondPositive, secondBound⟩ := minimum true
  refine ⟨min first second, lt_min firstPositive secondPositive, ?_⟩
  intro point family
  cases family
  · exact (min_le_left _ _).trans (firstBound point)
  · exact (min_le_right _ _).trans (secondBound point)

/-- The reference values are pulled back to the target surface point by point.
An error estimate for one normal or one point is not sufficient. -/
theorem uniform_margin_and_pointwise_error_preserve_trapping
    (data : NullSurfaceReadout) (orientation : TimeOrientation)
    (reference : data.Point -> Bool -> Real) (margin error : Real)
    (regular : data.RegularGeometryAt orientation)
    (referenceLower : ∀ point family, margin ≤ reference point family)
    (errorSmall : error < margin)
    (controlled : ∀ point family, |data.convergenceAt point family - reference point family| ≤ error) :
    data.NonvacuousOrientedTrappingAt orientation ∧
      0 < margin - error ∧ ∀ point family, margin - error ≤ data.convergenceAt point family := by
  have residualPositive : 0 < margin - error := sub_pos.mpr errorSmall
  have lower (point : data.Point) (family : Bool) :
      margin - error ≤ data.convergenceAt point family := by
    have referenceBound := referenceLower point family
    have errorBound := (abs_le.mp (controlled point family)).1
    linarith
  refine ⟨⟨regular, ?_⟩, residualPositive, lower⟩
  intro point family
  have positive := lt_of_lt_of_le residualPositive (lower point family)
  change 0 < -data.expansionAt point family / 2 at positive
  linarith

end NullSurfaceReadout

end

end NullSurfaceGeometry

universe
  uDescription uConfiguration uSpacetime uSurface uDirection uRegime
  uTheory uWorld uDerivation

/--
The proof-free model retains all nine selected physical indices and all five
relation families consumed by the shared route. It contains no proof that
either surface is trapped, that the target is controlled, or that the
stability calculation succeeds.
-/
structure TrappedSurfaceStabilityCalculationModel
    (Description : Type uDescription)
    (Configuration : Type uConfiguration)
    (Spacetime : Type uSpacetime)
    (Surface : Type uSurface)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  description : Description
  referenceConfiguration : Configuration
  targetConfiguration : Configuration
  referenceSpacetime : Spacetime
  targetSpacetime : Spacetime
  referenceSurface : Surface
  targetSurface : Surface
  direction : Direction
  regime : Regime
  validity : ValidityContext Description Regime
  configurationRealizedBy :
    Configuration → Spacetime → Regime → Prop
  closedSpacelikeSurfaceIn :
    Surface → Spacetime → Regime → Prop
  trappedToward :
    Surface → Direction → Spacetime → Regime → Prop
  controlledDepartureFrom :
    Configuration → Configuration → Regime → Prop

/--
Proof-free ordinary constraint selecting one exact stability comparison. It
retains the reference and target physical indices but no setup, calculation,
or trapped-surface proof.
-/
structure TrappedSurfaceStabilityConstraint
    (Description : Type uDescription)
    (Configuration : Type uConfiguration)
    (Spacetime : Type uSpacetime)
    (Surface : Type uSurface)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  description : Description
  referenceConfiguration : Configuration
  targetConfiguration : Configuration
  referenceSpacetime : Spacetime
  targetSpacetime : Spacetime
  referenceSurface : Surface
  targetSurface : Surface
  direction : Direction
  regime : Regime

/--
Proof-free source constraint for one paper-local stability derivation. It
retains the ordinary comparison constraint and typed derivation vocabulary,
but no proof that the source obtains and no target-trapping output.
-/
structure TrappedSurfaceStabilityDerivationConstraint
    (Description : Type uDescription)
    (Configuration : Type uConfiguration)
    (Spacetime : Type uSpacetime)
    (Surface : Type uSurface)
    (Direction : Type uDirection)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  stabilityConstraint :
    TrappedSurfaceStabilityConstraint
      Description Configuration Spacetime Surface Direction Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected situated stability phenomenon. It retains the reference-target
comparison data but stores no proof that either surface is trapped or that
the target is a controlled departure.
-/
structure TrappedSurfaceStabilityPhenomenon
    (Description : Type uDescription)
    (Configuration : Type uConfiguration)
    (Spacetime : Type uSpacetime)
    (Surface : Type uSurface)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  description : Description
  referenceConfiguration : Configuration
  targetConfiguration : Configuration
  referenceSpacetime : Spacetime
  targetSpacetime : Spacetime
  referenceSurface : Surface
  targetSurface : Surface
  direction : Direction
  regime : Regime

namespace TrappedSurfaceStabilityCalculationModel

variable
  {Description : Type uDescription}
  {Configuration : Type uConfiguration}
  {Spacetime : Type uSpacetime}
  {Surface : Type uSurface}
  {Direction : Type uDirection}
  {Regime : Type uRegime}

/--
The direct inhabited stopping point of the shared robustness inference.
Unlike the implication-valued stability calculation, the valid reference
trapped surface, controlled target departure, and closed trapped target
surface all hold at one calculation model.
-/
def NonvacuousTrappedSurfaceStabilityAt
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  model.validity.validAt model.description model.regime ∧
    model.configurationRealizedBy
        model.referenceConfiguration model.referenceSpacetime model.regime ∧
      model.closedSpacelikeSurfaceIn
          model.referenceSurface model.referenceSpacetime model.regime ∧
        model.trappedToward
            model.referenceSurface model.direction model.referenceSpacetime
              model.regime ∧
          model.configurationRealizedBy
              model.targetConfiguration model.targetSpacetime model.regime ∧
            model.controlledDepartureFrom
                model.targetConfiguration model.referenceConfiguration
                  model.regime ∧
              model.closedSpacelikeSurfaceIn
                  model.targetSurface model.targetSpacetime model.regime ∧
                model.trappedToward
                    model.targetSurface model.direction model.targetSpacetime
                      model.regime

/-- The proof-free ordinary stability constraint selected by this model. -/
def selectedTrappedSurfaceStabilityConstraint
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) :
    TrappedSurfaceStabilityConstraint
      Description Configuration Spacetime Surface Direction Regime where
  description := model.description
  referenceConfiguration := model.referenceConfiguration
  targetConfiguration := model.targetConfiguration
  referenceSpacetime := model.referenceSpacetime
  targetSpacetime := model.targetSpacetime
  referenceSurface := model.referenceSurface
  targetSurface := model.targetSurface
  direction := model.direction
  regime := model.regime

/-- The selected stability constraint with one paper-local derivation. -/
def selectedTrappedSurfaceStabilityDerivationConstraint
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    TrappedSurfaceStabilityDerivationConstraint
      Description Configuration Spacetime Surface Direction Regime Derivation
    where
  stabilityConstraint := model.selectedTrappedSurfaceStabilityConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free stability phenomenon selected by this model. -/
def selectedTrappedSurfaceStabilityPhenomenon
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) :
    TrappedSurfaceStabilityPhenomenon
      Description Configuration Spacetime Surface Direction Regime where
  description := model.description
  referenceConfiguration := model.referenceConfiguration
  targetConfiguration := model.targetConfiguration
  referenceSpacetime := model.referenceSpacetime
  targetSpacetime := model.targetSpacetime
  referenceSurface := model.referenceSurface
  targetSurface := model.targetSurface
  direction := model.direction
  regime := model.regime

end TrappedSurfaceStabilityCalculationModel

structure TrappedSurfaceStabilityTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Configuration : Type uConfiguration)
    (Spacetime : Type uSpacetime)
    (Surface : Type uSurface)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    TrappedSurfaceStabilityCalculationModel
      Description Configuration Spacetime Surface Direction Regime

structure TrappedSurfaceStabilityWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Configuration : Type uConfiguration)
    (Spacetime : Type uSpacetime)
    (Surface : Type uSurface)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  world : World
  model :
    TrappedSurfaceStabilityCalculationModel
      Description Configuration Spacetime Surface Direction Regime

inductive TrappedSurfaceStabilityClaim where
  | selectedTrappedSurfaceStabilitySemantics
  | selectedTrappedSurfaceStabilitySetup
  | referenceTrappedSurface
  | controlledTarget
  | stabilityCalculation
  | routeApplicable
  | targetTrappedSurface
  | nonvacuousStability
  | establishedStability
deriving DecidableEq, Repr

structure TrappedSurfaceStabilityInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Configuration : Type uConfiguration)
    (Spacetime : Type uSpacetime)
    (Surface : Type uSurface)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  theoryUsesStabilityModel :
    Theory →
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime →
      Prop
  stabilityModelRepresentsWorld :
    TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime →
      World → Prop
  theoryClaim :
    Theory →
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime →
      TrappedSurfaceStabilityClaim → Prop
  physicalClaim :
    World →
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime →
      TrappedSurfaceStabilityClaim → Prop

structure TrappedSurfaceStabilityContext
    (Description : Type uDescription)
    (Configuration : Type uConfiguration)
    (Spacetime : Type uSpacetime)
    (Surface : Type uSurface)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedReferenceConfiguration : Configuration
  selectedTargetConfiguration : Configuration
  selectedReferenceSpacetime : Spacetime
  selectedTargetSpacetime : Spacetime
  selectedReferenceSurface : Surface
  selectedTargetSurface : Surface
  selectedDirection : Direction
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  configurationRealizedBy :
    Configuration → Spacetime → Regime → Prop
  closedSpacelikeSurfaceIn :
    Surface → Spacetime → Regime → Prop
  trappedToward :
    Surface → Direction → Spacetime → Regime → Prop
  controlledDepartureFrom :
    Configuration → Configuration → Regime → Prop

namespace TrappedSurfaceStabilityContext

variable
  {Description : Type uDescription}
  {Configuration : Type uConfiguration}
  {Spacetime : Type uSpacetime}
  {Surface : Type uSurface}
  {Direction : Type uDirection}
  {Regime : Type uRegime}
  (context :
    TrappedSurfaceStabilityContext
      Description Configuration Spacetime Surface Direction Regime)

def modelAt
    (description : Description)
    (referenceConfiguration targetConfiguration : Configuration)
    (referenceSpacetime targetSpacetime : Spacetime)
    (referenceSurface targetSurface : Surface)
    (direction : Direction)
    (regime : Regime) :
    TrappedSurfaceStabilityCalculationModel
      Description Configuration Spacetime Surface Direction Regime where
  description := description
  referenceConfiguration := referenceConfiguration
  targetConfiguration := targetConfiguration
  referenceSpacetime := referenceSpacetime
  targetSpacetime := targetSpacetime
  referenceSurface := referenceSurface
  targetSurface := targetSurface
  direction := direction
  regime := regime
  validity := context.validity
  configurationRealizedBy := context.configurationRealizedBy
  closedSpacelikeSurfaceIn := context.closedSpacelikeSurfaceIn
  trappedToward := context.trappedToward
  controlledDepartureFrom := context.controlledDepartureFrom

def calculationModel :
    TrappedSurfaceStabilityCalculationModel
      Description Configuration Spacetime Surface Direction Regime :=
  context.modelAt context.selectedDescription
    context.selectedReferenceConfiguration context.selectedTargetConfiguration
      context.selectedReferenceSpacetime context.selectedTargetSpacetime
        context.selectedReferenceSurface context.selectedTargetSurface
          context.selectedDirection context.selectedRegime

def SelectedTrappedSurfaceStabilitySemanticsAt
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  model = context.calculationModel

def ModelReferenceTrappedSurfaceSetupAt
    (_context :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  model.validity.validAt model.description model.regime ∧
    model.configurationRealizedBy
        model.referenceConfiguration model.referenceSpacetime model.regime ∧
      model.closedSpacelikeSurfaceIn
          model.referenceSurface model.referenceSpacetime model.regime ∧
        model.trappedToward
          model.referenceSurface model.direction model.referenceSpacetime
            model.regime

def ReferenceTrappedSurfaceSetupAt
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  context.SelectedTrappedSurfaceStabilitySemanticsAt model ∧
    context.ModelReferenceTrappedSurfaceSetupAt model

def ModelControlledTargetSetupAt
    (_context :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  model.configurationRealizedBy
      model.targetConfiguration model.targetSpacetime model.regime ∧
    model.controlledDepartureFrom
      model.targetConfiguration model.referenceConfiguration model.regime

def ControlledTargetSetupAt
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  context.SelectedTrappedSurfaceStabilitySemanticsAt model ∧
    context.ModelControlledTargetSetupAt model

/--
The exact pre-output boundary for theory/model/world grounding.  It fixes the
complete context-selected model and requires an actually realized trapped
reference configuration together with an actually realized controlled target
configuration.  It does not require the stability calculation or its target
trapping output.
-/
def SelectedTrappedSurfaceStabilitySetupAt
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  context.SelectedTrappedSurfaceStabilitySemanticsAt model ∧
    context.ModelReferenceTrappedSurfaceSetupAt model ∧
      context.ModelControlledTargetSetupAt model

def TargetTrappedSurfaceAt
    (_context :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  model.closedSpacelikeSurfaceIn
      model.targetSurface model.targetSpacetime model.regime ∧
    model.trappedToward
      model.targetSurface model.direction model.targetSpacetime model.regime

/--
The exact mathematical or physical stability estimate remains paper-local.
Its output is only the closed and trapped target surface.
-/
def StabilityCalculationAt
    (_context :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  _context.ModelReferenceTrappedSurfaceSetupAt model →
    _context.ModelControlledTargetSetupAt model →
      _context.TargetTrappedSurfaceAt model

def TrappedSurfaceStabilityRouteApplicableAt
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  context.SelectedTrappedSurfaceStabilitySetupAt model ∧
    context.StabilityCalculationAt model

/--
Ordinary structural semantics for one selected trapped-surface stability
route. Satisfaction requires the exact comparison constraint and complete raw
route; the explained phenomenon is the direct nonvacuous reference-target
stability comparison.
-/
def toStructuralExplanationContext
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) :
    StructuralExplanationContext
      (TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime)
      (TrappedSurfaceStabilityConstraint
        Description Configuration Spacetime Surface Direction Regime)
      (TrappedSurfaceStabilityPhenomenon
        Description Configuration Spacetime Surface Direction Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedTrappedSurfaceStabilityConstraint ∧
        scope = () ∧
          context.TrappedSurfaceStabilityRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedTrappedSurfaceStabilityPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousTrappedSurfaceStabilityAt

/-- Ordinary structural explanation of one selected stability route. -/
def DirectStructuralTrappedSurfaceStabilityExplanationAt
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedTrappedSurfaceStabilityPhenomenon ()

/--
Source-sensitive structural semantics for one selected stability route. The
source constraint adds a typed paper-local derivation and raw realization
relation without storing an established stability endpoint.
-/
def toSourceStructuralExplanationContext
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime)
      (TrappedSurfaceStabilityDerivationConstraint
        Description Configuration Spacetime Surface Direction Regime
          Derivation)
      (TrappedSurfaceStabilityPhenomenon
        Description Configuration Spacetime Surface Direction Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedTrappedSurfaceStabilityDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.TrappedSurfaceStabilityRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedTrappedSurfaceStabilityPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousTrappedSurfaceStabilityAt

/-- Source-sensitive structural explanation of one selected stability route. -/
def DirectSourceStructuralTrappedSurfaceStabilityExplanationAt
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedTrappedSurfaceStabilityPhenomenon ()

def EstablishedTrappedSurfaceStabilityAt
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  context.SelectedTrappedSurfaceStabilitySetupAt model ∧
    context.TargetTrappedSurfaceAt model

theorem established_stability_iff_selected_setup_and_target_output
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime} :
    context.EstablishedTrappedSurfaceStabilityAt model ↔
      context.SelectedTrappedSurfaceStabilitySetupAt model ∧
        context.TargetTrappedSurfaceAt model := by
  rfl

def StabilityClaimHoldsAt
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime)
    (claim : TrappedSurfaceStabilityClaim) : Prop :=
  match claim with
  | .selectedTrappedSurfaceStabilitySemantics =>
      context.SelectedTrappedSurfaceStabilitySemanticsAt model
  | .selectedTrappedSurfaceStabilitySetup =>
      context.SelectedTrappedSurfaceStabilitySetupAt model
  | .referenceTrappedSurface =>
      context.ReferenceTrappedSurfaceSetupAt model
  | .controlledTarget =>
      context.ControlledTargetSetupAt model
  | .stabilityCalculation =>
      context.StabilityCalculationAt model
  | .routeApplicable =>
      context.TrappedSurfaceStabilityRouteApplicableAt model
  | .targetTrappedSurface =>
      context.TargetTrappedSurfaceAt model
  | .nonvacuousStability =>
      model.NonvacuousTrappedSurfaceStabilityAt
  | .establishedStability =>
      context.EstablishedTrappedSurfaceStabilityAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TrappedSurfaceStabilityInterpretation
        Theory World Description Configuration Spacetime Surface Direction
          Regime) :
    TheoryModelContext
      (TrappedSurfaceStabilityWorld
        World Description Configuration Spacetime Surface Direction Regime)
      (TrappedSurfaceStabilityTheory
        Theory Description Configuration Spacetime Surface Direction Regime)
      (TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime)
      TrappedSurfaceStabilityClaim
      Unit where
  modelOf calculation theory :=
    calculation = theory.model ∧
      context.SelectedTrappedSurfaceStabilitySetupAt calculation ∧
        interpretation.theoryUsesStabilityModel theory.theory calculation
  represents calculation world _scope :=
    calculation = world.model ∧
      context.SelectedTrappedSurfaceStabilitySetupAt calculation ∧
        interpretation.stabilityModelRepresentsWorld calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedTrappedSurfaceStabilitySemanticsAt calculation ∧
      context.StabilityClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesStabilityModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.stabilityModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def stabilityTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) :
    TrappedSurfaceStabilityTheory
      Theory Description Configuration Spacetime Surface Direction Regime :=
  ⟨theory, model⟩

def stabilityWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) :
    TrappedSurfaceStabilityWorld
      World Description Configuration Spacetime Surface Direction Regime :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TrappedSurfaceStabilityInterpretation
        Theory World Description Configuration Spacetime Surface Direction
          Regime)
    (theory : Theory)
    (world : World)
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (stabilityTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (stabilityWorldAt world model) ()

def TheoryModelGroundedTrappedSurfaceStabilityAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TrappedSurfaceStabilityInterpretation
        Theory World Description Configuration Spacetime Surface Direction
          Regime)
    (theory : Theory)
    (world : World)
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  context.EstablishedTrappedSurfaceStabilityAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TrappedSurfaceStabilityInterpretation
        Theory World Description Configuration Spacetime Surface Direction
          Regime)
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (selectedSetup :
      context.SelectedTrappedSurfaceStabilitySetupAt model)
    (theoryUse :
      interpretation.theoryUsesStabilityModel theory model)
    (worldRepresentation :
      interpretation.stabilityModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.StabilityClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.StabilityClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_stability_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TrappedSurfaceStabilityInterpretation
        Theory World Description Configuration Spacetime Surface Direction
          Regime)
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedTrappedSurfaceStabilitySetupAt model :=
  grounding.1.1.2.1

theorem setup_and_stability_calculation_make_route_applicable
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (reference :
      context.ReferenceTrappedSurfaceSetupAt model)
    (target : context.ControlledTargetSetupAt model)
    (calculation : context.StabilityCalculationAt model) :
    context.TrappedSurfaceStabilityRouteApplicableAt model :=
  ⟨⟨reference.1, reference.2, target.2⟩, calculation⟩

theorem applicable_route_establishes_trapped_surface_stability
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (route :
      context.TrappedSurfaceStabilityRouteApplicableAt model) :
    context.EstablishedTrappedSurfaceStabilityAt model := by
  exact ⟨route.1, route.2 route.1.2.1 route.1.2.2⟩

/--
The complete raw stability route structurally explains the selected
reference-target phenomenon without consuming an established endpoint.
-/
theorem
    applicable_route_realizes_structural_trapped_surface_stability_explanation
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (route :
      context.TrappedSurfaceStabilityRouteApplicableAt model) :
    context.DirectStructuralTrappedSurfaceStabilityExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedTrappedSurfaceStabilityConstraint
      model.selectedTrappedSurfaceStabilityPhenomenon ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _scope,
        ⟨⟨_selected, reference, target⟩, calculation⟩⟩
    have candidateCalculation :
        context.StabilityCalculationAt candidate :=
      calculation
    rcases reference with
      ⟨valid, referenceRealized, referenceClosed, referenceTrapped⟩
    rcases target with ⟨targetRealized, controlledDeparture⟩
    rcases
      candidateCalculation
        ⟨valid, referenceRealized, referenceClosed, referenceTrapped⟩
        ⟨targetRealized, controlledDeparture⟩
      with ⟨targetClosed, targetTrapped⟩
    have nonvacuous :
        candidate.NonvacuousTrappedSurfaceStabilityAt :=
      ⟨valid, referenceRealized, referenceClosed, referenceTrapped,
        targetRealized, controlledDeparture,
        targetClosed, targetTrapped⟩
    exact ⟨rfl, rfl, rfl, nonvacuous⟩

/--
A realized typed paper derivation and complete raw route structurally explain
the selected stability phenomenon without consuming an established endpoint
or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_trapped_surface_stability_explanation
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      context.TrappedSurfaceStabilityRouteApplicableAt model) :
    context.DirectSourceStructuralTrappedSurfaceStabilityExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedTrappedSurfaceStabilityDerivationConstraint
      sourceDerivation derivationObtains)
    model.selectedTrappedSurfaceStabilityPhenomenon ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _scope, _sourceRealized,
        ⟨⟨_selected, reference, target⟩, calculation⟩⟩
    have candidateCalculation :
        context.StabilityCalculationAt candidate :=
      calculation
    rcases reference with
      ⟨valid, referenceRealized, referenceClosed, referenceTrapped⟩
    rcases target with ⟨targetRealized, controlledDeparture⟩
    rcases
      candidateCalculation
        ⟨valid, referenceRealized, referenceClosed, referenceTrapped⟩
        ⟨targetRealized, controlledDeparture⟩
      with ⟨targetClosed, targetTrapped⟩
    have nonvacuous :
        candidate.NonvacuousTrappedSurfaceStabilityAt :=
      ⟨valid, referenceRealized, referenceClosed, referenceTrapped,
        targetRealized, controlledDeparture,
        targetClosed, targetTrapped⟩
    exact ⟨rfl, rfl, rfl, nonvacuous⟩

/-- A source-sensitive stability explanation exposes its paper derivation. -/
theorem
    source_structural_trapped_surface_stability_explanation_exposes_derivation
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralTrappedSurfaceStabilityExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary stability explanation. -/
theorem
    source_structural_trapped_surface_stability_explanation_entails_ordinary_explanation
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralTrappedSurfaceStabilityExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralTrappedSurfaceStabilityExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_trapped_surface_stability_explanation
        satisfies.2.2.2.2

/-- Structural stability explanation entails its direct nonvacuous endpoint. -/
theorem
    structural_trapped_surface_stability_explanation_entails_nonvacuous_stability
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (explanation :
      context.DirectStructuralTrappedSurfaceStabilityExplanationAt model) :
    model.NonvacuousTrappedSurfaceStabilityAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedTrappedSurfaceStabilityPhenomenon ()
        explanation
  exact obtains.2.2.2

/--
An established robustness route exposes one actual valid reference and target
trapped-surface comparison rather than only an implication-valued calculation.
-/
theorem established_stability_exhibits_nonvacuous_trapped_surface_stability
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (established : context.EstablishedTrappedSurfaceStabilityAt model) :
    model.NonvacuousTrappedSurfaceStabilityAt := by
  rcases established with
    ⟨⟨_selected, ⟨valid, referenceRealized, referenceClosed,
        referenceTrapped⟩,
      ⟨targetRealized, controlledDeparture⟩⟩,
      targetClosed, targetTrapped⟩
  exact
    ⟨valid, referenceRealized, referenceClosed, referenceTrapped,
      targetRealized, controlledDeparture, targetClosed, targetTrapped⟩

theorem established_stability_exposes_selected_semantics
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (established : context.EstablishedTrappedSurfaceStabilityAt model) :
    context.SelectedTrappedSurfaceStabilitySemanticsAt model :=
  established.1.1

theorem established_stability_exposes_selected_setup
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (established : context.EstablishedTrappedSurfaceStabilityAt model) :
    context.SelectedTrappedSurfaceStabilitySetupAt model :=
  established.1

theorem established_stability_exposes_reference_setup
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (established : context.EstablishedTrappedSurfaceStabilityAt model) :
    context.ReferenceTrappedSurfaceSetupAt model :=
  ⟨established.1.1, established.1.2.1⟩

theorem established_stability_exposes_controlled_target
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (established : context.EstablishedTrappedSurfaceStabilityAt model) :
    context.ControlledTargetSetupAt model :=
  ⟨established.1.1, established.1.2.2⟩

theorem established_stability_exposes_calculation
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (established : context.EstablishedTrappedSurfaceStabilityAt model) :
    context.StabilityCalculationAt model := by
  intro _reference _target
  exact established.2

theorem established_stability_exposes_complete_route
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (established : context.EstablishedTrappedSurfaceStabilityAt model) :
    context.TrappedSurfaceStabilityRouteApplicableAt model :=
  ⟨established.1,
    context.established_stability_exposes_calculation established⟩

theorem established_stability_exposes_target_trapped_surface
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (established : context.EstablishedTrappedSurfaceStabilityAt model) :
    context.TargetTrappedSurfaceAt model :=
  established.2

theorem established_stability_realizes_every_shared_claim
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (established : context.EstablishedTrappedSurfaceStabilityAt model) :
    ∀ claim, context.StabilityClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedTrappedSurfaceStabilitySemantics => exact established.1.1
  | selectedTrappedSurfaceStabilitySetup => exact established.1
  | referenceTrappedSurface =>
      exact context.established_stability_exposes_reference_setup established
  | controlledTarget =>
      exact context.established_stability_exposes_controlled_target established
  | stabilityCalculation =>
      exact context.established_stability_exposes_calculation established
  | routeApplicable =>
      exact context.established_stability_exposes_complete_route established
  | targetTrappedSurface => exact established.2
  | nonvacuousStability =>
      exact
        context
          |>.established_stability_exhibits_nonvacuous_trapped_surface_stability
            established
  | establishedStability => exact established

theorem established_stability_and_grounding_establish_grounded_stability
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TrappedSurfaceStabilityInterpretation
        Theory World Description Configuration Spacetime Surface Direction
          Regime}
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (established : context.EstablishedTrappedSurfaceStabilityAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedTrappedSurfaceStabilityAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_stability_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TrappedSurfaceStabilityInterpretation
        Theory World Description Configuration Spacetime Surface Direction
          Regime}
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (grounded :
      context.TheoryModelGroundedTrappedSurfaceStabilityAt
        interpretation theory world model) :
    context.TrappedSurfaceStabilityRouteApplicableAt model :=
  context.established_stability_exposes_complete_route grounded.1

theorem grounded_stability_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TrappedSurfaceStabilityInterpretation
        Theory World Description Configuration Spacetime Surface Direction
          Regime}
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (grounded :
      context.TheoryModelGroundedTrappedSurfaceStabilityAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_stability_transfers_all_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TrappedSurfaceStabilityInterpretation
        Theory World Description Configuration Spacetime Surface Direction
          Regime}
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (grounded :
      context.TheoryModelGroundedTrappedSurfaceStabilityAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (stabilityTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (stabilityWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨context.established_stability_exposes_selected_semantics grounded.1,
      context.established_stability_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (stabilityTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (stabilityWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def referenceAndControlledWithoutTarget :
    TrappedSurfaceStabilityContext Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedReferenceConfiguration := false
  selectedTargetConfiguration := true
  selectedReferenceSpacetime := false
  selectedTargetSpacetime := true
  selectedReferenceSurface := false
  selectedTargetSurface := true
  selectedDirection := false
  selectedRegime := false
  validity := { validAt := fun _ _ => True }
  configurationRealizedBy := fun configuration spacetime _ =>
    configuration = spacetime
  closedSpacelikeSurfaceIn := fun surface spacetime _ =>
    surface = false ∧ spacetime = false
  trappedToward := fun surface direction spacetime _ =>
    surface = false ∧ direction = false ∧ spacetime = false
  controlledDepartureFrom := fun target reference _ =>
    target = true ∧ reference = false

theorem reference_trapping_does_not_supply_target_trapping :
    referenceAndControlledWithoutTarget.ReferenceTrappedSurfaceSetupAt
        referenceAndControlledWithoutTarget.calculationModel ∧
      ¬referenceAndControlledWithoutTarget.TargetTrappedSurfaceAt
        referenceAndControlledWithoutTarget.calculationModel := by
  simp [ReferenceTrappedSurfaceSetupAt,
    SelectedTrappedSurfaceStabilitySemanticsAt,
    ModelReferenceTrappedSurfaceSetupAt, TargetTrappedSurfaceAt,
    calculationModel, modelAt, referenceAndControlledWithoutTarget]

theorem controlled_departure_does_not_supply_target_trapping :
    referenceAndControlledWithoutTarget.ControlledTargetSetupAt
        referenceAndControlledWithoutTarget.calculationModel ∧
      ¬referenceAndControlledWithoutTarget.TargetTrappedSurfaceAt
        referenceAndControlledWithoutTarget.calculationModel := by
  simp [ControlledTargetSetupAt,
    SelectedTrappedSurfaceStabilitySemanticsAt,
    ModelControlledTargetSetupAt, TargetTrappedSurfaceAt,
    calculationModel, modelAt, referenceAndControlledWithoutTarget]

def targetTrappedWithoutReference :
    TrappedSurfaceStabilityContext Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedReferenceConfiguration := false
  selectedTargetConfiguration := true
  selectedReferenceSpacetime := false
  selectedTargetSpacetime := true
  selectedReferenceSurface := false
  selectedTargetSurface := true
  selectedDirection := false
  selectedRegime := false
  validity := { validAt := fun _ _ => False }
  configurationRealizedBy := fun configuration spacetime _ =>
    configuration = spacetime
  closedSpacelikeSurfaceIn := fun surface spacetime _ =>
    surface = true ∧ spacetime = true
  trappedToward := fun surface direction spacetime _ =>
    surface = true ∧ direction = false ∧ spacetime = true
  controlledDepartureFrom := fun _ _ _ => True

theorem target_trapping_does_not_reconstruct_stability_route :
    targetTrappedWithoutReference.TargetTrappedSurfaceAt
        targetTrappedWithoutReference.calculationModel ∧
      ¬targetTrappedWithoutReference.TrappedSurfaceStabilityRouteApplicableAt
        targetTrappedWithoutReference.calculationModel := by
  simp [TargetTrappedSurfaceAt, TrappedSurfaceStabilityRouteApplicableAt,
    SelectedTrappedSurfaceStabilitySetupAt,
    SelectedTrappedSurfaceStabilitySemanticsAt,
    ModelReferenceTrappedSurfaceSetupAt, ModelControlledTargetSetupAt,
    calculationModel, modelAt,
    targetTrappedWithoutReference]

def vacuousCalculationWithoutSetups :
    TrappedSurfaceStabilityContext Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedReferenceConfiguration := false
  selectedTargetConfiguration := true
  selectedReferenceSpacetime := false
  selectedTargetSpacetime := true
  selectedReferenceSurface := false
  selectedTargetSurface := true
  selectedDirection := false
  selectedRegime := false
  validity := { validAt := fun _ _ => False }
  configurationRealizedBy := fun _ _ _ => False
  closedSpacelikeSurfaceIn := fun _ _ _ => False
  trappedToward := fun _ _ _ _ => False
  controlledDepartureFrom := fun _ _ _ => False

theorem implication_valued_calculation_without_setups_is_not_applicable :
    vacuousCalculationWithoutSetups.StabilityCalculationAt
        vacuousCalculationWithoutSetups.calculationModel ∧
      ¬vacuousCalculationWithoutSetups.ReferenceTrappedSurfaceSetupAt
        vacuousCalculationWithoutSetups.calculationModel ∧
      ¬vacuousCalculationWithoutSetups.ControlledTargetSetupAt
        vacuousCalculationWithoutSetups.calculationModel ∧
      ¬(vacuousCalculationWithoutSetups
        |>.TrappedSurfaceStabilityRouteApplicableAt
          vacuousCalculationWithoutSetups.calculationModel) ∧
      ¬vacuousCalculationWithoutSetups.EstablishedTrappedSurfaceStabilityAt
        vacuousCalculationWithoutSetups.calculationModel := by
  simp [StabilityCalculationAt, ModelReferenceTrappedSurfaceSetupAt,
    ModelControlledTargetSetupAt, ReferenceTrappedSurfaceSetupAt,
    ControlledTargetSetupAt, SelectedTrappedSurfaceStabilitySetupAt,
    TrappedSurfaceStabilityRouteApplicableAt,
    EstablishedTrappedSurfaceStabilityAt, calculationModel, modelAt,
    vacuousCalculationWithoutSetups]

theorem implication_valued_calculation_without_setups_is_not_directly_nonvacuous :
    vacuousCalculationWithoutSetups.StabilityCalculationAt
        vacuousCalculationWithoutSetups.calculationModel ∧
      ¬vacuousCalculationWithoutSetups.calculationModel.NonvacuousTrappedSurfaceStabilityAt := by
  constructor
  · exact
      implication_valued_calculation_without_setups_is_not_applicable.1
  · intro direct
    simpa [calculationModel, modelAt, vacuousCalculationWithoutSetups]
      using direct.1

def completedStability :
    TrappedSurfaceStabilityContext Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedReferenceConfiguration := ()
  selectedTargetConfiguration := ()
  selectedReferenceSpacetime := ()
  selectedTargetSpacetime := ()
  selectedReferenceSurface := ()
  selectedTargetSurface := ()
  selectedDirection := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  configurationRealizedBy := fun _ _ _ => True
  closedSpacelikeSurfaceIn := fun _ _ _ => True
  trappedToward := fun _ _ _ _ => True
  controlledDepartureFrom := fun _ _ _ => True

theorem completedStabilityResult :
    completedStability.EstablishedTrappedSurfaceStabilityAt
      completedStability.calculationModel := by
  simp [EstablishedTrappedSurfaceStabilityAt,
    SelectedTrappedSurfaceStabilitySetupAt,
    SelectedTrappedSurfaceStabilitySemanticsAt,
    ModelReferenceTrappedSurfaceSetupAt,
    ModelControlledTargetSetupAt, TargetTrappedSurfaceAt,
    calculationModel, modelAt, completedStability]

/--
A completed stability endpoint and ordinary explanation do not determine the
typed paper derivation that supplied the route.
-/
theorem
    completed_stability_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedStability.EstablishedTrappedSurfaceStabilityAt
        completedStability.calculationModel ∧
      completedStability.DirectStructuralTrappedSurfaceStabilityExplanationAt
        completedStability.calculationModel ∧
        ¬completedStability.DirectSourceStructuralTrappedSurfaceStabilityExplanationAt
          completedStability.calculationModel () (fun _ : Unit => False) := by
  have route :=
    completedStability.established_stability_exposes_complete_route
      completedStabilityResult
  have ordinary :=
    completedStability
      |>.applicable_route_realizes_structural_trapped_surface_stability_explanation
        route
  refine ⟨completedStabilityResult, ordinary, ?_⟩
  intro source
  exact
    completedStability
      |>.source_structural_trapped_surface_stability_explanation_exposes_derivation
        source

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def rejectingInterpretation :
    TrappedSurfaceStabilityInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesStabilityModel := fun _ _ => False
  stabilityModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_stability_does_not_supply_theory_model_grounding :
    completedStability.EstablishedTrappedSurfaceStabilityAt
        completedStability.calculationModel ∧
      ¬completedStability.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected
          completedStability.calculationModel := by
  constructor
  · exact completedStabilityResult
  · intro grounding
    exact grounding.1.1.2.2

def acceptingInterpretation :
    TrappedSurfaceStabilityInterpretation
      TestTheory TestWorld Bool Bool Bool Bool Bool Bool where
  theoryUsesStabilityModel := fun _ _ => True
  stabilityModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedSetupGroundingWithoutTargetOutput :
    referenceAndControlledWithoutTarget.TheoryModelGroundingAt
      acceptingInterpretation .selected .selected
        referenceAndControlledWithoutTarget.calculationModel := by
  apply
    referenceAndControlledWithoutTarget.theory_model_inputs_establish_grounding
      acceptingInterpretation
  · simp [SelectedTrappedSurfaceStabilitySetupAt,
      SelectedTrappedSurfaceStabilitySemanticsAt,
      ModelReferenceTrappedSurfaceSetupAt,
      ModelControlledTargetSetupAt, calculationModel, modelAt,
      referenceAndControlledWithoutTarget]
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

/--
The exact realized reference and controlled-target input can be grounded even
when the later target-trapping result and the established stability result are
false.
-/
theorem selected_stability_setup_can_ground_without_target_output :
    (referenceAndControlledWithoutTarget
        |>.SelectedTrappedSurfaceStabilitySetupAt
          referenceAndControlledWithoutTarget.calculationModel) ∧
      referenceAndControlledWithoutTarget.TheoryModelGroundingAt
          acceptingInterpretation .selected .selected
            referenceAndControlledWithoutTarget.calculationModel ∧
        ¬referenceAndControlledWithoutTarget.TargetTrappedSurfaceAt
            referenceAndControlledWithoutTarget.calculationModel ∧
          ¬(referenceAndControlledWithoutTarget
            |>.EstablishedTrappedSurfaceStabilityAt
              referenceAndControlledWithoutTarget.calculationModel) := by
  refine ⟨?_, selectedSetupGroundingWithoutTargetOutput, ?_, ?_⟩
  · exact
      referenceAndControlledWithoutTarget
        |>.theory_model_grounding_exposes_selected_stability_setup
          acceptingInterpretation selectedSetupGroundingWithoutTargetOutput
  · exact reference_trapping_does_not_supply_target_trapping.2
  · intro established
    exact reference_trapping_does_not_supply_target_trapping.2 established.2

theorem theory_model_grounding_does_not_supply_stability_route :
    referenceAndControlledWithoutTarget.TheoryModelGroundingAt
        acceptingInterpretation .selected .selected
          referenceAndControlledWithoutTarget.calculationModel ∧
      ¬(referenceAndControlledWithoutTarget
        |>.TrappedSurfaceStabilityRouteApplicableAt
          referenceAndControlledWithoutTarget.calculationModel) := by
  constructor
  · exact selectedSetupGroundingWithoutTargetOutput
  · intro route
    exact reference_trapping_does_not_supply_target_trapping.2
      (route.2 route.1.2.1 route.1.2.2)

/--
A declared target-trapping output cannot ground a candidate model when the
realized reference setup is absent.
-/
theorem target_trapping_without_selected_setup_cannot_ground :
    targetTrappedWithoutReference.TargetTrappedSurfaceAt
        targetTrappedWithoutReference.calculationModel ∧
      ¬targetTrappedWithoutReference.SelectedTrappedSurfaceStabilitySetupAt
          targetTrappedWithoutReference.calculationModel ∧
        ¬targetTrappedWithoutReference.TheoryModelGroundingAt
          acceptingInterpretation .selected .selected
            targetTrappedWithoutReference.calculationModel := by
  have target :
      targetTrappedWithoutReference.TargetTrappedSurfaceAt
        targetTrappedWithoutReference.calculationModel := by
    simpa using target_trapping_does_not_reconstruct_stability_route.1
  have noSetup :
      ¬targetTrappedWithoutReference.SelectedTrappedSurfaceStabilitySetupAt
        targetTrappedWithoutReference.calculationModel := by
    simp [SelectedTrappedSurfaceStabilitySetupAt,
      SelectedTrappedSurfaceStabilitySemanticsAt,
      ModelReferenceTrappedSurfaceSetupAt,
      ModelControlledTargetSetupAt, calculationModel, modelAt,
      targetTrappedWithoutReference]
  refine ⟨target, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (targetTrappedWithoutReference
      |>.theory_model_grounding_exposes_selected_stability_setup
        acceptingInterpretation grounding)

theorem theory_and_world_claims_do_not_reconstruct_stability_route :
    let semantics :=
      vacuousCalculationWithoutSetups.toTheoryModelContext
        acceptingInterpretation
    let theory :=
      stabilityTheoryAt TestTheory.selected
        vacuousCalculationWithoutSetups.calculationModel
    let world :=
      stabilityWorldAt TestWorld.selected
        vacuousCalculationWithoutSetups.calculationModel
    (∀ claim,
      semantics.theoryEntails theory claim () ∧
        semantics.trueIn world claim ()) ∧
      ¬(vacuousCalculationWithoutSetups
        |>.TrappedSurfaceStabilityRouteApplicableAt
          vacuousCalculationWithoutSetups.calculationModel) := by
  dsimp
  constructor
  · intro _
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · exact
      implication_valued_calculation_without_setups_is_not_applicable.2.2.2.1

def selectedSemanticsSensitive :
    TrappedSurfaceStabilityContext Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedReferenceConfiguration := false
  selectedTargetConfiguration := false
  selectedReferenceSpacetime := false
  selectedTargetSpacetime := false
  selectedReferenceSurface := false
  selectedTargetSurface := false
  selectedDirection := false
  selectedRegime := false
  validity := { validAt := fun _ _ => True }
  configurationRealizedBy := fun _ _ _ => True
  closedSpacelikeSurfaceIn := fun _ _ _ => True
  trappedToward := fun _ _ _ _ => True
  controlledDepartureFrom := fun _ _ _ => True

def selectedSemanticsModel := selectedSemanticsSensitive.calculationModel

def changedDescriptionModel :=
  { selectedSemanticsModel with description := true }

def changedReferenceConfigurationModel :=
  { selectedSemanticsModel with referenceConfiguration := true }

def changedTargetConfigurationModel :=
  { selectedSemanticsModel with targetConfiguration := true }

def changedReferenceSpacetimeModel :=
  { selectedSemanticsModel with referenceSpacetime := true }

def changedTargetSpacetimeModel :=
  { selectedSemanticsModel with targetSpacetime := true }

def changedReferenceSurfaceModel :=
  { selectedSemanticsModel with referenceSurface := true }

def changedTargetSurfaceModel :=
  { selectedSemanticsModel with targetSurface := true }

def changedDirectionModel :=
  { selectedSemanticsModel with direction := true }

def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

def changedValidityModel :=
  { selectedSemanticsModel with
      validity := { validAt := fun _ _ => False } }

def changedConfigurationRealizationModel :=
  { selectedSemanticsModel with
      configurationRealizedBy := fun _ _ _ => False }

def changedClosedSurfaceModel :=
  { selectedSemanticsModel with
      closedSpacelikeSurfaceIn := fun _ _ _ => False }

def changedTrappingModel :=
  { selectedSemanticsModel with
      trappedToward := fun _ _ _ _ => False }

def changedControlledDepartureModel :=
  { selectedSemanticsModel with
      controlledDepartureFrom := fun _ _ _ => False }

theorem selected_stability_indices_and_relations_are_not_semantically_inert :
    selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedDescriptionModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedReferenceConfigurationModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedTargetConfigurationModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedReferenceSpacetimeModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedTargetSpacetimeModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedReferenceSurfaceModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedTargetSurfaceModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedDirectionModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedRegimeModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedValidityModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedConfigurationRealizationModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedClosedSurfaceModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedTrappingModel ∧
      ¬selectedSemanticsSensitive.SelectedTrappedSurfaceStabilitySemanticsAt
        changedControlledDepartureModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg
      TrappedSurfaceStabilityCalculationModel.description selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceStabilityCalculationModel.referenceConfiguration selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceStabilityCalculationModel.targetConfiguration selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceStabilityCalculationModel.referenceSpacetime selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceStabilityCalculationModel.targetSpacetime selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceStabilityCalculationModel.referenceSurface selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceStabilityCalculationModel.targetSurface selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceStabilityCalculationModel.direction selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceStabilityCalculationModel.regime selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.validity.validAt false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.configurationRealizedBy false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.closedSpacelikeSurfaceIn false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.trappedToward false false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.controlledDepartureFrom false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial

def directStabilityContext :
    TrappedSurfaceStabilityContext Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedReferenceConfiguration := false
  selectedTargetConfiguration := false
  selectedReferenceSpacetime := false
  selectedTargetSpacetime := false
  selectedReferenceSurface := false
  selectedTargetSurface := false
  selectedDirection := false
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  configurationRealizedBy := fun configuration spacetime regime =>
    configuration = false ∧ spacetime = false ∧ regime = false
  closedSpacelikeSurfaceIn := fun surface spacetime regime =>
    surface = false ∧ spacetime = false ∧ regime = false
  trappedToward := fun surface direction spacetime regime =>
    surface = false ∧ direction = false ∧ spacetime = false ∧
      regime = false
  controlledDepartureFrom := fun target reference regime =>
    target = false ∧ reference = false ∧ regime = false

def directStabilityModel :
    TrappedSurfaceStabilityCalculationModel
      Bool Bool Bool Bool Bool Bool :=
  directStabilityContext.calculationModel

inductive DirectTrappedSurfaceStabilityIndex where
  | description
  | referenceConfiguration
  | targetConfiguration
  | referenceSpacetime
  | targetSpacetime
  | referenceSurface
  | targetSurface
  | direction
  | regime
deriving DecidableEq, Repr

def modelWithChangedDirectStabilityIndex
    (index : DirectTrappedSurfaceStabilityIndex) :
    TrappedSurfaceStabilityCalculationModel
      Bool Bool Bool Bool Bool Bool :=
  match index with
  | .description => { directStabilityModel with description := true }
  | .referenceConfiguration =>
      { directStabilityModel with referenceConfiguration := true }
  | .targetConfiguration =>
      { directStabilityModel with targetConfiguration := true }
  | .referenceSpacetime =>
      { directStabilityModel with referenceSpacetime := true }
  | .targetSpacetime =>
      { directStabilityModel with targetSpacetime := true }
  | .referenceSurface =>
      { directStabilityModel with referenceSurface := true }
  | .targetSurface =>
      { directStabilityModel with targetSurface := true }
  | .direction => { directStabilityModel with direction := true }
  | .regime => { directStabilityModel with regime := true }

inductive DirectTrappedSurfaceStabilityRelation where
  | validity
  | configurationRealization
  | closedSurface
  | trapping
  | controlledDeparture
deriving DecidableEq, Repr

def modelWithChangedDirectStabilityRelation
    (relation : DirectTrappedSurfaceStabilityRelation) :
    TrappedSurfaceStabilityCalculationModel
      Bool Bool Bool Bool Bool Bool :=
  match relation with
  | .validity =>
      { directStabilityModel with
          validity := { validAt := fun _ _ => False } }
  | .configurationRealization =>
      { directStabilityModel with
          configurationRealizedBy := fun _ _ _ => False }
  | .closedSurface =>
      { directStabilityModel with
          closedSpacelikeSurfaceIn := fun _ _ _ => False }
  | .trapping =>
      { directStabilityModel with
          trappedToward := fun _ _ _ _ => False }
  | .controlledDeparture =>
      { directStabilityModel with
          controlledDepartureFrom := fun _ _ _ => False }

theorem direct_stability_model_exhibits_nonvacuous_trapped_surface_stability :
    directStabilityModel.NonvacuousTrappedSurfaceStabilityAt := by
  simp [
    TrappedSurfaceStabilityCalculationModel.NonvacuousTrappedSurfaceStabilityAt,
    directStabilityModel, directStabilityContext, calculationModel, modelAt]

theorem every_selected_stability_index_directly_changes_nonvacuous_stability :
    ∀ index : DirectTrappedSurfaceStabilityIndex,
      directStabilityModel.NonvacuousTrappedSurfaceStabilityAt ∧
        ¬(modelWithChangedDirectStabilityIndex index
          |>.NonvacuousTrappedSurfaceStabilityAt) := by
  intro index
  constructor
  · exact
      direct_stability_model_exhibits_nonvacuous_trapped_surface_stability
  · cases index <;>
      simp [
        TrappedSurfaceStabilityCalculationModel.NonvacuousTrappedSurfaceStabilityAt,
        modelWithChangedDirectStabilityIndex, directStabilityModel,
        directStabilityContext, calculationModel, modelAt]

theorem every_stability_relation_directly_changes_nonvacuous_stability :
    ∀ relation : DirectTrappedSurfaceStabilityRelation,
      directStabilityModel.NonvacuousTrappedSurfaceStabilityAt ∧
        ¬(modelWithChangedDirectStabilityRelation relation
          |>.NonvacuousTrappedSurfaceStabilityAt) := by
  intro relation
  constructor
  · exact
      direct_stability_model_exhibits_nonvacuous_trapped_surface_stability
  · cases relation <;>
      simp [
        TrappedSurfaceStabilityCalculationModel.NonvacuousTrappedSurfaceStabilityAt,
        modelWithChangedDirectStabilityRelation, directStabilityModel,
        directStabilityContext, calculationModel, modelAt]

theorem all_fourteen_stability_model_components_directly_change_nonvacuous_stability :
    directStabilityModel.NonvacuousTrappedSurfaceStabilityAt ∧
      (∀ index : DirectTrappedSurfaceStabilityIndex,
        ¬(modelWithChangedDirectStabilityIndex index
          |>.NonvacuousTrappedSurfaceStabilityAt)) ∧
        ∀ relation : DirectTrappedSurfaceStabilityRelation,
          ¬(modelWithChangedDirectStabilityRelation relation
            |>.NonvacuousTrappedSurfaceStabilityAt) := by
  constructor
  · exact
      direct_stability_model_exhibits_nonvacuous_trapped_surface_stability
  constructor
  · intro index
    exact
      (every_selected_stability_index_directly_changes_nonvacuous_stability
        index).2
  · intro relation
    exact
      (every_stability_relation_directly_changes_nonvacuous_stability
        relation).2

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalTrappedStabilitySource where
  | penrose1965NonsphericalCollapse
  | hawking1965OpenCosmology
deriving DecidableEq, Repr

inductive PhysicalTrappedStabilityGeometry where
  | nonsphericalCollapse
  | spatiallyFlatCosmology
  | negativelyCurvedCosmology
  | positivelyCurvedCosmology
deriving DecidableEq, Repr

inductive PhysicalTrappedStabilityDirection where
  | future
  | past
deriving DecidableEq, Repr

inductive PhysicalTrappedStabilityGlobalHandoff where
  | notProvided
  | directNoncompactCauchy
  | noncompactHyperbolicCover
  | timelikeMatterFlowReplacement
deriving DecidableEq, Repr

inductive PhysicalTrappedStabilityDerivation where
  | schwarzschildInteriorAndControlledNonsphericalDeparture
  | friedmannLargeSphereAndFinitePastConvergenceMargin
deriving DecidableEq, Repr

inductive PhysicalTrappedStabilityInterpretiveClaim where
  | sourceSpecificStrictTrappingStabilityIsEstablished
  | marginalReferenceTrappingAutomaticallySurvivesPerturbations
  | oneTrappedNullFamilySuffices
  | arbitrarilyLargePerturbationsPreserveTrapping
  | pastAndFutureTrappingAreInterchangeable
  | schwarzschildThresholdIsIndependentOfMass
  | extremalKerrAutomaticallyProvidesTheSameTrappedReference
  | flatAndOpenFriedmannConvergencesHaveTheSameRadialSign
  | positiveExpansionAloneGuaranteesALargeTrappedSphere
  | compactHyperbolicSliceNeedsNoNoncompactCover
  | coveringIncompletenessDescendsWithoutABridge
  | localStabilityAutomaticallySuppliesGlobalCauchyHypotheses
  | trappingStabilityAloneEstablishesNullIncompleteness
  | trappingStabilityAloneEstablishesCurvatureDivergence
  | openCosmologyStabilityAlsoEstablishesClosedUniverses
deriving DecidableEq, Repr

structure PhysicalTrappedStabilityReadout where
  source : PhysicalTrappedStabilitySource
  geometry : PhysicalTrappedStabilityGeometry
  direction : PhysicalTrappedStabilityDirection
  derivation : PhysicalTrappedStabilityDerivation
  globalHandoff : PhysicalTrappedStabilityGlobalHandoff
  referenceConfigurationRealized : Bool
  targetConfigurationRealized : Bool
  referenceSurfaceClosed : Bool
  targetSurfaceClosed : Bool
  bothNullFamiliesTransported : Bool
  timeOrientationPreserved : Bool
  sourceSpecificDerivationObtains : Bool
  perturbationControlled : Bool
  referenceInwardConvergence : ℚ
  referenceOutwardConvergence : ℚ
  referenceInwardExpansion : ℚ
  referenceOutwardExpansion : ℚ
  strictConvergenceMargin : ℚ
  perturbationBound : ℚ
  targetInwardConvergence : ℚ
  targetOutwardConvergence : ℚ
  targetInwardExpansion : ℚ
  targetOutwardExpansion : ℚ
  positiveNullNormalization : ℚ
  schwarzschildMass : ℚ
  schwarzschildSurfaceRadius : ℚ
  schwarzschildRadialFactor : ℚ
  kerrRotationParameter : ℚ
  subextremalKerrReferenceTrapped : Bool
  referenceSpherical : Bool
  targetSpherical : Bool
  controlledNonsphericalDeparture : Bool
  curvatureIndex : ℚ
  scaleFactor : ℚ
  scaleFactorDerivative : ℚ
  matterDensity : ℚ
  comovingSphereRadius : ℚ
  radialRadicand : ℚ
  radialRoot : ℚ
  densityRoot : ℚ
  expansionConvergenceTerm : ℚ
  radialConvergenceTerm : ℚ
  normalMatterAssumed : Bool
  cosmologicalConstantIncluded : Bool
  referenceExactlyHomogeneous : Bool
  targetExactlyHomogeneous : Bool
  exactTargetSymmetryRequired : Bool
  originalSpatialSliceCompact : Bool
  cauchySurfaceAvailable : Bool
  cauchySurfaceNoncompact : Bool
  noncompactCoveringAvailable : Bool
  coveringDescentAvailable : Bool
  uniqueTimelikeMatterFlow : Bool
  noClosedTimelikeLinesInCover : Bool
  completeConnectedNoncompactSlice : Bool
  positiveDensityLowerBound : Bool
  normalFlowScalarProductBounded : Bool
  globalReplacementBridgeAvailable : Bool
  nullIncompletenessEstablishedByStabilityAlone : Bool
  curvatureDivergenceEstablishedByStabilityAlone : Bool
  closedUniverseExtensionEstablished : Bool

def physicalPenrose1965NonsphericalStabilityReadout :
    PhysicalTrappedStabilityReadout where
  source := .penrose1965NonsphericalCollapse
  geometry := .nonsphericalCollapse
  direction := .future
  derivation := .schwarzschildInteriorAndControlledNonsphericalDeparture
  globalHandoff := .directNoncompactCauchy
  referenceConfigurationRealized := true
  targetConfigurationRealized := true
  referenceSurfaceClosed := true
  targetSurfaceClosed := true
  bothNullFamiliesTransported := true
  timeOrientationPreserved := true
  sourceSpecificDerivationObtains := true
  perturbationControlled := true
  referenceInwardConvergence := 2
  referenceOutwardConvergence := 1
  referenceInwardExpansion := -2
  referenceOutwardExpansion := -1
  strictConvergenceMargin := 1
  perturbationBound := 1 / 4
  targetInwardConvergence := 7 / 4
  targetOutwardConvergence := 3 / 4
  targetInwardExpansion := -7 / 4
  targetOutwardExpansion := -3 / 4
  positiveNullNormalization := 1
  schwarzschildMass := 1
  schwarzschildSurfaceRadius := 1
  schwarzschildRadialFactor := -1
  kerrRotationParameter := 1 / 2
  subextremalKerrReferenceTrapped := true
  referenceSpherical := true
  targetSpherical := false
  controlledNonsphericalDeparture := true
  curvatureIndex := 0
  scaleFactor := 0
  scaleFactorDerivative := 0
  matterDensity := 0
  comovingSphereRadius := 0
  radialRadicand := 0
  radialRoot := 0
  densityRoot := 0
  expansionConvergenceTerm := 0
  radialConvergenceTerm := 0
  normalMatterAssumed := true
  cosmologicalConstantIncluded := false
  referenceExactlyHomogeneous := false
  targetExactlyHomogeneous := false
  exactTargetSymmetryRequired := false
  originalSpatialSliceCompact := false
  cauchySurfaceAvailable := true
  cauchySurfaceNoncompact := true
  noncompactCoveringAvailable := false
  coveringDescentAvailable := false
  uniqueTimelikeMatterFlow := false
  noClosedTimelikeLinesInCover := false
  completeConnectedNoncompactSlice := false
  positiveDensityLowerBound := false
  normalFlowScalarProductBounded := false
  globalReplacementBridgeAvailable := false
  nullIncompletenessEstablishedByStabilityAlone := false
  curvatureDivergenceEstablishedByStabilityAlone := false
  closedUniverseExtensionEstablished := false

def physicalHawking1965FlatCosmologyStabilityReadout :
    PhysicalTrappedStabilityReadout where
  source := .hawking1965OpenCosmology
  geometry := .spatiallyFlatCosmology
  direction := .past
  derivation := .friedmannLargeSphereAndFinitePastConvergenceMargin
  globalHandoff := .directNoncompactCauchy
  referenceConfigurationRealized := true
  targetConfigurationRealized := true
  referenceSurfaceClosed := true
  targetSurfaceClosed := true
  bothNullFamiliesTransported := true
  timeOrientationPreserved := true
  sourceSpecificDerivationObtains := true
  perturbationControlled := true
  referenceInwardConvergence := 3
  referenceOutwardConvergence := 5
  referenceInwardExpansion := -3
  referenceOutwardExpansion := -5
  strictConvergenceMargin := 2
  perturbationBound := 1 / 2
  targetInwardConvergence := 11 / 4
  targetOutwardConvergence := 19 / 4
  targetInwardExpansion := -11 / 4
  targetOutwardExpansion := -19 / 4
  positiveNullNormalization := 1
  schwarzschildMass := 0
  schwarzschildSurfaceRadius := 0
  schwarzschildRadialFactor := 0
  kerrRotationParameter := 0
  subextremalKerrReferenceTrapped := false
  referenceSpherical := false
  targetSpherical := false
  controlledNonsphericalDeparture := false
  curvatureIndex := 0
  scaleFactor := 1
  scaleFactorDerivative := 2
  matterDensity := 12
  comovingSphereRadius := 2
  radialRadicand := 1
  radialRoot := 1
  densityRoot := 2
  expansionConvergenceTerm := 4
  radialConvergenceTerm := 1
  normalMatterAssumed := true
  cosmologicalConstantIncluded := false
  referenceExactlyHomogeneous := true
  targetExactlyHomogeneous := false
  exactTargetSymmetryRequired := false
  originalSpatialSliceCompact := false
  cauchySurfaceAvailable := true
  cauchySurfaceNoncompact := true
  noncompactCoveringAvailable := false
  coveringDescentAvailable := false
  uniqueTimelikeMatterFlow := false
  noClosedTimelikeLinesInCover := false
  completeConnectedNoncompactSlice := false
  positiveDensityLowerBound := false
  normalFlowScalarProductBounded := false
  globalReplacementBridgeAvailable := false
  nullIncompletenessEstablishedByStabilityAlone := false
  curvatureDivergenceEstablishedByStabilityAlone := false
  closedUniverseExtensionEstablished := false

def physicalHawking1965OpenCosmologyStabilityReadout :
    PhysicalTrappedStabilityReadout :=
  { physicalHawking1965FlatCosmologyStabilityReadout with
    geometry := .negativelyCurvedCosmology
    referenceInwardConvergence := 3 / 2
    referenceOutwardConvergence := 13 / 2
    referenceInwardExpansion := -3 / 2
    referenceOutwardExpansion := -13 / 2
    strictConvergenceMargin := 1
    perturbationBound := 1 / 4
    targetInwardConvergence := 5 / 4
    targetOutwardConvergence := 25 / 4
    targetInwardExpansion := -5 / 4
    targetOutwardExpansion := -25 / 4
    curvatureIndex := -1
    matterDensity := 9
    comovingSphereRadius := 4 / 3
    radialRadicand := 25 / 9
    radialRoot := 5 / 3
    radialConvergenceTerm := 5 / 2 }

def physicalHawking1965CompactHyperbolicCoverStabilityReadout :
    PhysicalTrappedStabilityReadout :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
    globalHandoff := .noncompactHyperbolicCover
    originalSpatialSliceCompact := true
    noncompactCoveringAvailable := true
    coveringDescentAvailable := true }

def physicalHawking1965MatterFlowStabilityReadout :
    PhysicalTrappedStabilityReadout :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
    globalHandoff := .timelikeMatterFlowReplacement
    cauchySurfaceAvailable := false
    cauchySurfaceNoncompact := false
    uniqueTimelikeMatterFlow := true
    noClosedTimelikeLinesInCover := true
    completeConnectedNoncompactSlice := true
    positiveDensityLowerBound := true
    normalFlowScalarProductBounded := true
    globalReplacementBridgeAvailable := true }

def PhysicalStrictTrappingReferenceAt
    (readout : PhysicalTrappedStabilityReadout) : Prop :=
  readout.referenceConfigurationRealized = true ∧
    readout.referenceSurfaceClosed = true ∧
      readout.bothNullFamiliesTransported = true ∧
        0 < readout.positiveNullNormalization ∧
          0 < readout.strictConvergenceMargin ∧
            readout.strictConvergenceMargin ≤ readout.referenceInwardConvergence ∧
              readout.strictConvergenceMargin ≤
                  readout.referenceOutwardConvergence ∧
                readout.referenceInwardExpansion =
                    -readout.referenceInwardConvergence ∧
                  readout.referenceOutwardExpansion =
                    -readout.referenceOutwardConvergence

def PhysicalControlledTrappingDepartureAt
    (readout : PhysicalTrappedStabilityReadout) : Prop :=
  readout.targetConfigurationRealized = true ∧
    readout.targetSurfaceClosed = true ∧
      readout.timeOrientationPreserved = true ∧
        readout.perturbationControlled = true ∧
          0 < readout.perturbationBound ∧
            readout.perturbationBound < readout.strictConvergenceMargin ∧
              |readout.targetInwardConvergence -
                    readout.referenceInwardConvergence| ≤
                readout.perturbationBound ∧
                |readout.targetOutwardConvergence -
                      readout.referenceOutwardConvergence| ≤
                  readout.perturbationBound ∧
                  0 < readout.targetInwardConvergence ∧
                    0 < readout.targetOutwardConvergence ∧
                      readout.targetInwardExpansion =
                          -readout.targetInwardConvergence ∧
                        readout.targetOutwardExpansion =
                          -readout.targetOutwardConvergence

def PhysicalTrappedStabilityGlobalHandoffAt
    (readout : PhysicalTrappedStabilityReadout) : Prop :=
  match readout.globalHandoff with
  | .notProvided => False
  | .directNoncompactCauchy =>
      readout.cauchySurfaceAvailable = true ∧
        readout.cauchySurfaceNoncompact = true ∧
          readout.originalSpatialSliceCompact = false
  | .noncompactHyperbolicCover =>
      readout.geometry = .negativelyCurvedCosmology ∧
        readout.originalSpatialSliceCompact = true ∧
          readout.cauchySurfaceAvailable = true ∧
            readout.cauchySurfaceNoncompact = true ∧
              readout.noncompactCoveringAvailable = true ∧
                readout.coveringDescentAvailable = true
  | .timelikeMatterFlowReplacement =>
      readout.cauchySurfaceAvailable = false ∧
        readout.uniqueTimelikeMatterFlow = true ∧
          readout.noClosedTimelikeLinesInCover = true ∧
            readout.completeConnectedNoncompactSlice = true ∧
              readout.positiveDensityLowerBound = true ∧
                readout.normalFlowScalarProductBounded = true ∧
                  readout.globalReplacementBridgeAvailable = true

def PhysicalCommonTrappedStabilityAt
    (readout : PhysicalTrappedStabilityReadout) : Prop :=
  readout.sourceSpecificDerivationObtains = true ∧
    PhysicalStrictTrappingReferenceAt readout ∧
      PhysicalControlledTrappingDepartureAt readout ∧
        readout.nullIncompletenessEstablishedByStabilityAlone = false ∧
          readout.curvatureDivergenceEstablishedByStabilityAlone = false ∧
            readout.closedUniverseExtensionEstablished = false ∧
              directStabilityModel.NonvacuousTrappedSurfaceStabilityAt

def PhysicalPenroseNonsphericalStabilityAt
    (readout : PhysicalTrappedStabilityReadout) : Prop :=
  readout.source = .penrose1965NonsphericalCollapse ∧
    readout.geometry = .nonsphericalCollapse ∧
      readout.direction = .future ∧
        readout.derivation =
            .schwarzschildInteriorAndControlledNonsphericalDeparture ∧
          PhysicalCommonTrappedStabilityAt readout ∧
            0 < readout.schwarzschildMass ∧
              0 < readout.schwarzschildSurfaceRadius ∧
                readout.schwarzschildSurfaceRadius <
                    2 * readout.schwarzschildMass ∧
                  readout.schwarzschildRadialFactor =
                      1 - 2 * readout.schwarzschildMass /
                        readout.schwarzschildSurfaceRadius ∧
                    readout.schwarzschildRadialFactor < 0 ∧
                      0 ≤ readout.kerrRotationParameter ∧
                        readout.kerrRotationParameter <
                            readout.schwarzschildMass ∧
                          readout.subextremalKerrReferenceTrapped = true ∧
                            readout.referenceSpherical = true ∧
                              readout.targetSpherical = false ∧
                                readout.controlledNonsphericalDeparture = true ∧
                                  readout.exactTargetSymmetryRequired = false

def PhysicalHawkingFriedmannLargeSphereAt
    (readout : PhysicalTrappedStabilityReadout) : Prop :=
  readout.source = .hawking1965OpenCosmology ∧
    readout.direction = .past ∧
      readout.derivation =
          .friedmannLargeSphereAndFinitePastConvergenceMargin ∧
        ((readout.geometry = .spatiallyFlatCosmology ∧
            readout.curvatureIndex = 0) ∨
          (readout.geometry = .negativelyCurvedCosmology ∧
            readout.curvatureIndex = -1)) ∧
          PhysicalCommonTrappedStabilityAt readout ∧
            0 < readout.scaleFactor ∧
              0 < readout.scaleFactorDerivative ∧
                0 < readout.matterDensity ∧
                  0 < readout.comovingSphereRadius ∧
                    readout.radialRadicand =
                        1 - readout.curvatureIndex *
                          readout.comovingSphereRadius ^ 2 ∧
                      0 ≤ readout.radialRoot ∧
                        readout.radialRoot ^ 2 = readout.radialRadicand ∧
                          0 ≤ readout.densityRoot ∧
                            readout.densityRoot ^ 2 =
                                readout.matterDensity * readout.scaleFactor ^ 2 /
                                    3 - readout.curvatureIndex ∧
                              3 * (readout.curvatureIndex +
                                    readout.scaleFactorDerivative ^ 2) /
                                  readout.scaleFactor ^ 2 =
                                readout.matterDensity ∧
                                readout.expansionConvergenceTerm =
                                    2 * readout.scaleFactorDerivative /
                                      readout.scaleFactor ∧
                                  readout.expansionConvergenceTerm =
                                      2 * readout.densityRoot /
                                        readout.scaleFactor ∧
                                    readout.radialConvergenceTerm =
                                        2 * readout.radialRoot /
                                          (readout.comovingSphereRadius *
                                            readout.scaleFactor) ∧
                                      readout.comovingSphereRadius *
                                          readout.densityRoot >
                                        readout.radialRoot ∧
                                        readout.referenceInwardConvergence =
                                            readout.expansionConvergenceTerm -
                                              readout.radialConvergenceTerm ∧
                                          readout.referenceOutwardConvergence =
                                              readout.expansionConvergenceTerm +
                                                readout.radialConvergenceTerm ∧
                                            readout.normalMatterAssumed = true ∧
                                              readout.cosmologicalConstantIncluded =
                                                  false ∧
                                                readout.referenceExactlyHomogeneous =
                                                    true ∧
                                                  readout.targetExactlyHomogeneous =
                                                      false ∧
                                                    readout.exactTargetSymmetryRequired =
                                                      false

def PhysicalSourceTrappedStabilityAt
    (source : PhysicalTrappedStabilitySource)
    (readout : PhysicalTrappedStabilityReadout) : Prop :=
  readout.source = source ∧
    match source with
    | .penrose1965NonsphericalCollapse =>
        PhysicalPenroseNonsphericalStabilityAt readout
    | .hawking1965OpenCosmology =>
        PhysicalHawkingFriedmannLargeSphereAt readout

def physicalTrappedStabilityInterpretationPossibility :
    PossibilityStatusContext
      PhysicalTrappedStabilityInterpretiveClaim PhysicalTrappedStabilitySource where
  consideredPossibleAt := fun _ _ => True

def physicalTrappedStabilityInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalTrappedStabilityInterpretiveClaim PhysicalTrappedStabilitySource where
  establishedAt := fun claim _ =>
    claim = .sourceSpecificStrictTrappingStabilityIsEstablished

def physicalPenrosePastDirectionStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with direction := .past }

def physicalPenroseExteriorSurfaceStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      schwarzschildSurfaceRadius := 3 }

def physicalPenroseMassIndependentThresholdStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      schwarzschildMass := 2 }

def physicalPenroseExtremalKerrStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      kerrRotationParameter := 1 }

def physicalPenroseExactTargetSymmetryStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      targetSpherical := true }

def physicalPenroseUncontrolledNonsphericalStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      controlledNonsphericalDeparture := false }

def physicalPenroseOneNullFamilyStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      referenceOutwardConvergence := 0
      referenceOutwardExpansion := 0 }

def physicalPenroseMarginalReferenceStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      strictConvergenceMargin := 0 }

def physicalPenroseUncontrolledPerturbationStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      perturbationControlled := false }

def physicalPenroseMarginSaturatingPerturbationStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      perturbationBound := 1 }

def physicalPenroseTargetTrappingLostStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      targetOutwardConvergence := 0
      targetOutwardExpansion := 0 }

def physicalPenroseMissingCauchyStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      cauchySurfaceAvailable := false }

def physicalPenroseLocalWithoutGlobalStabilityReadout :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      globalHandoff := .notProvided
      cauchySurfaceAvailable := false
      cauchySurfaceNoncompact := false }

def physicalPenroseIncompletenessFromStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      nullIncompletenessEstablishedByStabilityAlone := true }

def physicalPenroseCurvatureFromStabilityControl :=
  { physicalPenrose1965NonsphericalStabilityReadout with
      curvatureDivergenceEstablishedByStabilityAlone := true }

def physicalHawkingFutureDirectionStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with direction := .future }

def physicalHawkingClosedCurvatureStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
      geometry := .positivelyCurvedCosmology
      curvatureIndex := 1 }

def physicalHawkingZeroDensityStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with matterDensity := 0 }

def physicalHawkingWrongFriedmannDensityStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with matterDensity := 12 }

def physicalHawkingWrongRadialRootStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with radialRoot := 1 }

def physicalHawkingCollapsedNullFamilySignsStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
      referenceInwardConvergence := 13 / 2
      referenceInwardExpansion := -13 / 2 }

def physicalHawkingTooSmallSphereStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
      comovingSphereRadius := 1 / 2 }

def physicalHawkingMissingSecondNullFamilyStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
      referenceOutwardConvergence := 0
      referenceOutwardExpansion := 0 }

def physicalHawkingMarginalReferenceStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
      strictConvergenceMargin := 0 }

def physicalHawkingExcessivePerturbationStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
      perturbationBound := 1 }

def physicalHawkingPerturbedFamilyNotTrappedStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
      targetInwardConvergence := 0
      targetInwardExpansion := 0 }

def physicalHawkingExactTargetHomogeneityStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
      targetExactlyHomogeneous := true }

def physicalHawkingMissingCoveringStabilityControl :=
  { physicalHawking1965CompactHyperbolicCoverStabilityReadout with
      noncompactCoveringAvailable := false }

def physicalHawkingMissingCoveringDescentStabilityControl :=
  { physicalHawking1965CompactHyperbolicCoverStabilityReadout with
      coveringDescentAvailable := false }

def physicalHawkingCompactSliceWithoutCoverStabilityControl :=
  { physicalHawking1965CompactHyperbolicCoverStabilityReadout with
      globalHandoff := .directNoncompactCauchy }

def physicalHawkingMissingMatterFlowStabilityControl :=
  { physicalHawking1965MatterFlowStabilityReadout with
      uniqueTimelikeMatterFlow := false }

def physicalHawkingMissingDensityLowerBoundStabilityControl :=
  { physicalHawking1965MatterFlowStabilityReadout with
      positiveDensityLowerBound := false }

def physicalHawkingMissingGlobalReplacementBridgeStabilityControl :=
  { physicalHawking1965MatterFlowStabilityReadout with
      globalReplacementBridgeAvailable := false }

def physicalHawkingClosedUniverseScopeStabilityControl :=
  { physicalHawking1965OpenCosmologyStabilityReadout with
      closedUniverseExtensionEstablished := true }

theorem physical_penrose_nonspherical_future_trapping_stability_is_nonvacuous :
    PhysicalPenroseNonsphericalStabilityAt
        physicalPenrose1965NonsphericalStabilityReadout ∧
      PhysicalTrappedStabilityGlobalHandoffAt
        physicalPenrose1965NonsphericalStabilityReadout := by
  norm_num [PhysicalPenroseNonsphericalStabilityAt,
    PhysicalCommonTrappedStabilityAt, PhysicalStrictTrappingReferenceAt,
    PhysicalControlledTrappingDepartureAt,
    PhysicalTrappedStabilityGlobalHandoffAt,
    physicalPenrose1965NonsphericalStabilityReadout,
    direct_stability_model_exhibits_nonvacuous_trapped_surface_stability]

theorem physical_hawking_flat_past_large_sphere_stability_is_nonvacuous :
    PhysicalHawkingFriedmannLargeSphereAt
        physicalHawking1965FlatCosmologyStabilityReadout ∧
      PhysicalTrappedStabilityGlobalHandoffAt
        physicalHawking1965FlatCosmologyStabilityReadout := by
  norm_num [PhysicalHawkingFriedmannLargeSphereAt,
    PhysicalCommonTrappedStabilityAt, PhysicalStrictTrappingReferenceAt,
    PhysicalControlledTrappingDepartureAt,
    PhysicalTrappedStabilityGlobalHandoffAt,
    physicalHawking1965FlatCosmologyStabilityReadout,
    direct_stability_model_exhibits_nonvacuous_trapped_surface_stability]

theorem physical_hawking_open_past_large_sphere_stability_is_nonvacuous :
    PhysicalHawkingFriedmannLargeSphereAt
        physicalHawking1965OpenCosmologyStabilityReadout ∧
      PhysicalTrappedStabilityGlobalHandoffAt
        physicalHawking1965OpenCosmologyStabilityReadout := by
  norm_num [PhysicalHawkingFriedmannLargeSphereAt,
    PhysicalCommonTrappedStabilityAt, PhysicalStrictTrappingReferenceAt,
    PhysicalControlledTrappingDepartureAt,
    PhysicalTrappedStabilityGlobalHandoffAt,
    physicalHawking1965OpenCosmologyStabilityReadout,
    physicalHawking1965FlatCosmologyStabilityReadout,
    direct_stability_model_exhibits_nonvacuous_trapped_surface_stability]

theorem physical_hawking_compact_hyperbolic_cover_stability_is_nonvacuous :
    PhysicalHawkingFriedmannLargeSphereAt
        physicalHawking1965CompactHyperbolicCoverStabilityReadout ∧
      PhysicalTrappedStabilityGlobalHandoffAt
        physicalHawking1965CompactHyperbolicCoverStabilityReadout := by
  norm_num [PhysicalHawkingFriedmannLargeSphereAt,
    PhysicalCommonTrappedStabilityAt, PhysicalStrictTrappingReferenceAt,
    PhysicalControlledTrappingDepartureAt,
    PhysicalTrappedStabilityGlobalHandoffAt,
    physicalHawking1965CompactHyperbolicCoverStabilityReadout,
    physicalHawking1965OpenCosmologyStabilityReadout,
    physicalHawking1965FlatCosmologyStabilityReadout,
    direct_stability_model_exhibits_nonvacuous_trapped_surface_stability]

theorem physical_hawking_matter_flow_global_handoff_stability_is_nonvacuous :
    PhysicalHawkingFriedmannLargeSphereAt
        physicalHawking1965MatterFlowStabilityReadout ∧
      PhysicalTrappedStabilityGlobalHandoffAt
        physicalHawking1965MatterFlowStabilityReadout := by
  norm_num [PhysicalHawkingFriedmannLargeSphereAt,
    PhysicalCommonTrappedStabilityAt, PhysicalStrictTrappingReferenceAt,
    PhysicalControlledTrappingDepartureAt,
    PhysicalTrappedStabilityGlobalHandoffAt,
    physicalHawking1965MatterFlowStabilityReadout,
    physicalHawking1965OpenCosmologyStabilityReadout,
    physicalHawking1965FlatCosmologyStabilityReadout,
    direct_stability_model_exhibits_nonvacuous_trapped_surface_stability]

theorem
    penrose_nonspherical_stability_requires_mass_dependent_interior_and_subextremal_reference :
    PhysicalPenroseNonsphericalStabilityAt
        physicalPenrose1965NonsphericalStabilityReadout ∧
      physicalPenrose1965NonsphericalStabilityReadout.schwarzschildMass = 1 ∧
        physicalPenrose1965NonsphericalStabilityReadout.schwarzschildSurfaceRadius =
            1 ∧
          physicalPenrose1965NonsphericalStabilityReadout.schwarzschildRadialFactor =
              -1 ∧
            physicalPenrose1965NonsphericalStabilityReadout.kerrRotationParameter =
                1 / 2 ∧
              ¬PhysicalPenroseNonsphericalStabilityAt
                  physicalPenrosePastDirectionStabilityControl ∧
                ¬PhysicalPenroseNonsphericalStabilityAt
                    physicalPenroseExteriorSurfaceStabilityControl ∧
                  ¬PhysicalPenroseNonsphericalStabilityAt
                      physicalPenroseMassIndependentThresholdStabilityControl ∧
                    ¬PhysicalPenroseNonsphericalStabilityAt
                      physicalPenroseExtremalKerrStabilityControl := by
  refine
    ⟨physical_penrose_nonspherical_future_trapping_stability_is_nonvacuous.1,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalPenroseNonsphericalStabilityAt,
      PhysicalCommonTrappedStabilityAt, PhysicalStrictTrappingReferenceAt,
      PhysicalControlledTrappingDepartureAt,
      physicalPenrosePastDirectionStabilityControl,
      physicalPenroseExteriorSurfaceStabilityControl,
      physicalPenroseMassIndependentThresholdStabilityControl,
      physicalPenroseExtremalKerrStabilityControl,
      physicalPenrose1965NonsphericalStabilityReadout,
      direct_stability_model_exhibits_nonvacuous_trapped_surface_stability]
  all_goals decide

theorem
    penrose_controlled_nonspherical_departure_does_not_assume_exact_target_symmetry :
    PhysicalPenroseNonsphericalStabilityAt
        physicalPenrose1965NonsphericalStabilityReadout ∧
      physicalPenrose1965NonsphericalStabilityReadout.referenceSpherical =
          true ∧
        physicalPenrose1965NonsphericalStabilityReadout.targetSpherical =
            false ∧
          physicalPenrose1965NonsphericalStabilityReadout.controlledNonsphericalDeparture =
              true ∧
            ¬PhysicalPenroseNonsphericalStabilityAt
                physicalPenroseExactTargetSymmetryStabilityControl ∧
              ¬PhysicalPenroseNonsphericalStabilityAt
                physicalPenroseUncontrolledNonsphericalStabilityControl := by
  refine
    ⟨physical_penrose_nonspherical_future_trapping_stability_is_nonvacuous.1,
      rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalPenroseNonsphericalStabilityAt,
      physicalPenroseExactTargetSymmetryStabilityControl,
      physicalPenroseUncontrolledNonsphericalStabilityControl,
      physicalPenrose1965NonsphericalStabilityReadout]

theorem strict_trapping_stability_requires_both_null_families_and_open_margin :
    PhysicalCommonTrappedStabilityAt
        physicalPenrose1965NonsphericalStabilityReadout ∧
      physicalPenrose1965NonsphericalStabilityReadout.referenceInwardExpansion =
          -2 ∧
        physicalPenrose1965NonsphericalStabilityReadout.referenceOutwardExpansion =
            -1 ∧
          physicalPenrose1965NonsphericalStabilityReadout.targetInwardExpansion =
              -7 / 4 ∧
            physicalPenrose1965NonsphericalStabilityReadout.targetOutwardExpansion =
                -3 / 4 ∧
              ¬PhysicalCommonTrappedStabilityAt
                  physicalPenroseOneNullFamilyStabilityControl ∧
                ¬PhysicalCommonTrappedStabilityAt
                    physicalPenroseMarginalReferenceStabilityControl ∧
                  ¬PhysicalCommonTrappedStabilityAt
                      physicalPenroseUncontrolledPerturbationStabilityControl ∧
                    ¬PhysicalCommonTrappedStabilityAt
                        physicalPenroseMarginSaturatingPerturbationStabilityControl ∧
                      ¬PhysicalCommonTrappedStabilityAt
                        physicalPenroseTargetTrappingLostStabilityControl := by
  have positive :=
    physical_penrose_nonspherical_future_trapping_stability_is_nonvacuous.1
  refine ⟨positive.2.2.2.2.1, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalCommonTrappedStabilityAt,
      PhysicalStrictTrappingReferenceAt,
      PhysicalControlledTrappingDepartureAt,
      physicalPenroseOneNullFamilyStabilityControl,
      physicalPenroseMarginalReferenceStabilityControl,
      physicalPenroseUncontrolledPerturbationStabilityControl,
      physicalPenroseMarginSaturatingPerturbationStabilityControl,
      physicalPenroseTargetTrappingLostStabilityControl,
      physicalPenrose1965NonsphericalStabilityReadout]

theorem
    hawking_flat_and_open_large_spheres_retain_distinct_friedmann_and_radial_data :
    PhysicalHawkingFriedmannLargeSphereAt
        physicalHawking1965FlatCosmologyStabilityReadout ∧
      PhysicalHawkingFriedmannLargeSphereAt
          physicalHawking1965OpenCosmologyStabilityReadout ∧
        physicalHawking1965FlatCosmologyStabilityReadout.curvatureIndex = 0 ∧
          physicalHawking1965FlatCosmologyStabilityReadout.matterDensity = 12 ∧
            physicalHawking1965OpenCosmologyStabilityReadout.curvatureIndex =
                -1 ∧
              physicalHawking1965OpenCosmologyStabilityReadout.matterDensity =
                  9 ∧
                physicalHawking1965OpenCosmologyStabilityReadout.radialRoot =
                    5 / 3 ∧
                  physicalHawking1965OpenCosmologyStabilityReadout.radialConvergenceTerm =
                      5 / 2 ∧
                    ¬PhysicalHawkingFriedmannLargeSphereAt
                        physicalHawkingClosedCurvatureStabilityControl ∧
                      ¬PhysicalHawkingFriedmannLargeSphereAt
                          physicalHawkingZeroDensityStabilityControl ∧
                        ¬PhysicalHawkingFriedmannLargeSphereAt
                            physicalHawkingWrongFriedmannDensityStabilityControl ∧
                          ¬PhysicalHawkingFriedmannLargeSphereAt
                            physicalHawkingWrongRadialRootStabilityControl := by
  refine
    ⟨physical_hawking_flat_past_large_sphere_stability_is_nonvacuous.1,
      physical_hawking_open_past_large_sphere_stability_is_nonvacuous.1,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHawkingFriedmannLargeSphereAt,
      PhysicalCommonTrappedStabilityAt, PhysicalStrictTrappingReferenceAt,
      PhysicalControlledTrappingDepartureAt,
      physicalHawkingClosedCurvatureStabilityControl,
      physicalHawkingZeroDensityStabilityControl,
      physicalHawkingWrongFriedmannDensityStabilityControl,
      physicalHawkingWrongRadialRootStabilityControl,
      physicalHawking1965OpenCosmologyStabilityReadout,
      physicalHawking1965FlatCosmologyStabilityReadout]

theorem
    hawking_past_null_families_require_opposite_radial_signs_and_a_large_sphere :
    PhysicalHawkingFriedmannLargeSphereAt
        physicalHawking1965OpenCosmologyStabilityReadout ∧
      physicalHawking1965OpenCosmologyStabilityReadout.direction = .past ∧
        physicalHawking1965OpenCosmologyStabilityReadout.expansionConvergenceTerm =
            4 ∧
          physicalHawking1965OpenCosmologyStabilityReadout.referenceInwardConvergence =
              3 / 2 ∧
            physicalHawking1965OpenCosmologyStabilityReadout.referenceOutwardConvergence =
                13 / 2 ∧
              ¬PhysicalHawkingFriedmannLargeSphereAt
                  physicalHawkingFutureDirectionStabilityControl ∧
                ¬PhysicalHawkingFriedmannLargeSphereAt
                    physicalHawkingCollapsedNullFamilySignsStabilityControl ∧
                  ¬PhysicalHawkingFriedmannLargeSphereAt
                      physicalHawkingTooSmallSphereStabilityControl ∧
                    ¬PhysicalHawkingFriedmannLargeSphereAt
                      physicalHawkingMissingSecondNullFamilyStabilityControl := by
  refine
    ⟨physical_hawking_open_past_large_sphere_stability_is_nonvacuous.1,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHawkingFriedmannLargeSphereAt,
      PhysicalCommonTrappedStabilityAt, PhysicalStrictTrappingReferenceAt,
      PhysicalControlledTrappingDepartureAt,
      physicalHawkingFutureDirectionStabilityControl,
      physicalHawkingCollapsedNullFamilySignsStabilityControl,
      physicalHawkingTooSmallSphereStabilityControl,
      physicalHawkingMissingSecondNullFamilyStabilityControl,
      physicalHawking1965OpenCosmologyStabilityReadout,
      physicalHawking1965FlatCosmologyStabilityReadout,
      direct_stability_model_exhibits_nonvacuous_trapped_surface_stability]
  all_goals decide

theorem
    hawking_finite_convergence_margin_preserves_irregular_but_controlled_target :
    PhysicalHawkingFriedmannLargeSphereAt
        physicalHawking1965OpenCosmologyStabilityReadout ∧
      physicalHawking1965OpenCosmologyStabilityReadout.strictConvergenceMargin =
          1 ∧
        physicalHawking1965OpenCosmologyStabilityReadout.perturbationBound =
            1 / 4 ∧
          physicalHawking1965OpenCosmologyStabilityReadout.targetInwardConvergence =
              5 / 4 ∧
            physicalHawking1965OpenCosmologyStabilityReadout.targetOutwardConvergence =
                25 / 4 ∧
              physicalHawking1965OpenCosmologyStabilityReadout.targetExactlyHomogeneous =
                  false ∧
                ¬PhysicalHawkingFriedmannLargeSphereAt
                    physicalHawkingMarginalReferenceStabilityControl ∧
                  ¬PhysicalHawkingFriedmannLargeSphereAt
                      physicalHawkingExcessivePerturbationStabilityControl ∧
                    ¬PhysicalHawkingFriedmannLargeSphereAt
                        physicalHawkingPerturbedFamilyNotTrappedStabilityControl ∧
                      ¬PhysicalHawkingFriedmannLargeSphereAt
                        physicalHawkingExactTargetHomogeneityStabilityControl := by
  refine
    ⟨physical_hawking_open_past_large_sphere_stability_is_nonvacuous.1,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHawkingFriedmannLargeSphereAt,
      PhysicalCommonTrappedStabilityAt, PhysicalStrictTrappingReferenceAt,
      PhysicalControlledTrappingDepartureAt,
      physicalHawkingMarginalReferenceStabilityControl,
      physicalHawkingExcessivePerturbationStabilityControl,
      physicalHawkingPerturbedFamilyNotTrappedStabilityControl,
      physicalHawkingExactTargetHomogeneityStabilityControl,
      physicalHawking1965OpenCosmologyStabilityReadout,
      physicalHawking1965FlatCosmologyStabilityReadout]

theorem
    compact_hyperbolic_stability_handoff_requires_noncompact_cover_and_descent :
    PhysicalHawkingFriedmannLargeSphereAt
        physicalHawking1965CompactHyperbolicCoverStabilityReadout ∧
      PhysicalTrappedStabilityGlobalHandoffAt
          physicalHawking1965CompactHyperbolicCoverStabilityReadout ∧
        physicalHawking1965CompactHyperbolicCoverStabilityReadout.originalSpatialSliceCompact =
            true ∧
          physicalHawking1965CompactHyperbolicCoverStabilityReadout.noncompactCoveringAvailable =
              true ∧
            physicalHawking1965CompactHyperbolicCoverStabilityReadout.coveringDescentAvailable =
                true ∧
              ¬PhysicalTrappedStabilityGlobalHandoffAt
                  physicalHawkingMissingCoveringStabilityControl ∧
                ¬PhysicalTrappedStabilityGlobalHandoffAt
                    physicalHawkingMissingCoveringDescentStabilityControl ∧
                  ¬PhysicalTrappedStabilityGlobalHandoffAt
                    physicalHawkingCompactSliceWithoutCoverStabilityControl := by
  obtain ⟨stable, handoff⟩ :=
    physical_hawking_compact_hyperbolic_cover_stability_is_nonvacuous
  refine ⟨stable, handoff, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    simp [PhysicalTrappedStabilityGlobalHandoffAt,
      physicalHawkingMissingCoveringStabilityControl,
      physicalHawkingMissingCoveringDescentStabilityControl,
      physicalHawkingCompactSliceWithoutCoverStabilityControl,
      physicalHawking1965CompactHyperbolicCoverStabilityReadout,
      physicalHawking1965OpenCosmologyStabilityReadout,
      physicalHawking1965FlatCosmologyStabilityReadout]

theorem
    hawking_matter_flow_handoff_requires_global_conditions_beyond_local_stability :
    PhysicalHawkingFriedmannLargeSphereAt
        physicalHawking1965MatterFlowStabilityReadout ∧
      PhysicalTrappedStabilityGlobalHandoffAt
          physicalHawking1965MatterFlowStabilityReadout ∧
        physicalHawking1965MatterFlowStabilityReadout.cauchySurfaceAvailable =
            false ∧
          physicalHawking1965MatterFlowStabilityReadout.uniqueTimelikeMatterFlow =
              true ∧
            physicalHawking1965MatterFlowStabilityReadout.positiveDensityLowerBound =
                true ∧
              ¬PhysicalTrappedStabilityGlobalHandoffAt
                  physicalHawkingMissingMatterFlowStabilityControl ∧
                ¬PhysicalTrappedStabilityGlobalHandoffAt
                    physicalHawkingMissingDensityLowerBoundStabilityControl ∧
                  ¬PhysicalTrappedStabilityGlobalHandoffAt
                    physicalHawkingMissingGlobalReplacementBridgeStabilityControl := by
  obtain ⟨stable, handoff⟩ :=
    physical_hawking_matter_flow_global_handoff_stability_is_nonvacuous
  refine ⟨stable, handoff, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    simp [PhysicalTrappedStabilityGlobalHandoffAt,
      physicalHawkingMissingMatterFlowStabilityControl,
      physicalHawkingMissingDensityLowerBoundStabilityControl,
      physicalHawkingMissingGlobalReplacementBridgeStabilityControl,
      physicalHawking1965MatterFlowStabilityReadout,
      physicalHawking1965OpenCosmologyStabilityReadout,
      physicalHawking1965FlatCosmologyStabilityReadout]

theorem
    stable_local_trapping_does_not_supply_global_handoff_or_incompleteness :
    PhysicalPenroseNonsphericalStabilityAt
        physicalPenroseLocalWithoutGlobalStabilityReadout ∧
      ¬PhysicalTrappedStabilityGlobalHandoffAt
          physicalPenroseLocalWithoutGlobalStabilityReadout ∧
        ¬PhysicalTrappedStabilityGlobalHandoffAt
            physicalPenroseMissingCauchyStabilityControl ∧
          ¬PhysicalPenroseNonsphericalStabilityAt
              physicalPenroseIncompletenessFromStabilityControl ∧
            ¬PhysicalPenroseNonsphericalStabilityAt
                physicalPenroseCurvatureFromStabilityControl ∧
              ¬PhysicalHawkingFriedmannLargeSphereAt
                physicalHawkingClosedUniverseScopeStabilityControl := by
  norm_num [PhysicalPenroseNonsphericalStabilityAt,
    PhysicalHawkingFriedmannLargeSphereAt,
    PhysicalCommonTrappedStabilityAt, PhysicalStrictTrappingReferenceAt,
    PhysicalControlledTrappingDepartureAt,
    PhysicalTrappedStabilityGlobalHandoffAt,
    physicalPenroseLocalWithoutGlobalStabilityReadout,
    physicalPenroseMissingCauchyStabilityControl,
    physicalPenroseIncompletenessFromStabilityControl,
    physicalPenroseCurvatureFromStabilityControl,
    physicalPenrose1965NonsphericalStabilityReadout,
    physicalHawkingClosedUniverseScopeStabilityControl,
    physicalHawking1965OpenCosmologyStabilityReadout,
    physicalHawking1965FlatCosmologyStabilityReadout,
    direct_stability_model_exhibits_nonvacuous_trapped_surface_stability]

theorem trapped_surface_stability_source_overclaims_remain_epistemically_open :
    physicalTrappedStabilityInterpretationPossibility.TentativeAt
        physicalTrappedStabilityInterpretationEstablishment
          .marginalReferenceTrappingAutomaticallySurvivesPerturbations
            .penrose1965NonsphericalCollapse ∧
      physicalTrappedStabilityInterpretationPossibility.TentativeAt
          physicalTrappedStabilityInterpretationEstablishment
            .oneTrappedNullFamilySuffices
              .penrose1965NonsphericalCollapse ∧
        physicalTrappedStabilityInterpretationPossibility.TentativeAt
            physicalTrappedStabilityInterpretationEstablishment
              .extremalKerrAutomaticallyProvidesTheSameTrappedReference
                .penrose1965NonsphericalCollapse ∧
          physicalTrappedStabilityInterpretationPossibility.TentativeAt
              physicalTrappedStabilityInterpretationEstablishment
                .pastAndFutureTrappingAreInterchangeable
                  .hawking1965OpenCosmology ∧
            physicalTrappedStabilityInterpretationPossibility.TentativeAt
                physicalTrappedStabilityInterpretationEstablishment
                  .positiveExpansionAloneGuaranteesALargeTrappedSphere
                    .hawking1965OpenCosmology ∧
              physicalTrappedStabilityInterpretationPossibility.TentativeAt
                  physicalTrappedStabilityInterpretationEstablishment
                    .compactHyperbolicSliceNeedsNoNoncompactCover
                      .hawking1965OpenCosmology ∧
                physicalTrappedStabilityInterpretationPossibility.TentativeAt
                    physicalTrappedStabilityInterpretationEstablishment
                      .coveringIncompletenessDescendsWithoutABridge
                        .hawking1965OpenCosmology ∧
                  physicalTrappedStabilityInterpretationPossibility.TentativeAt
                      physicalTrappedStabilityInterpretationEstablishment
                        .localStabilityAutomaticallySuppliesGlobalCauchyHypotheses
                          .hawking1965OpenCosmology ∧
                    physicalTrappedStabilityInterpretationPossibility.TentativeAt
                        physicalTrappedStabilityInterpretationEstablishment
                          .trappingStabilityAloneEstablishesNullIncompleteness
                            .penrose1965NonsphericalCollapse ∧
                      physicalTrappedStabilityInterpretationPossibility.TentativeAt
                          physicalTrappedStabilityInterpretationEstablishment
                            .trappingStabilityAloneEstablishesCurvatureDivergence
                              .penrose1965NonsphericalCollapse ∧
                        physicalTrappedStabilityInterpretationPossibility.TentativeAt
                            physicalTrappedStabilityInterpretationEstablishment
                              .openCosmologyStabilityAlsoEstablishesClosedUniverses
                                .hawking1965OpenCosmology := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalTrappedStabilityInterpretationPossibility,
    physicalTrappedStabilityInterpretationEstablishment]

theorem
    trapped_surface_stability_distinguishes_future_collapse_past_friedmann_margins_coverings_and_global_scope :
    PhysicalSourceTrappedStabilityAt
        .penrose1965NonsphericalCollapse
          physicalPenrose1965NonsphericalStabilityReadout ∧
      PhysicalSourceTrappedStabilityAt
          .hawking1965OpenCosmology
            physicalHawking1965FlatCosmologyStabilityReadout ∧
        PhysicalSourceTrappedStabilityAt
            .hawking1965OpenCosmology
              physicalHawking1965OpenCosmologyStabilityReadout ∧
          PhysicalSourceTrappedStabilityAt
              .hawking1965OpenCosmology
                physicalHawking1965CompactHyperbolicCoverStabilityReadout ∧
            PhysicalSourceTrappedStabilityAt
                .hawking1965OpenCosmology
                  physicalHawking1965MatterFlowStabilityReadout ∧
              physicalPenrose1965NonsphericalStabilityReadout.direction =
                  .future ∧
                physicalHawking1965OpenCosmologyStabilityReadout.direction =
                    .past ∧
                  physicalHawking1965OpenCosmologyStabilityReadout.referenceInwardConvergence =
                      3 / 2 ∧
                    physicalHawking1965OpenCosmologyStabilityReadout.referenceOutwardConvergence =
                        13 / 2 ∧
                      physicalHawking1965CompactHyperbolicCoverStabilityReadout.originalSpatialSliceCompact =
                          true ∧
                        physicalHawking1965MatterFlowStabilityReadout.cauchySurfaceAvailable =
                            false ∧
                          physicalPenrose1965NonsphericalStabilityReadout.nullIncompletenessEstablishedByStabilityAlone =
                            false := by
  exact
    ⟨⟨rfl,
        physical_penrose_nonspherical_future_trapping_stability_is_nonvacuous.1⟩,
      ⟨rfl,
        physical_hawking_flat_past_large_sphere_stability_is_nonvacuous.1⟩,
      ⟨rfl,
        physical_hawking_open_past_large_sphere_stability_is_nonvacuous.1⟩,
      ⟨rfl,
        physical_hawking_compact_hyperbolic_cover_stability_is_nonvacuous.1⟩,
      ⟨rfl,
        physical_hawking_matter_flow_global_handoff_stability_is_nonvacuous.1⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Countermodels

end TrappedSurfaceStabilityContext

end PhysicsLogic.Framework
