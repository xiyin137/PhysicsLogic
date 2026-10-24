import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.Dynamics
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Homogeneous Cosmic Expansion

Friedmann 1922 and Lemaitre 1927 independently use the same narrow technical
inference. A homogeneous relativistic cosmology is represented by a spatial
scale at two ordered times. A paper-local field-equation calculation supplies
a radius-evolution relation, a separate paper-local calculation selects a
nonstationary radius history containing both selected radius-time points and
shows that the later radius is larger, and an interpretation bridge identifies
that increase as homogeneous cosmic expansion.

The neutral expansion API does not assume a Friedmann equation, a selected
cosmological constant, stationary or periodic classification, redshift,
observational calibration, or a physical driving cause. Source-qualified
countermodels separately retain the distinct 1922 and 1927 arguments.

A separate closed homogeneous-fluid component ties the constraint, pressure
equation, and energy conservation to derivatives of one radius and density
history. It is shared by Friedmann's dust equations (4)-(5) and Lemaitre's
equations (2)-(4), without imposing their different time units, matter
normalizations, integration constants, or branch choices on the neutral API.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

/- Keep reusable dynamics before source controls: Lean shares generated numeral
proofs within a module, and public clients must not depend on control helpers. -/
/-! ## Actual closed homogeneous-fluid histories -/

/-- Proof-free functions and constant coefficients. `curvatureSpeed` is the
light speed in the selected time coordinate: Friedmann keeps `c`, whereas
Lemaitre's interval (1) uses length-valued proper time and this coefficient
is one. `coupling * density` and `coupling * pressure` must use that same
time convention. No field equation or derivative is stored as data. -/
structure HomogeneousFluidHistory where
  radius : Real → Real
  density : Real → Real
  pressure : Real → Real
  curvatureSpeed : Real
  coupling : Real
  cosmologicalTerm : Real

namespace HomogeneousFluidHistory

open Filter Topology

noncomputable section

def rate (history : HomogeneousFluidHistory) : Real → Real :=
  deriv history.radius

def acceleration (history : HomogeneousFluidHistory) : Real → Real :=
  deriv history.rate

def PhysicalConstants (history : HomogeneousFluidHistory) : Prop :=
  0 < history.curvatureSpeed ∧ 0 < history.coupling

/-- The positivity and differentiability needed by the local equations.
In particular, a totalized `deriv` at a nonsmooth history is not a solution. -/
def RegularAt (history : HomogeneousFluidHistory) (time : Real) : Prop :=
  0 < history.radius time ∧
    DifferentiableAt Real history.radius time ∧
      DifferentiableAt Real history.rate time ∧
        DifferentiableAt Real history.density time

/-- The field constraint multiplied by `R^2`; the positive-radius domain
makes this equivalent to the original equation with denominators. -/
def constraintResidual (history : HomogeneousFluidHistory) (time : Real) : Real :=
  3 * history.rate time ^ 2 + 3 * history.curvatureSpeed ^ 2 -
    (history.cosmologicalTerm + history.coupling * history.density time) *
      history.radius time ^ 2

/-- The spatial pressure equation multiplied by `R^2`. -/
def pressureResidual (history : HomogeneousFluidHistory) (time : Real) : Real :=
  2 * history.radius time * history.acceleration time +
    history.rate time ^ 2 + history.curvatureSpeed ^ 2 -
      (history.cosmologicalTerm - history.coupling * history.pressure time) *
        history.radius time ^ 2

/-- Local energy conservation multiplied by `R`, with the pressure work
term retained. Constant dust mass does not mean constant radiative energy. -/
def energyResidual (history : HomogeneousFluidHistory) (time : Real) : Real :=
  history.radius time * deriv history.density time +
    3 * history.rate time * (history.density time + history.pressure time)

def ConstraintAt (history : HomogeneousFluidHistory) (time : Real) : Prop :=
  history.constraintResidual time = 0

def PressureEquationAt (history : HomogeneousFluidHistory) (time : Real) : Prop :=
  history.pressureResidual time = 0

def EnergyConservationAt (history : HomogeneousFluidHistory) (time : Real) : Prop :=
  history.energyResidual time = 0

/-- A pointwise constraint alone cannot be differentiated as an identity. -/
def ConstraintHoldsNear (history : HomogeneousFluidHistory) (time : Real) : Prop :=
  ∀ᶠ nearby in 𝓝 time, history.ConstraintAt nearby

def NonvacuousHomogeneousFluidEvolutionAt
    (history : HomogeneousFluidHistory) (time : Real) : Prop :=
  history.PhysicalConstants ∧ history.RegularAt time ∧
    history.ConstraintAt time ∧ history.PressureEquationAt time ∧
      history.EnergyConservationAt time

theorem constraint_near_implies_constraint
    (history : HomogeneousFluidHistory) (time : Real)
    (near : history.ConstraintHoldsNear time) : history.ConstraintAt time :=
  near.self_of_nhds

theorem constraint_on_open_domain_holds_near
    (history : HomogeneousFluidHistory) (domain : Set Real)
    (domainOpen : IsOpen domain)
    (constraint : ∀ time ∈ domain, history.ConstraintAt time)
    (time : Real) (inDomain : time ∈ domain) :
    history.ConstraintHoldsNear time := by
  filter_upwards [domainOpen.mem_nhds inDomain] with nearby nearbyInDomain
  exact constraint nearby nearbyInDomain

theorem constraint_residual_has_actual_derivative
    (history : HomogeneousFluidHistory) (time : Real)
    (regular : history.RegularAt time) :
    HasDerivAt history.constraintResidual
      (6 * history.rate time * history.acceleration time -
        history.coupling * deriv history.density time * history.radius time ^ 2 -
          2 * (history.cosmologicalTerm + history.coupling * history.density time) *
            history.radius time * history.rate time) time := by
  have radiusDerivative := regular.2.1.hasDerivAt
  have rateDerivative := regular.2.2.1.hasDerivAt
  have densityDerivative := regular.2.2.2.hasDerivAt
  have calculated :=
    ((rateDerivative.pow 2).const_mul 3 |>.add_const
      (3 * history.curvatureSpeed ^ 2)).sub
        (((densityDerivative.const_mul history.coupling).const_add
          history.cosmologicalTerm).mul (radiusDerivative.pow 2))
  convert calculated using 1
  dsimp [constraintResidual, rate, acceleration]
  ring

/-- Differentiating the constraint gives `3 R' * pressureResidual =
kappa R^2 * energyResidual`. The factor `R'` is retained, not cancelled
silently at a turning point or on a static branch. -/
theorem differentiated_constraint_retains_rate_factor
    (history : HomogeneousFluidHistory) (time : Real)
    (regular : history.RegularAt time)
    (near : history.ConstraintHoldsNear time) :
    3 * history.rate time * history.pressureResidual time =
      history.coupling * history.radius time ^ 2 * history.energyResidual time := by
  have derivativeZero : HasDerivAt history.constraintResidual 0 time :=
    (hasDerivAt_const time (0 : Real)).congr_of_eventuallyEq near
  have differentiated :=
    (history.constraint_residual_has_actual_derivative time regular).unique
      derivativeZero
  have constraint := history.constraint_near_implies_constraint time near
  dsimp [ConstraintAt, constraintResidual] at constraint
  dsimp [pressureResidual, energyResidual]
  linear_combination history.radius time * differentiated +
    history.rate time * constraint

theorem field_equations_imply_energy_conservation
    (history : HomogeneousFluidHistory) (time : Real)
    (constants : history.PhysicalConstants)
    (regular : history.RegularAt time)
    (near : history.ConstraintHoldsNear time)
    (pressureEquation : history.PressureEquationAt time) :
    history.EnergyConservationAt time := by
  have balance := history.differentiated_constraint_retains_rate_factor time regular near
  rw [show history.pressureResidual time = 0 from pressureEquation, mul_zero] at balance
  exact (mul_eq_zero.mp balance.symm).resolve_left
    (mul_ne_zero (ne_of_gt constants.2) (pow_ne_zero 2 (ne_of_gt regular.1)))

theorem constraint_and_conservation_leave_turning_point_alternative
    (history : HomogeneousFluidHistory) (time : Real)
    (regular : history.RegularAt time)
    (near : history.ConstraintHoldsNear time)
    (conservation : history.EnergyConservationAt time) :
    history.rate time = 0 ∨ history.PressureEquationAt time := by
  have balance := history.differentiated_constraint_retains_rate_factor time regular near
  rw [show history.energyResidual time = 0 from conservation, mul_zero] at balance
  rcases mul_eq_zero.mp balance with rateZero | pressureZero
  · exact Or.inl ((mul_eq_zero.mp rateZero).resolve_left (by norm_num))
  · exact Or.inr pressureZero

theorem moving_constraint_and_conservation_imply_pressure_equation
    (history : HomogeneousFluidHistory) (time : Real)
    (regular : history.RegularAt time)
    (near : history.ConstraintHoldsNear time)
    (conservation : history.EnergyConservationAt time)
    (moving : history.rate time ≠ 0) :
    history.PressureEquationAt time :=
  (history.constraint_and_conservation_leave_turning_point_alternative
    time regular near conservation).resolve_left moving

theorem field_equations_realize_nonvacuous_fluid_evolution
    (history : HomogeneousFluidHistory) (time : Real)
    (constants : history.PhysicalConstants)
    (regular : history.RegularAt time)
    (near : history.ConstraintHoldsNear time)
    (pressureEquation : history.PressureEquationAt time) :
    history.NonvacuousHomogeneousFluidEvolutionAt time :=
  ⟨constants, regular, history.constraint_near_implies_constraint time near,
    pressureEquation,
    history.field_equations_imply_energy_conservation time constants regular near
      pressureEquation⟩

theorem moving_constraint_and_conservation_realize_nonvacuous_fluid_evolution
    (history : HomogeneousFluidHistory) (time : Real)
    (constants : history.PhysicalConstants)
    (regular : history.RegularAt time)
    (near : history.ConstraintHoldsNear time)
    (conservation : history.EnergyConservationAt time)
    (moving : history.rate time ≠ 0) :
    history.NonvacuousHomogeneousFluidEvolutionAt time :=
  ⟨constants, regular, history.constraint_near_implies_constraint time near,
    history.moving_constraint_and_conservation_imply_pressure_equation
      time regular near conservation moving, conservation⟩

end

end HomogeneousFluidHistory

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.Dynamics
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uCosmos uGeometry uMatter uTime uRadius uRegime uTheory uWorld uDerivation

/--
The selected cosmological data constrained by a homogeneous-expansion route.
This proof-free type contains neither an evolution relation nor an expanding
history, so naming a value does not establish or explain expansion.
-/
structure HomogeneousExpansionStructuralConstraint
    (Cosmos : Type uCosmos)
    (Geometry : Type uGeometry)
    (Matter : Type uMatter)
    (Time : Type uTime)
    (Radius : Type uRadius)
    (Regime : Type uRegime) where
  cosmos : Cosmos
  geometry : Geometry
  matter : Matter
  earlierTime : Time
  laterTime : Time
  earlierRadius : Radius
  laterRadius : Radius
  regime : Regime

/--
The selected nonstationary increasing radius history together with its
physical interpretation as homogeneous expansion. The distinct type keeps
the explanandum separate from the structural constraint used to derive it.
-/
structure SelectedHomogeneousExpansionPhenomenon
    (Cosmos : Type uCosmos)
    (Geometry : Type uGeometry)
    (Matter : Type uMatter)
    (Time : Type uTime)
    (Radius : Type uRadius)
    (Regime : Type uRegime) where
  cosmos : Cosmos
  geometry : Geometry
  matter : Matter
  earlierTime : Time
  laterTime : Time
  earlierRadius : Radius
  laterRadius : Radius
  regime : Regime

/--
Proof-free data selected from one homogeneous-expansion calculation. Besides
the eight physical indices, the model retains exactly the proposition-valued
relations used by the shared route.
-/
structure HomogeneousCosmicExpansionModel
    (Cosmos : Type uCosmos)
    (Geometry : Type uGeometry)
    (Matter : Type uMatter)
    (Time : Type uTime)
    (Radius : Type uRadius)
    (Regime : Type uRegime) where
  cosmos : Cosmos
  geometry : Geometry
  matter : Matter
  earlierTime : Time
  laterTime : Time
  earlierRadius : Radius
  laterRadius : Radius
  regime : Regime
  homogeneousSpatialGeometryAt :
    Geometry → Cosmos → Regime → Prop
  uniformMatterDistributionAt :
    Matter → Cosmos → Regime → Prop
  relativisticFieldEquationsApplicableAt :
    Geometry → Matter → Cosmos → Regime → Prop
  radiusRepresentsSpatialScaleAt :
    Radius → Geometry → Cosmos → Time → Regime → Prop
  earlierThan : Time → Time → Prop
  radiusEvolutionRelationObtainedAt :
    Geometry → Matter → Cosmos → Regime → Prop
  selectedRadiusHistoryRealizesNonstationarySolutionAt :
    Geometry → Matter → Cosmos → Radius → Time → Radius → Time →
      Regime → Prop
  radiusIncreasesBetweenAt :
    Cosmos → Radius → Time → Radius → Time → Regime → Prop
  homogeneousCosmicExpansionAt :
    Cosmos → Radius → Time → Radius → Time → Regime → Prop

/--
Proof-free source constraint for one paper-local homogeneous-expansion
derivation. It retains the exact selected physical model, a typed derivation
token, and the proposition-valued interpretation of that token, but neither a
proof that the derivation obtains nor an expansion output.
-/
structure HomogeneousCosmicExpansionSourceConstraint
    (Cosmos : Type uCosmos)
    (Geometry : Type uGeometry)
    (Matter : Type uMatter)
    (Time : Type uTime)
    (Radius : Type uRadius)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    HomogeneousCosmicExpansionModel
      Cosmos Geometry Matter Time Radius Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

structure HomogeneousCosmicExpansionTheory
    (Theory : Type uTheory)
    (Cosmos : Type uCosmos)
    (Geometry : Type uGeometry)
    (Matter : Type uMatter)
    (Time : Type uTime)
    (Radius : Type uRadius)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    HomogeneousCosmicExpansionModel
      Cosmos Geometry Matter Time Radius Regime

structure HomogeneousCosmicExpansionWorld
    (World : Type uWorld)
    (Cosmos : Type uCosmos)
    (Geometry : Type uGeometry)
    (Matter : Type uMatter)
    (Time : Type uTime)
    (Radius : Type uRadius)
    (Regime : Type uRegime) where
  world : World
  model :
    HomogeneousCosmicExpansionModel
      Cosmos Geometry Matter Time Radius Regime

inductive HomogeneousCosmicExpansionClaim where
  | selectedHomogeneousCosmicExpansionSemantics
  | homogeneousSpatialGeometry
  | uniformMatterDistribution
  | relativisticFieldEquationsApplicable
  | earlierRadiusRepresentsSpatialScale
  | laterRadiusRepresentsSpatialScale
  | orderedTimes
  | homogeneousExpansionSetup
  | radiusEvolutionCalculation
  | increasingBranchCalculation
  | expansionInterpretation
  | radiusEvolutionRelation
  | selectedNonstationaryRadiusHistory
  | increasingRadius
  | homogeneousCosmicExpansion
  | nonvacuousHomogeneousCosmicExpansion
  | routeApplicable
  | establishedHomogeneousCosmicExpansion
deriving DecidableEq, Repr

structure HomogeneousCosmicExpansionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Cosmos : Type uCosmos)
    (Geometry : Type uGeometry)
    (Matter : Type uMatter)
    (Time : Type uTime)
    (Radius : Type uRadius)
    (Regime : Type uRegime) where
  theoryUsesHomogeneousExpansionModel :
    Theory →
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime →
      Prop
  homogeneousExpansionModelRepresentsWorld :
    HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime →
      World → Prop
  theoryClaim :
    Theory →
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime →
      HomogeneousCosmicExpansionClaim → Prop
  physicalClaim :
    World →
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime →
      HomogeneousCosmicExpansionClaim → Prop

/--
Shared proposition-valued vocabulary for a homogeneous expansion route. Each
paper supplies the physical content of every predicate and every calculation
bridge.
-/
structure HomogeneousCosmicExpansionContext
    (Cosmos : Type uCosmos)
    (Geometry : Type uGeometry)
    (Matter : Type uMatter)
    (Time : Type uTime)
    (Radius : Type uRadius)
    (Regime : Type uRegime) where
  selectedCosmos : Cosmos
  selectedGeometry : Geometry
  selectedMatter : Matter
  selectedEarlierTime : Time
  selectedLaterTime : Time
  selectedEarlierRadius : Radius
  selectedLaterRadius : Radius
  selectedRegime : Regime
  homogeneousSpatialGeometryAt :
    Geometry → Cosmos → Regime → Prop
  uniformMatterDistributionAt :
    Matter → Cosmos → Regime → Prop
  relativisticFieldEquationsApplicableAt :
    Geometry → Matter → Cosmos → Regime → Prop
  radiusRepresentsSpatialScaleAt :
    Radius → Geometry → Cosmos → Time → Regime → Prop
  earlierThan : Time → Time → Prop
  radiusEvolutionRelationObtainedAt :
    Geometry → Matter → Cosmos → Regime → Prop
  selectedRadiusHistoryRealizesNonstationarySolutionAt :
    Geometry → Matter → Cosmos → Radius → Time → Radius → Time →
      Regime → Prop
  radiusIncreasesBetweenAt :
    Cosmos → Radius → Time → Radius → Time → Regime → Prop
  homogeneousCosmicExpansionAt :
    Cosmos → Radius → Time → Radius → Time → Regime → Prop

namespace HomogeneousCosmicExpansionModel

variable
  {Cosmos : Type uCosmos}
  {Geometry : Type uGeometry}
  {Matter : Type uMatter}
  {Time : Type uTime}
  {Radius : Type uRadius}
  {Regime : Type uRegime}

def selectedHomogeneousExpansionStructuralConstraint
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) :
    HomogeneousExpansionStructuralConstraint
      Cosmos Geometry Matter Time Radius Regime where
  cosmos := model.cosmos
  geometry := model.geometry
  matter := model.matter
  earlierTime := model.earlierTime
  laterTime := model.laterTime
  earlierRadius := model.earlierRadius
  laterRadius := model.laterRadius
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedHomogeneousCosmicExpansionSourceConstraint
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    HomogeneousCosmicExpansionSourceConstraint
      Cosmos Geometry Matter Time Radius Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedHomogeneousExpansionPhenomenon
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) :
    SelectedHomogeneousExpansionPhenomenon
      Cosmos Geometry Matter Time Radius Regime where
  cosmos := model.cosmos
  geometry := model.geometry
  matter := model.matter
  earlierTime := model.earlierTime
  laterTime := model.laterTime
  earlierRadius := model.earlierRadius
  laterRadius := model.laterRadius
  regime := model.regime

/--
The output explained by the shared route, separated from the setup and
calculation contracts that establish it.
-/
def SelectedHomogeneousExpansionPhenomenonAt
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.selectedRadiusHistoryRealizesNonstationarySolutionAt
      model.geometry model.matter model.cosmos
        model.earlierRadius model.earlierTime
          model.laterRadius model.laterTime model.regime ∧
    model.radiusIncreasesBetweenAt
        model.cosmos model.earlierRadius model.earlierTime
          model.laterRadius model.laterTime model.regime ∧
      model.homogeneousCosmicExpansionAt
        model.cosmos model.earlierRadius model.earlierTime
          model.laterRadius model.laterTime model.regime

def HomogeneousExpansionSetup
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.homogeneousSpatialGeometryAt
      model.geometry model.cosmos model.regime ∧
    model.uniformMatterDistributionAt
        model.matter model.cosmos model.regime ∧
      model.relativisticFieldEquationsApplicableAt
          model.geometry model.matter model.cosmos model.regime ∧
        model.radiusRepresentsSpatialScaleAt
            model.earlierRadius model.geometry model.cosmos
              model.earlierTime model.regime ∧
          model.radiusRepresentsSpatialScaleAt
              model.laterRadius model.geometry model.cosmos
                model.laterTime model.regime ∧
            model.earlierThan model.earlierTime model.laterTime

def RadiusEvolutionCalculation
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.HomogeneousExpansionSetup →
    model.radiusEvolutionRelationObtainedAt
      model.geometry model.matter model.cosmos model.regime

def IncreasingBranchCalculation
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.HomogeneousExpansionSetup →
    model.radiusEvolutionRelationObtainedAt
        model.geometry model.matter model.cosmos model.regime →
      model.selectedRadiusHistoryRealizesNonstationarySolutionAt
          model.geometry model.matter model.cosmos
            model.earlierRadius model.earlierTime
              model.laterRadius model.laterTime model.regime ∧
        model.radiusIncreasesBetweenAt
          model.cosmos model.earlierRadius model.earlierTime
            model.laterRadius model.laterTime model.regime

def ExpansionInterpretation
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.HomogeneousExpansionSetup →
    model.selectedRadiusHistoryRealizesNonstationarySolutionAt
        model.geometry model.matter model.cosmos
          model.earlierRadius model.earlierTime
            model.laterRadius model.laterTime model.regime →
      model.radiusIncreasesBetweenAt
          model.cosmos model.earlierRadius model.earlierTime
            model.laterRadius model.laterTime model.regime →
        model.homogeneousCosmicExpansionAt
          model.cosmos model.earlierRadius model.earlierTime
            model.laterRadius model.laterTime model.regime

def TechnicalRouteApplicable
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.HomogeneousExpansionSetup ∧
    model.RadiusEvolutionCalculation ∧
      model.IncreasingBranchCalculation ∧
        model.ExpansionInterpretation

/--
The physical stopping point of the shared route, stated directly on one
model. Unlike the calculation contracts, this proposition cannot hold merely
because the homogeneous setup is false.
-/
def NonvacuousHomogeneousCosmicExpansionAt
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.HomogeneousExpansionSetup ∧
    model.radiusEvolutionRelationObtainedAt
        model.geometry model.matter model.cosmos model.regime ∧
      model.selectedRadiusHistoryRealizesNonstationarySolutionAt
          model.geometry model.matter model.cosmos
            model.earlierRadius model.earlierTime
              model.laterRadius model.laterTime model.regime ∧
        model.radiusIncreasesBetweenAt
            model.cosmos model.earlierRadius model.earlierTime
              model.laterRadius model.laterTime model.regime ∧
          model.homogeneousCosmicExpansionAt
            model.cosmos model.earlierRadius model.earlierTime
              model.laterRadius model.laterTime model.regime

/--
The selected field-equation history as a neutral dynamics on spatial radii.
The evolution parameter is the ordered pair of physical endpoint times.  The
relation requires the radius-evolution equation, endpoint ordering, and one
solution history through those endpoints; it does not require radius increase
or interpret the history as cosmic expansion.
-/
def toRadiusHistoryDynamics
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) :
    Dynamics Radius (Time × Time) where
  evolves interval initial final :=
    model.radiusEvolutionRelationObtainedAt
        model.geometry model.matter model.cosmos model.regime ∧
      model.earlierThan interval.1 interval.2 ∧
        model.selectedRadiusHistoryRealizesNonstationarySolutionAt
          model.geometry model.matter model.cosmos
            initial interval.1 final interval.2 model.regime

/-- A completed expansion contains an actual forward radius evolution. -/
theorem nonvacuous_expansion_exhibits_selected_forward_radius_evolution
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime)
    (expansion : model.NonvacuousHomogeneousCosmicExpansionAt) :
    model.toRadiusHistoryDynamics.HasForwardEvolutionAt
      (model.earlierTime, model.laterTime) model.earlierRadius :=
  ⟨model.laterRadius, expansion.2.1,
    expansion.1.2.2.2.2.2, expansion.2.2.1⟩

end HomogeneousCosmicExpansionModel

namespace HomogeneousCosmicExpansionContext

variable
  {Cosmos : Type uCosmos}
  {Geometry : Type uGeometry}
  {Matter : Type uMatter}
  {Time : Type uTime}
  {Radius : Type uRadius}
  {Regime : Type uRegime}
  (context :
    HomogeneousCosmicExpansionContext
      Cosmos Geometry Matter Time Radius Regime)

def modelAt
    (cosmos : Cosmos)
    (geometry : Geometry)
    (matter : Matter)
    (earlierTime laterTime : Time)
    (earlierRadius laterRadius : Radius)
    (regime : Regime) :
    HomogeneousCosmicExpansionModel
      Cosmos Geometry Matter Time Radius Regime :=
  {
    cosmos := cosmos
    geometry := geometry
    matter := matter
    earlierTime := earlierTime
    laterTime := laterTime
    earlierRadius := earlierRadius
    laterRadius := laterRadius
    regime := regime
    homogeneousSpatialGeometryAt := context.homogeneousSpatialGeometryAt
    uniformMatterDistributionAt := context.uniformMatterDistributionAt
    relativisticFieldEquationsApplicableAt :=
      context.relativisticFieldEquationsApplicableAt
    radiusRepresentsSpatialScaleAt :=
      context.radiusRepresentsSpatialScaleAt
    earlierThan := context.earlierThan
    radiusEvolutionRelationObtainedAt :=
      context.radiusEvolutionRelationObtainedAt
    selectedRadiusHistoryRealizesNonstationarySolutionAt :=
      context.selectedRadiusHistoryRealizesNonstationarySolutionAt
    radiusIncreasesBetweenAt := context.radiusIncreasesBetweenAt
    homogeneousCosmicExpansionAt := context.homogeneousCosmicExpansionAt
  }

/--
The unique cosmological model fixed by the context's eight selected physical
values and nine proposition-valued relation families.
-/
def selectedModel :
    HomogeneousCosmicExpansionModel
      Cosmos Geometry Matter Time Radius Regime :=
  context.modelAt
    context.selectedCosmos context.selectedGeometry context.selectedMatter
      context.selectedEarlierTime context.selectedLaterTime
        context.selectedEarlierRadius context.selectedLaterRadius
          context.selectedRegime

/--
Exact homogeneous-expansion semantics requires the supplied model to equal
the context-selected model, rather than a model reconstructed from its own
indices.
-/
def SelectedHomogeneousCosmicExpansionSemanticsAt
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model = context.selectedModel

/--
The exactly selected cosmological model together with the homogeneous,
relativistic, spatial-scale, and time-ordering premises needed before any
radius-evolution or branch-selection calculation is used.
-/
def SelectedHomogeneousCosmicExpansionSetupAt
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  context.SelectedHomogeneousCosmicExpansionSemanticsAt model ∧
    model.HomogeneousExpansionSetup

def HomogeneousExpansionSetupAt
    (_context :
      HomogeneousCosmicExpansionContext
        Cosmos Geometry Matter Time Radius Regime)
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.HomogeneousExpansionSetup

/--
The paper-local reduction of the relativistic field equations to a
radius-evolution relation. The setup does not perform this calculation.
-/
def RadiusEvolutionCalculationAt
    (_context :
      HomogeneousCosmicExpansionContext
        Cosmos Geometry Matter Time Radius Regime)
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.RadiusEvolutionCalculation

/--
The paper-local selection of a nonstationary increasing solution. An evolution
relation alone can also allow static, contracting, bouncing, or periodic
branches.
-/
def IncreasingBranchCalculationAt
    (_context :
      HomogeneousCosmicExpansionContext
        Cosmos Geometry Matter Time Radius Regime)
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.IncreasingBranchCalculation

/--
The paper-local physical interpretation of the selected radius change.
Monotonic change of a coordinate or auxiliary parameter is not expansion
without this bridge.
-/
def ExpansionInterpretationAt
    (_context :
      HomogeneousCosmicExpansionContext
        Cosmos Geometry Matter Time Radius Regime)
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  model.ExpansionInterpretation

def HomogeneousCosmicExpansionRouteApplicableAt
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  context.SelectedHomogeneousCosmicExpansionSemanticsAt model ∧
    model.TechnicalRouteApplicable

/-!
This structural projection is deliberately route-bounded. Satisfaction
requires the exact context-selected model, homogeneous relativistic setup,
field-equation reduction, increasing-branch selection, and physical expansion
interpretation. The constraint stores no evolution or expansion output, and
the result is not a causal explanation of why expansion occurs.
-/
def toStructuralExplanationContext
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) :
    StructuralExplanationContext
      (HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime)
      (HomogeneousExpansionStructuralConstraint
        Cosmos Geometry Matter Time Radius Regime)
      (SelectedHomogeneousExpansionPhenomenon
        Cosmos Geometry Matter Time Radius Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedHomogeneousExpansionStructuralConstraint ∧
        regime = model.regime ∧
          context.HomogeneousCosmicExpansionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedHomogeneousExpansionPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedHomogeneousExpansionPhenomenonAt

/-!
The source-sensitive projection additionally requires one realized typed
paper derivation. The physical route and expansion phenomenon remain exactly
those of the ordinary homogeneous-expansion projection.
-/
def toSourceStructuralExplanationContext
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime)
      (HomogeneousCosmicExpansionSourceConstraint
        Cosmos Geometry Matter Time Radius Regime Derivation)
      (SelectedHomogeneousExpansionPhenomenon
        Cosmos Geometry Matter Time Radius Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedHomogeneousCosmicExpansionSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedHomogeneousExpansionStructuralConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The complete source-ordered route structurally explains the selected
homogeneous expansion phenomenon. It does not assert a physical cause,
deterministic evolution, or uniqueness of the selected branch.
-/
def RouteStructuralHomogeneousExpansionExplanationAt
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedHomogeneousExpansionPhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def SourceStructuralHomogeneousExpansionExplanationAt
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedHomogeneousExpansionPhenomenon model.regime

def EstablishedHomogeneousCosmicExpansionAt
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  context.SelectedHomogeneousCosmicExpansionSemanticsAt model ∧
    model.NonvacuousHomogeneousCosmicExpansionAt

def ClaimHoldsAt
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime)
    (claim : HomogeneousCosmicExpansionClaim) : Prop :=
  match claim with
  | .selectedHomogeneousCosmicExpansionSemantics =>
      context.SelectedHomogeneousCosmicExpansionSemanticsAt model
  | .homogeneousSpatialGeometry =>
      model.homogeneousSpatialGeometryAt
        model.geometry model.cosmos model.regime
  | .uniformMatterDistribution =>
      model.uniformMatterDistributionAt
        model.matter model.cosmos model.regime
  | .relativisticFieldEquationsApplicable =>
      model.relativisticFieldEquationsApplicableAt
        model.geometry model.matter model.cosmos model.regime
  | .earlierRadiusRepresentsSpatialScale =>
      model.radiusRepresentsSpatialScaleAt
        model.earlierRadius model.geometry model.cosmos
          model.earlierTime model.regime
  | .laterRadiusRepresentsSpatialScale =>
      model.radiusRepresentsSpatialScaleAt
        model.laterRadius model.geometry model.cosmos
          model.laterTime model.regime
  | .orderedTimes =>
      model.earlierThan model.earlierTime model.laterTime
  | .homogeneousExpansionSetup =>
      context.HomogeneousExpansionSetupAt model
  | .radiusEvolutionCalculation =>
      context.RadiusEvolutionCalculationAt model
  | .increasingBranchCalculation =>
      context.IncreasingBranchCalculationAt model
  | .expansionInterpretation =>
      context.ExpansionInterpretationAt model
  | .radiusEvolutionRelation =>
      model.radiusEvolutionRelationObtainedAt
        model.geometry model.matter model.cosmos model.regime
  | .selectedNonstationaryRadiusHistory =>
      model.selectedRadiusHistoryRealizesNonstationarySolutionAt
        model.geometry model.matter model.cosmos
          model.earlierRadius model.earlierTime
            model.laterRadius model.laterTime model.regime
  | .increasingRadius =>
      model.radiusIncreasesBetweenAt
        model.cosmos model.earlierRadius model.earlierTime
          model.laterRadius model.laterTime model.regime
  | .homogeneousCosmicExpansion =>
      model.homogeneousCosmicExpansionAt
        model.cosmos model.earlierRadius model.earlierTime
          model.laterRadius model.laterTime model.regime
  | .nonvacuousHomogeneousCosmicExpansion =>
      model.NonvacuousHomogeneousCosmicExpansionAt
  | .routeApplicable =>
      context.HomogeneousCosmicExpansionRouteApplicableAt model
  | .establishedHomogeneousCosmicExpansion =>
      context.EstablishedHomogeneousCosmicExpansionAt model

def expansionTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) :
    HomogeneousCosmicExpansionTheory
      Theory Cosmos Geometry Matter Time Radius Regime :=
  ⟨theory, model⟩

def expansionWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) :
    HomogeneousCosmicExpansionWorld
      World Cosmos Geometry Matter Time Radius Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HomogeneousCosmicExpansionInterpretation
        Theory World Cosmos Geometry Matter Time Radius Regime) :
    TheoryModelContext
      (HomogeneousCosmicExpansionWorld
        World Cosmos Geometry Matter Time Radius Regime)
      (HomogeneousCosmicExpansionTheory
        Theory Cosmos Geometry Matter Time Radius Regime)
      (HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime)
      HomogeneousCosmicExpansionClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedHomogeneousCosmicExpansionSetupAt model ∧
        interpretation.theoryUsesHomogeneousExpansionModel
          theory.theory model
  represents model world _ :=
    world.model = model ∧
      context.SelectedHomogeneousCosmicExpansionSetupAt model ∧
        interpretation.homogeneousExpansionModelRepresentsWorld
          model world.world
  modelEntails model claim _ :=
    context.SelectedHomogeneousCosmicExpansionSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesHomogeneousExpansionModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.homogeneousExpansionModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HomogeneousCosmicExpansionInterpretation
        Theory World Cosmos Geometry Matter Time Radius Regime)
    (theory : Theory)
    (world : World)
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (expansionTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (expansionWorldAt world model) ())

def TheoryModelGroundedHomogeneousCosmicExpansionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HomogeneousCosmicExpansionInterpretation
        Theory World Cosmos Geometry Matter Time Radius Regime)
    (theory : Theory)
    (world : World)
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) : Prop :=
  context.EstablishedHomogeneousCosmicExpansionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculations_and_interpretation_make_route_applicable
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (selected :
      context.SelectedHomogeneousCosmicExpansionSemanticsAt model)
    (setup : context.HomogeneousExpansionSetupAt model)
    (evolution : context.RadiusEvolutionCalculationAt model)
    (branch : context.IncreasingBranchCalculationAt model)
    (interpretation : context.ExpansionInterpretationAt model) :
    context.HomogeneousCosmicExpansionRouteApplicableAt model :=
  ⟨selected, setup, evolution, branch, interpretation⟩

/--
The source-ordered calculation route produces the selected nonstationary,
increasing, physically interpreted expansion phenomenon directly. The proof
does not consume the output-led established-expansion endpoint.
-/
theorem applicable_route_establishes_selected_homogeneous_expansion_phenomenon
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (applicable :
      context.HomogeneousCosmicExpansionRouteApplicableAt model) :
    model.SelectedHomogeneousExpansionPhenomenonAt := by
  rcases applicable with
    ⟨_selected, setup, evolutionCalculation, branchCalculation,
      interpretation⟩
  have evolution := evolutionCalculation setup
  have branch := branchCalculation setup evolution
  exact ⟨branch.1, branch.2, interpretation setup branch.1 branch.2⟩

/--
The selected homogeneous-expansion constraint necessitates the physical
phenomenon by executing the retained calculation route in source order.
-/
theorem selected_homogeneous_expansion_constraint_necessitates_phenomenon
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime) :
    ∀ candidate,
      (context.toStructuralExplanationContext model).satisfies candidate
          model.selectedHomogeneousExpansionStructuralConstraint model.regime →
        (context.toStructuralExplanationContext model).phenomenonObtains
          candidate model.selectedHomogeneousExpansionPhenomenon model.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
  exact
    ⟨rfl, rfl, rfl,
      context
        |>.applicable_route_establishes_selected_homogeneous_expansion_phenomenon
          candidateRoute⟩

/--
The exact homogeneous relativistic route is a satisfied structural constraint
that necessitates the selected expansion phenomenon.
-/
theorem applicable_route_realizes_structural_homogeneous_expansion_explanation
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (applicable :
      context.HomogeneousCosmicExpansionRouteApplicableAt model) :
    context.RouteStructuralHomogeneousExpansionExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedHomogeneousExpansionStructuralConstraint
        model.selectedHomogeneousExpansionPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · exact
      context.selected_homogeneous_expansion_constraint_necessitates_phenomenon
        model

/--
A realized paper derivation and the raw applicable route explain the selected
homogeneous expansion without consuming an established or nonvacuous endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_homogeneous_expansion_explanation
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.HomogeneousCosmicExpansionRouteApplicableAt model) :
    context.SourceStructuralHomogeneousExpansionExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedHomogeneousCosmicExpansionSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedHomogeneousExpansionPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfied
    exact
      context
        |>.selected_homogeneous_expansion_constraint_necessitates_phenomenon
          model candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_homogeneous_expansion_explanation_exposes_derivation
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralHomogeneousExpansionExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary homogeneous-
expansion explanation.
-/
theorem
    source_structural_homogeneous_expansion_explanation_entails_ordinary_explanation
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralHomogeneousExpansionExplanationAt model
        sourceDerivation derivationObtains) :
    context.RouteStructuralHomogeneousExpansionExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_homogeneous_expansion_explanation
      ordinarySatisfies.2.2.2

/-- Structural explanation entails the exact selected expansion output. -/
theorem structural_homogeneous_expansion_explanation_entails_phenomenon
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (explanation :
      context.RouteStructuralHomogeneousExpansionExplanationAt model) :
    model.SelectedHomogeneousExpansionPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedHomogeneousExpansionPhenomenon model.regime explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails the selected expansion output. -/
theorem source_structural_homogeneous_expansion_explanation_entails_phenomenon
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralHomogeneousExpansionExplanationAt model
        sourceDerivation derivationObtains) :
    model.SelectedHomogeneousExpansionPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedHomogeneousExpansionPhenomenon model.regime
        explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_homogeneous_cosmic_expansion
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (applicable :
      context.HomogeneousCosmicExpansionRouteApplicableAt model) :
    context.EstablishedHomogeneousCosmicExpansionAt model := by
  rcases applicable with
    ⟨selected, setup, evolutionCalculation, branchCalculation,
      interpretation⟩
  have evolution := evolutionCalculation setup
  have branch := branchCalculation setup evolution
  have expansion := interpretation setup branch.1 branch.2
  exact
    ⟨selected, setup, evolution, branch.1, branch.2, expansion⟩

theorem established_expansion_iff_selected_nonvacuous
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime} :
    context.EstablishedHomogeneousCosmicExpansionAt model ↔
      context.SelectedHomogeneousCosmicExpansionSemanticsAt model ∧
        model.NonvacuousHomogeneousCosmicExpansionAt :=
  Iff.rfl

theorem established_expansion_exposes_selected_cosmic_semantics
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (established :
      context.EstablishedHomogeneousCosmicExpansionAt model) :
    context.SelectedHomogeneousCosmicExpansionSemanticsAt model :=
  established.1

theorem established_expansion_exposes_complete_route
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (established :
      context.EstablishedHomogeneousCosmicExpansionAt model) :
    context.HomogeneousCosmicExpansionRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, evolution, selectedHistory, increase, expansion⟩
  exact
    ⟨selected, setup, (fun _ => evolution),
      (fun _ _ => ⟨selectedHistory, increase⟩),
      (fun _ _ _ => expansion)⟩

theorem established_expansion_exposes_evolution_and_branch
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (established :
      context.EstablishedHomogeneousCosmicExpansionAt model) :
    model.radiusEvolutionRelationObtainedAt
        model.geometry model.matter model.cosmos model.regime ∧
      model.selectedRadiusHistoryRealizesNonstationarySolutionAt
          model.geometry model.matter model.cosmos
            model.earlierRadius model.earlierTime
              model.laterRadius model.laterTime model.regime ∧
        model.radiusIncreasesBetweenAt
          model.cosmos model.earlierRadius model.earlierTime
            model.laterRadius model.laterTime model.regime :=
  ⟨established.2.2.1, established.2.2.2.1,
    established.2.2.2.2.1⟩

theorem established_expansion_exposes_physical_interpretation
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (established :
      context.EstablishedHomogeneousCosmicExpansionAt model) :
    model.homogeneousCosmicExpansionAt
      model.cosmos model.earlierRadius model.earlierTime
        model.laterRadius model.laterTime model.regime :=
  established.2.2.2.2.2

theorem established_expansion_exhibits_nonvacuous_homogeneous_cosmic_expansion
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (established :
      context.EstablishedHomogeneousCosmicExpansionAt model) :
    model.NonvacuousHomogeneousCosmicExpansionAt :=
  established.2

/--
The established technical result realizes one neutral forward evolution of
the represented spatial radius.  It makes no uniqueness or totality claim.
-/
theorem established_expansion_exhibits_selected_forward_radius_evolution
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (established :
      context.EstablishedHomogeneousCosmicExpansionAt model) :
    model.toRadiusHistoryDynamics.HasForwardEvolutionAt
      (model.earlierTime, model.laterTime) model.earlierRadius :=
  model.nonvacuous_expansion_exhibits_selected_forward_radius_evolution
    established.2

theorem established_expansion_realizes_every_shared_claim
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime)
    (established :
      context.EstablishedHomogeneousCosmicExpansionAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  have route := context.established_expansion_exposes_complete_route established
  cases claim with
  | selectedHomogeneousCosmicExpansionSemantics => exact established.1
  | homogeneousSpatialGeometry => exact established.2.1.1
  | uniformMatterDistribution => exact established.2.1.2.1
  | relativisticFieldEquationsApplicable =>
      exact established.2.1.2.2.1
  | earlierRadiusRepresentsSpatialScale =>
      exact established.2.1.2.2.2.1
  | laterRadiusRepresentsSpatialScale =>
      exact established.2.1.2.2.2.2.1
  | orderedTimes => exact established.2.1.2.2.2.2.2
  | homogeneousExpansionSetup => exact established.2.1
  | radiusEvolutionCalculation => exact route.2.2.1
  | increasingBranchCalculation => exact route.2.2.2.1
  | expansionInterpretation => exact route.2.2.2.2
  | radiusEvolutionRelation => exact established.2.2.1
  | selectedNonstationaryRadiusHistory => exact established.2.2.2.1
  | increasingRadius => exact established.2.2.2.2.1
  | homogeneousCosmicExpansion => exact established.2.2.2.2.2
  | nonvacuousHomogeneousCosmicExpansion =>
      exact context
        |>.established_expansion_exhibits_nonvacuous_homogeneous_cosmic_expansion
          established
  | routeApplicable => exact route
  | establishedHomogeneousCosmicExpansion => exact established

/--
An exact selected homogeneous relativistic setup can be connected to a
containing theory and represented world before any radius-evolution
calculation, branch selection, expansion interpretation, route, or expansion
conclusion is supplied.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HomogeneousCosmicExpansionInterpretation
        Theory World Cosmos Geometry Matter Time Radius Regime)
    (theory : Theory)
    (world : World)
    (model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime)
    (selectedSetup :
      context.SelectedHomogeneousCosmicExpansionSetupAt model)
    (theoryUses :
      interpretation.theoryUsesHomogeneousExpansionModel theory model)
    (represents :
      interpretation.homogeneousExpansionModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (expansionTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (expansionWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      HomogeneousCosmicExpansionInterpretation
        Theory World Cosmos Geometry Matter Time Radius Regime}
    {theory : Theory}
    {world : World}
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedHomogeneousCosmicExpansionSetupAt model :=
  grounding.1.1.2.1

theorem established_expansion_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      HomogeneousCosmicExpansionInterpretation
        Theory World Cosmos Geometry Matter Time Radius Regime)
    {theory : Theory}
    {world : World}
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (established :
      context.EstablishedHomogeneousCosmicExpansionAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedHomogeneousCosmicExpansionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_expansion_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      HomogeneousCosmicExpansionInterpretation
        Theory World Cosmos Geometry Matter Time Radius Regime}
    {theory : Theory}
    {world : World}
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (grounded :
      context.TheoryModelGroundedHomogeneousCosmicExpansionAt
        interpretation theory world model) :
    context.HomogeneousCosmicExpansionRouteApplicableAt model :=
  context.established_expansion_exposes_complete_route grounded.1

theorem grounded_expansion_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      HomogeneousCosmicExpansionInterpretation
        Theory World Cosmos Geometry Matter Time Radius Regime}
    {theory : Theory}
    {world : World}
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (grounded :
      context.TheoryModelGroundedHomogeneousCosmicExpansionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_expansion_transfers_every_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      HomogeneousCosmicExpansionInterpretation
        Theory World Cosmos Geometry Matter Time Radius Regime}
    {theory : Theory}
    {world : World}
    {model :
      HomogeneousCosmicExpansionModel
        Cosmos Geometry Matter Time Radius Regime}
    (grounded :
      context.TheoryModelGroundedHomogeneousCosmicExpansionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (expansionTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (expansionWorldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_expansion_realizes_every_shared_claim
        model grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (expansionTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (expansionWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def setupWithoutEvolution :
    HomogeneousCosmicExpansionContext
      Unit Unit Unit Unit Unit Unit where
  selectedCosmos := ()
  selectedGeometry := ()
  selectedMatter := ()
  selectedEarlierTime := ()
  selectedLaterTime := ()
  selectedEarlierRadius := ()
  selectedLaterRadius := ()
  selectedRegime := ()
  homogeneousSpatialGeometryAt := fun _ _ _ => True
  uniformMatterDistributionAt := fun _ _ _ => True
  relativisticFieldEquationsApplicableAt := fun _ _ _ _ => True
  radiusRepresentsSpatialScaleAt := fun _ _ _ _ _ => True
  earlierThan := fun _ _ => True
  radiusEvolutionRelationObtainedAt := fun _ _ _ _ => False
  selectedRadiusHistoryRealizesNonstationarySolutionAt :=
    fun _ _ _ _ _ _ _ _ => False
  radiusIncreasesBetweenAt := fun _ _ _ _ _ _ => False
  homogeneousCosmicExpansionAt := fun _ _ _ _ _ _ => False

theorem a_homogeneous_relativistic_setup_does_not_supply_radius_evolution :
    let model := setupWithoutEvolution.selectedModel
    setupWithoutEvolution.HomogeneousExpansionSetupAt model ∧
      ¬setupWithoutEvolution.RadiusEvolutionCalculationAt model := by
  dsimp
  constructor
  · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro calculation
    exact calculation
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

def evolutionAndIncreaseWithoutSelectedHistory :
    HomogeneousCosmicExpansionContext
      Unit Unit Unit Unit Unit Unit where
  selectedCosmos := ()
  selectedGeometry := ()
  selectedMatter := ()
  selectedEarlierTime := ()
  selectedLaterTime := ()
  selectedEarlierRadius := ()
  selectedLaterRadius := ()
  selectedRegime := ()
  homogeneousSpatialGeometryAt := fun _ _ _ => True
  uniformMatterDistributionAt := fun _ _ _ => True
  relativisticFieldEquationsApplicableAt := fun _ _ _ _ => True
  radiusRepresentsSpatialScaleAt := fun _ _ _ _ _ => True
  earlierThan := fun _ _ => True
  radiusEvolutionRelationObtainedAt := fun _ _ _ _ => True
  selectedRadiusHistoryRealizesNonstationarySolutionAt :=
    fun _ _ _ _ _ _ _ _ => False
  radiusIncreasesBetweenAt := fun _ _ _ _ _ _ => True
  homogeneousCosmicExpansionAt := fun _ _ _ _ _ _ => True

theorem evolution_and_increasing_pair_do_not_place_selected_radii_on_solution :
    let model := evolutionAndIncreaseWithoutSelectedHistory.selectedModel
    evolutionAndIncreaseWithoutSelectedHistory.RadiusEvolutionCalculationAt
        model ∧
      model.radiusEvolutionRelationObtainedAt () () () () ∧
        model.radiusIncreasesBetweenAt () () () () () () ∧
          ¬model.selectedRadiusHistoryRealizesNonstationarySolutionAt
              () () () () () () () () ∧
            ¬(evolutionAndIncreaseWithoutSelectedHistory
              |>.HomogeneousCosmicExpansionRouteApplicableAt model) := by
  dsimp
  refine ⟨(fun _ => trivial), trivial, trivial, id, ?_⟩
  intro route
  have evolution := route.2.2.1 route.2.1
  exact (route.2.2.2.1 route.2.1 evolution).1

def increasingRadiusWithoutInterpretation :
    HomogeneousCosmicExpansionContext
      Unit Unit Unit Unit Unit Unit where
  selectedCosmos := ()
  selectedGeometry := ()
  selectedMatter := ()
  selectedEarlierTime := ()
  selectedLaterTime := ()
  selectedEarlierRadius := ()
  selectedLaterRadius := ()
  selectedRegime := ()
  homogeneousSpatialGeometryAt := fun _ _ _ => True
  uniformMatterDistributionAt := fun _ _ _ => True
  relativisticFieldEquationsApplicableAt := fun _ _ _ _ => True
  radiusRepresentsSpatialScaleAt := fun _ _ _ _ _ => True
  earlierThan := fun _ _ => True
  radiusEvolutionRelationObtainedAt := fun _ _ _ _ => True
  selectedRadiusHistoryRealizesNonstationarySolutionAt :=
    fun _ _ _ _ _ _ _ _ => True
  radiusIncreasesBetweenAt := fun _ _ _ _ _ _ => True
  homogeneousCosmicExpansionAt := fun _ _ _ _ _ _ => False

theorem an_increasing_radius_does_not_supply_the_expansion_interpretation :
    let model := increasingRadiusWithoutInterpretation.selectedModel
    increasingRadiusWithoutInterpretation.radiusIncreasesBetweenAt
        () () () () () () ∧
      ¬increasingRadiusWithoutInterpretation.ExpansionInterpretationAt
        model := by
  dsimp
  constructor
  · trivial
  · intro interpretation
    exact interpretation
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
      trivial trivial

def vacuousCalculationsWithoutSetup :
    HomogeneousCosmicExpansionContext
      Unit Unit Unit Unit Unit Unit where
  selectedCosmos := ()
  selectedGeometry := ()
  selectedMatter := ()
  selectedEarlierTime := ()
  selectedLaterTime := ()
  selectedEarlierRadius := ()
  selectedLaterRadius := ()
  selectedRegime := ()
  homogeneousSpatialGeometryAt := fun _ _ _ => False
  uniformMatterDistributionAt := fun _ _ _ => False
  relativisticFieldEquationsApplicableAt := fun _ _ _ _ => False
  radiusRepresentsSpatialScaleAt := fun _ _ _ _ _ => False
  earlierThan := fun _ _ => False
  radiusEvolutionRelationObtainedAt := fun _ _ _ _ => False
  selectedRadiusHistoryRealizesNonstationarySolutionAt :=
    fun _ _ _ _ _ _ _ _ => False
  radiusIncreasesBetweenAt := fun _ _ _ _ _ _ => False
  homogeneousCosmicExpansionAt := fun _ _ _ _ _ _ => False

theorem implication_valued_calculations_without_setup_are_not_applicable :
    let model := vacuousCalculationsWithoutSetup.selectedModel
    vacuousCalculationsWithoutSetup.RadiusEvolutionCalculationAt model ∧
      vacuousCalculationsWithoutSetup.IncreasingBranchCalculationAt model ∧
        vacuousCalculationsWithoutSetup.ExpansionInterpretationAt model ∧
          ¬(vacuousCalculationsWithoutSetup
            |>.HomogeneousCosmicExpansionRouteApplicableAt model) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro applicable
    exact applicable.2.1.1

theorem implication_valued_calculations_without_setup_do_not_exhibit_nonvacuous_expansion :
    let model := vacuousCalculationsWithoutSetup.selectedModel
    ¬model.NonvacuousHomogeneousCosmicExpansionAt := by
  dsimp [HomogeneousCosmicExpansionModel.NonvacuousHomogeneousCosmicExpansionAt,
    HomogeneousCosmicExpansionModel.HomogeneousExpansionSetup]
  intro nonvacuous
  exact nonvacuous.1.1

/--
Terminal history, increase, and expansion predicates can all be declared in a
model whose homogeneous relativistic setup is false. Such outputs obtain, but
they do not reconstruct the route that would structurally explain them.
-/
def expansionOutputsWithoutHomogeneousRelativisticRoute :
    HomogeneousCosmicExpansionContext
      Unit Unit Unit Unit Unit Unit :=
  { vacuousCalculationsWithoutSetup with
    selectedRadiusHistoryRealizesNonstationarySolutionAt :=
      fun _ _ _ _ _ _ _ _ => True
    radiusIncreasesBetweenAt := fun _ _ _ _ _ _ => True
    homogeneousCosmicExpansionAt := fun _ _ _ _ _ _ => True }

theorem
    expansion_outputs_without_homogeneous_relativistic_route_do_not_realize_structural_explanation :
    let model :=
      expansionOutputsWithoutHomogeneousRelativisticRoute.selectedModel
    (expansionOutputsWithoutHomogeneousRelativisticRoute
      |>.toStructuralExplanationContext model).phenomenonObtains model
        model.selectedHomogeneousExpansionPhenomenon model.regime ∧
      ¬(expansionOutputsWithoutHomogeneousRelativisticRoute
        |>.HomogeneousCosmicExpansionRouteApplicableAt model) ∧
        ¬(expansionOutputsWithoutHomogeneousRelativisticRoute
          |>.RouteStructuralHomogeneousExpansionExplanationAt model) := by
  let model :=
    expansionOutputsWithoutHomogeneousRelativisticRoute.selectedModel
  have phenomenon :
      (expansionOutputsWithoutHomogeneousRelativisticRoute
        |>.toStructuralExplanationContext model).phenomenonObtains model
          model.selectedHomogeneousExpansionPhenomenon model.regime := by
    exact ⟨rfl, rfl, rfl, trivial, trivial, trivial⟩
  have noRoute :
      ¬(expansionOutputsWithoutHomogeneousRelativisticRoute
        |>.HomogeneousCosmicExpansionRouteApplicableAt model) := by
    intro route
    exact route.2.1.1
  have noExplanation :
      ¬(expansionOutputsWithoutHomogeneousRelativisticRoute
        |>.RouteStructuralHomogeneousExpansionExplanationAt model) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

def completedExpansion :
    HomogeneousCosmicExpansionContext
      Unit Unit Unit Unit Unit Unit where
  selectedCosmos := ()
  selectedGeometry := ()
  selectedMatter := ()
  selectedEarlierTime := ()
  selectedLaterTime := ()
  selectedEarlierRadius := ()
  selectedLaterRadius := ()
  selectedRegime := ()
  homogeneousSpatialGeometryAt := fun _ _ _ => True
  uniformMatterDistributionAt := fun _ _ _ => True
  relativisticFieldEquationsApplicableAt := fun _ _ _ _ => True
  radiusRepresentsSpatialScaleAt := fun _ _ _ _ _ => True
  earlierThan := fun _ _ => True
  radiusEvolutionRelationObtainedAt := fun _ _ _ _ => True
  selectedRadiusHistoryRealizesNonstationarySolutionAt :=
    fun _ _ _ _ _ _ _ _ => True
  radiusIncreasesBetweenAt := fun _ _ _ _ _ _ => True
  homogeneousCosmicExpansionAt := fun _ _ _ _ _ _ => True

def completedExpansionRoute :
    let model := completedExpansion.selectedModel
    completedExpansion.HomogeneousCosmicExpansionRouteApplicableAt model := by
  dsimp
  exact
    ⟨rfl,
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
      (fun _ => trivial),
      (fun _ _ => ⟨trivial, trivial⟩),
      (fun _ _ _ => trivial)⟩

theorem completed_expansion_is_established :
    let model := completedExpansion.selectedModel
    completedExpansion.EstablishedHomogeneousCosmicExpansionAt model := by
  dsimp
  apply completedExpansion.applicable_route_establishes_homogeneous_cosmic_expansion
  exact completedExpansionRoute

theorem completed_expansion_exhibits_nonvacuous_homogeneous_cosmic_expansion :
    let model := completedExpansion.selectedModel
    model.NonvacuousHomogeneousCosmicExpansionAt := by
  exact completedExpansion
    |>.established_expansion_exhibits_nonvacuous_homogeneous_cosmic_expansion
      completed_expansion_is_established

/--
A completed expansion and its full shared route do not manufacture a
paper-local derivation. Thus output-equivalent Friedmann and Lemaitre routes
remain source-distinct.
-/
theorem
    completed_expansion_and_route_without_source_derivation_have_no_source_structural_explanation :
    let model := completedExpansion.selectedModel
    completedExpansion.EstablishedHomogeneousCosmicExpansionAt model ∧
      completedExpansion.HomogeneousCosmicExpansionRouteApplicableAt model ∧
        ((completedExpansion.toSourceStructuralExplanationContext
            model () (fun _ : Unit => False))
          |>.phenomenonObtains model
            model.selectedHomogeneousExpansionPhenomenon model.regime) ∧
          ¬(completedExpansion
            |>.SourceStructuralHomogeneousExpansionExplanationAt
              model () (fun _ : Unit => False)) := by
  let model := completedExpansion.selectedModel
  have outputs : model.SelectedHomogeneousExpansionPhenomenonAt :=
    completedExpansion
      |>.applicable_route_establishes_selected_homogeneous_expansion_phenomenon
        completedExpansionRoute
  have phenomenon :
      (completedExpansion.toSourceStructuralExplanationContext
          model () (fun _ : Unit => False))
        |>.phenomenonObtains model
          model.selectedHomogeneousExpansionPhenomenon model.regime :=
    ⟨rfl, rfl, rfl, outputs⟩
  refine
    ⟨completed_expansion_is_established, completedExpansionRoute,
      phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
An equation-backed ordered radius history is neutral dynamics even when no
increase or physical expansion interpretation is available.
-/
def forwardEvolutionWithoutExpansion :
    HomogeneousCosmicExpansionContext
      Bool Bool Bool Bool Bool Bool where
  selectedCosmos := false
  selectedGeometry := false
  selectedMatter := false
  selectedEarlierTime := false
  selectedLaterTime := true
  selectedEarlierRadius := false
  selectedLaterRadius := true
  selectedRegime := false
  homogeneousSpatialGeometryAt := fun _ _ _ => True
  uniformMatterDistributionAt := fun _ _ _ => True
  relativisticFieldEquationsApplicableAt := fun _ _ _ _ => True
  radiusRepresentsSpatialScaleAt := fun _ _ _ _ _ => True
  earlierThan := fun earlier later => earlier = false ∧ later = true
  radiusEvolutionRelationObtainedAt := fun _ _ _ _ => True
  selectedRadiusHistoryRealizesNonstationarySolutionAt :=
    fun _ _ _ initial initialTime final finalTime _ =>
      initial = false ∧ initialTime = false ∧
        final = true ∧ finalTime = true
  radiusIncreasesBetweenAt := fun _ _ _ _ _ _ => False
  homogeneousCosmicExpansionAt := fun _ _ _ _ _ _ => False

theorem selected_forward_radius_evolution_does_not_supply_increase_or_expansion :
    let model := forwardEvolutionWithoutExpansion.selectedModel
    model.toRadiusHistoryDynamics.HasForwardEvolutionAt
        (model.earlierTime, model.laterTime) model.earlierRadius ∧
      ¬model.radiusIncreasesBetweenAt
          model.cosmos model.earlierRadius model.earlierTime
            model.laterRadius model.laterTime model.regime ∧
        ¬model.homogeneousCosmicExpansionAt
            model.cosmos model.earlierRadius model.earlierTime
              model.laterRadius model.laterTime model.regime ∧
          ¬model.NonvacuousHomogeneousCosmicExpansionAt := by
  simp [forwardEvolutionWithoutExpansion,
    HomogeneousCosmicExpansionContext.selectedModel,
    HomogeneousCosmicExpansionContext.modelAt,
    HomogeneousCosmicExpansionModel.toRadiusHistoryDynamics,
    Dynamics.HasForwardEvolutionAt,
    HomogeneousCosmicExpansionModel.NonvacuousHomogeneousCosmicExpansionAt]

/--
One selected expanding solution can coexist with a second continuation from
the same represented radius and time interval.  The technical expansion route
therefore does not assert deterministic or well-posed cosmological dynamics.
-/
inductive BranchRadius where
  | initial
  | selectedLater
  | alternativeLater
deriving DecidableEq, Repr

def branchingExpansion :
    HomogeneousCosmicExpansionContext
      Bool Bool Bool Bool BranchRadius Bool where
  selectedCosmos := false
  selectedGeometry := false
  selectedMatter := false
  selectedEarlierTime := false
  selectedLaterTime := true
  selectedEarlierRadius := .initial
  selectedLaterRadius := .selectedLater
  selectedRegime := false
  homogeneousSpatialGeometryAt := fun _ _ _ => True
  uniformMatterDistributionAt := fun _ _ _ => True
  relativisticFieldEquationsApplicableAt := fun _ _ _ _ => True
  radiusRepresentsSpatialScaleAt := fun _ _ _ _ _ => True
  earlierThan := fun earlier later => earlier = false ∧ later = true
  radiusEvolutionRelationObtainedAt := fun _ _ _ _ => True
  selectedRadiusHistoryRealizesNonstationarySolutionAt :=
    fun _ _ _ initialRadius initialTime final finalTime _ =>
      initialRadius = .initial ∧ initialTime = false ∧
        (final = .selectedLater ∨ final = .alternativeLater) ∧
          finalTime = true
  radiusIncreasesBetweenAt :=
    fun _ initialRadius initialTime final finalTime _ =>
      initialRadius = .initial ∧ initialTime = false ∧
        final = .selectedLater ∧ finalTime = true
  homogeneousCosmicExpansionAt :=
    fun _ initialRadius initialTime final finalTime _ =>
      initialRadius = .initial ∧ initialTime = false ∧
        final = .selectedLater ∧ finalTime = true

theorem established_cosmic_expansion_does_not_supply_forward_determinism :
    let model := branchingExpansion.selectedModel
    branchingExpansion.EstablishedHomogeneousCosmicExpansionAt model ∧
      model.toRadiusHistoryDynamics.ForwardBranchingAt
          (model.earlierTime, model.laterTime) model.earlierRadius ∧
        ¬model.toRadiusHistoryDynamics.ForwardDeterministicAt
          (model.earlierTime, model.laterTime) model.earlierRadius := by
  let model := branchingExpansion.selectedModel
  have selected :
      branchingExpansion.SelectedHomogeneousCosmicExpansionSemanticsAt
        model := rfl
  have nonvacuous : model.NonvacuousHomogeneousCosmicExpansionAt := by
    simp [model, branchingExpansion,
      HomogeneousCosmicExpansionContext.selectedModel,
      HomogeneousCosmicExpansionContext.modelAt,
      HomogeneousCosmicExpansionModel.NonvacuousHomogeneousCosmicExpansionAt,
      HomogeneousCosmicExpansionModel.HomogeneousExpansionSetup]
  have firstEvolution :
      model.toRadiusHistoryDynamics.evolves
        (model.earlierTime, model.laterTime) model.earlierRadius
          .selectedLater := by
    simp [model, branchingExpansion,
      HomogeneousCosmicExpansionContext.selectedModel,
      HomogeneousCosmicExpansionContext.modelAt,
      HomogeneousCosmicExpansionModel.toRadiusHistoryDynamics]
  have secondEvolution :
      model.toRadiusHistoryDynamics.evolves
        (model.earlierTime, model.laterTime) model.earlierRadius
          .alternativeLater := by
    simp [model, branchingExpansion,
      HomogeneousCosmicExpansionContext.selectedModel,
      HomogeneousCosmicExpansionContext.modelAt,
      HomogeneousCosmicExpansionModel.toRadiusHistoryDynamics]
  have branching :
      model.toRadiusHistoryDynamics.ForwardBranchingAt
        (model.earlierTime, model.laterTime) model.earlierRadius :=
    ⟨.selectedLater, .alternativeLater,
      firstEvolution, secondEvolution, by decide⟩
  refine ⟨⟨selected, nonvacuous⟩, branching, ?_⟩
  intro deterministic
  exact (by decide : BranchRadius.selectedLater ≠ .alternativeLater)
    (deterministic .selectedLater .alternativeLater
      firstEvolution secondEvolution)

/--
A route can structurally explain one selected expanding history while the
same initial radius and interval allow a distinct continuation. Structural
explanation therefore adds neither determinism nor unique evolution.
-/
theorem structurally_explained_expansion_does_not_supply_forward_determinism :
    let model := branchingExpansion.selectedModel
    branchingExpansion.RouteStructuralHomogeneousExpansionExplanationAt
        model ∧
      model.toRadiusHistoryDynamics.ForwardBranchingAt
          (model.earlierTime, model.laterTime) model.earlierRadius ∧
        ¬model.toRadiusHistoryDynamics.ForwardDeterministicAt
          (model.earlierTime, model.laterTime) model.earlierRadius := by
  let model := branchingExpansion.selectedModel
  have setup : model.HomogeneousExpansionSetup :=
    ⟨trivial, trivial, trivial, trivial, trivial, ⟨rfl, rfl⟩⟩
  have evolutionCalculation : model.RadiusEvolutionCalculation :=
    fun _setup => trivial
  have branchCalculation : model.IncreasingBranchCalculation :=
    fun _setup _evolution =>
      ⟨⟨rfl, rfl, Or.inl rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  have interpretation : model.ExpansionInterpretation :=
    fun _setup _history _increase => ⟨rfl, rfl, rfl, rfl⟩
  have applicable :
      branchingExpansion.HomogeneousCosmicExpansionRouteApplicableAt
        model :=
    ⟨rfl, setup, evolutionCalculation, branchCalculation, interpretation⟩
  have explanation :
      branchingExpansion.RouteStructuralHomogeneousExpansionExplanationAt
        model :=
    branchingExpansion
      |>.applicable_route_realizes_structural_homogeneous_expansion_explanation
        applicable
  have firstEvolution :
      model.toRadiusHistoryDynamics.evolves
        (model.earlierTime, model.laterTime) model.earlierRadius
          .selectedLater :=
    ⟨trivial, ⟨rfl, rfl⟩, ⟨rfl, rfl, Or.inl rfl, rfl⟩⟩
  have secondEvolution :
      model.toRadiusHistoryDynamics.evolves
        (model.earlierTime, model.laterTime) model.earlierRadius
          .alternativeLater :=
    ⟨trivial, ⟨rfl, rfl⟩, ⟨rfl, rfl, Or.inr rfl, rfl⟩⟩
  have branching :
      model.toRadiusHistoryDynamics.ForwardBranchingAt
        (model.earlierTime, model.laterTime) model.earlierRadius :=
    ⟨.selectedLater, .alternativeLater,
      firstEvolution, secondEvolution, by intro equality; cases equality⟩
  have notDeterministic :
      ¬model.toRadiusHistoryDynamics.ForwardDeterministicAt
        (model.earlierTime, model.laterTime) model.earlierRadius := by
    intro deterministic
    have equality :=
      deterministic .selectedLater .alternativeLater
        firstEvolution secondEvolution
    cases equality
  exact ⟨explanation, branching, notDeterministic⟩

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def rejectingInterpretation :
    HomogeneousCosmicExpansionInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesHomogeneousExpansionModel := fun _ _ => True
  homogeneousExpansionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .homogeneousCosmicExpansion => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem a_completed_expansion_route_does_not_supply_theory_model_grounding :
    let model := completedExpansion.selectedModel
    completedExpansion.EstablishedHomogeneousCosmicExpansionAt model ∧
      ¬completedExpansion.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected model := by
  dsimp
  refine ⟨completed_expansion_is_established, ?_⟩
  intro grounding
  have modelConclusion :
      (completedExpansion.toTheoryModelContext
        rejectingInterpretation).modelEntails
          completedExpansion.selectedModel
          .homogeneousCosmicExpansion () :=
    ⟨completed_expansion_is_established.1,
      completed_expansion_is_established.2.2.2.2.2⟩
  exact
    (grounding.1.2 .homogeneousCosmicExpansion modelConclusion).2

def allClaimsDeclaredTrue :
    HomogeneousCosmicExpansionInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesHomogeneousExpansionModel := fun _ _ => True
  homogeneousExpansionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem a_false_homogeneous_setup_cannot_be_theory_model_grounded :
    ¬vacuousCalculationsWithoutSetup.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected
        vacuousCalculationsWithoutSetup.selectedModel := by
  intro grounding
  have selectedSetup :=
    vacuousCalculationsWithoutSetup
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact selectedSetup.2.1

def declaredClaimsGroundingWithoutExpansionRoute :
    setupWithoutEvolution.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected
        setupWithoutEvolution.selectedModel := by
  apply
    setupWithoutEvolution.theory_model_inputs_establish_grounding
      allClaimsDeclaredTrue .selected .selected
        setupWithoutEvolution.selectedModel
  · exact
      ⟨rfl,
        ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_expansion_route :
    setupWithoutEvolution.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          setupWithoutEvolution.selectedModel ∧
      ¬(setupWithoutEvolution
        |>.HomogeneousCosmicExpansionRouteApplicableAt
          setupWithoutEvolution.selectedModel) :=
  ⟨declaredClaimsGroundingWithoutExpansionRoute,
    fun route =>
      a_homogeneous_relativistic_setup_does_not_supply_radius_evolution.2
        route.2.2.1⟩

theorem theory_and_world_claims_do_not_reconstruct_the_expansion_route :
    let model := setupWithoutEvolution.selectedModel
    (∀ claim,
      (setupWithoutEvolution.toTheoryModelContext
        allClaimsDeclaredTrue).theoryEntails
          (expansionTheoryAt TestTheory.selected model) claim () ∧
        (setupWithoutEvolution.toTheoryModelContext
          allClaimsDeclaredTrue).trueIn
            (expansionWorldAt TestWorld.selected model) claim ()) ∧
      ¬(setupWithoutEvolution
        |>.HomogeneousCosmicExpansionRouteApplicableAt model) := by
  dsimp
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact (a_homogeneous_relativistic_setup_does_not_supply_radius_evolution
      ).2 route.2.2.1

def selectedSemanticsContext :
    HomogeneousCosmicExpansionContext
      Bool Bool Bool Bool Bool Bool where
  selectedCosmos := false
  selectedGeometry := false
  selectedMatter := false
  selectedEarlierTime := false
  selectedLaterTime := true
  selectedEarlierRadius := false
  selectedLaterRadius := true
  selectedRegime := false
  homogeneousSpatialGeometryAt := fun geometry cosmos regime =>
    geometry = false ∧ cosmos = false ∧ regime = false
  uniformMatterDistributionAt := fun matter cosmos regime =>
    matter = false ∧ cosmos = false ∧ regime = false
  relativisticFieldEquationsApplicableAt :=
    fun geometry matter cosmos regime =>
      geometry = false ∧ matter = false ∧ cosmos = false ∧
        regime = false
  radiusRepresentsSpatialScaleAt :=
    fun radius geometry cosmos time regime =>
      radius = time ∧ geometry = false ∧ cosmos = false ∧
        regime = false
  earlierThan := fun earlier later => earlier = false ∧ later = true
  radiusEvolutionRelationObtainedAt :=
    fun geometry matter cosmos regime =>
      geometry = false ∧ matter = false ∧ cosmos = false ∧
        regime = false
  selectedRadiusHistoryRealizesNonstationarySolutionAt :=
    fun geometry matter cosmos earlierRadius earlierTime laterRadius
        laterTime regime =>
      geometry = false ∧ matter = false ∧ cosmos = false ∧
        earlierRadius = false ∧ earlierTime = false ∧
          laterRadius = true ∧ laterTime = true ∧ regime = false
  radiusIncreasesBetweenAt :=
    fun cosmos earlierRadius earlierTime laterRadius laterTime regime =>
      cosmos = false ∧ earlierRadius = false ∧ earlierTime = false ∧
        laterRadius = true ∧ laterTime = true ∧ regime = false
  homogeneousCosmicExpansionAt :=
    fun cosmos earlierRadius earlierTime laterRadius laterTime regime =>
      cosmos = false ∧ earlierRadius = false ∧ earlierTime = false ∧
        laterRadius = true ∧ laterTime = true ∧ regime = false

def selectedSemanticsModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedCosmosModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with cosmos := true }

def changedGeometryModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with geometry := true }

def changedMatterModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with matter := true }

def changedEarlierTimeModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with earlierTime := true }

def changedLaterTimeModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with laterTime := false }

def changedEarlierRadiusModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with earlierRadius := true }

def changedLaterRadiusModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with laterRadius := false }

def changedRegimeModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedHomogeneousGeometryModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      homogeneousSpatialGeometryAt := fun _ _ _ => False }

def changedUniformMatterModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      uniformMatterDistributionAt := fun _ _ _ => False }

def changedRelativisticEquationsModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      relativisticFieldEquationsApplicableAt := fun _ _ _ _ => False }

def changedRadiusRepresentationModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      radiusRepresentsSpatialScaleAt := fun _ _ _ _ _ => False }

def changedTimeOrderingModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with earlierThan := fun _ _ => False }

def changedRadiusEvolutionModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      radiusEvolutionRelationObtainedAt := fun _ _ _ _ => False }

def changedSelectedRadiusHistoryModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      selectedRadiusHistoryRealizesNonstationarySolutionAt :=
        fun _ _ _ _ _ _ _ _ => False }

def changedRadiusIncreaseModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      radiusIncreasesBetweenAt := fun _ _ _ _ _ _ => False }

def changedExpansionInterpretationModel :
    HomogeneousCosmicExpansionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      homogeneousCosmicExpansionAt := fun _ _ _ _ _ _ => False }

/-- The retained finite cosmology realizes the complete selected route. -/
theorem selected_semantics_model_has_nonvacuous_homogeneous_expansion_route :
    selectedSemanticsContext.EstablishedHomogeneousCosmicExpansionAt
      selectedSemanticsModel := by
  apply selectedSemanticsContext
    |>.applicable_route_establishes_homogeneous_cosmic_expansion
  apply selectedSemanticsContext
    |>.setup_calculations_and_interpretation_make_route_applicable
  · rfl
  · simp [selectedSemanticsModel, selectedSemanticsContext,
      HomogeneousCosmicExpansionContext.selectedModel,
      HomogeneousCosmicExpansionContext.modelAt,
      HomogeneousCosmicExpansionContext.HomogeneousExpansionSetupAt,
      HomogeneousCosmicExpansionModel.HomogeneousExpansionSetup]
  · intro _
    simp [selectedSemanticsModel, selectedSemanticsContext,
      HomogeneousCosmicExpansionContext.selectedModel,
      HomogeneousCosmicExpansionContext.modelAt]
  · intro _ _
    simp [selectedSemanticsModel, selectedSemanticsContext,
      HomogeneousCosmicExpansionContext.selectedModel,
      HomogeneousCosmicExpansionContext.modelAt]
  · intro _ _ _
    simp [selectedSemanticsModel, selectedSemanticsContext,
      HomogeneousCosmicExpansionContext.selectedModel,
      HomogeneousCosmicExpansionContext.modelAt]

theorem selected_semantics_model_exhibits_nonvacuous_homogeneous_cosmic_expansion :
    selectedSemanticsModel.NonvacuousHomogeneousCosmicExpansionAt :=
  selectedSemanticsContext
    |>.established_expansion_exhibits_nonvacuous_homogeneous_cosmic_expansion
      selected_semantics_model_has_nonvacuous_homogeneous_expansion_route

/-- Every selected cosmological index changes a route-used predicate. -/
theorem all_eight_selected_cosmic_indices_are_semantically_active :
    (selectedSemanticsModel.homogeneousSpatialGeometryAt
        selectedSemanticsModel.geometry selectedSemanticsModel.cosmos
        selectedSemanticsModel.regime ∧
      ¬changedCosmosModel.homogeneousSpatialGeometryAt
        changedCosmosModel.geometry changedCosmosModel.cosmos
        changedCosmosModel.regime) ∧
    (selectedSemanticsModel.homogeneousSpatialGeometryAt
        selectedSemanticsModel.geometry selectedSemanticsModel.cosmos
        selectedSemanticsModel.regime ∧
      ¬changedGeometryModel.homogeneousSpatialGeometryAt
        changedGeometryModel.geometry changedGeometryModel.cosmos
        changedGeometryModel.regime) ∧
    (selectedSemanticsModel.uniformMatterDistributionAt
        selectedSemanticsModel.matter selectedSemanticsModel.cosmos
        selectedSemanticsModel.regime ∧
      ¬changedMatterModel.uniformMatterDistributionAt
        changedMatterModel.matter changedMatterModel.cosmos
        changedMatterModel.regime) ∧
    (selectedSemanticsModel.radiusRepresentsSpatialScaleAt
        selectedSemanticsModel.earlierRadius selectedSemanticsModel.geometry
        selectedSemanticsModel.cosmos selectedSemanticsModel.earlierTime
        selectedSemanticsModel.regime ∧
      ¬changedEarlierTimeModel.radiusRepresentsSpatialScaleAt
        changedEarlierTimeModel.earlierRadius changedEarlierTimeModel.geometry
        changedEarlierTimeModel.cosmos changedEarlierTimeModel.earlierTime
        changedEarlierTimeModel.regime) ∧
    (selectedSemanticsModel.radiusRepresentsSpatialScaleAt
        selectedSemanticsModel.laterRadius selectedSemanticsModel.geometry
        selectedSemanticsModel.cosmos selectedSemanticsModel.laterTime
        selectedSemanticsModel.regime ∧
      ¬changedLaterTimeModel.radiusRepresentsSpatialScaleAt
        changedLaterTimeModel.laterRadius changedLaterTimeModel.geometry
        changedLaterTimeModel.cosmos changedLaterTimeModel.laterTime
        changedLaterTimeModel.regime) ∧
    (selectedSemanticsModel.radiusRepresentsSpatialScaleAt
        selectedSemanticsModel.earlierRadius selectedSemanticsModel.geometry
        selectedSemanticsModel.cosmos selectedSemanticsModel.earlierTime
        selectedSemanticsModel.regime ∧
      ¬changedEarlierRadiusModel.radiusRepresentsSpatialScaleAt
        changedEarlierRadiusModel.earlierRadius
        changedEarlierRadiusModel.geometry changedEarlierRadiusModel.cosmos
        changedEarlierRadiusModel.earlierTime changedEarlierRadiusModel.regime) ∧
    (selectedSemanticsModel.radiusRepresentsSpatialScaleAt
        selectedSemanticsModel.laterRadius selectedSemanticsModel.geometry
        selectedSemanticsModel.cosmos selectedSemanticsModel.laterTime
        selectedSemanticsModel.regime ∧
      ¬changedLaterRadiusModel.radiusRepresentsSpatialScaleAt
        changedLaterRadiusModel.laterRadius changedLaterRadiusModel.geometry
        changedLaterRadiusModel.cosmos changedLaterRadiusModel.laterTime
        changedLaterRadiusModel.regime) ∧
    (selectedSemanticsModel.homogeneousSpatialGeometryAt
        selectedSemanticsModel.geometry selectedSemanticsModel.cosmos
        selectedSemanticsModel.regime ∧
      ¬changedRegimeModel.homogeneousSpatialGeometryAt
        changedRegimeModel.geometry changedRegimeModel.cosmos
        changedRegimeModel.regime) := by
  simp [selectedSemanticsModel, selectedSemanticsContext,
    changedCosmosModel, changedGeometryModel, changedMatterModel,
    changedEarlierTimeModel, changedLaterTimeModel,
    changedEarlierRadiusModel, changedLaterRadiusModel, changedRegimeModel,
    HomogeneousCosmicExpansionContext.selectedModel,
    HomogeneousCosmicExpansionContext.modelAt]

/-- Every retained relation changes a selected route truth value. -/
theorem all_nine_cosmic_relation_families_change_selected_route_semantics :
    (selectedSemanticsModel.homogeneousSpatialGeometryAt false false false ∧
      ¬changedHomogeneousGeometryModel.homogeneousSpatialGeometryAt
        false false false) ∧
    (selectedSemanticsModel.uniformMatterDistributionAt false false false ∧
      ¬changedUniformMatterModel.uniformMatterDistributionAt
        false false false) ∧
    (selectedSemanticsModel.relativisticFieldEquationsApplicableAt
        false false false false ∧
      ¬(changedRelativisticEquationsModel
        |>.relativisticFieldEquationsApplicableAt false false false false)) ∧
    (selectedSemanticsModel.radiusRepresentsSpatialScaleAt
        false false false false false ∧
      ¬changedRadiusRepresentationModel.radiusRepresentsSpatialScaleAt
        false false false false false) ∧
    (selectedSemanticsModel.earlierThan false true ∧
      ¬changedTimeOrderingModel.earlierThan false true) ∧
    (selectedSemanticsModel.radiusEvolutionRelationObtainedAt
        false false false false ∧
      ¬changedRadiusEvolutionModel.radiusEvolutionRelationObtainedAt
        false false false false) ∧
    (selectedSemanticsModel.selectedRadiusHistoryRealizesNonstationarySolutionAt
        false false false false false true true false ∧
      ¬(changedSelectedRadiusHistoryModel
        |>.selectedRadiusHistoryRealizesNonstationarySolutionAt
          false false false false false true true false)) ∧
    (selectedSemanticsModel.radiusIncreasesBetweenAt
        false false false true true false ∧
      ¬(changedRadiusIncreaseModel.radiusIncreasesBetweenAt
        false false false true true false)) ∧
    (selectedSemanticsModel.homogeneousCosmicExpansionAt
        false false false true true false ∧
      ¬(changedExpansionInterpretationModel.homogeneousCosmicExpansionAt
        false false false true true false)) := by
  simp [selectedSemanticsModel, selectedSemanticsContext,
    changedHomogeneousGeometryModel, changedUniformMatterModel,
    changedRelativisticEquationsModel, changedRadiusRepresentationModel,
    changedTimeOrderingModel, changedRadiusEvolutionModel,
    changedSelectedRadiusHistoryModel, changedRadiusIncreaseModel,
    changedExpansionInterpretationModel,
    HomogeneousCosmicExpansionContext.selectedModel,
    HomogeneousCosmicExpansionContext.modelAt]

theorem all_eight_selected_cosmic_indices_are_observable :
    selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedCosmosModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedGeometryModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedMatterModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedEarlierTimeModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedLaterTimeModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedEarlierRadiusModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedLaterRadiusModel) ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.cosmos) selected
    simp [changedCosmosModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.geometry) selected
    simp [changedGeometryModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.matter) selected
    simp [changedMatterModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.earlierTime) selected
    simp [changedEarlierTimeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.laterTime) selected
    simp [changedLaterTimeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.earlierRadius) selected
    simp [changedEarlierRadiusModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.laterRadius) selected
    simp [changedLaterRadiusModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem selected_cosmic_relations_are_not_semantically_inert :
    ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedHomogeneousGeometryModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedUniformMatterModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedRelativisticEquationsModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedRadiusRepresentationModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedTimeOrderingModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedRadiusEvolutionModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedSelectedRadiusHistoryModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedRadiusIncreaseModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedExpansionInterpretationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.homogeneousSpatialGeometryAt false false false)
        selected
    simp [changedHomogeneousGeometryModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.uniformMatterDistributionAt false false false)
        selected
    simp [changedUniformMatterModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.relativisticFieldEquationsApplicableAt
            false false false false)
        selected
    simp [changedRelativisticEquationsModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.radiusRepresentsSpatialScaleAt
            false false false false false)
        selected
    simp [changedRadiusRepresentationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.earlierThan false true) selected
    simp [changedTimeOrderingModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.radiusEvolutionRelationObtainedAt
            false false false false)
        selected
    simp [changedRadiusEvolutionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.selectedRadiusHistoryRealizesNonstationarySolutionAt
            false false false false false true true false)
        selected
    simp [changedSelectedRadiusHistoryModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.radiusIncreasesBetweenAt
            false false false true true false)
        selected
    simp [changedRadiusIncreaseModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.homogeneousCosmicExpansionAt
            false false false true true false)
        selected
    simp [changedExpansionInterpretationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse

theorem selected_cosmic_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedCosmosModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedGeometryModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedMatterModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedEarlierTimeModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedLaterTimeModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedEarlierRadiusModel) ∧
      (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedLaterRadiusModel) ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedRegimeModel) ∧
    (¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedHomogeneousGeometryModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedUniformMatterModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedRelativisticEquationsModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedRadiusRepresentationModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedTimeOrderingModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedRadiusEvolutionModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedSelectedRadiusHistoryModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedRadiusIncreaseModel ∧
      ¬selectedSemanticsContext.SelectedHomogeneousCosmicExpansionSemanticsAt
        changedExpansionInterpretationModel) :=
  ⟨all_eight_selected_cosmic_indices_are_observable,
    selected_cosmic_relations_are_not_semantically_inert⟩

/--
Each selected physical index is needed by the direct realized expansion
proposition, not merely by whole-record equality.
-/
theorem all_eight_selected_cosmic_indices_directly_change_nonvacuous_expansion :
    selectedSemanticsModel.NonvacuousHomogeneousCosmicExpansionAt ∧
      (¬changedCosmosModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedGeometryModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedMatterModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedEarlierTimeModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedLaterTimeModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedEarlierRadiusModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedLaterRadiusModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      ¬changedRegimeModel.NonvacuousHomogeneousCosmicExpansionAt := by
  simp [HomogeneousCosmicExpansionModel.NonvacuousHomogeneousCosmicExpansionAt,
    HomogeneousCosmicExpansionModel.HomogeneousExpansionSetup,
    selectedSemanticsModel, selectedSemanticsContext,
    changedCosmosModel, changedGeometryModel, changedMatterModel,
    changedEarlierTimeModel, changedLaterTimeModel,
    changedEarlierRadiusModel, changedLaterRadiusModel, changedRegimeModel,
    HomogeneousCosmicExpansionContext.selectedModel,
    HomogeneousCosmicExpansionContext.modelAt]

/--
Each retained proposition family is needed by the direct realized expansion
proposition, not merely by whole-record equality.
-/
theorem all_nine_cosmic_relation_families_directly_change_nonvacuous_expansion :
    selectedSemanticsModel.NonvacuousHomogeneousCosmicExpansionAt ∧
      (¬changedHomogeneousGeometryModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedUniformMatterModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedRelativisticEquationsModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedRadiusRepresentationModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedTimeOrderingModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedRadiusEvolutionModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedSelectedRadiusHistoryModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedRadiusIncreaseModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      ¬changedExpansionInterpretationModel.NonvacuousHomogeneousCosmicExpansionAt := by
  simp [HomogeneousCosmicExpansionModel.NonvacuousHomogeneousCosmicExpansionAt,
    HomogeneousCosmicExpansionModel.HomogeneousExpansionSetup,
    selectedSemanticsModel, selectedSemanticsContext,
    changedHomogeneousGeometryModel, changedUniformMatterModel,
    changedRelativisticEquationsModel, changedRadiusRepresentationModel,
    changedTimeOrderingModel, changedRadiusEvolutionModel,
    changedSelectedRadiusHistoryModel, changedRadiusIncreaseModel,
    changedExpansionInterpretationModel,
    HomogeneousCosmicExpansionContext.selectedModel,
    HomogeneousCosmicExpansionContext.modelAt]

theorem selected_cosmic_indices_and_relations_directly_change_nonvacuous_expansion :
    (selectedSemanticsModel.NonvacuousHomogeneousCosmicExpansionAt ∧
      (¬changedCosmosModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedGeometryModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedMatterModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedEarlierTimeModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedLaterTimeModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedEarlierRadiusModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedLaterRadiusModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      ¬changedRegimeModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
    (selectedSemanticsModel.NonvacuousHomogeneousCosmicExpansionAt ∧
      (¬changedHomogeneousGeometryModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedUniformMatterModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedRelativisticEquationsModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedRadiusRepresentationModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedTimeOrderingModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedRadiusEvolutionModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedSelectedRadiusHistoryModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      (¬changedRadiusIncreaseModel.NonvacuousHomogeneousCosmicExpansionAt) ∧
      ¬changedExpansionInterpretationModel.NonvacuousHomogeneousCosmicExpansionAt) :=
  ⟨all_eight_selected_cosmic_indices_directly_change_nonvacuous_expansion,
    all_nine_cosmic_relation_families_directly_change_nonvacuous_expansion⟩

inductive PhysicalExpansionCosmos where
  | friedmannWorld
  | lemaitreWorld
deriving DecidableEq, Repr

inductive PhysicalExpansionGeometry where
  | closedFriedmann
  | lemaitreGeometry
deriving DecidableEq, Repr

inductive PhysicalExpansionMatter where
  | uniformDust
  | uniformFluid
deriving DecidableEq, Repr

inductive PhysicalExpansionTime where
  | friedmannEarly
  | friedmannLate
  | lemaitreEarly
  | lemaitreLate
deriving DecidableEq, Repr

inductive PhysicalExpansionRadius where
  | friedmannSmall
  | friedmannLarge
  | lemaitreSmall
  | lemaitreLarge
deriving DecidableEq, Repr

inductive PhysicalExpansionRegime where
  | friedmannRelativistic
  | lemaitreRelativistic
deriving DecidableEq, Repr

def physicalFriedmannExpansionContext :
    HomogeneousCosmicExpansionContext
      PhysicalExpansionCosmos PhysicalExpansionGeometry PhysicalExpansionMatter
        PhysicalExpansionTime PhysicalExpansionRadius PhysicalExpansionRegime where
  selectedCosmos := .friedmannWorld
  selectedGeometry := .closedFriedmann
  selectedMatter := .uniformDust
  selectedEarlierTime := .friedmannEarly
  selectedLaterTime := .friedmannLate
  selectedEarlierRadius := .friedmannSmall
  selectedLaterRadius := .friedmannLarge
  selectedRegime := .friedmannRelativistic
  homogeneousSpatialGeometryAt
    | .closedFriedmann, .friedmannWorld, .friedmannRelativistic => True
    | .lemaitreGeometry, .lemaitreWorld, .lemaitreRelativistic => True
    | _, _, _ => False
  uniformMatterDistributionAt
    | .uniformDust, .friedmannWorld, .friedmannRelativistic => True
    | .uniformFluid, .lemaitreWorld, .lemaitreRelativistic => True
    | _, _, _ => False
  relativisticFieldEquationsApplicableAt
    | .closedFriedmann, .uniformDust, .friedmannWorld,
        .friedmannRelativistic => True
    | .lemaitreGeometry, .uniformFluid, .lemaitreWorld,
        .lemaitreRelativistic => True
    | _, _, _, _ => False
  radiusRepresentsSpatialScaleAt
    | .friedmannSmall, .closedFriedmann, .friedmannWorld,
        .friedmannEarly, .friedmannRelativistic => True
    | .friedmannLarge, .closedFriedmann, .friedmannWorld,
        .friedmannLate, .friedmannRelativistic => True
    | .lemaitreSmall, .lemaitreGeometry, .lemaitreWorld,
        .lemaitreEarly, .lemaitreRelativistic => True
    | .lemaitreLarge, .lemaitreGeometry, .lemaitreWorld,
        .lemaitreLate, .lemaitreRelativistic => True
    | _, _, _, _, _ => False
  earlierThan
    | .friedmannEarly, .friedmannLate => True
    | .lemaitreEarly, .lemaitreLate => True
    | _, _ => False
  radiusEvolutionRelationObtainedAt
    | .closedFriedmann, .uniformDust, .friedmannWorld,
        .friedmannRelativistic => True
    | .lemaitreGeometry, .uniformFluid, .lemaitreWorld,
        .lemaitreRelativistic => True
    | _, _, _, _ => False
  selectedRadiusHistoryRealizesNonstationarySolutionAt
    | .closedFriedmann, .uniformDust, .friedmannWorld,
        .friedmannSmall, .friedmannEarly, .friedmannLarge,
        .friedmannLate, .friedmannRelativistic => True
    | .lemaitreGeometry, .uniformFluid, .lemaitreWorld,
        .lemaitreSmall, .lemaitreEarly, .lemaitreLarge,
        .lemaitreLate, .lemaitreRelativistic => True
    | _, _, _, _, _, _, _, _ => False
  radiusIncreasesBetweenAt
    | .friedmannWorld, .friedmannSmall, .friedmannEarly,
        .friedmannLarge, .friedmannLate, .friedmannRelativistic => True
    | .lemaitreWorld, .lemaitreSmall, .lemaitreEarly,
        .lemaitreLarge, .lemaitreLate, .lemaitreRelativistic => True
    | _, _, _, _, _, _ => False
  homogeneousCosmicExpansionAt
    | .friedmannWorld, .friedmannSmall, .friedmannEarly,
        .friedmannLarge, .friedmannLate, .friedmannRelativistic => True
    | .lemaitreWorld, .lemaitreSmall, .lemaitreEarly,
        .lemaitreLarge, .lemaitreLate, .lemaitreRelativistic => True
    | _, _, _, _, _, _ => False

def physicalFriedmannExpansionModel :=
  physicalFriedmannExpansionContext.selectedModel

def physicalExpansionWithoutHistoryContext :
    HomogeneousCosmicExpansionContext
      PhysicalExpansionCosmos PhysicalExpansionGeometry PhysicalExpansionMatter
        PhysicalExpansionTime PhysicalExpansionRadius PhysicalExpansionRegime :=
  { physicalFriedmannExpansionContext with
      selectedRadiusHistoryRealizesNonstationarySolutionAt
        | .lemaitreGeometry, .uniformFluid, .lemaitreWorld,
            .lemaitreSmall, .lemaitreEarly, .lemaitreLarge,
            .lemaitreLate, .lemaitreRelativistic => True
        | _, _, _, _, _, _, _, _ => False }

def physicalExpansionWithoutHistoryModel :=
  physicalExpansionWithoutHistoryContext.selectedModel

def physicalExpansionWithoutInterpretationContext :
    HomogeneousCosmicExpansionContext
      PhysicalExpansionCosmos PhysicalExpansionGeometry PhysicalExpansionMatter
        PhysicalExpansionTime PhysicalExpansionRadius PhysicalExpansionRegime :=
  { physicalFriedmannExpansionContext with
      homogeneousCosmicExpansionAt
        | .lemaitreWorld, .lemaitreSmall, .lemaitreEarly,
            .lemaitreLarge, .lemaitreLate, .lemaitreRelativistic => True
        | _, _, _, _, _, _ => False }

def physicalExpansionWithoutInterpretationModel :=
  physicalExpansionWithoutInterpretationContext.selectedModel

def lemaitreExpansionControlContext :
    HomogeneousCosmicExpansionContext
      PhysicalExpansionCosmos PhysicalExpansionGeometry PhysicalExpansionMatter
        PhysicalExpansionTime PhysicalExpansionRadius PhysicalExpansionRegime :=
  { physicalFriedmannExpansionContext with
      selectedCosmos := .lemaitreWorld
      selectedGeometry := .lemaitreGeometry
      selectedMatter := .uniformFluid
      selectedEarlierTime := .lemaitreEarly
      selectedLaterTime := .lemaitreLate
      selectedEarlierRadius := .lemaitreSmall
      selectedLaterRadius := .lemaitreLarge
      selectedRegime := .lemaitreRelativistic }

def lemaitreExpansionControlModel := lemaitreExpansionControlContext.selectedModel

theorem
    cosmic_expansion_distinguishes_times_radii_histories_geometries_and_controls :
    physicalFriedmannExpansionModel.earlierTime ≠
        physicalFriedmannExpansionModel.laterTime ∧
      physicalFriedmannExpansionModel.earlierRadius ≠
          physicalFriedmannExpansionModel.laterRadius ∧
        physicalFriedmannExpansionModel.cosmos ≠
            lemaitreExpansionControlModel.cosmos ∧
          physicalFriedmannExpansionModel.geometry ≠
              lemaitreExpansionControlModel.geometry ∧
            physicalExpansionWithoutHistoryModel.radiusEvolutionRelationObtainedAt
                .closedFriedmann .uniformDust .friedmannWorld
                  .friedmannRelativistic ∧
              physicalExpansionWithoutHistoryModel.radiusIncreasesBetweenAt
                  .friedmannWorld .friedmannSmall .friedmannEarly
                    .friedmannLarge .friedmannLate .friedmannRelativistic ∧
                ¬physicalExpansionWithoutHistoryModel.selectedRadiusHistoryRealizesNonstationarySolutionAt
                    .closedFriedmann .uniformDust .friedmannWorld
                      .friedmannSmall .friedmannEarly .friedmannLarge
                        .friedmannLate .friedmannRelativistic ∧
                  physicalExpansionWithoutInterpretationModel.radiusIncreasesBetweenAt
                      .friedmannWorld .friedmannSmall .friedmannEarly
                        .friedmannLarge .friedmannLate
                          .friedmannRelativistic ∧
                    ¬physicalExpansionWithoutInterpretationModel.homogeneousCosmicExpansionAt
                        .friedmannWorld .friedmannSmall .friedmannEarly
                          .friedmannLarge .friedmannLate
                            .friedmannRelativistic ∧
                      physicalFriedmannExpansionContext.EstablishedHomogeneousCosmicExpansionAt
                          physicalFriedmannExpansionModel ∧
                        lemaitreExpansionControlContext.EstablishedHomogeneousCosmicExpansionAt
                            lemaitreExpansionControlModel := by
  simp [physicalFriedmannExpansionContext, physicalFriedmannExpansionModel,
    physicalExpansionWithoutHistoryContext, physicalExpansionWithoutHistoryModel,
    physicalExpansionWithoutInterpretationContext,
    physicalExpansionWithoutInterpretationModel,
    lemaitreExpansionControlContext, lemaitreExpansionControlModel,
    EstablishedHomogeneousCosmicExpansionAt,
    SelectedHomogeneousCosmicExpansionSemanticsAt,
    HomogeneousCosmicExpansionModel.NonvacuousHomogeneousCosmicExpansionAt,
    HomogeneousCosmicExpansionModel.HomogeneousExpansionSetup,
    selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalCosmologySource where
  | friedmann1922VariableCurvature
  | lemaitre1927NebularExpansion
deriving DecidableEq, Repr

inductive PhysicalCosmologyMechanism where
  | nonstationaryTurningRootClassification
  | constantMassRadiusRedshiftCalibration
deriving DecidableEq, Repr

inductive PhysicalCosmologyWorldBranch where
  | stationaryEinsteinMatter
  | stationaryDeSitterVacuum
  | monotoneFromZeroRadius
  | monotoneFromUpperTurningRadius
  | periodicBetweenZeroAndLowerRoot
  | asymptoticConstantMassExpansion
deriving DecidableEq, Repr

inductive PhysicalCosmologyTemporalReading where
  | noSelectedPeriodicReading
  | finiteWorldByPeriodIdentification
  | unboundedTimeWithRecurringCurvature
deriving DecidableEq, Repr

inductive PhysicalCosmologyScopeClaim where
  | selectedHomogeneousExpansion
  | friedmannConditionalWorldBranches
  | lemaitreQualifiedNebularCalibration
  | actualWorldUniquelyDetermined
  | cosmologicalConstantExactlyMeasured
  | illustrativeWorldPeriodEmpiricallyMeasured
  | allWorldBranchesExpandMonotonically
  | periodIdentificationAndUnboundedTimeTogether
  | lemaitreExpansionStartsAtZeroRadius
  | exactUniversalRecessionDistanceLaw
  | exactUniversalExpansionRate
  | allCosmicPressureVanishes
  | radiationEstablishedAsExpansionCause
  | uniqueGlobalRadiusHistoryFromLocalLaw
  | exactObservationalDistances
  | spatiallyDistinguishedCosmicCenter
deriving DecidableEq, Repr

structure PhysicalSourceCosmologyReadout where
  source : PhysicalCosmologySource
  mechanism : PhysicalCosmologyMechanism
  selectedBranch : PhysicalCosmologyWorldBranch
  temporalReading : PhysicalCosmologyTemporalReading
  model :
    HomogeneousCosmicExpansionModel
      PhysicalExpansionCosmos PhysicalExpansionGeometry PhysicalExpansionMatter
        PhysicalExpansionTime PhysicalExpansionRadius PhysicalExpansionRegime
  cosmos : PhysicalExpansionCosmos
  geometry : PhysicalExpansionGeometry
  matter : PhysicalExpansionMatter
  earlierRadiusValue : Real
  laterRadiusValue : Real
  speedOfLightValue : Real
  massIntegrationParameterValue : Real
  cosmologicalParameterValue : Real
  criticalCosmologicalParameterValue : Real
  lowerTurningRadiusValue : Real
  upperTurningRadiusValue : Real
  forbiddenBetweenRootRadiusValue : Real
  einsteinMatterDensityValue : Real
  deSitterMatterDensityValue : Real
  firstMonotoneOriginRadiusValue : Real
  secondMonotoneOriginRadiusValue : Real
  periodicMinimumRadiusValue : Real
  periodicMaximumRadiusValue : Real
  worldPeriodValue : Real
  integerPeriodMultipleValue : Nat
  eventTimeSeparationValue : Real
  illustrativeSolarMassCount : Nat
  illustrativeWorldPeriodYears : Nat
  asymptoticPastRadiusValue : Real
  emittedLightPeriodValue : Real
  observedLightPeriodValue : Real
  equivalentDopplerVelocityValue : Real
  nearbySourceDistanceValue : Real
  selectedRadiusDerivativeValue : Real
  radialVelocityCatalogCount : Nat
  calibratedNebulaCount : Nat
  possibleNebulaCount : Nat
  averageNebulaDistanceMegaparsec : Real
  averageNebularVelocityKilometersPerSecond : Real
  weightedExpansionRateKilometersPerSecondPerMegaparsec : Real
  unweightedExpansionRateKilometersPerSecondPerMegaparsec : Real
  nebularPeculiarVelocityKilometersPerSecond : Real
  absoluteMagnitudeUncertaintyValue : Real
  lowerRelativeDistanceFactor : Real
  upperRelativeDistanceFactor : Real
  generalRadiationPressureValue : Real
  astronomicalPressureValue : Real
  astronomicalMatterDensityValue : Real
  negligiblePressureThresholdValue : Real
  radiusChangeValue : Real
  radiationExpansionWorkValue : Real
  positiveSpatialCurvatureRetained : Bool
  homogeneousMatterDistributionRetained : Bool
  cosmologicalTermRetained : Bool
  radiusEvolutionRelationRetained : Bool
  nonstationaryRadiusHistoryRetained : Bool
  increasingRadiusRetained : Bool
  homogeneousExpansionInterpretationRetained : Bool
  orthogonalTimeSlicingChosenForCalculation : Bool
  orthogonalSlicingPhysicallyJustified : Bool
  stationaryEinsteinBranchRetained : Bool
  stationaryDeSitterBranchRetained : Bool
  nonstationaryBranchRetained : Bool
  lowerUpperTurningRootsClassified : Bool
  betweenRootRadiusAdmissible : Bool
  firstMonotoneBranchRetained : Bool
  secondMonotoneBranchRetained : Bool
  periodicBranchRetained : Bool
  periodicBranchGloballyExpanding : Bool
  periodIdentifiedEventsRetained : Bool
  finiteWorldExistenceEstablished : Bool
  unboundedTimeRetained : Bool
  genuineRecurringCurvatureRetained : Bool
  illustrativePeriodEmpiricallyMeasured : Bool
  actualWorldUniquelyDetermined : Bool
  cosmologicalConstantExactlyMeasured : Bool
  distinguishedSpatialCenterPresent : Bool
  homogeneousSlicingRetained : Bool
  totalMassConstant : Bool
  radiationPressureInGeneralEquationsRetained : Bool
  astronomicalPressureApproximationScoped : Bool
  pressureZeroInAllRegimes : Bool
  asymptoticPastRadiusAtInfinitePast : Bool
  zeroRadiusInitialOriginClaimed : Bool
  exactPeriodRadiusRedshiftRetained : Bool
  nearbyVelocityDistanceApproximationRetained : Bool
  exactUniversalVelocityDistanceLawEstablished : Bool
  sampleRestrictedCalibrationRetained : Bool
  substantialDistanceAndVelocityErrorsRetained : Bool
  exactUniversalExpansionRateEstablished : Bool
  radiationPressureDoesExpansionWork : Bool
  radiationCauseSuggested : Bool
  radiationCauseDerived : Bool
  fullRadiusHistoryDeterminedByLocalVelocityLaw : Bool

noncomputable section

def physicalFriedmann1922CurvatureReadout :
    PhysicalSourceCosmologyReadout where
  source := .friedmann1922VariableCurvature
  mechanism := .nonstationaryTurningRootClassification
  selectedBranch := .monotoneFromZeroRadius
  temporalReading := .noSelectedPeriodicReading
  model := physicalFriedmannExpansionModel
  cosmos := .friedmannWorld
  geometry := .closedFriedmann
  matter := .uniformDust
  earlierRadiusValue := 1 / 4
  laterRadiusValue := 1 / 2
  speedOfLightValue := 1
  massIntegrationParameterValue := 6 / 7
  cosmologicalParameterValue := 3 / 7
  criticalCosmologicalParameterValue := 49 / 81
  lowerTurningRadiusValue := 1
  upperTurningRadiusValue := 2
  forbiddenBetweenRootRadiusValue := 3 / 2
  einsteinMatterDensityValue := 1
  deSitterMatterDensityValue := 0
  firstMonotoneOriginRadiusValue := 0
  secondMonotoneOriginRadiusValue := 2
  periodicMinimumRadiusValue := 0
  periodicMaximumRadiusValue := 1
  worldPeriodValue := 2
  integerPeriodMultipleValue := 2
  eventTimeSeparationValue := 4
  illustrativeSolarMassCount := 5 * 10 ^ (21 : Nat)
  illustrativeWorldPeriodYears := 10 ^ (10 : Nat)
  asymptoticPastRadiusValue := 0
  emittedLightPeriodValue := 1
  observedLightPeriodValue := 1
  equivalentDopplerVelocityValue := 0
  nearbySourceDistanceValue := 1
  selectedRadiusDerivativeValue := 1
  radialVelocityCatalogCount := 0
  calibratedNebulaCount := 0
  possibleNebulaCount := 0
  averageNebulaDistanceMegaparsec := 0
  averageNebularVelocityKilometersPerSecond := 0
  weightedExpansionRateKilometersPerSecondPerMegaparsec := 0
  unweightedExpansionRateKilometersPerSecondPerMegaparsec := 0
  nebularPeculiarVelocityKilometersPerSecond := 0
  absoluteMagnitudeUncertaintyValue := 0
  lowerRelativeDistanceFactor := 0
  upperRelativeDistanceFactor := 0
  generalRadiationPressureValue := 0
  astronomicalPressureValue := 0
  astronomicalMatterDensityValue := 1
  negligiblePressureThresholdValue := 1
  radiusChangeValue := 0
  radiationExpansionWorkValue := 0
  positiveSpatialCurvatureRetained := true
  homogeneousMatterDistributionRetained := true
  cosmologicalTermRetained := true
  radiusEvolutionRelationRetained := true
  nonstationaryRadiusHistoryRetained := true
  increasingRadiusRetained := true
  homogeneousExpansionInterpretationRetained := true
  orthogonalTimeSlicingChosenForCalculation := true
  orthogonalSlicingPhysicallyJustified := false
  stationaryEinsteinBranchRetained := true
  stationaryDeSitterBranchRetained := true
  nonstationaryBranchRetained := true
  lowerUpperTurningRootsClassified := true
  betweenRootRadiusAdmissible := false
  firstMonotoneBranchRetained := true
  secondMonotoneBranchRetained := true
  periodicBranchRetained := true
  periodicBranchGloballyExpanding := false
  periodIdentifiedEventsRetained := false
  finiteWorldExistenceEstablished := false
  unboundedTimeRetained := false
  genuineRecurringCurvatureRetained := false
  illustrativePeriodEmpiricallyMeasured := false
  actualWorldUniquelyDetermined := false
  cosmologicalConstantExactlyMeasured := false
  distinguishedSpatialCenterPresent := false
  homogeneousSlicingRetained := true
  totalMassConstant := true
  radiationPressureInGeneralEquationsRetained := false
  astronomicalPressureApproximationScoped := false
  pressureZeroInAllRegimes := false
  asymptoticPastRadiusAtInfinitePast := false
  zeroRadiusInitialOriginClaimed := false
  exactPeriodRadiusRedshiftRetained := false
  nearbyVelocityDistanceApproximationRetained := false
  exactUniversalVelocityDistanceLawEstablished := false
  sampleRestrictedCalibrationRetained := false
  substantialDistanceAndVelocityErrorsRetained := false
  exactUniversalExpansionRateEstablished := false
  radiationPressureDoesExpansionWork := false
  radiationCauseSuggested := false
  radiationCauseDerived := false
  fullRadiusHistoryDeterminedByLocalVelocityLaw := false

def physicalFriedmannFinitePeriodReadout :=
  { physicalFriedmann1922CurvatureReadout with
    temporalReading := .finiteWorldByPeriodIdentification
    periodIdentifiedEventsRetained := true
    finiteWorldExistenceEstablished := true }

def physicalFriedmannUnboundedPeriodReadout :=
  { physicalFriedmann1922CurvatureReadout with
    temporalReading := .unboundedTimeWithRecurringCurvature
    unboundedTimeRetained := true
    genuineRecurringCurvatureRetained := true }

def physicalLemaitre1927NebularReadout :
    PhysicalSourceCosmologyReadout :=
  { physicalFriedmann1922CurvatureReadout with
    source := .lemaitre1927NebularExpansion
    mechanism := .constantMassRadiusRedshiftCalibration
    selectedBranch := .asymptoticConstantMassExpansion
    model := lemaitreExpansionControlModel
    cosmos := .lemaitreWorld
    geometry := .lemaitreGeometry
    matter := .uniformFluid
    earlierRadiusValue := 2
    laterRadiusValue := 3
    speedOfLightValue := 2
    asymptoticPastRadiusValue := 1
    emittedLightPeriodValue := 2
    observedLightPeriodValue := 3
    equivalentDopplerVelocityValue := 1
    nearbySourceDistanceValue := 3 / 2
    selectedRadiusDerivativeValue := 1
    radialVelocityCatalogCount := 43
    calibratedNebulaCount := 42
    possibleNebulaCount := 100
    averageNebulaDistanceMegaparsec := 19 / 20
    averageNebularVelocityKilometersPerSecond := 600
    weightedExpansionRateKilometersPerSecondPerMegaparsec := 625
    unweightedExpansionRateKilometersPerSecondPerMegaparsec := 575
    nebularPeculiarVelocityKilometersPerSecond := 300
    absoluteMagnitudeUncertaintyValue := 2
    lowerRelativeDistanceFactor := 2 / 5
    upperRelativeDistanceFactor := 5 / 2
    generalRadiationPressureValue := 10
    astronomicalPressureValue := 1
    astronomicalMatterDensityValue := 100
    negligiblePressureThresholdValue := 1
    radiusChangeValue := 2
    radiationExpansionWorkValue := 20
    orthogonalTimeSlicingChosenForCalculation := false
    stationaryEinsteinBranchRetained := false
    stationaryDeSitterBranchRetained := false
    lowerUpperTurningRootsClassified := false
    firstMonotoneBranchRetained := false
    secondMonotoneBranchRetained := false
    periodicBranchRetained := false
    radiationPressureInGeneralEquationsRetained := true
    astronomicalPressureApproximationScoped := true
    asymptoticPastRadiusAtInfinitePast := true
    exactPeriodRadiusRedshiftRetained := true
    nearbyVelocityDistanceApproximationRetained := true
    sampleRestrictedCalibrationRetained := true
    substantialDistanceAndVelocityErrorsRetained := true
    radiationPressureDoesExpansionWork := true
    radiationCauseSuggested := true }

def physicalTurningPolynomial
    (readout : PhysicalSourceCosmologyReadout)
    (radius : Real) : Real :=
  readout.massIntegrationParameterValue - radius +
    readout.cosmologicalParameterValue /
        (3 * readout.speedOfLightValue ^ 2) * radius ^ 3

def PhysicalSourceEstablishedCosmicExpansionAt
    (readout : PhysicalSourceCosmologyReadout) : Prop :=
  readout.model.NonvacuousHomogeneousCosmicExpansionAt ∧
    readout.cosmos = readout.model.cosmos ∧
      readout.geometry = readout.model.geometry ∧
        readout.matter = readout.model.matter ∧
          0 < readout.earlierRadiusValue ∧
            readout.earlierRadiusValue < readout.laterRadiusValue ∧
              readout.positiveSpatialCurvatureRetained = true ∧
                readout.homogeneousMatterDistributionRetained = true ∧
                  readout.cosmologicalTermRetained = true ∧
                    readout.radiusEvolutionRelationRetained = true ∧
                      readout.nonstationaryRadiusHistoryRetained = true ∧
                        readout.increasingRadiusRetained = true ∧
                          readout.homogeneousExpansionInterpretationRetained =
                              true ∧
                            readout.actualWorldUniquelyDetermined = false ∧
                              readout.cosmologicalConstantExactlyMeasured =
                                  false ∧
                                readout.exactUniversalExpansionRateEstablished =
                                  false

def PhysicalFriedmannVariableCurvatureAt
    (readout : PhysicalSourceCosmologyReadout) : Prop :=
  PhysicalSourceEstablishedCosmicExpansionAt readout ∧
    readout.source = .friedmann1922VariableCurvature ∧
      readout.mechanism = .nonstationaryTurningRootClassification ∧
        readout.model = physicalFriedmannExpansionModel ∧
          readout.orthogonalTimeSlicingChosenForCalculation = true ∧
            readout.orthogonalSlicingPhysicallyJustified = false ∧
              readout.stationaryEinsteinBranchRetained = true ∧
                readout.stationaryDeSitterBranchRetained = true ∧
                  0 < readout.einsteinMatterDensityValue ∧
                    readout.deSitterMatterDensityValue = 0 ∧
                      readout.nonstationaryBranchRetained = true ∧
                        readout.lowerUpperTurningRootsClassified = true ∧
                          0 < readout.massIntegrationParameterValue ∧
                            0 < readout.cosmologicalParameterValue ∧
                              readout.criticalCosmologicalParameterValue =
                                  4 * readout.speedOfLightValue ^ 2 /
                                    (9 *
                                      readout.massIntegrationParameterValue ^ 2) ∧
                                readout.cosmologicalParameterValue <
                                    readout.criticalCosmologicalParameterValue ∧
                                  0 < readout.lowerTurningRadiusValue ∧
                                    readout.lowerTurningRadiusValue <
                                        readout.upperTurningRadiusValue ∧
                                      physicalTurningPolynomial readout
                                          readout.lowerTurningRadiusValue = 0 ∧
                                        physicalTurningPolynomial readout
                                            readout.upperTurningRadiusValue =
                                              0 ∧
                                          readout.lowerTurningRadiusValue <
                                              readout.forbiddenBetweenRootRadiusValue ∧
                                            readout.forbiddenBetweenRootRadiusValue <
                                                readout.upperTurningRadiusValue ∧
                                              physicalTurningPolynomial readout
                                                  readout.forbiddenBetweenRootRadiusValue <
                                                    0 ∧
                                                readout.betweenRootRadiusAdmissible =
                                                    false ∧
                                                  readout.firstMonotoneBranchRetained =
                                                      true ∧
                                                    readout.secondMonotoneBranchRetained =
                                                        true ∧
                                                      readout.firstMonotoneOriginRadiusValue =
                                                          0 ∧
                                                        readout.secondMonotoneOriginRadiusValue =
                                                            readout.upperTurningRadiusValue ∧
                                                          readout.periodicBranchRetained =
                                                              true ∧
                                                            readout.periodicMinimumRadiusValue =
                                                                0 ∧
                                                              readout.periodicMaximumRadiusValue =
                                                                  readout.lowerTurningRadiusValue ∧
                                                                readout.periodicBranchGloballyExpanding =
                                                                    false ∧
                                                                  readout.illustrativeSolarMassCount =
                                                                      5 * 10 ^ (21 : Nat) ∧
                                                                    readout.illustrativeWorldPeriodYears =
                                                                        10 ^ (10 : Nat) ∧
                                                                      readout.illustrativePeriodEmpiricallyMeasured =
                                                                        false

def PhysicalFriedmannFinitePeriodIdentificationAt
    (readout : PhysicalSourceCosmologyReadout) : Prop :=
  PhysicalFriedmannVariableCurvatureAt readout ∧
    readout.temporalReading = .finiteWorldByPeriodIdentification ∧
      0 < readout.worldPeriodValue ∧
        0 < readout.integerPeriodMultipleValue ∧
          readout.eventTimeSeparationValue =
              (readout.integerPeriodMultipleValue : Real) *
                readout.worldPeriodValue ∧
            readout.periodIdentifiedEventsRetained = true ∧
              readout.finiteWorldExistenceEstablished = true ∧
                readout.unboundedTimeRetained = false ∧
                  readout.genuineRecurringCurvatureRetained = false

def PhysicalFriedmannUnboundedCurvaturePeriodicityAt
    (readout : PhysicalSourceCosmologyReadout) : Prop :=
  PhysicalFriedmannVariableCurvatureAt readout ∧
    readout.temporalReading = .unboundedTimeWithRecurringCurvature ∧
      0 < readout.worldPeriodValue ∧
        readout.periodIdentifiedEventsRetained = false ∧
          readout.finiteWorldExistenceEstablished = false ∧
            readout.unboundedTimeRetained = true ∧
              readout.genuineRecurringCurvatureRetained = true

def PhysicalLemaitreConstantMassRedshiftAt
    (readout : PhysicalSourceCosmologyReadout) : Prop :=
  PhysicalSourceEstablishedCosmicExpansionAt readout ∧
    readout.source = .lemaitre1927NebularExpansion ∧
      readout.mechanism = .constantMassRadiusRedshiftCalibration ∧
        readout.selectedBranch = .asymptoticConstantMassExpansion ∧
          readout.model = lemaitreExpansionControlModel ∧
            readout.distinguishedSpatialCenterPresent = false ∧
              readout.homogeneousSlicingRetained = true ∧
                readout.totalMassConstant = true ∧
                  0 < readout.asymptoticPastRadiusValue ∧
                    readout.asymptoticPastRadiusValue <
                        readout.earlierRadiusValue ∧
                      readout.asymptoticPastRadiusAtInfinitePast = true ∧
                        readout.zeroRadiusInitialOriginClaimed = false ∧
                          readout.exactPeriodRadiusRedshiftRetained = true ∧
                            0 < readout.emittedLightPeriodValue ∧
                              readout.emittedLightPeriodValue <
                                  readout.observedLightPeriodValue ∧
                                readout.observedLightPeriodValue /
                                    readout.emittedLightPeriodValue =
                                      readout.laterRadiusValue /
                                        readout.earlierRadiusValue ∧
                                  readout.equivalentDopplerVelocityValue /
                                      readout.speedOfLightValue =
                                        readout.laterRadiusValue /
                                            readout.earlierRadiusValue - 1 ∧
                                    readout.nearbyVelocityDistanceApproximationRetained =
                                        true ∧
                                      0 < readout.nearbySourceDistanceValue ∧
                                        readout.selectedRadiusDerivativeValue /
                                            readout.laterRadiusValue =
                                              readout.equivalentDopplerVelocityValue /
                                                (readout.speedOfLightValue *
                                                  readout.nearbySourceDistanceValue) ∧
                                          readout.exactUniversalVelocityDistanceLawEstablished =
                                            false

def PhysicalLemaitreQualifiedNebularCalibrationAt
    (readout : PhysicalSourceCosmologyReadout) : Prop :=
  PhysicalLemaitreConstantMassRedshiftAt readout ∧
    readout.radialVelocityCatalogCount = 43 ∧
      readout.calibratedNebulaCount = 42 ∧
        readout.calibratedNebulaCount < readout.possibleNebulaCount ∧
          readout.averageNebulaDistanceMegaparsec = 19 / 20 ∧
            readout.averageNebularVelocityKilometersPerSecond = 600 ∧
              readout.weightedExpansionRateKilometersPerSecondPerMegaparsec =
                  625 ∧
                readout.unweightedExpansionRateKilometersPerSecondPerMegaparsec =
                    575 ∧
                  readout.nebularPeculiarVelocityKilometersPerSecond = 300 ∧
                    readout.absoluteMagnitudeUncertaintyValue = 2 ∧
                      readout.lowerRelativeDistanceFactor = 2 / 5 ∧
                        readout.upperRelativeDistanceFactor = 5 / 2 ∧
                          readout.sampleRestrictedCalibrationRetained = true ∧
                            readout.substantialDistanceAndVelocityErrorsRetained =
                                true ∧
                              readout.exactUniversalExpansionRateEstablished =
                                false

def PhysicalLemaitreScopedPressureAndCausationAt
    (readout : PhysicalSourceCosmologyReadout) : Prop :=
  PhysicalLemaitreQualifiedNebularCalibrationAt readout ∧
    readout.radiationPressureInGeneralEquationsRetained = true ∧
      readout.astronomicalPressureApproximationScoped = true ∧
        0 < readout.generalRadiationPressureValue ∧
          0 < readout.astronomicalMatterDensityValue ∧
            0 < readout.negligiblePressureThresholdValue ∧
              |readout.astronomicalPressureValue| <
                  readout.negligiblePressureThresholdValue *
                    readout.astronomicalMatterDensityValue ∧
                readout.pressureZeroInAllRegimes = false ∧
                  readout.radiationPressureDoesExpansionWork = true ∧
                    readout.radiationExpansionWorkValue =
                        readout.generalRadiationPressureValue *
                          readout.radiusChangeValue ∧
                      readout.radiationCauseSuggested = true ∧
                        readout.radiationCauseDerived = false ∧
                          readout.fullRadiusHistoryDeterminedByLocalVelocityLaw =
                            false

def physicalFriedmannHistoryErasedControl :=
  { physicalFriedmann1922CurvatureReadout with
    model := physicalExpansionWithoutHistoryModel }
def physicalFriedmannInterpretationErasedControl :=
  { physicalFriedmann1922CurvatureReadout with
    model := physicalExpansionWithoutInterpretationModel }
def physicalFriedmannSlicingClaimedPhysicalControl :=
  { physicalFriedmann1922CurvatureReadout with
    orthogonalSlicingPhysicallyJustified := true }
def physicalFriedmannEinsteinMatterErasedControl :=
  { physicalFriedmann1922CurvatureReadout with
    einsteinMatterDensityValue := 0 }
def physicalFriedmannDeSitterMatterConflatedControl :=
  { physicalFriedmann1922CurvatureReadout with
    deSitterMatterDensityValue := 1 }
def physicalFriedmannCriticalParameterWrongControl :=
  { physicalFriedmann1922CurvatureReadout with
    criticalCosmologicalParameterValue := 1 }
def physicalFriedmannLowerTurningRootWrongControl :=
  { physicalFriedmann1922CurvatureReadout with
    lowerTurningRadiusValue := 3 }
def physicalFriedmannForbiddenIntervalClaimedAllowedControl :=
  { physicalFriedmann1922CurvatureReadout with
    betweenRootRadiusAdmissible := true }
def physicalFriedmannFirstMonotoneOriginConflatedControl :=
  { physicalFriedmann1922CurvatureReadout with
    firstMonotoneOriginRadiusValue := 2 }
def physicalFriedmannSecondMonotoneOriginConflatedControl :=
  { physicalFriedmann1922CurvatureReadout with
    secondMonotoneOriginRadiusValue := 0 }
def physicalFriedmannPeriodicMaximumWrongControl :=
  { physicalFriedmann1922CurvatureReadout with
    periodicMaximumRadiusValue := 2 }
def physicalFriedmannPeriodicAlwaysExpandingClaimedControl :=
  { physicalFriedmann1922CurvatureReadout with
    periodicBranchGloballyExpanding := true }
def physicalFriedmannFiniteReadingClaimedUnboundedControl :=
  { physicalFriedmannFinitePeriodReadout with
    unboundedTimeRetained := true }
def physicalFriedmannUnboundedReadingClaimedFiniteControl :=
  { physicalFriedmannUnboundedPeriodReadout with
    finiteWorldExistenceEstablished := true }
def physicalFriedmannActualWorldClaimedDeterminedControl :=
  { physicalFriedmann1922CurvatureReadout with
    actualWorldUniquelyDetermined := true }
def physicalFriedmannCosmologicalConstantClaimedMeasuredControl :=
  { physicalFriedmann1922CurvatureReadout with
    cosmologicalConstantExactlyMeasured := true }
def physicalFriedmannIllustrativePeriodClaimedMeasuredControl :=
  { physicalFriedmann1922CurvatureReadout with
    illustrativePeriodEmpiricallyMeasured := true }
def physicalLemaitreSpuriousCenterRetainedControl :=
  { physicalLemaitre1927NebularReadout with
    distinguishedSpatialCenterPresent := true }
def physicalLemaitreConstantMassErasedControl :=
  { physicalLemaitre1927NebularReadout with
    totalMassConstant := false }
def physicalLemaitreZeroRadiusOriginClaimedControl :=
  { physicalLemaitre1927NebularReadout with
    asymptoticPastRadiusValue := 0
    zeroRadiusInitialOriginClaimed := true }
def physicalLemaitreExactRedshiftRatioWrongControl :=
  { physicalLemaitre1927NebularReadout with
    observedLightPeriodValue := 4 }
def physicalLemaitreNearbyVelocityApproximationErasedControl :=
  { physicalLemaitre1927NebularReadout with
    nearbyVelocityDistanceApproximationRetained := false }
def physicalLemaitreUniversalLinearLawClaimedControl :=
  { physicalLemaitre1927NebularReadout with
    exactUniversalVelocityDistanceLawEstablished := true }
def physicalLemaitreFortyThreeCatalogConflatedWithSampleControl :=
  { physicalLemaitre1927NebularReadout with
    calibratedNebulaCount := 43 }
def physicalLemaitreWeightedAndUnweightedRateConflatedControl :=
  { physicalLemaitre1927NebularReadout with
    unweightedExpansionRateKilometersPerSecondPerMegaparsec := 625 }
def physicalLemaitrePeculiarVelocityErasedControl :=
  { physicalLemaitre1927NebularReadout with
    nebularPeculiarVelocityKilometersPerSecond := 0 }
def physicalLemaitreDistanceUncertaintyErasedControl :=
  { physicalLemaitre1927NebularReadout with
    lowerRelativeDistanceFactor := 1
    upperRelativeDistanceFactor := 1 }
def physicalLemaitreExactExpansionRateClaimedControl :=
  { physicalLemaitre1927NebularReadout with
    exactUniversalExpansionRateEstablished := true }
def physicalLemaitrePressureEverywhereZeroClaimedControl :=
  { physicalLemaitre1927NebularReadout with
    pressureZeroInAllRegimes := true }
def physicalLemaitreRadiationCauseClaimedDerivedControl :=
  { physicalLemaitre1927NebularReadout with
    radiationCauseDerived := true }
def physicalLemaitreFullRadiusHistoryClaimedControl :=
  { physicalLemaitre1927NebularReadout with
    fullRadiusHistoryDeterminedByLocalVelocityLaw := true }

def physicalCosmologyPossibility :
    PossibilityStatusContext PhysicalCosmologyScopeClaim PhysicalCosmologySource
    where
  consideredPossibleAt := fun _ _ => True

def physicalCosmologyEstablishment :
    EstablishmentStatusContext
      PhysicalCosmologyScopeClaim PhysicalCosmologySource where
  establishedAt := fun claim source =>
    claim = .selectedHomogeneousExpansion ∨
      (claim = .friedmannConditionalWorldBranches ∧
          source = .friedmann1922VariableCurvature) ∨
        (claim = .lemaitreQualifiedNebularCalibration ∧
            source = .lemaitre1927NebularExpansion)

theorem physical_friedmann_selected_expansion_is_nonvacuous :
    physicalFriedmannExpansionModel.NonvacuousHomogeneousCosmicExpansionAt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, friedmann, _⟩ :=
    cosmic_expansion_distinguishes_times_radii_histories_geometries_and_controls
  exact friedmann.2

theorem physical_lemaitre_selected_expansion_is_nonvacuous :
    lemaitreExpansionControlModel.NonvacuousHomogeneousCosmicExpansionAt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, lemaitre⟩ :=
    cosmic_expansion_distinguishes_times_radii_histories_geometries_and_controls
  exact lemaitre.2

theorem physical_friedmann_variable_curvature_route_is_nonvacuous :
    PhysicalFriedmannVariableCurvatureAt
      physicalFriedmann1922CurvatureReadout := by
  refine ⟨⟨physical_friedmann_selected_expansion_is_nonvacuous, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalFriedmann1922CurvatureReadout,
      physicalFriedmannExpansionModel, physicalFriedmannExpansionContext,
      physicalTurningPolynomial, selectedModel, modelAt]

theorem physical_friedmann_finite_period_reading_is_nonvacuous :
    PhysicalFriedmannFinitePeriodIdentificationAt
      physicalFriedmannFinitePeriodReadout := by
  refine ⟨?_, ?_⟩
  · simpa [PhysicalFriedmannVariableCurvatureAt,
      PhysicalSourceEstablishedCosmicExpansionAt,
      physicalFriedmannFinitePeriodReadout,
      physicalFriedmann1922CurvatureReadout] using
        physical_friedmann_variable_curvature_route_is_nonvacuous
  · norm_num [physicalFriedmannFinitePeriodReadout,
      physicalFriedmann1922CurvatureReadout]

theorem physical_friedmann_unbounded_period_reading_is_nonvacuous :
    PhysicalFriedmannUnboundedCurvaturePeriodicityAt
      physicalFriedmannUnboundedPeriodReadout := by
  refine ⟨?_, ?_⟩
  · simpa [PhysicalFriedmannVariableCurvatureAt,
      PhysicalSourceEstablishedCosmicExpansionAt,
      physicalFriedmannUnboundedPeriodReadout,
      physicalFriedmann1922CurvatureReadout] using
        physical_friedmann_variable_curvature_route_is_nonvacuous
  · norm_num [physicalFriedmannUnboundedPeriodReadout,
      physicalFriedmann1922CurvatureReadout]

theorem physical_lemaitre_constant_mass_redshift_is_nonvacuous :
    PhysicalLemaitreConstantMassRedshiftAt
      physicalLemaitre1927NebularReadout := by
  refine ⟨⟨physical_lemaitre_selected_expansion_is_nonvacuous, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalLemaitre1927NebularReadout,
      physicalFriedmann1922CurvatureReadout,
      lemaitreExpansionControlModel, lemaitreExpansionControlContext,
      physicalFriedmannExpansionContext, selectedModel, modelAt] <;>
      simp [one_div] <;>
      rfl

theorem physical_lemaitre_qualified_nebular_calibration_is_nonvacuous :
    PhysicalLemaitreQualifiedNebularCalibrationAt
      physicalLemaitre1927NebularReadout := by
  refine ⟨physical_lemaitre_constant_mass_redshift_is_nonvacuous, ?_⟩
  norm_num [physicalLemaitre1927NebularReadout,
    physicalFriedmann1922CurvatureReadout]

theorem physical_lemaitre_scoped_pressure_and_causation_are_nonvacuous :
    PhysicalLemaitreScopedPressureAndCausationAt
      physicalLemaitre1927NebularReadout := by
  refine ⟨physical_lemaitre_qualified_nebular_calibration_is_nonvacuous, ?_⟩
  norm_num [physicalLemaitre1927NebularReadout,
    physicalFriedmann1922CurvatureReadout]

theorem friedmann_stationary_matter_and_vacuum_worlds_are_distinct :
    PhysicalFriedmannVariableCurvatureAt
        physicalFriedmann1922CurvatureReadout ∧
      physicalFriedmann1922CurvatureReadout.einsteinMatterDensityValue = 1 ∧
        physicalFriedmann1922CurvatureReadout.deSitterMatterDensityValue = 0 ∧
          ¬PhysicalFriedmannVariableCurvatureAt
              physicalFriedmannEinsteinMatterErasedControl ∧
            ¬PhysicalFriedmannVariableCurvatureAt
                physicalFriedmannDeSitterMatterConflatedControl := by
  refine ⟨physical_friedmann_variable_curvature_route_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalFriedmannVariableCurvatureAt,
      physicalFriedmannEinsteinMatterErasedControl,
      physicalFriedmannDeSitterMatterConflatedControl,
      physicalFriedmann1922CurvatureReadout]

theorem friedmann_orthogonal_slicing_is_calculational_not_physical :
    physicalFriedmann1922CurvatureReadout.orthogonalTimeSlicingChosenForCalculation =
        true ∧
      physicalFriedmann1922CurvatureReadout.orthogonalSlicingPhysicallyJustified =
          false ∧
        ¬PhysicalFriedmannVariableCurvatureAt
            physicalFriedmannSlicingClaimedPhysicalControl := by
  refine ⟨rfl, rfl, ?_⟩
  simp [PhysicalFriedmannVariableCurvatureAt,
    physicalFriedmannSlicingClaimedPhysicalControl,
    physicalFriedmann1922CurvatureReadout]

theorem friedmann_two_positive_turning_roots_exclude_intermediate_radius :
    physicalFriedmann1922CurvatureReadout.lowerTurningRadiusValue = 1 ∧
      physicalFriedmann1922CurvatureReadout.upperTurningRadiusValue = 2 ∧
        physicalTurningPolynomial physicalFriedmann1922CurvatureReadout
            physicalFriedmann1922CurvatureReadout.forbiddenBetweenRootRadiusValue <
              0 ∧
          ¬PhysicalFriedmannVariableCurvatureAt
              physicalFriedmannCriticalParameterWrongControl ∧
            ¬PhysicalFriedmannVariableCurvatureAt
                physicalFriedmannLowerTurningRootWrongControl ∧
              ¬PhysicalFriedmannVariableCurvatureAt
                  physicalFriedmannForbiddenIntervalClaimedAllowedControl := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · norm_num [physicalTurningPolynomial,
      physicalFriedmann1922CurvatureReadout]
  all_goals
    norm_num [PhysicalFriedmannVariableCurvatureAt,
      physicalFriedmannCriticalParameterWrongControl,
      physicalFriedmannLowerTurningRootWrongControl,
      physicalFriedmannForbiddenIntervalClaimedAllowedControl,
      physicalFriedmann1922CurvatureReadout, physicalTurningPolynomial]

theorem friedmann_monotone_worlds_have_distinct_zero_and_positive_origins :
    physicalFriedmann1922CurvatureReadout.firstMonotoneOriginRadiusValue = 0 ∧
      physicalFriedmann1922CurvatureReadout.secondMonotoneOriginRadiusValue =
          2 ∧
        ¬PhysicalFriedmannVariableCurvatureAt
            physicalFriedmannFirstMonotoneOriginConflatedControl ∧
          ¬PhysicalFriedmannVariableCurvatureAt
              physicalFriedmannSecondMonotoneOriginConflatedControl := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalFriedmannVariableCurvatureAt,
      physicalFriedmannFirstMonotoneOriginConflatedControl,
      physicalFriedmannSecondMonotoneOriginConflatedControl,
      physicalFriedmann1922CurvatureReadout]

theorem friedmann_periodic_branch_does_not_expand_at_all_times :
    physicalFriedmann1922CurvatureReadout.periodicMinimumRadiusValue = 0 ∧
      physicalFriedmann1922CurvatureReadout.periodicMaximumRadiusValue = 1 ∧
        physicalFriedmann1922CurvatureReadout.periodicBranchGloballyExpanding =
            false ∧
          ¬PhysicalFriedmannVariableCurvatureAt
              physicalFriedmannPeriodicMaximumWrongControl ∧
            ¬PhysicalFriedmannVariableCurvatureAt
                physicalFriedmannPeriodicAlwaysExpandingClaimedControl := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalFriedmannVariableCurvatureAt,
      physicalFriedmannPeriodicMaximumWrongControl,
      physicalFriedmannPeriodicAlwaysExpandingClaimedControl,
      physicalFriedmann1922CurvatureReadout]

theorem friedmann_finite_and_unbounded_periodic_time_readings_are_distinct :
    PhysicalFriedmannFinitePeriodIdentificationAt
        physicalFriedmannFinitePeriodReadout ∧
      PhysicalFriedmannUnboundedCurvaturePeriodicityAt
          physicalFriedmannUnboundedPeriodReadout ∧
        physicalFriedmannFinitePeriodReadout.temporalReading ≠
            physicalFriedmannUnboundedPeriodReadout.temporalReading ∧
          ¬PhysicalFriedmannFinitePeriodIdentificationAt
              physicalFriedmannFiniteReadingClaimedUnboundedControl ∧
            ¬PhysicalFriedmannUnboundedCurvaturePeriodicityAt
                physicalFriedmannUnboundedReadingClaimedFiniteControl := by
  refine ⟨physical_friedmann_finite_period_reading_is_nonvacuous,
    physical_friedmann_unbounded_period_reading_is_nonvacuous,
    by decide, ?_, ?_⟩
  all_goals
    simp [PhysicalFriedmannFinitePeriodIdentificationAt,
      PhysicalFriedmannUnboundedCurvaturePeriodicityAt,
      physicalFriedmannFiniteReadingClaimedUnboundedControl,
      physicalFriedmannUnboundedReadingClaimedFiniteControl,
      physicalFriedmannFinitePeriodReadout,
      physicalFriedmannUnboundedPeriodReadout,
      physicalFriedmann1922CurvatureReadout]

theorem friedmann_illustrative_period_does_not_determine_the_actual_universe :
    physicalFriedmann1922CurvatureReadout.illustrativeSolarMassCount =
        5 * 10 ^ (21 : Nat) ∧
      physicalFriedmann1922CurvatureReadout.illustrativeWorldPeriodYears =
          10 ^ (10 : Nat) ∧
        physicalFriedmann1922CurvatureReadout.actualWorldUniquelyDetermined =
            false ∧
          ¬PhysicalFriedmannVariableCurvatureAt
              physicalFriedmannIllustrativePeriodClaimedMeasuredControl ∧
            ¬PhysicalSourceEstablishedCosmicExpansionAt
                physicalFriedmannActualWorldClaimedDeterminedControl ∧
              ¬PhysicalSourceEstablishedCosmicExpansionAt
                  physicalFriedmannCosmologicalConstantClaimedMeasuredControl := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    simp [PhysicalFriedmannVariableCurvatureAt,
      PhysicalSourceEstablishedCosmicExpansionAt,
      physicalFriedmannIllustrativePeriodClaimedMeasuredControl,
      physicalFriedmannActualWorldClaimedDeterminedControl,
      physicalFriedmannCosmologicalConstantClaimedMeasuredControl,
      physicalFriedmann1922CurvatureReadout]

theorem lemmaitre_constant_mass_expands_from_nonzero_asymptotic_radius :
    PhysicalLemaitreConstantMassRedshiftAt
        physicalLemaitre1927NebularReadout ∧
      physicalLemaitre1927NebularReadout.asymptoticPastRadiusValue = 1 ∧
        physicalLemaitre1927NebularReadout.zeroRadiusInitialOriginClaimed =
            false ∧
          ¬PhysicalLemaitreConstantMassRedshiftAt
              physicalLemaitreConstantMassErasedControl ∧
            ¬PhysicalLemaitreConstantMassRedshiftAt
                physicalLemaitreZeroRadiusOriginClaimedControl := by
  refine ⟨physical_lemaitre_constant_mass_redshift_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalLemaitreConstantMassRedshiftAt,
      physicalLemaitreConstantMassErasedControl,
      physicalLemaitreZeroRadiusOriginClaimedControl,
      physicalLemaitre1927NebularReadout,
      physicalFriedmann1922CurvatureReadout]

theorem lemmaitre_homogeneous_coordinates_exclude_a_spurious_cosmic_center :
    physicalLemaitre1927NebularReadout.distinguishedSpatialCenterPresent =
        false ∧
      ¬PhysicalLemaitreConstantMassRedshiftAt
          physicalLemaitreSpuriousCenterRetainedControl := by
  refine ⟨rfl, ?_⟩
  simp [PhysicalLemaitreConstantMassRedshiftAt,
    physicalLemaitreSpuriousCenterRetainedControl,
    physicalLemaitre1927NebularReadout,
    physicalFriedmann1922CurvatureReadout]

theorem lemmaitre_exact_radius_redshift_is_distinct_from_nearby_approximation :
    physicalLemaitre1927NebularReadout.observedLightPeriodValue /
        physicalLemaitre1927NebularReadout.emittedLightPeriodValue =
      physicalLemaitre1927NebularReadout.laterRadiusValue /
        physicalLemaitre1927NebularReadout.earlierRadiusValue ∧
      physicalLemaitre1927NebularReadout.exactUniversalVelocityDistanceLawEstablished =
          false ∧
        ¬PhysicalLemaitreConstantMassRedshiftAt
            physicalLemaitreExactRedshiftRatioWrongControl ∧
          ¬PhysicalLemaitreConstantMassRedshiftAt
              physicalLemaitreNearbyVelocityApproximationErasedControl ∧
            ¬PhysicalLemaitreConstantMassRedshiftAt
                physicalLemaitreUniversalLinearLawClaimedControl := by
  refine ⟨by norm_num [physicalLemaitre1927NebularReadout,
    physicalFriedmann1922CurvatureReadout], rfl, ?_, ?_, ?_⟩
  · intro invalid
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ratio, _⟩ :=
      invalid
    norm_num [physicalLemaitreExactRedshiftRatioWrongControl,
      physicalLemaitre1927NebularReadout,
      physicalFriedmann1922CurvatureReadout] at ratio
    exact (by norm_num : (2 : Real) ≠ 3 / 2) ratio
  · simp [PhysicalLemaitreConstantMassRedshiftAt,
      physicalLemaitreNearbyVelocityApproximationErasedControl,
      physicalLemaitre1927NebularReadout,
      physicalFriedmann1922CurvatureReadout]
  · simp [PhysicalLemaitreConstantMassRedshiftAt,
      physicalLemaitreUniversalLinearLawClaimedControl,
      physicalLemaitre1927NebularReadout,
      physicalFriedmann1922CurvatureReadout]

theorem lemmaitre_uses_forty_two_nebulae_from_a_forty_three_object_catalog :
    physicalLemaitre1927NebularReadout.radialVelocityCatalogCount = 43 ∧
      physicalLemaitre1927NebularReadout.calibratedNebulaCount = 42 ∧
        ¬PhysicalLemaitreQualifiedNebularCalibrationAt
            physicalLemaitreFortyThreeCatalogConflatedWithSampleControl := by
  refine ⟨rfl, rfl, ?_⟩
  norm_num [PhysicalLemaitreQualifiedNebularCalibrationAt,
    physicalLemaitreFortyThreeCatalogConflatedWithSampleControl,
    physicalLemaitre1927NebularReadout,
    physicalFriedmann1922CurvatureReadout]

theorem lemmaitre_weighted_and_unweighted_rates_remain_distinct_estimates :
    physicalLemaitre1927NebularReadout.weightedExpansionRateKilometersPerSecondPerMegaparsec =
        625 ∧
      physicalLemaitre1927NebularReadout.unweightedExpansionRateKilometersPerSecondPerMegaparsec =
          575 ∧
        physicalLemaitre1927NebularReadout.averageNebularVelocityKilometersPerSecond =
            600 ∧
          ¬PhysicalLemaitreQualifiedNebularCalibrationAt
              physicalLemaitreWeightedAndUnweightedRateConflatedControl ∧
            ¬PhysicalSourceEstablishedCosmicExpansionAt
                physicalLemaitreExactExpansionRateClaimedControl := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalLemaitreQualifiedNebularCalibrationAt,
      PhysicalSourceEstablishedCosmicExpansionAt,
      physicalLemaitreWeightedAndUnweightedRateConflatedControl,
      physicalLemaitreExactExpansionRateClaimedControl,
      physicalLemaitre1927NebularReadout,
      physicalFriedmann1922CurvatureReadout]

theorem lemmaitre_peculiar_velocities_and_distance_errors_are_indispensable :
    physicalLemaitre1927NebularReadout.nebularPeculiarVelocityKilometersPerSecond =
        300 ∧
      physicalLemaitre1927NebularReadout.lowerRelativeDistanceFactor =
          (2 / 5 : Real) ∧
        physicalLemaitre1927NebularReadout.upperRelativeDistanceFactor =
            (5 / 2 : Real) ∧
          ¬PhysicalLemaitreQualifiedNebularCalibrationAt
              physicalLemaitrePeculiarVelocityErasedControl ∧
            ¬PhysicalLemaitreQualifiedNebularCalibrationAt
                physicalLemaitreDistanceUncertaintyErasedControl := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalLemaitreQualifiedNebularCalibrationAt,
      physicalLemaitrePeculiarVelocityErasedControl,
      physicalLemaitreDistanceUncertaintyErasedControl,
      physicalLemaitre1927NebularReadout,
      physicalFriedmann1922CurvatureReadout]

theorem lemmaitre_astronomical_pressure_approximation_is_not_global_zero :
    physicalLemaitre1927NebularReadout.generalRadiationPressureValue = 10 ∧
      physicalLemaitre1927NebularReadout.astronomicalPressureValue = 1 ∧
        physicalLemaitre1927NebularReadout.pressureZeroInAllRegimes = false ∧
          ¬PhysicalLemaitreScopedPressureAndCausationAt
              physicalLemaitrePressureEverywhereZeroClaimedControl := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [PhysicalLemaitreScopedPressureAndCausationAt,
    physicalLemaitrePressureEverywhereZeroClaimedControl,
    physicalLemaitre1927NebularReadout,
    physicalFriedmann1922CurvatureReadout]

theorem lemmaitre_radiation_work_suggests_but_does_not_derive_expansion_cause :
    physicalLemaitre1927NebularReadout.radiationExpansionWorkValue = 20 ∧
      physicalLemaitre1927NebularReadout.radiationCauseSuggested = true ∧
        physicalLemaitre1927NebularReadout.radiationCauseDerived = false ∧
          ¬PhysicalLemaitreScopedPressureAndCausationAt
              physicalLemaitreRadiationCauseClaimedDerivedControl ∧
            ¬PhysicalLemaitreScopedPressureAndCausationAt
                physicalLemaitreFullRadiusHistoryClaimedControl := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    simp [PhysicalLemaitreScopedPressureAndCausationAt,
      physicalLemaitreRadiationCauseClaimedDerivedControl,
      physicalLemaitreFullRadiusHistoryClaimedControl,
      physicalLemaitre1927NebularReadout,
      physicalFriedmann1922CurvatureReadout]

theorem variable_curvature_and_nebular_calibration_are_distinct_source_routes :
    PhysicalFriedmannVariableCurvatureAt
        physicalFriedmann1922CurvatureReadout ∧
      PhysicalLemaitreScopedPressureAndCausationAt
          physicalLemaitre1927NebularReadout ∧
        physicalFriedmann1922CurvatureReadout.source ≠
            physicalLemaitre1927NebularReadout.source ∧
          physicalFriedmann1922CurvatureReadout.mechanism ≠
              physicalLemaitre1927NebularReadout.mechanism ∧
            physicalFriedmann1922CurvatureReadout.selectedBranch ≠
                physicalLemaitre1927NebularReadout.selectedBranch := by
  exact ⟨physical_friedmann_variable_curvature_route_is_nonvacuous,
    physical_lemaitre_scoped_pressure_and_causation_are_nonvacuous,
    by decide, by decide, by decide⟩

theorem cosmological_expansion_source_overclaims_remain_epistemically_open :
    physicalCosmologyPossibility.TentativeAt physicalCosmologyEstablishment
        .actualWorldUniquelyDetermined
          .friedmann1922VariableCurvature ∧
      physicalCosmologyPossibility.TentativeAt physicalCosmologyEstablishment
          .cosmologicalConstantExactlyMeasured
            .friedmann1922VariableCurvature ∧
        physicalCosmologyPossibility.TentativeAt physicalCosmologyEstablishment
            .illustrativeWorldPeriodEmpiricallyMeasured
              .friedmann1922VariableCurvature ∧
          physicalCosmologyPossibility.TentativeAt physicalCosmologyEstablishment
              .allWorldBranchesExpandMonotonically
                .friedmann1922VariableCurvature ∧
            physicalCosmologyPossibility.TentativeAt physicalCosmologyEstablishment
                .periodIdentificationAndUnboundedTimeTogether
                  .friedmann1922VariableCurvature ∧
              physicalCosmologyPossibility.TentativeAt physicalCosmologyEstablishment
                  .lemaitreExpansionStartsAtZeroRadius
                    .lemaitre1927NebularExpansion ∧
                physicalCosmologyPossibility.TentativeAt physicalCosmologyEstablishment
                    .exactUniversalRecessionDistanceLaw
                      .lemaitre1927NebularExpansion ∧
                  physicalCosmologyPossibility.TentativeAt physicalCosmologyEstablishment
                      .exactUniversalExpansionRate
                        .lemaitre1927NebularExpansion ∧
                    physicalCosmologyPossibility.TentativeAt
                        physicalCosmologyEstablishment
                          .allCosmicPressureVanishes
                            .lemaitre1927NebularExpansion ∧
                      physicalCosmologyPossibility.TentativeAt
                          physicalCosmologyEstablishment
                            .radiationEstablishedAsExpansionCause
                              .lemaitre1927NebularExpansion ∧
                        physicalCosmologyPossibility.TentativeAt
                            physicalCosmologyEstablishment
                              .uniqueGlobalRadiusHistoryFromLocalLaw
                                .lemaitre1927NebularExpansion ∧
                          physicalCosmologyPossibility.TentativeAt
                              physicalCosmologyEstablishment
                                .exactObservationalDistances
                                  .lemaitre1927NebularExpansion ∧
                            physicalCosmologyPossibility.TentativeAt
                                physicalCosmologyEstablishment
                                  .spatiallyDistinguishedCosmicCenter
                                    .lemaitre1927NebularExpansion := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalCosmologyPossibility, physicalCosmologyEstablishment]

theorem
    cosmic_sources_distinguish_root_branches_periodic_time_redshift_nebular_rates_and_scope :
    PhysicalFriedmannVariableCurvatureAt
        physicalFriedmann1922CurvatureReadout ∧
      PhysicalFriedmannFinitePeriodIdentificationAt
          physicalFriedmannFinitePeriodReadout ∧
        PhysicalFriedmannUnboundedCurvaturePeriodicityAt
            physicalFriedmannUnboundedPeriodReadout ∧
          PhysicalLemaitreScopedPressureAndCausationAt
              physicalLemaitre1927NebularReadout ∧
            physicalFriedmann1922CurvatureReadout.firstMonotoneOriginRadiusValue =
                0 ∧
              physicalLemaitre1927NebularReadout.asymptoticPastRadiusValue =
                  1 ∧
                physicalLemaitre1927NebularReadout.calibratedNebulaCount =
                    42 ∧
                  physicalLemaitre1927NebularReadout.weightedExpansionRateKilometersPerSecondPerMegaparsec =
                    625 := by
  exact ⟨physical_friedmann_variable_curvature_route_is_nonvacuous,
    physical_friedmann_finite_period_reading_is_nonvacuous,
    physical_friedmann_unbounded_period_reading_is_nonvacuous,
    physical_lemaitre_scoped_pressure_and_causation_are_nonvacuous,
    rfl, rfl, rfl, rfl⟩

end

end Countermodels

end HomogeneousCosmicExpansionContext

end PhysicsLogic.Framework
