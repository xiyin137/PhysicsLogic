import PhysicsLogic.GeneralRelativity.EinsteinEquations
import PhysicsLogic.SpaceTime.Hypersurfaces
import PhysicsLogic.SpaceTime.Conformal
import PhysicsLogic.SpaceTime.Geodesics
import PhysicsLogic.SpaceTime.Symmetries
import PhysicsLogic.ClassicalFieldTheory.Fields

namespace PhysicsLogic.GeneralRelativity

open SpaceTime ClassicalFieldTheory

/-- Causal event horizon: the no-escape boundary defined relative to future null
    infinity of an asymptotic structure. -/
def CausalEventHorizon {metric : SpacetimeMetric}
    (connection : ConnectionTheory metric)
    (asymp : AsymptoticStructure metric) : Set SpaceTimePoint :=
  {x | ¬∃ (γ : Curve), NullGeodesic connection γ ∧
       γ 0 = x ∧ ∃ (t : TimeScale), t > 0 ∧ γ t ∈ asymp.futureNullInfinity}

/-- General black-hole structure.

    A black hole is not merely a positive-mass solution of the Einstein
    equations.  The structure also carries an asymptotic region and a nonempty
    causal event horizon, so non-black-hole spacetimes cannot inhabit this type
    without supplying the defining no-escape structure. -/
structure BlackHole (consts : GRConstants) where
  metric : SpacetimeMetric
  connection : ConnectionTheory metric
  curvature : CurvatureTheory metric
  mass : InvariantMass
  mass_pos : mass > 0
  satisfies_efe : ∃ T, satisfiesEFE consts curvature T
  /-- Asymptotic structure used to define future null infinity. -/
  asymptoticStructure : AsymptoticStructure metric
  /-- Nonempty event horizon of this spacetime. -/
  eventHorizon : Set SpaceTimePoint
  /-- The supplied horizon is the causal no-escape horizon. -/
  eventHorizon_eq_causal :
    eventHorizon = CausalEventHorizon connection asymptoticStructure
  /-- The event horizon is nonempty. -/
  eventHorizon_nonempty : ∃ x, x ∈ eventHorizon

/-- Event horizon: boundary of causal past of future null infinity -/
def EventHorizon (consts : GRConstants) (bh : BlackHole consts)
    (asymp : AsymptoticStructure bh.metric) : Set SpaceTimePoint :=
  CausalEventHorizon bh.connection asymp

/-- The horizon stored by a `BlackHole` is its causal event horizon for the
    stored asymptotic structure. -/
theorem BlackHole.eventHorizon_eq_EventHorizon
    {consts : GRConstants} (bh : BlackHole consts) :
    bh.eventHorizon = EventHorizon consts bh bh.asymptoticStructure :=
  bh.eventHorizon_eq_causal

/-- Trapped surface: closed 2-surface where both null expansions are negative.
    Both outgoing and ingoing families of null geodesics orthogonal to S converge. -/
def TrappedSurface (_metric : SpacetimeMetric) (S : Set SpaceTimePoint) : Prop :=
  ∀ p ∈ S, ∃ (θ_out θ_in : SurfaceGravityScale), θ_out < 0 ∧ θ_in < 0

/-- Apparent horizon: outermost trapped surface at given time -/
def ApparentHorizon (consts : GRConstants) (bh : BlackHole consts) (t : TimeScale) :
    Set SpaceTimePoint :=
  {x | x 0 = t ∧ ∃ S, x ∈ S ∧ TrappedSurface bh.metric S ∧
       ∀ S', TrappedSurface bh.metric S' → (∀ y ∈ S', y 0 = t) → S' ⊆ S}

/-- Black hole region: points that cannot reach infinity -/
def BlackHoleRegion (consts : GRConstants) (bh : BlackHole consts)
    (asymp : AsymptoticStructure bh.metric) : Set SpaceTimePoint :=
  {x | ¬∃ (γ : Curve), TimelikeGeodesic bh.connection γ ∧
       γ 0 = x ∧ ∃ (t : TimeScale), t > 0 ∧ γ t ∈ asymp.futureNullInfinity}

/-- Infinitesimal variation data appearing in the black-hole first law. -/
structure BlackHoleVariation where
  /-- Variation of ADM/invariant mass. -/
  massVariation : InvariantMass
  /-- Variation of horizon area. -/
  areaVariation : AreaScale
  /-- Variation of angular momentum. -/
  angularMomentumVariation : ActionScale
  /-- Variation of charge. -/
  chargeVariation : ChargeScale
  /-- Horizon angular velocity multiplying `δJ`. -/
  angularVelocity : FrequencyScale
  /-- Electric potential multiplying `δQ`. -/
  electricPotential : PotentialScale

/-- Full variational first law:
    `δM = κ δA/(8πG) + Ω δJ + Φ δQ`.

    The equality is stated on numeric representatives because the current units
    layer is still migrating from legacy `Dimful` aliases to typed
    `Quantity dimension` values. -/
def FirstLawIdentity {consts : GRConstants} {bh : BlackHole consts}
    (surfaceGravity : (ξ : SpaceTimePoint → Fin 4 → ScalingDimension) →
      TimelikeKilling bh.connection ξ → SurfaceGravityScale) : Prop :=
  ∀ (ξ : SpaceTimePoint → Fin 4 → ScalingDimension)
      (h : TimelikeKilling bh.connection ξ)
      (δ : BlackHoleVariation),
    δ.massVariation.value =
      (surfaceGravity ξ h).value * δ.areaVariation.value /
        (8 * Real.pi * consts.G.value) +
      δ.angularVelocity.value * δ.angularMomentumVariation.value +
      δ.electricPotential.value * δ.chargeVariation.value

/-- Numeric right-hand side of the black-hole first law for a displayed
variation: `κ δA/(8πG) + Ω δJ + Φ δQ`. -/
noncomputable def firstLawVariationRHS
    (consts : GRConstants)
    (surfaceGravity : SurfaceGravityScale)
    (δ : BlackHoleVariation) : ℝ :=
  surfaceGravity.value * δ.areaVariation.value /
      (8 * Real.pi * consts.G.value) +
    δ.angularVelocity.value * δ.angularMomentumVariation.value +
    δ.electricPotential.value * δ.chargeVariation.value

/-- Numeric first-law residual, with zero meaning that the displayed
variation obeys the first-law balance for the supplied surface gravity. -/
noncomputable def firstLawVariationResidual
    (consts : GRConstants)
    (surfaceGravity : SurfaceGravityScale)
    (δ : BlackHoleVariation) : ℝ :=
  δ.massVariation.value - firstLawVariationRHS consts surfaceGravity δ

/-- Mass variation obtained by solving the first-law balance for `δM`. -/
noncomputable def firstLawSolvedMassVariation
    (consts : GRConstants)
    (surfaceGravity : SurfaceGravityScale)
    (areaVariation : AreaScale)
    (angularMomentumVariation : ActionScale)
    (chargeVariation : ChargeScale)
    (angularVelocity : FrequencyScale)
    (electricPotential : PotentialScale) : InvariantMass where
  value :=
    surfaceGravity.value * areaVariation.value /
        (8 * Real.pi * consts.G.value) +
      angularVelocity.value * angularMomentumVariation.value +
      electricPotential.value * chargeVariation.value

/-- Variation data whose mass variation is determined by the black-hole
first-law right-hand side. -/
noncomputable def firstLawSolvedVariation
    (consts : GRConstants)
    (surfaceGravity : SurfaceGravityScale)
    (areaVariation : AreaScale)
    (angularMomentumVariation : ActionScale)
    (chargeVariation : ChargeScale)
    (angularVelocity : FrequencyScale)
    (electricPotential : PotentialScale) : BlackHoleVariation where
  massVariation := firstLawSolvedMassVariation consts surfaceGravity
    areaVariation angularMomentumVariation chargeVariation angularVelocity
    electricPotential
  areaVariation := areaVariation
  angularMomentumVariation := angularMomentumVariation
  chargeVariation := chargeVariation
  angularVelocity := angularVelocity
  electricPotential := electricPotential

/-- Solving the first-law balance for `δM` gives a variation with zero
first-law residual. -/
theorem firstLawSolvedVariation_residual_zero
    (consts : GRConstants)
    (surfaceGravity : SurfaceGravityScale)
    (areaVariation : AreaScale)
    (angularMomentumVariation : ActionScale)
    (chargeVariation : ChargeScale)
    (angularVelocity : FrequencyScale)
    (electricPotential : PotentialScale) :
    firstLawVariationResidual consts surfaceGravity
      (firstLawSolvedVariation consts surfaceGravity areaVariation
        angularMomentumVariation chargeVariation angularVelocity
        electricPotential) = 0 := by
  unfold firstLawVariationResidual firstLawVariationRHS
  unfold firstLawSolvedVariation firstLawSolvedMassVariation
  ring

end PhysicsLogic.GeneralRelativity
