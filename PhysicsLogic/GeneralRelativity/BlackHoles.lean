import PhysicsLogic.GeneralRelativity.Kerr
import PhysicsLogic.SpaceTime.Hypersurfaces
import PhysicsLogic.SpaceTime.Conformal
import PhysicsLogic.SpaceTime.Geodesics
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

/-- Structure for black hole thermodynamics -/
structure BlackHoleThermodynamics (consts : GRConstants) (bh : BlackHole consts) where
  /-- Surface gravity κ at horizon -/
  surfaceGravity : (ξ : SpaceTimePoint → Fin 4 → ScalingDimension) →
    TimelikeKilling bh.connection ξ → SurfaceGravityScale
  /-- Bekenstein-Hawking entropy: S_BH = (k_B c³/4ℏG) A -/
  bekensteinHawkingEntropy : EntropyMeasure
  /-- Hawking temperature: T_H = ℏκ/(2πk_B c) -/
  hawkingTemperature : SurfaceGravityScale → TemperatureScale  -- function of κ
  /-- Horizon area as a function of time -/
  horizonArea : TimeScale → AreaScale
  /-- Positive surface gravity implies positive Hawking temperature. -/
  surface_gravity_temperature_sign : ∀ (ξ : SpaceTimePoint → Fin 4 → ScalingDimension)
      (h : TimelikeKilling bh.connection ξ),
    surfaceGravity ξ h > 0 → hawkingTemperature (surfaceGravity ξ h) > 0
  /-- Full variational first law `δM = κδA/(8πG) + ΩδJ + ΦδQ`. -/
  first_law_full : FirstLawIdentity surfaceGravity
  /-- Hawking area theorem: horizon area never decreases (classical, assuming NEC) -/
  hawking_area_theorem : ∀ (T : TensorField 4 4),
    NullEnergyCondition bh.metric T →
    ∀ (t₁ t₂ : TimeScale), t₁ ≤ t₂ → horizonArea t₁ ≤ horizonArea t₂

/-- Structure for singularity theorems -/
structure SingularityTheorems where
  /-- Penrose singularity theorem: trapped surface + NEC → geodesic incompleteness.
      Some causal geodesic cannot be extended to arbitrary parameter values. -/
  penrose_theorem : ∀ (metric : SpacetimeMetric) (ct : ConnectionTheory metric)
    (T : TensorField 4 4),
    NullEnergyCondition metric T →
    (∃ S, TrappedSurface metric S) →
    ∃ (γ : Curve), Geodesic ct γ ∧ ∃ t_max, ∀ t > t_max, γ t = γ t_max
  /-- Hawking-Penrose singularity theorem: SEC + global hyperbolicity → some
      causal geodesic is incomplete (cannot be extended indefinitely). -/
  hawking_penrose_theorem : ∀ (metric : SpacetimeMetric) (ct : ConnectionTheory metric)
    (T : TensorField 4 4),
    StrongEnergyCondition metric T →
    GloballyHyperbolic metric →
    ∃ (γ : Curve), Geodesic ct γ ∧ ∃ t_max, ∀ t > t_max, γ t = γ t_max

end PhysicsLogic.GeneralRelativity
