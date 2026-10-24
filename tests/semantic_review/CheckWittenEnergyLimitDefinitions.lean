import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
open PhysicsLogic.Paradigm.ThermodynamicLimit

universe u v

example (box : PeriodicCartanGaugeReadout) : box.spatialVolume = box.boxLength ^ 3 := rfl

example {V : Type u} {R : Type v} (s : PeriodicIndexData V R Real) (r : R) :
    s.finiteSpatialVolume r = (0 < (s.periodicCartanGaugeReadout r).boxLength) := rfl

example {V : Type u} {R : Type v} (s : PeriodicIndexData V R Real) (v : V) :
    s.periodicSpatialVolume v = (s.periodicCartanGaugeReadout (s.periodic v)).boxLength ^ 3 := rfl

example {V : Type u} {R : Type v} (s : PeriodicIndexData V R Real) :
    s.PeriodicSpectralGroundEnergyIdentification =
      (∀ v, IsGLB (Set.range (s.regulatedSpectralReadout (s.periodic v)).spectrum.energy)
        (s.groundStateEnergy (s.periodic v))) := rfl

example {V : Type u} {R : Type v} (s : PeriodicIndexData V R Real)
    (volume : V → Real) (limit : Filter V) :
    s.CofinalNormalizedPeriodicGroundEnergyLimit volume limit =
      (s.zeroEnergy = 0 ∧ limit.NeBot ∧ volume = s.periodicSpatialVolume ∧ (∀ v, 0 < volume v) ∧
        Filter.Tendsto volume limit Filter.atTop ∧
          Filter.Tendsto (fun v => s.groundStateEnergy (s.periodic v)) limit
            (nhds (s.infiniteVolumeGroundStateEnergyFor .periodic))) := rfl

example {V : Type u} {R : Type v} (s : PeriodicIndexData V R Real) (limit : Filter V) :
    s.CofinalPeriodicBoxGroundEnergyLimit limit =
      (s.zeroEnergy = 0 ∧ limit.NeBot ∧
        Filter.Tendsto (fun v => (s.periodicCartanGaugeReadout (s.periodic v)).boxLength ^ 3)
          limit Filter.atTop ∧
        Filter.Tendsto (fun v => s.groundStateEnergy (s.periodic v)) limit
          (nhds (s.infiniteVolumeGroundStateEnergyFor .periodic))) := rfl

open IndexSystem.ThermodynamicCountermodels

example (n : Nat) : spatialVolume n = (n : Real) + 1 := rfl
example (n : Nat) : energyAt (some n) = 1 / ((n : Real) + 1) := rfl
example : energyAt none = 0 := rfl

example (n : Nat) : fixedUnitBox n =
    ({ boxLength := 1, coordinate := 0, gaugeTranslatedCoordinate := 2 * Real.pi,
       wavefunction := fun _ => 1 } : PeriodicCartanGaugeReadout) := rfl

-- Read every relation, not just the names of the positive and zero queries.
example : finiteBrokenInfiniteRestored =
    ({ finiteDescription := some
       limitingDescription := none
       volumeAdmissible := fun n => 0 < spatialVolume n
       finiteFamilyAdmissibleFor := fun family _ =>
         family = some ∧ ∀ n, 0 < spatialVolume n
       finiteHasPropertyAt := fun description positive =>
         ∃ n, description = some n ∧
           if positive then 0 < energyAt (some n) else energyAt (some n) = 0
       limitHasPropertyAt := fun description positive =>
         description = none ∧ if positive then 0 < energyAt none else energyAt none = 0
       uniformInVolume := fun family positive =>
         ∀ n, if positive then 0 < energyAt (family n) else energyAt (family n) = 0
       thermodynamicLimitOf := fun description family =>
         description = none ∧ family = some ∧
           Filter.Tendsto spatialVolume Filter.atTop Filter.atTop ∧
             Filter.Tendsto (fun n => energyAt (family n)) Filter.atTop
               (nhds (energyAt description)) } : FiniteVolumeLimitContext Nat (Option Nat) Bool) := rfl

-- Bottom makes numerical convergence vacuous, but fails this physical domain.
example {V : Type u} {R : Type v} (s : PeriodicIndexData V R Real)
    (volume : V → Real) :
    Filter.Tendsto volume ⊥ Filter.atTop ∧
      Filter.Tendsto (fun v => s.groundStateEnergy (s.periodic v)) ⊥
        (nhds (s.infiniteVolumeGroundStateEnergyFor .periodic)) ∧
          ¬s.CofinalNormalizedPeriodicGroundEnergyLimit volume ⊥ := by
  refine ⟨Filter.tendsto_bot, Filter.tendsto_bot, ?_⟩
  intro admitted
  exact admitted.2.1.ne rfl

-- Keeping one finite volume is proper but not a large-volume limit.
example : ¬Filter.Tendsto spatialVolume (pure 0 : Filter Nat) Filter.atTop := by
  intro converges
  have above : ∀ᶠ n in (pure 0 : Filter Nat), (2 : Real) ≤ spatialVolume n :=
    (Filter.tendsto_atTop.mp converges) 2
  have impossible : (2 : Real) ≤ 1 := by
    simpa [spatialVolume] using above
  norm_num at impossible
