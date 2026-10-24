/-!
Archived after a dependency audit found that this catch-all module coupled
unrelated density-functional and single-sky cosmology clients. Both wrappers
only renamed existing neutral contexts. Active clients now construct
`Philosophy/Determination.DeterminationContext` or
`Paradigm/CosmologicalInference.CosmicVarianceContext` directly.
-/

import PhysicsLogic.Paradigm.CosmologicalInference
import PhysicsLogic.Philosophy.Determination

/-!
# Cross-Domain Adapters

These adapters keep paper-local physical vocabularies while showing that the
neutral layer removes repeated logical machinery. They cover density
determination in condensed matter and single-realization sampling in
cosmology. Nuclear-EFT power counting remains paper-local until a second
independent paper demonstrates reuse.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.DomainAdapters

namespace DensityFunctional

open PhysicsLogic.Philosophy.Determination

universe uGroundState uDensity uCondition

structure DensityFramework
    (GroundStateDescription : Type uGroundState) (Density : Type uDensity)
    (Condition : Type uCondition) where
  densityOf : GroundStateDescription → Density
  admissibleGroundState : GroundStateDescription → Condition → Prop

variable
  {GroundStateDescription : Type uGroundState} {Density : Type uDensity}
  {Condition : Type uCondition}

def DensityFramework.toDeterminationContext
    (framework :
      DensityFramework GroundStateDescription Density Condition) :
    DeterminationContext GroundStateDescription Density Condition where
  reduce := framework.densityOf
  admissible := framework.admissibleGroundState

def DensityFramework.DensityDeterminesGroundStateAt
    (framework :
      DensityFramework GroundStateDescription Density Condition)
    (condition : Condition) : Prop :=
  ∀ left right,
    framework.admissibleGroundState left condition →
      framework.admissibleGroundState right condition →
        framework.densityOf left = framework.densityOf right →
          left = right

theorem density_uniqueness_realizes_restricted_determination
    (framework :
      DensityFramework GroundStateDescription Density Condition)
    (condition : Condition)
    (uniqueness :
      framework.DensityDeterminesGroundStateAt condition) :
    framework.toDeterminationContext.ReducedDeterminesFullAt condition :=
  uniqueness

end DensityFunctional

namespace SingleSkyCosmology

open PhysicsLogic.Paradigm.CosmologicalInference

universe uModel uSky uMultipole uEstimate

structure SkyFramework
    (Model : Type uModel) (Sky : Type uSky)
    (Multipole : Type uMultipole) (Estimate : Type uEstimate) where
  possibleSky : Sky → Model → Prop
  multipoleAccessibleOn : Multipole → Sky → Prop
  estimateOn : Sky → Multipole → Estimate
  ensemblePrediction : Model → Multipole → Estimate
  observedSky : Sky → Prop
  noiseFree : Sky → Multipole → Prop
  independentSky : Sky → Sky → Prop

variable
  {Model : Type uModel} {Sky : Type uSky}
  {Multipole : Type uMultipole} {Estimate : Type uEstimate}

def SkyFramework.toCosmicVarianceContext
    (framework : SkyFramework Model Sky Multipole Estimate) :
    CosmicVarianceContext Model Sky Multipole Estimate where
  possibleUnder := framework.possibleSky
  observableIn := framework.multipoleAccessibleOn
  estimateFrom := framework.estimateOn
  ensembleTarget := framework.ensemblePrediction
  accessible := framework.observedSky
  measurementNoiseFree := framework.noiseFree
  independentReplica := framework.independentSky

def SkyFramework.DistinctPossibleSkyEstimatesAt
    (framework : SkyFramework Model Sky Multipole Estimate)
    (model : Model) (multipole : Multipole) : Prop :=
  ∃ first second,
    framework.possibleSky first model ∧
      framework.possibleSky second model ∧
      framework.multipoleAccessibleOn multipole first ∧
      framework.multipoleAccessibleOn multipole second ∧
      framework.estimateOn first multipole ≠
        framework.estimateOn second multipole

theorem distinct_possible_skies_realize_sampling_variation
    (framework : SkyFramework Model Sky Multipole Estimate)
    (model : Model) (multipole : Multipole)
    (different :
      framework.DistinctPossibleSkyEstimatesAt model multipole) :
    framework.toCosmicVarianceContext.SamplingVariationAt
      model multipole :=
  different

theorem single_sky_sampling_variation_blocks_exact_ensemble_recovery
    (framework : SkyFramework Model Sky Multipole Estimate)
    (model : Model) (multipole : Multipole)
    (different :
      framework.DistinctPossibleSkyEstimatesAt model multipole) :
    ¬(framework.toCosmicVarianceContext).RecoversEnsembleTargetFromEveryRealization
      model multipole :=
  sampling_variation_excludes_exact_recovery_from_every_realization
    framework.toCosmicVarianceContext model multipole different

end SingleSkyCosmology

end PhysicsLogic.Paradigm.DomainAdapters
