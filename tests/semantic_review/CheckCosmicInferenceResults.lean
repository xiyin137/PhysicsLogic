import PhysicsLogic.Paradigm.CosmologicalInference

open PhysicsLogic.Paradigm.CosmologicalInference

universe u v w z
variable {Model : Type u} {Realization : Type v} {Observable : Type w} {Estimate : Type z}

example : ∀ (context : EnsembleSamplingContext Model Realization Observable Estimate)
    (model : Model) (observable : Observable),
    context.SamplingVariationAt model observable →
      ¬context.RecoversEnsembleTargetFromEveryRealization model observable :=
  sampling_variation_excludes_exact_recovery_from_every_realization

example : ∀ (context : EnsembleSamplingContext Model Realization Observable Estimate)
    (model : Model) (observable : Observable),
    ∃ decode : Realization → Estimate,
      ∀ sample, context.possibleUnder sample model → context.observableIn observable sample →
        decode sample = context.ensembleTarget model observable :=
  each_fixed_model_admits_a_constant_exact_rule

example : ∀ (context : EnsembleSamplingContext Model Realization Observable Estimate)
    (first second : Model) (observable : Observable) (realization : Realization),
    context.possibleUnder realization first → context.possibleUnder realization second →
      context.observableIn observable realization →
      context.ensembleTarget first observable ≠ context.ensembleTarget second observable →
      ¬∃ decode : Realization → Estimate,
        ∀ model, model = first ∨ model = second →
          ∀ sample, context.possibleUnder sample model →
            context.observableIn observable sample →
              decode sample = context.ensembleTarget model observable :=
  shared_realization_excludes_uniform_exact_decoder

open Countermodels

example : (∀ model, separatedReadingModels.SamplingVariationAt model ()) ∧
    (∀ model, ¬separatedReadingModels.RecoversEnsembleTargetFromEveryRealization model ()) ∧
    ∃ decode : Nat → Nat,
      (decode 0 = 1 ∧ decode 2 = 1 ∧ decode 4 = 5 ∧ decode 6 = 5) ∧
      ∀ model reading, separatedReadingModels.possibleUnder reading model →
        separatedReadingModels.observableIn () reading →
          decode reading = separatedReadingModels.ensembleTarget model () :=
  varying_estimates_can_admit_a_uniform_exact_decoder

example : ¬∃ reading, separatedReadingModels.possibleUnder reading false ∧
    separatedReadingModels.possibleUnder reading true :=
  separated_readings_do_not_have_cross_model_overlap

#print axioms shared_realization_excludes_uniform_exact_decoder
