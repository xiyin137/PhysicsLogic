/-!
# Cosmic Variance and One-Realization Inference

A theory may predict an ensemble distribution while observation provides one
realization. Knox 1995 and Scott-Srednicki-White 1993 independently require
the same neutral distinction: possible realizations can produce different
estimates even when instrumental noise is absent, so that fixed estimator
does not recover the ensemble target from every possible realization.
This is not a quantification over alternative estimators. A rule that must
work for several unknown models has a separate obstruction: a shared
observable realization cannot decode to two distinct ensemble targets.
The statements here concern every possible realization, not almost-sure
recovery under probability laws. The finite diagnostics below are not
Gaussian CMB models or claims of statistical optimality.

Observer selection, anthropic bounds, cosmological measures, and
clock-dependent stationary distributions remain paper-local. Their former
generic interfaces had only one paper client each and are archived under
`deprecated/paradigm-prototypes/`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.CosmologicalInference

universe uModel uRealization uObservable uEstimate

structure EnsembleSamplingContext
    (Model : Type uModel) (Realization : Type uRealization)
    (Observable : Type uObservable) (Estimate : Type uEstimate) where
  possibleUnder : Realization -> Model -> Prop
  observableIn : Observable -> Realization -> Prop
  estimateFrom : Realization -> Observable -> Estimate
  ensembleTarget : Model -> Observable -> Estimate

variable
  {Model : Type uModel} {Realization : Type uRealization}
  {Observable : Type uObservable} {Estimate : Type uEstimate}

def EnsembleSamplingContext.SamplingVariationAt
    (context :
      EnsembleSamplingContext Model Realization Observable Estimate)
    (model : Model) (observable : Observable) : Prop :=
  ∃ first second,
    context.possibleUnder first model /\
      context.possibleUnder second model /\
        context.observableIn observable first /\
          context.observableIn observable second /\
            context.estimateFrom first observable ≠
              context.estimateFrom second observable

def EnsembleSamplingContext.RecoversEnsembleTargetFromEveryRealization
    (context :
      EnsembleSamplingContext Model Realization Observable Estimate)
    (model : Model) (observable : Observable) : Prop :=
  ∀ realization,
    context.possibleUnder realization model ->
      context.observableIn observable realization ->
        context.estimateFrom realization observable =
          context.ensembleTarget model observable

theorem sampling_variation_excludes_exact_recovery_from_every_realization
    (context :
      EnsembleSamplingContext Model Realization Observable Estimate)
    (model : Model) (observable : Observable)
    (variation : context.SamplingVariationAt model observable) :
    ¬context.RecoversEnsembleTargetFromEveryRealization
      model observable := by
  intro recovery
  obtain
    ⟨first, second, firstPossible, secondPossible,
      firstIn, secondIn, different⟩ := variation
  exact different
    ((recovery first firstPossible firstIn).trans
      (recovery second secondPossible secondIn).symm)

theorem sampling_variation_exhibits_distinct_possible_realizations
    (context :
      EnsembleSamplingContext Model Realization Observable Estimate)
    (model : Model) (observable : Observable)
    (variation : context.SamplingVariationAt model observable) :
    ∃ first second,
      first ≠ second /\
        context.possibleUnder first model /\
          context.possibleUnder second model /\
            context.observableIn observable first /\
              context.observableIn observable second := by
  obtain
    ⟨first, second, firstPossible, secondPossible,
      firstIn, secondIn, different⟩ := variation
  have distinct : first ≠ second := by
    intro equality
    subst second
    exact different rfl
  exact
    ⟨first, second, distinct, firstPossible, secondPossible,
      firstIn, secondIn⟩

/-- The order of quantifiers matters: after fixing a known model, a constant
rule can return its target without using any observation. This is not a rule
for inferring an unknown model's target. -/
theorem each_fixed_model_admits_a_constant_exact_rule
    (context : EnsembleSamplingContext Model Realization Observable Estimate)
    (model : Model) (observable : Observable) :
    ∃ decode : Realization → Estimate,
      ∀ realization, context.possibleUnder realization model →
        context.observableIn observable realization →
          decode realization = context.ensembleTarget model observable := by
  exact ⟨fun _ => context.ensembleTarget model observable, fun _ _ _ => rfl⟩

/-- Unlike variation of a chosen estimator, an overlapping observation with
different targets excludes every single rule that must work for both models.
The decoder receives the realization, not the unknown model. -/
theorem shared_realization_excludes_uniform_exact_decoder
    (context : EnsembleSamplingContext Model Realization Observable Estimate)
    (first second : Model) (observable : Observable)
    (realization : Realization)
    (firstPossible : context.possibleUnder realization first)
    (secondPossible : context.possibleUnder realization second)
    (accessible : context.observableIn observable realization)
    (different : context.ensembleTarget first observable ≠
      context.ensembleTarget second observable) :
    ¬∃ decode : Realization → Estimate,
      ∀ model, model = first ∨ model = second →
        ∀ sample, context.possibleUnder sample model →
          context.observableIn observable sample →
            decode sample = context.ensembleTarget model observable := by
  rintro ⟨decode, recovers⟩
  exact different
    ((recovers first (Or.inl rfl) realization firstPossible accessible).symm.trans
      (recovers second (Or.inr rfl) realization secondPossible accessible))

namespace Countermodels

/-- An observation is a number, not a tagged pair carrying the unknown model.
The two possible readings are 0 or 2 for target 1, and 4 or 6 for target 5.
This finite logical diagnostic does not specify probabilities. -/
def separatedReadingModels : EnsembleSamplingContext Bool Nat Unit Nat where
  possibleUnder reading upper :=
    if upper then reading = 4 ∨ reading = 6 else reading = 0 ∨ reading = 2
  observableIn _ reading := reading = 0 ∨ reading = 2 ∨ reading = 4 ∨ reading = 6
  estimateFrom reading _ := reading
  ensembleTarget upper _ := if upper then 5 else 1

theorem varying_estimates_can_admit_a_uniform_exact_decoder :
    (∀ model, separatedReadingModels.SamplingVariationAt model ()) ∧
      (∀ model, ¬separatedReadingModels.RecoversEnsembleTargetFromEveryRealization
        model ()) ∧
      ∃ decode : Nat → Nat,
        (decode 0 = 1 ∧ decode 2 = 1 ∧ decode 4 = 5 ∧ decode 6 = 5) ∧
        ∀ model reading, separatedReadingModels.possibleUnder reading model →
          separatedReadingModels.observableIn () reading →
            decode reading = separatedReadingModels.ensembleTarget model () := by
  have variation : ∀ model, separatedReadingModels.SamplingVariationAt model () := by
    intro model
    cases model
    · refine ⟨0, 2, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [separatedReadingModels]
    · refine ⟨4, 6, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [separatedReadingModels]
  refine ⟨variation, fun model =>
    sampling_variation_excludes_exact_recovery_from_every_realization
      separatedReadingModels model () (variation model),
    fun reading => if reading < 3 then 1 else 5, by decide, ?_⟩
  intro model reading possible _
  cases model <;> simp only [separatedReadingModels, Bool.false_eq_true,
    if_false, if_true] at possible ⊢ <;> rcases possible with rfl | rfl <;> decide

theorem separated_readings_do_not_have_cross_model_overlap :
    ¬∃ reading, separatedReadingModels.possibleUnder reading false ∧
      separatedReadingModels.possibleUnder reading true := by
  rintro ⟨reading, lower, upper⟩
  simp only [separatedReadingModels, Bool.false_eq_true, if_false, if_true] at lower upper
  rcases lower with rfl | rfl <;> simp at upper

inductive SkyRealization where
  | low
  | high
  | control
deriving DecidableEq

inductive CosmologicalModel where
  | selected
  | control
deriving DecidableEq

inductive SkyObservable where
  | power
  | control
deriving DecidableEq

inductive SkyEstimate where
  | low
  | high
  | control
deriving DecidableEq

def noiseFreeSingleSkySampling :
    EnsembleSamplingContext
      CosmologicalModel SkyRealization SkyObservable SkyEstimate where
  possibleUnder
    | .low, .selected => True
    | .high, .selected => True
    | .control, .control => True
    | _, _ => False
  observableIn
    | .power, .low => True
    | .power, .high => True
    | .control, .control => True
    | _, _ => False
  estimateFrom
    | .low, .power => .low
    | .high, .power => .high
    | .control, .control => .control
    | _, _ => .low
  ensembleTarget
    | .selected, .power => .low
    | .control, .control => .control
    | _, _ => .low

def measurementNoiseFree : SkyRealization → SkyObservable → Prop
  | .low, .power => True
  | .high, .power => True
  | .control, .control => True
  | _, _ => False

theorem sky_has_sampling_variation :
    noiseFreeSingleSkySampling.SamplingVariationAt .selected .power := by
  exact
    ⟨.low, .high, trivial, trivial, trivial, trivial, by decide⟩

theorem noise_free_single_sky_retains_cosmic_variance :
    measurementNoiseFree .low .power /\
      noiseFreeSingleSkySampling.SamplingVariationAt .selected .power /\
      ¬noiseFreeSingleSkySampling.RecoversEnsembleTargetFromEveryRealization
        .selected .power := by
  refine
    ⟨trivial, sky_has_sampling_variation,
      sampling_variation_excludes_exact_recovery_from_every_realization
        noiseFreeSingleSkySampling .selected .power
          sky_has_sampling_variation⟩

theorem cosmic_variance_distinguishes_models_realizations_observables_and_controls :
    noiseFreeSingleSkySampling.possibleUnder .low .selected /\
      noiseFreeSingleSkySampling.possibleUnder .high .selected /\
      ¬noiseFreeSingleSkySampling.possibleUnder .control .selected /\
      noiseFreeSingleSkySampling.observableIn .power .low /\
      noiseFreeSingleSkySampling.observableIn .power .high /\
      ¬noiseFreeSingleSkySampling.observableIn .control .high /\
      noiseFreeSingleSkySampling.estimateFrom .low .power = .low /\
      noiseFreeSingleSkySampling.estimateFrom .high .power = .high /\
      noiseFreeSingleSkySampling.ensembleTarget .selected .power = .low /\
      noiseFreeSingleSkySampling.possibleUnder .control .control /\
      noiseFreeSingleSkySampling.observableIn .control .control /\
      noiseFreeSingleSkySampling.estimateFrom .control .control = .control /\
      noiseFreeSingleSkySampling.ensembleTarget .control .control = .control /\
      measurementNoiseFree .control .control := by
  simp [noiseFreeSingleSkySampling, measurementNoiseFree]

end Countermodels

end PhysicsLogic.Paradigm.CosmologicalInference
