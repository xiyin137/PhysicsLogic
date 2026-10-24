import PhysicsLogicConsumer.CoarseGraining

set_option autoImplicit false
noncomputable section

open MeasureTheory PhysicsLogic.Framework PhysicsLogicConsumer.CoarseGraining
open scoped BigOperators

example (value : Bool) : spin value = if value then 1 else -1 := rfl
example (configuration : Outer) : coordinate configuration =
    ![spin configuration.1, spin configuration.2.1,
      spin configuration.2.2.1, spin configuration.2.2.2] := rfl
example (configuration : Outer) : magnetization configuration = ∑ site, coordinate configuration site := rfl
example (configuration : Outer) : fourSpin configuration = ∏ site, coordinate configuration site := rfl
example : star.beta = 1 := rfl
example (configuration : Micro) : star.energy configuration =
    -(Real.log 2 / 2) * spin configuration.1 * magnetization configuration.2 := rfl
example (configuration : Micro) : star.boltzmannWeight configuration =
    Real.exp (-star.beta * star.energy configuration) := rfl
example : star.partition = ∑ configuration, star.boltzmannWeight configuration := rfl
example (configuration : Micro) : star.probability configuration =
    star.boltzmannWeight configuration / star.partition := rfl
example (configuration : Outer) : reducedWeight configuration =
    ∑ hidden, star.boltzmannWeight (hidden, configuration) := rfl
example (configuration : Outer) : reducedProbability configuration =
    ∑ hidden, star.probability (hidden, configuration) := rfl
example (configuration : Outer) : reducedEnergy configuration = -Real.log (reducedWeight configuration) := rfl
example (configuration : Outer) : reducedWeightFormula configuration =
    if configuration.1 = configuration.2.1 ∧ configuration.1 = configuration.2.2.1 ∧
        configuration.1 = configuration.2.2.2 then 17 / 4
      else if fourSpin configuration = -1 then 5 / 2 else 2 := rfl
example (constant : Real) (field : Fin 4 -> Real) (coupling : Fin 4 -> Fin 4 -> Real)
    (configuration : Outer) : pairwiseEnergy constant field coupling configuration =
      constant + (∑ site, field site * coordinate configuration site) +
        ∑ left, ∑ right, coupling left right * coordinate configuration left * coordinate configuration right := rfl
example (energy : Outer -> Real) : IsPairwiseEnergy energy ↔
    ∃ constant field coupling, energy = pairwiseEnergy constant field coupling := Iff.rfl
example (energy : Outer -> Real) : fourSpinCoefficient energy =
    (∑ configuration, fourSpin configuration * energy configuration) / 16 := rfl
example : reduction = (StatisticalCoarseGraining.Data.mk star.law Prod.snd :
    StatisticalCoarseGraining.Data Micro Outer) := rfl
example : nullHiddenControl = (StatisticalCoarseGraining.Data.mk (Measure.dirac true) (fun _ => ()) :
    StatisticalCoarseGraining.Data Bool Unit) := rfl
example (value : Real) : doubledMagnetization value = 2 * value := rfl
example (model : PairwiseModel) : model.canonical.beta = 1 := rfl
example (model : PairwiseModel) : model.canonical.energy =
    pairwiseEnergy model.constant model.field model.coupling := rfl
example (model : PairwiseModel) : pairwiseLawFamily model = model.canonical.law := rfl

open MarkovDecimation

example (bond : Real) (source target : Bool) : transition bond source target =
    (1 + bond * spin source * spin target) / 2 := rfl
example (source target : Bool) : ferromagneticPairEnergy source target =
    if source = target then -Real.log 3 else 0 := rfl
example (source target : Bool) : antiferromagneticPairEnergy source target =
    if source = target then 0 else -Real.log 3 := rfl
example (bond : Real) (source target : Bool) : iteratedTransition bond 0 source target =
    if source = target then 1 else 0 := rfl
example (bond : Real) (distance : Nat) (source target : Bool) :
    iteratedTransition bond (distance + 1) source target =
      ∑ middle, iteratedTransition bond distance source middle * transition bond middle target := rfl
example (bond : Real) (distance : Nat) : correlation bond distance =
    ∑ source, ∑ target, (1 / 2 : Real) * iteratedTransition bond distance source target * spin source * spin target := rfl
example : blockTwo.domain = fun distance => ∃ retainedDistance, distance = 2 * retainedDistance := rfl
example : blockTwo.argument = fun distance => distance / 2 := rfl
example : blockTwo.prefactor = 1 := rfl
example (bond : Real) (source target middle : Bool) :
    conditionalMiddleProbability bond source target middle =
      transition bond source middle * transition bond middle target /
        transition (bond ^ 2) source target := rfl

open LimitingRegime PhysicsLogic.Paradigm.OrderedLimits Filter

example (index : Nat) : alignmentApproach index = 1 - (1 / 2 : Real) ^ (index + 1) := rfl
example : limitFamily =
    (ObservableLimitFamily.mk
      (fun steps index => correlation (alignmentApproach index) (2 ^ steps)) atTop atTop) := rfl
