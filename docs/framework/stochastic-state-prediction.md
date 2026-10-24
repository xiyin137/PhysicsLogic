# Stochastic State Prediction

`PhysicsLogic/Framework/StochasticStatePrediction.lean` exports the existing
`InitialEnsemblePrediction` namespace independently of memory-kernel physics.
Mori 1965, Zwanzig 1973, and Bond et al. 1991 use the same conditional-prediction
semantics for different physical observations. The ordering index can be
physical time, discrete observations, or increasing spatial resolution.

## Actual Probability Semantics

`MarkovOn` requires a normalized initial law, a nonempty observation domain,
measurable observations, and equality almost surely of predictions given
the entire observed past and given the current state. It quantifies over
every measurable integrable real query of every selected future state.
`NonvacuousMarkovOn` also requires an actual L2 observation with positive
variance. `pastRecord` generates exactly the past information algebra; no
finite-history or current-only replacement is hidden in its definition.

`MeasurableStateClosureOn` instead requires a measurable deterministic update
valid for every initial sample. It implies Markov prediction, but the converse
fails. Reconstructing all microscopic coordinates is sufficient for closure,
not necessary.

## Conditional Inputs

An input independent of the whole history retains its actual pushforward
law after conditioning. The conditional query integral uses that law, not
an assigned covariance or an independently chosen transition density.
If the future observation is a measurable function of the current readout
and such an input, all integrable future-query predictions depend only on
the current readout. Applying this to every ordered pair yields `MarkovOn`.

The residual criterion also treats correlated future and current values.
If a future query minus a current-state predictor is known from the past,
independent of the entire current state, and has strictly positive variance,
the process is not Markov. A mean-only or pairwise-uncorrelated test cannot
replace these hypotheses.

## Physical Clients

- Mori and Zwanzig retain their existing full-state and scalar-observation
  distinctions. The memory framework composes an actual nonzero ensemble
  with exact force-state closure to obtain nonvacuous prediction.
- Bond's sharp-k preparation retains actual Gaussian increment laws,
  monotone variance, the zero baseline, and independence from the entire
  earlier resolution history. Arbitrary finite independent bands realize it.
  A three-band witness is Markov without pointwise deterministic closure.
- The Gaussian-filter control uses the same two initial Gaussian bands with
  weights `a` and `a^2`, corresponding to squared wave numbers 1 and 2 and
  squared radius `-2 log(a)`. Every one-point law is Gaussian, yet the
  history is not Markov. The actual residual variance is `1/5`.

The last control represents one nondegenerate finite-band spectrum, not
every possible spectrum or a continuum cosmological density field.
Continuous paths, absorbing boundaries, reflection, first passage, and
field-to-halo identification remain separate mathematical or physical inputs.
No white-noise limit or ontic indeterminism is inferred.

Bond's paper-local first-passage refinement also compares two actual Gaussian
Markov histories with matching one-point laws at all three observed scales.
One adds independent bands, while the other rescales the same initial
coordinate. Their first-crossing probabilities differ by a strictly positive
returned-path contribution. The shared Markov contract therefore cannot
determine a first-passage law without further transition and path information.
The actual reflection and killed-density-family logic stays paper-local;
no new shared framework is extracted from this one-paper use.

The crossing-rate refinement stays separate too. Root-and-derivative
counting measures, strictly earlier first-event selection, ensemble
intensities, and their regularity assumptions do not follow from Markov
prediction. A normalized smooth control computes repeated upcrossings
without recounting the first event. Its point-process and rate logic is
paper-local until another independent source demonstrates a shared need.

The Gaussian-gradient extension uses the existing initial-ensemble
all-integrable-query theorem with an independent residual. Its result is an
actual conditional Gaussian kernel, not merely a regression coefficient.
The same backward increment has zero mean given the earlier field and mean
F/Lambda given the current field. This checks the conditioning sigma-algebra
directly. Crossing-window integration, density representatives, continuous
sampling completeness, and law-preserving first-hit reflection remain
separate paper-local commitments; the shared prediction theorem supplies
none of them automatically.

## Survival-Conditioned Histories

Bond's paper-local extension tests the whole-past/current distinction after
conditioning on a genuine positive-probability survivor population. The
Gaussian-window field is continuous in its resolution weight, and survival
tests every intermediate resolution, not only a finite sampling. Its
positive survivor cohorts are measurable from the observed past and have
the same current-field conditional law. Nevertheless, both endpoint and
first-passage probabilities are zero in one cohort and one in the other.

The full observed past reconstructs the two initial bands in this particular
control. That is not a general assumption about non-Markov physics. Actual
conditional-expectation obstructions establish failure of full-history
sufficiency; arbitrary probability assignments at null histories cannot do
so. Equal ensemble means are compatible with that failure, and a bounded
current-averaged first-passage forecast still exists. Thus the failure is
not a theorem that every possible one-time kernel or PDE is impossible.

The finite joint-history identity and its optional density realization,
continuous survival, and cohort construction remain paper-local. The
shared framework is not expanded before another independent source needs
the same interfaces.

## Independent Reuse

The statistical-mechanics consumer constructs its own three-coordinate
variance-two Gaussian ensemble. The library computes conditional laws and
all integrable query predictions for a fresh third coordinate given two
earlier observations. A separate correlated history has exact static
coarse-grained predictions but fails Markov prediction; its actual
past-recoverable residual has variance one.

Source mutation guards retain the history, measure, integrability,
independence, variance, and physical-filter weights. The elaborated consumer
audit forbids importing paper or production countermodel witnesses.
