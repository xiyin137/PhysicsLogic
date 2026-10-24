# Cosmological Observation and Inference

This source map records the primary-source basis for
`Paradigm/CosmologicalInference.lean`. The active Lean file formalizes the
one independently repeated ensemble-sampling structure rather than using a
generic label such as “cosmological uncertainty.” Observer selection and
measure/clock semantics remain paper-local; their former one-client generic
interfaces are archived under `deprecated/paradigm-prototypes/`.

## Primary-source anchors

### Knox 1995

The theoretical angular power is an ensemble quantity, while the observed
multipoles are one realization. Even with zero instrumental noise and
full-sky coverage, finite mode sampling leaves nonzero estimator variance.
The Lean `EnsembleSamplingContext` therefore separates possible
realizations, the estimator on a realization, and the ensemble target.
Instrumental noise belongs to the narrower technical calculation route, not
to this neutral sampling contract. Independent sky patches enter
Scott-Srednicki-White's later area-scaling approximation and are likewise not
a premise of the shared one-realization inference.

### Weinberg 1987

Requiring gravitationally bound structures gives an observer-compatibility
bound on vacuum energy. The paper separately asks how values are distributed
inside that bound and whether the bound explains the much smaller observed
value. The Lean selection context consequently represents prior
admissibility, observer compatibility, conditioned admissibility, and
parameter identification as different propositions. Parameter identification
requires both an actual conditioned world and agreement of the parameter
across all conditioned worlds. Weinberg supplies the former for its selected
world but does not assert the latter.

### Linde, Linde, and Mezhlumian 1993

The paper distinguishes probability at a comoving point from weighting by
physical volume and studies stationarity under different time variables.
The Lean measure context therefore indexes event rankings by measure and
stationarity by both measure and clock. Possibly vacuous agreement laws are
separated from robust ranking and invariant stationarity: the substantive
notions require two distinct admissible choices and an actual ranking or
stationary-distribution witness. Linde-Linde-Mezhlumian establishes existence
separately for two selected clocks while obtaining different distributions;
it does not assert invariant stationarity of one common distribution.

### Archived horizon-observation prototype

An earlier abstraction combined Guth's horizon discussion with Knox's
one-sky inference into a generic bounded-access model of globally distinct
worlds agreeing on every accessible prediction. The primary-source audit did
not support that composition: Guth analyzes causal disconnection of precursor
regions, whereas Knox analyzes sampling variation of one sky. Neither paper
constructs the prototype's two-world observational-equivalence contract. The
abstraction and its countermodels are therefore archived under
`deprecated/paradigm-prototypes/` and are not active cosmological semantics.
Knox now independently realizes only the weaker
`ObservableAvailabilityContext`: a possible sky has an inhabited selected
multipole sector. That statement does not add an observer, apparatus,
performed measurement, prediction agreement, causal horizon, or global-world
equivalence.

## Checked distinctions

- exact, noise-free measurement of one realization does not eliminate
  sampling variation relative to an ensemble target;
- sampling variation requires distinct possible estimates without assuming
  an independently observable cosmological replica;
- correct observer conditioning preserves both prior admissibility and
  observer compatibility;
- a selected conditioned world makes conditioning nonvacuous;
- agreement of parameter values over an empty conditioned class does not
  identify a parameter;
- an observer-selection bound need not identify a unique observed parameter;
- two admissible cosmological measures may disagree about whether an event
  ranking holds;
- empty and singleton measure classes can satisfy an agreement law without
  establishing a robust ranking;
- stationarity under one admissible time parametrization need not be
  clock-invariant;
- empty and singleton clock classes can satisfy an agreement law without
  establishing invariant stationarity;
