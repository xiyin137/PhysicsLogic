# Validated Numerical Prediction

## Repeated use

`PhysicsLogic/Framework/ValidatedNumericalPrediction.lean` is the narrow
inference independently used by Fermi-Pasta-Ulam 1955, Zabusky-Kruskal 1965,
and Creutz 1980. It separates a finite numerical protocol, validation checks,
an observable-specific reliability interpretation, a reported-value
calculation, and a bridge from that value to a physical prediction.

## Exact selection

The context owns the system, run, regime, observable, and reported value.
Its `selectedModel` also retains all nine paper-local relation families used
by the route. `SelectedValidatedNumericalSemanticsAt` is full equality with
that model, and every model-entailment judgment carries this equality.

FPU and Creutz instantiate fixed paper-named outputs. Zabusky-Kruskal creates
one context for each existential recurrence witness, so the shared layer does
not choose an unrecorded final state. In the near-return refinement, FPU's
observable is its first-mode-energy one-percent criterion and Zabusky-
Kruskal's observable is waveform-profile nearness; their initial states remain
inputs to evolution rather than substitutes for those observables. The
mutation theorem changes each of the five indices and each retained relation
and proves every change directly violates exact selected semantics.

## Route and boundary

The output-led established result retains the exact selected setup and the
direct protocol, validation, reliability, numerical-calculation,
representation, and prediction facts at the model's selected reported value.
It therefore exposes `SelectedNumericalResultAt` and the direct nonvacuous
route without a second witness premise. The implication-valued validation,
calculation, and interpretation contracts are reconstructed from those
outputs; they are not stored as proof wrappers in the established result.

Theory/model/world grounding uses exact model identity, the physical
pre-calculation setup, paper-local theory use, world representation, and
conditional transfer. It does not perform the protocol, validation,
calculation, or prediction bridge. Discretization, convergence, Monte Carlo
kernels, recurrence, Wilson loops, and continuum transfer remain paper-local.

The established prediction alone realizes the proof-free
`Paradigm/ComputationalEvidence.ComputationalEvidenceContext`. That adapter
retains model scope, run representation and execution, result production,
selected validation, and claim support. It deliberately has no mathematical-
certification, physical-establishment, or cross-regime-transfer field. Papers
that explicitly discuss proof status must construct the separate
`MathematicalCertificationContext`; the general technical framework does not
manufacture a constant-false proof relation.

Countermodels enforce both dependency directions. An existential result for
a value different from the selected reported value cannot establish the
prediction. A selected setup can be grounded while reliability and the
prediction fail, whereas protocol, checks, reliability, and direct numerical
outputs cannot ground a model whose selected physical setup is false.
