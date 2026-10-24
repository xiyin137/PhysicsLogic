# Validated Numerical Near Return

## Repeated use

`PhysicsLogic/Framework/ValidatedNumericalNearReturn.lean` captures the
finite near-return inference independently used by Fermi-Pasta-Ulam 1955 and
Zabusky-Kruskal 1965. A checked numerical protocol is interpreted as reliable
for one explicitly selected observable-neighborhood criterion, and a separate
calculation evolves the selected initial state into that same neighborhood at
positive time.

## Exact selection

The context owns the physical system, run, selected final-state witness, and
the observable-neighborhood criterion. Initial state and return time are
derived from that run. Its `selectedModel` retains those six resulting values
and all nine relation families;
`SelectedValidatedNumericalNearReturnSemanticsAt` is full equality with that
model. FPU fixes its reported state directly. Zabusky-Kruskal constructs a
fresh context for each existential recurrence state.

The sensitivity theorems reject changes to system, run, derived initial
state, derived return time, final state, selected neighborhood criterion, or
any relation family through the same selected-semantics predicate used
downstream.

The direct near-return audit is stricter than exact record retention. A finite
witness satisfies `NonvacuousValidatedNumericalNearReturnAt`, while separate
mutations of all six selected values and all nine route-used relation
families make that proposition false. This checks the semantic content itself,
not merely equality with the context's chosen record.

## Route and boundary

`NearReturnCalculation` must calculate the model's selected final state, not
an unrelated existential witness. The output-led
`EstablishedValidatedNumericalNearReturnAt` is exact selected semantics
together with `NonvacuousValidatedNumericalNearReturnAt`: the exact setup,
executed protocol, passing checks, criterion-indexed reliability, evolution
to the selected final state, and selected neighborhood relation all hold at
one model. The complete implication-valued route and its existential
near-recurrence projection are reconstructed from those direct facts.
Reliability is indexed by the exact selected neighborhood criterion; a
countermodel validates a foreign criterion while proving that the selected
return route remains unavailable. A checked adapter realizes the lower-level
validated-prediction route without flattening either result.

Thus a protocol-free implication-valued calculation may remain logically true
while failing the established direct proposition. The selected-result
predicate remains as a compatibility projection, but exhaustive shared-claim
realization no longer needs it as a second premise.

The framework now also separates the common structural explanation from its
paper-local derivation. `DirectStructuralValidatedNumericalNearReturnExplanationAt`
requires the exact selected constraint, complete applicable route, and the
distinct positive-time observable-neighborhood phenomenon. The stronger
`DirectSourceStructuralValidatedNumericalNearReturnExplanationAt` pairs that
constraint with one typed derivation and additionally requires its independent
proposition-valued realization relation. The generic source theorem starts
from the realized derivation and complete route; it consumes neither an
established near-return endpoint nor the ordinary explanation. A source
explanation exposes its derivation and entails the ordinary explanation, while
a finite countermodel retains the route, established endpoint, ordinary
explanation, and selected phenomenon with a false derivation relation. Thus
validated near return does not reconstruct how a paper derived it.

That refinement now uses the selected run itself as the lower-level regime
index. The validity relation requires the model run to equal that regime;
observable selection, protocol execution, validation, reliability,
calculation, and representation are all scoped to the same run. The former
adapter used `Unit` as a regime and declared every state observable, which did
not preserve either paper's run-indexed finite-regime semantics.
Checked projections recover the run-regime equality and selected initial
profile, while a two-run countermodel rejects treating the selected run as
valid in the untested run's regime.

Grounding is independent of route completion and requires the exact selected
pre-calculation setup. One countermodel grounds that setup while withholding
the reliability and return output; the converse countermodel supplies
protocol, checks, reliability, and a selected return output but cannot ground
the model because its physical setup is false. Exact recurrence, asymptotic
nonergodicity, equipartition failure, thermalization, the nonlinear chain,
KdV dynamics, and soliton interactions remain paper-local or outside scope.

FPU selects the first Fourier-mode-energy neighborhood at one-percent
tolerance, matching the report's statement that mode one returns within one
percent. Zabusky-Kruskal selects waveform-profile nearness, matching the
paper's statement that the solitons almost reconstruct the initial waveform.
The framework does not identify these observables. Its checked refinement to
validated numerical prediction carries that same predicate as the selected
observable and the evolved state as the reported value; it does not relabel
the initial state as the observable.

Their source-sensitive explanations also remain distinct. FPU's typed token
is realized by the finite nonlinear chain, particle-coordinate finite-
difference protocol, Fourier modal-energy analysis, total-energy and linear-
control checks, pure first-mode setup, and one-percent modal-return
calculation on reprint pp. 981 and 986. Zabusky-Kruskal's token is realized by
the checked periodic KdV computation, isolated-pulse calculation, numerical
train identification, identity-preserving interaction with unresolved close
overlap, phase focusing, and waveform-reconstruction interpretation on PRL
pp. 240-243. Neither token contains exact recurrence, asymptotic
nonthermalization, or the other paper's mechanism.

## Source-Sensitive Prediction Composition

`SourceSensitivePredictionSupportedNumericalNearReturnAt` strengthens the
framework-to-framework refinement without identifying its two historical
clients. It requires exact selection of the lower numerical-prediction model
and upper near-return model, equality with the prediction model actually
derived from that near-return model, an inhabited positive-time near return,
separately sourced prediction and return explanations, and a third
paper-specific joining derivation. Named projections recover all three
derivations, both inhabited result layers, and the actual run, physical
regime, selected observable, positive time, executed protocol, validation,
reliability, evolution, and selected neighborhood return.

FPU's handoff retains the original finite fixed-endpoint quadratic chain
equation, at-most-64-particle scope, one-tenth nonlinear-force ratio,
particle-coordinate finite differences, periodic Fourier analysis, separate
total-energy and one-percent linear-control checks, and first-mode-energy
return. The report's modal-energy formula explicitly neglects the nonlinear
potential contribution, so that approximation is now an independent formal
paper-local predicate rather than being silently identified with exact total
energy. Exact trajectories, full-state recurrence, eventual equilibration,
and universal nonergodicity remain unestablished.

Zabusky-Kruskal's handoff fixes the actual state at the reported recurrence
time as the same selected value in both composed models. It retains the
printed nonlinear dispersive KdV equation, period-two cosine data, isolated
sech-squared pulse and amplitude-width-speed formulas, delta = 0.022,
stable rectangular finite differences, exact discrete momentum, only
five-significant-figure energy conservation, first-seven-pulse comparisons,
unresolved nonlinear collisions, soliton phase focusing, and imperfect
waveform reconstruction. The second return is worse, while exact
multisoliton dynamics, exact full-state recurrence, eventual thermalization
exclusion, and complete numerical details remain open.

A concrete missing-handoff countermodel retains the distinct FPU/KdV systems,
observables, and validation protocols; 32 particles, 30,000 cycles, 100 to
99 modal-energy return, one-percent control, 0.022 dispersion, period two,
eight pulses, exact momentum, nonzero numerical-energy drift, and worsening
second waveform return. Even with the complete inhabited upper result and
both independently sourced child explanations, the false joining derivation
prevents source-sensitive composition.
