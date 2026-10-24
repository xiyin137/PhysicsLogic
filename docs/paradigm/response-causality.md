# Retarded Response and Temporal Support

`PhysicsLogic/Paradigm/ResponseCausality.lean` formalizes the narrow causal
content shared by pulse-response calculations. The Lean module is the formal
content; this note records its source and architectural boundaries.

## Primary-source pressure

- Nakano 1956 writes the current at observation time `t` as a convolution of
  an arbitrary electric field over pulse times ending at `t`, and obtains the
  response kernel by investigating the response to a pulse field (pp. 77-78,
  equations (1)-(4)).
- Kubo 1957 states that the response at `t` is a superposition of the effects
  of pulses at `t'` with `-infinity < t' < t`, calls the pulse response the
  after-effect function, and elevates this result to Theorem 1 (pp. 572-574,
  equations (2.8)-(2.22)).

The archived originals and search-only OCR files are under
`references/paradigm/statistical-mechanics/nakano-1956/` and
`references/paradigm/statistical-mechanics/kubo-1957/`.

## Formal content

`ResponseCausalityContext` keeps six ingredients separate:

1. temporal order (`notLaterThan`);
2. occurrence of the stimulus;
3. occurrence of the response;
4. dependence of a response at one time on a stimulus at another;
5. temporal support of the selected response kernel;
6. the physical regime in which those relations are asserted.

`PastSupportedResponseAt` says every declared dependence has a source no
later than the response. `ResponseDependenceWitnessAt` requires an occurring
stimulus, an occurring response, and an actual dependence. Their conjunction
is `RetardedResponseAt`, so an empty dependence relation cannot satisfy the
substantive notion merely by vacuity.

The calculation route is also explicit. `KernelPastSupportedAt` gives the
kernel's temporal support, `KernelRepresentsResponseAt` identifies dependence
with occurrence plus kernel support, and `KernelResponseWitnessAt` supplies a
realized pair. Lean checks that these three inputs imply
`RetardedResponseAt`, and that retarded response excludes a witnessed future
dependence.

## Enforced boundaries

Finite countermodels establish that:

- empty dependence is past-supported but not retarded;
- a future-supported kernel may have real stimulus and response witnesses but
  is not retarded;
- stimulus and response occurrence do not by themselves establish dependence;
- retarded response does not imply a unique deterministic response value.

The module does not import or identify `Paradigm/Causality.lean` or
`Paradigm/CausalLocality.lean`. Temporal support is not controlled
interventionist influence and is not no-superluminal signalling. Likewise, a
positive-imaginary-frequency prescription is not promoted to retarded
response without a paper-local bridge to time-supported dependence.

Nakano and Kubo independently realize the paradigm through paper-local
adapters. Their imported integral calculations expose past kernel support,
exact dependence representation, and a nonvacuous witness; checked theorems
then derive retarded response. Kubo's operational observation qualification
remains separate from this ensemble-level temporal result.
