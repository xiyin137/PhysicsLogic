# Correlation-Decay Channel

`PhysicsLogic/Framework/CorrelationDecayChannel.lean` is the narrow
large-distance channel contract independently realized by
Kosterlitz-Thouless 1973 and Hastings-Koma 2006. It formalizes one logical
pattern:

```text
selected valid correlation channel
  + nonnegative bound beyond a selected separation
  + positive algebraic exponent or positive exponential rate
  + a nonzero witness outside the core
  => that selected channel tends to zero at large distance
```

## Shared Route

`CorrelationDecayChannelContext` retains the selected description, regime,
channel, minimum separation, algebraic offset and scale, algebraic exponent,
exponential rate, prefactor, actual correlation-norm readout, and validity
relation. `CorrelationDecayEnvelopeKind` keeps the algebraic and exponential
routes separate. `CorrelationDecayRouteAt .algebraic` means
`NonvacuousAlgebraicCorrelationDecayAt`; the exponential branch means
`NonvacuousExponentialCorrelationDecayAt`.

The branch-independent direct endpoint is
`NonvacuousSuppressedCorrelationChannelAt`: some selected-channel value
beyond the cutoff is nonzero, and the same selected readout tends to zero.
The endpoint does not say anything about another correlation channel.

## Structural Explanation

`CorrelationDecayChannelConstraint` retains the selected description, regime,
channel, cutoff, all envelope parameters, the correlation-norm function, and
the explicit envelope kind. `SuppressedCorrelationChannelPhenomenon` retains
only the selected nonvacuously suppressed channel. A candidate satisfies the
ordinary structural constraint only through the corresponding nonvacuous
algebraic or exponential route.

The source-sensitive refinement pairs the same constraint with one typed
paper-local derivation and an independent realization relation.
`source_structural_correlation_decay_explanation_exposes_derivation` prevents
the common asymptotic endpoint from manufacturing source provenance. A checked
countermodel has a complete algebraic route and ordinary explanation but an
always-false source relation, so it has no source-sensitive explanation.

## Paper Realizations

Kosterlitz-Thouless uses the algebraic branch for the spin-wave factor only.
Its typed source token retains positive-temperature source scope and the
power law beyond the vortex core. Decay of that factor still requires the
paper-local vortex limit and factorization bridge before it says anything
about the full planar-spin correlator.

Hastings-Koma uses the selected power-law or exponential branch for the
ground-sector-corrected bosonic correlation. Its typed source token retains
the printed corrected-correlation formula, including the selected branch and
all-positive-separation domain. The source-sensitive theorem also requires an
independently nonzero selected corrected value; an upper bound alone does not
create that witness. It does not establish decay of the unsubtracted bosonic
correlation.

## Exclusions

The framework defines no lattice Hamiltonian, vortex factorization,
ground-sector projector, spectral filter, thermodynamic-limit transfer, or
phase interpretation. It does not identify algebraic and exponential
envelopes, and it never promotes decay of one selected channel to decay of a
full, raw, or unrelated correlator.
