# Source-Qualified Canonical Gibbs Normalization

`PhysicsLogic/Framework/CanonicalGibbsNormalization.lean` formalizes the
precise overlap between Jaynes's original 1957 maximum-entropy derivation and
Metropolis et al.'s original 1953 canonical configuration-space average.

The proof-free context fixes the physical system, state domain, energy,
probability assignment or density, regime, inverse-temperature parameter,
positive partition value, source branch, and actual normalization functional.
An inhabited source-qualified result requires

```text
w(x) = exp(-beta E(x)),
Z = N[w] > 0,
p(x) = w(x) / Z,
N[p] = 1.
```

Here `N` is not an opaque canonical label: Jaynes supplies the finite
enumerated-energy sum, while Metropolis supplies the configuration-space
measure integral. Every admissible selected-state probability or density is
strictly positive. The common contract does not assume that an inverse
temperature is positive or that a probability density is at most one.

## Jaynes 1957

Part I, pp. 621-624, equations (2.4), (2.6), and (2.7) give

```text
p_i = exp(-lambda - mu E_i),
lambda = log Z,
Z = sum_i exp(-mu E_i).
```

The Lean adapter proves the actual pointwise identity
`p_i = exp(-mu E_i) / Z` and then proves that the finite probability sum is
one. Its independent source relation also retains constrained
maximum-entropy inference, the selected physical energy enumeration, the
mean-energy constraint, epistemic probability, and the explicit absence of a
microscopic-dynamics derivation.

The physical witness has `mu = -1`, energy levels `0` and `log 2`,
partition value `3`, and probabilities `1/3` and `2/3`. Its negative energy
multiplier proves that positivity of `beta` cannot be silently imported into
the common framework.

## Metropolis et al. 1953

Journal p. 1088, equation (2), begins with the canonical phase-space average

```text
<F> = integral(F exp(-E/kT)) / integral(exp(-E/kT)).
```

The separate assumption of velocity-independent forces allows the momentum
integrals to cancel, leaving the finite periodic configuration-space
integral. The paper-local Lean result retains positive `kT`, the positive
partition denominator, admissible configuration density, normalization
against the actual measure, and the Boltzmann-weighted observable numerator.
Its inverse temperature is specifically `beta = 1/kT`; Jaynes's
maximum-entropy premise is not imported.

The physical witness assigns measure `1/2` to each of two representative
configurations with energies `0` and `log 2`. It has partition value `3/4`,
normalized densities `4/3` and `2/3`, observable values `0` and `3`, and
canonical observable average `1`. A normalized continuous density greater
than one is therefore possible without violating probability normalization.

Pairwise detailed balance, accessibility, asymptotic sampling, finite
convergence rates, physical molecular dynamics, and the exact
thermodynamic-limit equation of state are not consequences of this canonical
target. The separate `EquilibriumSampling.lean` component continues to carry
the actual proposal, acceptance, balance, accessibility, and convergence
argument.

Value-bearing countermodels reject the wrong normalization branch, zero
partition, incorrect discrete probabilities, invented Jaynes dynamics,
missing Metropolis momentum separation, an incorrect observable numerator,
detailed balance inferred from the target alone, finite-time convergence,
an invented thermodynamic limit, and a source-sensitive explanation lacking
its independently supplied original derivation.

## Finite Driven-Work Realization

The neutral `FiniteCanonicalData` interface is also needed by the original
discrete-work cases of Jarzynski 1997 and Crooks 1999. It computes the
Boltzmann weights, finite partition sum, normalized probabilities, and free
energy directly from one inverse temperature and one energy function.
A nonempty finite state space supplies positive weights and a positive
partition sum; these are derived facts, not structure fields.

For equal inverse temperatures, a controlled energy change reweights the
initial canonical probability into the final canonical probability times
the actual partition ratio. The free-energy form requires nonzero inverse
temperature; the mean-work inequality separately requires positive inverse
temperature. Canonical preparation is not identified with Jaynes's
inferential derivation, and a canonical target alone supplies no dynamics.

`FiniteCanonicalData.pmf` and `.law` now construct an actual probability law
from these computed weights. Its normalization and its expectation as a
weighted finite-state sum are derived by the public API. The independent
driven-work and coarse-graining clients share this constructor; an additional
supplied measure cannot silently replace the canonical distribution.

## Thermal Fermion Realization

Kohn-Sham 1965 section III uses this same finite API for each fermionic
mode, with state space `{0,1}`, `beta = 1/(k_B T)` and energy generator
`(epsilon - mu) n`. The generator is grand energy, not bare physical energy.
The paper-local positive-temperature domain is stronger than the neutral
API. Its Fermi occupation, entropy, fluctuations, and grand free energy are
derived from computed probabilities. The actual product measure supplies
independent marginals; the complex spectral density, reference completeness,
summability, local functional, and caloric estimates remain paper-local.

This client does not claim Jaynes's inferential derivation or Metropolis's
configuration-integral derivation. It reuses the neutral finite normalization
and probability semantics, without expanding those source-branch enums.

The independent condensed-matter consumer selects three modes of energy
`log 2` at `beta=1, mu=0`. It computes `Z=27/8`, mean number `1`, variance
`2/3`, and entropy `3 log 3 - 2 log 2`. The fixed-one-particle sector has the
same one-body density but zero number variance and entropy `log 3`.
Conditioning the grand probabilities on that sector recovers the canonical
probabilities. It imports no paper modules or production witnesses.
