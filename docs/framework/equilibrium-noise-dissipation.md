# Equilibrium Noise-Dissipation

`PhysicsLogic/Framework/EquilibriumNoiseDissipation.lean` is earned by
Nyquist 1928, Callen-Welton 1951, and Kubo 1957.

The proof-free calculation model retains the selected system, regime,
temperature, force, and frequency sector; the validity, equilibrium,
dissipation, generalized-force, fluctuation, and physical-readout relations;
the paper-selected noise-value convention; the dissipation, noise, and
prediction value maps; and all three paper-local
calculation predicates. It distinguishes selected model data, route
applicability, the established relation, the containing theory, and the
represented world. These four selected indices and fifteen semantic maps,
relations, and calculation predicates form an exact nineteen-component model.
Applicability separately requires exact selected semantics and the model's
`TechnicalRouteApplicable` proposition. Its setup requires a witness in the
declared frequency sector, so the readouts and quantitative equality cannot
hold merely because the sector is empty.

`NonvacuousEquilibriumNoiseDissipationAt` is the direct output package. It
contains the inhabited equilibrium linear-dissipative setup, all three
completed paper-local calculations, sector-wide represented dissipation and
noise readouts, the paper-selected noise convention, and the sector-wide
equality with the prediction map. `EstablishedEquilibriumNoiseDissipationAt`
is definitionally exact selected semantics plus that direct package; it does
not store `RouteApplicableAt` or any implication-valued bridge. The complete
technical route remains reconstructible extensionally from the direct facts.
A finite Bool model realizes the endpoint, and exhaustive activity theorems
show that changing any of the four selected data or fifteen maps, relations,
and calculation predicates destroys the direct nonvacuous semantics.

## Canonical Transition Spectra

`ThermalTransitionSpectrum` is the shared spectral mechanism independently
needed by Callen-Welton sections II-IV and Kubo Theorem 3. Its proof-free
ensemble contains a state measure, energy function, and inverse temperature.
The partition integral and normalized exponential density are computed;
`Normalizable` explicitly requires integrability and a positive partition.
The resulting Mathlib tilted measure is proved to be a probability law.

A `TransitionSlice` contains a transition measure, endpoint states, and two
complex matrix-element functions. The integrands are

```text
F: p(initial) A(initial,final) B(final,initial)
B: p(final)   A(initial,final) B(final,initial).
```

The transition measure can describe a sum or a continuous spectral density.
Its physical spectral-resolution meaning is a separate source input; it is
not defined by restricting a product measure to a possibly null energy shell.
At a common energy gap Delta almost everywhere, the canonical weights give
`B = exp(-beta Delta) F`. For positive beta and nonzero Delta, the checked
relation is

```text
g = (F+B)/2 = E_beta(Delta) (F-B)/Delta.
```

The Planck and hyperbolic forms of `E_beta` are both proved. Distinct Hermitian
observables can have a complex cross spectrum. Positivity of self-noise uses
the additional self-adjoint-pair condition and its actual norm-square integral.

Callen-Welton's selected route now consumes this representation and the
separate printed matrix-element readouts `R=pi*omega*|Z|^2*Cminus` and
`N=|Z|^2*hbar*omega^2*Cplus`. Detailed balance, the sum/difference ratio, and
the quantum noise equality are derived. The classical comparison remains a
separate qualified input. Kubo's correlation route now derives its complex
nonzero-frequency FDT from the two separate spectral identifications.

Actual two-level models separate ordered spectra, the full transition sum,
and the symmetrized half-sum. Pauli X/Y cross correlations give imaginary
spectral weight. A centered Pauli Z in a degenerate Hamiltonian retains static
fluctuation despite its vanishing commutator. Invariant subtraction uses
equal-energy blocks, including degenerate off-diagonal entries, not merely
mean centering. The scalar value `E_beta(0)=1/beta` does not prove a full
zero-frequency FDT. Kubo's printed mixed Fourier sign is tested separately
from the consistent negative-sign spectral reconstruction.

The independent consumer constructs three energy levels and two unequal
complex transition strengths. It uses only this public API, not paper modules
or production witnesses. Finite controls do not establish dense-spectrum
golden-rule validity, an ordinary Fourier density for undamped finite systems,
analytic-strip convergence, or a measurement interpretation.

## Fixed-System Dynamics

`SpectralFamily` has one canonical ensemble and two fixed matrix kernels.
Only the spectral fibres, endpoint maps, and transition measures vary with
frequency. Both paper adapters now use this family; explicit representation
equalities tie its energies to the selected Hamiltonian and its kernels to
the selected physical observables. Kubo uses the full invariant-subtracted
operators. Callen-Welton retains one coordinate Q and matches the selected
hbar and Boltzmann constant to the generalized-Nyquist readout.

The energy-basis evolution and commutator are computed, not stored as claims:

```text
A_ij(t) = exp(i(E_i-E_j)t/hbar) A_ij
[H,A]_ij = (E_i-E_j) A_ij.
```

The checked evolution composes in time. The contribution
`p_i A_ij(t1) B_ji(t2)` depends only on `t2-t1`; at a selected gap
`Delta=hbar*omega`, the negative Fourier kernel cancels its time phase.
These statements do not prove that an arbitrary Hamiltonian has the chosen
energy representation, nor that an ordinary Fourier integral exists.

The invariant projection is equivalent to vanishing of the computed energy
commutator and is time independent. It removes entire equal-energy blocks;
the dynamic part has no invariant block. At a nonzero selected gap,
subtracting invariant parts leaves both ordered spectra unchanged. Reversing
the transition and exchanging the operators swaps forward and backward
spectra and reverses the energy gap.

Physical controls show that changing Q to 2Q only on an opposite-frequency
slice preserves its local thermal FDT but breaks the original fixed-Q line
matching. An active undamped line has constant nonzero norm and is not in
`L1(Real, volume)`. A degenerate Pauli X is time invariant despite nonzero
off-diagonal entries. These are scope boundaries, not failures of FDT.

The independent consumer additionally constructs all four nonzero matrix
elements of one three-level observable, at gaps `+/-log(2)` and
`+/-2log(2)`. It computes the forward weights `8/7, 4/7, 36/7, 9/7`, and
uses public theorems for one normalized state, all four FDT relations,
their time-phase selection, and invariant-subtraction compatibility.

Fixed system data do not by themselves establish physical spectral
resolution. The next contract makes completeness and multiplicity exact on
the declared energy window, without claiming a Hamiltonian spectral theorem.

## Canonical Spectral Bands

The state-pair measure is the product of the ensemble's base state measure
with itself. Its gap is `E(final)-E(initial)` and its two complex kernels are
the canonical populations times `A(initial,final) B(final,initial)`. Their
integrals over the inverse image of an energy band compute the canonical
ordered band weights. This restricts to a band, not to a possibly null
constant-energy shell used as a proposed conditional measure.

`BandResolution` keeps the frequency reference measure and the energy-gap
map together. `ReconstructsCanonicalOn` requires measurability, sigma
finiteness of the state measure, integrability of both raw and resolved
kernels, and equality of both band weights on every measurable sub-band of
the window. It contains no FDT equality or relaxation spectrum. These
requirements also exclude false equalities caused by totalized integrals.
`NonvacuousBandAt` adds a normalizable positive-temperature ensemble and an
actual band of nonzero forward weight.

The corresponding ordered spectra are native countably additive complex
`VectorMeasure`s. Reconstruction identifies the resolved and canonical
measures restricted to the window. It does not assert anything outside that
window, nor identify these correlation measures with a projection-valued
Hamiltonian measure. A canonical state-pair resolution is constructed using
one Dirac fibre per pair and proves the reconstruction conditions under the
stated measurable and integrable inputs.

On a nonzero-gap band, the thermal relation is

```text
(F_can(B) + B_can(B))/2 = integral_{Delta in B} E_beta(Delta) f(Delta) dnu.
```

The factor stays inside the integral, and its weighted integrability is
derived. Kubo's transport route consumes the reconstruction contract and
identifies the right side with his selected relaxation readout. Callen-Welton
retains the full coordinate-transition sum, twice the symmetrized half-sum.
The latter is not yet the force-noise variance: impedance, the Q-dot factor,
and the energy-to-frequency Jacobian remain separately identified inputs.

The reference-measure conventions are explicit. Callen-Welton's source J is
a density per energy gap, with `dDelta = hbar*domega`. The ordinary Kubo
Fourier-density reading uses the angular-frequency pushforward `domega` and
his `1/(2*pi)` transform convention. A finite atomic line measure does not
automatically satisfy either continuous-density convention. The generic band
contract permits atomic, continuous, or singular reference measures subject
to its exact convergence and reconstruction conditions; full static and
distributional Fourier statements remain separate.

An actual two-level Gibbs control doubles only the reference measure. All
Hamiltonian, temperature, observable, and local FDT data remain unchanged,
but the total forward weight is 2 instead of 1 and reconstruction fails.
The independent three-level consumer proves exact reconstruction for every
measurable band of its four-line spectrum. Its positive-band weights are
`F=44/7`, `B=13/7`, and `g=57/14`. Pulling the thermal factor out at the first
line gives `15/4`, not `57/14`. Four additional audited public API uses cover
complex spectral measures, band FDT, nonvacuity, and this averaging failure.

## Canonical Static Response

The shared imaginary-time kernel is an actual interval integral:

```text
K_beta(Delta) = integral_0^beta exp(-lambda Delta) d lambda
K_beta(0) = beta
K_beta(Delta) = (1-exp(-beta Delta))/Delta, for Delta != 0.
```

The full canonical response spectrum integrates this kernel times the
forward matrix-element integrand. At a selected gap it equals
`K_beta(Delta) F`; thermal integrability and nonvacuity follow from the
actual ordered weight. At nonzero gap it equals the existing relaxation
spectrum. At zero gap it is `beta F`, even though the commutator vanishes.
Thus `g = E_beta(Delta) C_full` holds at every gap for positive beta, but
`C_full` must not be identified with invariant-subtracted physical relaxation
at zero. Callen-Welton earns the nonzero-gap kernel corollary without being
credited with Kubo's later imaginary-time derivation or a full static
force-noise result.

The state-pair calculation identifies the invariant correlation with the
canonical forward band at zero gap. The corresponding full canonical
response band is beta times that invariant weight. Under explicit
integrability, the zero and nonzero bands add to the full response.
Kubo's original equations (3.15)-(3.17) remain paper-local:

```text
chi_iso(0) = C_full(all gaps) - beta <A_invariant B_invariant>
chi_T      = C_full(all gaps) - beta <A><B>
chi_T - chi_iso(0) = beta (<A_invariant B_invariant> - <A><B>).
```

The static route retains a normalized canonical ensemble, the selected
Hamiltonian, observables, temperature, convergent integrals, and an actual
zero-driving-frequency readout. It derives equality exactly when the
invariant correlation factorizes. The qualified ergodic-and-bath bridge
supplies this factorization, not the desired susceptibility equality.
The original large-bath discussion does not establish exact factorization
for every finite large bath. Its long-time, averaging, convergence, and
physical representation interpretations remain explicit source inputs.

Zero external driving frequency is not the zero internal spectral gap:
the isolated static readout integrates the canonical response over all
nonzero internal gaps. A two-level Pauli X control has no zero-gap weight
but isolated static response `2/(3 log(2))`. A degenerate Pauli Z control
instead has invariant weight 1, full canonical response 1, isolated
response 0, and isothermal response 1. These replace the former independently
assigned static-readout scalars. The section-4 dynamic observables have
zero invariant band and zero canonical-response band at zero gap.

`HasOrdinaryEnergyGapDensityOn` requires an exact integrable complex density
against energy-gap Lebesgue measure on the window. Its native spectral
measure must assign zero weight to every singleton. The actual static atom
of weight 1 and positive Pauli X line of weight 2/3 therefore cannot have
such a density. This does not rule out a continuum limit, coarse graining,
or regulated distributional Fourier interpretation, and a pointwise density
value is not an atom's mass.

The independent three-level consumer uses diag(0,1,2) with probabilities
`(4/7,2/7,1/7)`. It computes mean `4/7`, invariant and full response `6/7`,
isolated response `0`, and isothermal response `26/49`. The nonzero mean
makes omission of mean subtraction detectable. Six additional public-API
checks use no paper module or production countermodel witness.

## Structural Explanation

The framework now projects the completed technical route to
`StructuralExplanationContext`. The typed
`EquilibriumDissipativeConstraint` retains the selected system, regime,
temperature, generalized force, frequency sector, dissipative-value map, and
paper-local prediction map. The distinct
`FrequencyResolvedNoiseRelationPhenomenon` additionally retains the
calculated noise-value map. A candidate satisfies the constraint only when
the exact selected setup, all three calculations, both physical readouts, the
selected noise-value convention, and the sector-wide relation bridge are
applicable. The explained phenomenon requires represented dissipation and
noise values, the selected convention, and the frequency-resolved equality.

This is structural rather than causal explanation. It says that the complete
equilibrium calculation necessitates the represented relation under its
declared convention; it does not say that dissipation dynamically causes the
fluctuation, that a measurement has been performed, or that one-sided,
positive-frequency, ordered, and symmetrized spectra are interchangeable.
Nyquist, Callen-Welton, and Kubo independently realize this endpoint through
their distinct paper-local routes. Their source-facing theorems consume the
pre-endpoint calculation inputs and invoke
`applicable_route_realizes_structural_noise_dissipation_explanation`
directly. Nyquist uses frequency-local balance, matched-line mode counting,
and circuit readouts; Callen-Welton reconstructs the generalized relation from
its separate perturbative-dissipation, zero-force-fluctuation, and spectral
comparison stages; Kubo uses the exact application result, conductivity setup,
and conductivity/current-correlation calculation. None consumes
`EstablishedEquilibriumNoiseDissipationAt` or the nonvacuity endpoint. The
terminal-result projections remain compatibility theorems. A finite
countermodel retains an inhabited
equilibrium setup, all three calculation flags, and the correct numerical
equality while making both physical readouts false. The numerical relation
therefore does not by itself constitute the structural explanation.

## Source-Sensitive Explanation

The shared relation no longer erases how it was derived.
`EquilibriumNoiseDissipationSourceConstraint` is proof-free: it stores the
exact selected calculation, a typed paper-local derivation token, and the
proposition-valued interpretation of that token, but no proof or completed
noise relation. `toSourceStructuralExplanationContext` requires the token to
obtain and separately requires the ordinary equilibrium-dissipative
constraint. Its explained phenomenon is exactly the existing represented,
convention-indexed frequency relation.

Nyquist's `secondLawFilterAndTransmissionLineModes` token requires the raw
equal-temperature exchange setup, second-law frequency-balance calculation,
matched line, mode count, physical readouts, and classical relation.
Callen-Welton's `transitionAndEquilibriumSpectralSums` token requires the
perturbative dissipation sum, zero-force fluctuation sum, and their common
spectral comparison. Kubo's `responseCorrelationConductivityTheorem` token
requires the correlation-response predecessor, exact conductivity
application, and Section 7 conductivity/current-correlation calculation.
Their source theorems first derive the common applicable route and then invoke
the generic source-sensitive explanation theorem. No established shared
relation or nonvacuous endpoint is a premise.

The checked accessor
`source_structural_noise_dissipation_explanation_exposes_derivation` recovers
the paper-local derivation from any source-sensitive explanation. A separate
checked theorem,
`source_structural_noise_dissipation_explanation_entails_ordinary_explanation`,
forgets only that provenance: it retains the same selected dissipative
constraint, complete route, and frequency-scoped phenomenon as an ordinary
structural explanation.

A finite converse model has the complete applicable route, the established
frequency-resolved relation, and the explained phenomenon while interpreting
its derivation predicate as false. It therefore has no source-sensitive
structural explanation. Equal noise/dissipation outputs do not identify the
second-law circuit argument, the quantum spectral-sum argument, and the Kubo
response/correlation argument.

Theory and world membership require
`SelectedEquilibriumNoiseDissipationSetupAt`: the same exact selected model
and its valid, inhabited equilibrium linear-dissipative setup. The generic
`theory_model_inputs_establish_grounding` constructor then uses only those
facts, paper-local theory use and world representation, and conditional
claim-transfer bridges. It does not consume a dissipation calculation, an
equilibrium-noise calculation, a relation calculation, any readout bridge,
any direct readout or convention, route applicability, or the established
relation.

Nyquist uses a one-sided positive-frequency mean-square voltage spectrum.
Callen and Welton use a positive-frequency mean-square generalized-force
spectrum and separately include the oscillator zero-point factor. Kubo uses a
symmetrized current-correlation spectrum for selected tensor components. Each
adapter defines a named calculation model and
proves that it retains exactly the paper-selected data. Their grounded
certificates transfer all ten shared claims, including exact selected
semantics, the active frequency sector, and the selected noise convention.
The policy audit requires an
actual `theoryEntails` judgment rather than merely the shared claim type.

## Source-Valued Nyquist, Callen-Welton, And Kubo Witnesses

The generic framework deliberately retains only an equilibrium dissipative
setup, represented noise and dissipation values, a selected frequency sector,
and a convention-indexed relation. Separate source-valued readouts now make
the three original arguments physically distinguishable even if their names
are changed.

Nyquist's route retains equal-temperature conductors, frequency-local
second-law balance selected by a nondissipative filter, matched transmission
line, no reflections, mode counting, equipartition, and the one-sided law

```text
E^2 d nu = 4 R k T d nu.
```

His p. 113 Planck replacement keeps

```text
h nu / (exp(h nu / (k T)) - 1)
```

with zero zero-point contribution; it is not silently replaced by the later
half-quantum oscillator energy. The measured-current transfer and the claim
that microscopic carrier data enter only through resistance remain separate.
The gas-receiver kinetic-theory calculation stays expected but unperformed.

Callen and Welton instead retain a generalized force conjugate to an extensive
coordinate, zero-applied-force equilibrium, separate perturbative-transition
and equilibrium spectral sums, Boltzmann and upward/downward balance, and
power quadratic in the weak perturbation. Their oscillator factor is

```text
hbar omega / 2 + hbar omega / (exp(hbar omega / (k T)) - 1),
```

so its zero-point contribution is positive. The reduction to the classical
Nyquist form remains conditioned on high temperature or low frequency and is
approximate, not exact at all frequencies. Brownian, vacuum-radiation, and
acoustic branches stay scoped; the wall pressure variance is twice the volume
variance. Their final coherence-loss picture remains interpretive and leaves a
general theory of irreversibility as future work.

Kubo's witness retains a symmetrized spontaneous current correlation and its
conductivity relation, while refusing to identify it with an ordered trace or
with an actual joint observation. The observation bridge is qualified. The
classical kernel limit, isolated-static versus isothermal distinction,
time-reversal signs for reciprocity, full-frequency rather than projected-band
sum rule, and independent interacting Einstein relation remain explicit
boundaries.

Thirty-three source-valued mutations separately reject wrong coefficients,
missing second-law/filter/line steps, a false Nyquist half quantum, missing
spectral sums, an exact unqualified classical limit, invented completed
irreversibility theory, ordered/symmetrized collapse, observation collapse,
unqualified reciprocity, projected-band sum-rule transfer, and simple-to-
interacting Einstein collapse. Epistemic-status propositions retain the
unsupported stronger claims as unestablished.

Theory/world grounding is proved
from paper-local setup and representation premises without assuming route
applicability, an established shared result, or the final paper-local
fluctuation-dissipation calculation. A checked countermodel constructs that
grounding while both route applicability and the direct established endpoint
are false because its equilibrium-noise calculation is absent. A sensitivity
audit changes every one of
the nineteen retained components in turn and proves that the altered model is
not the selected calculation. The direct activity audit separately proves
that every such mutation destroys the nonvacuous sector-wide output. A
second countermodel makes all three
calculation predicates true over an empty sector; the missing frequency
witness still prevents establishment. Another countermodel gives a represented
noise value satisfying the numerical dissipation equality while denying the
selected convention; the technical route remains inapplicable.

The component does not define a universal Green function, susceptibility,
quantum zero-point prescription, reciprocity theorem, or Green-Kubo formula.
Those mechanisms and qualifications remain paper-local.

The paper-local countermodels are value-level as well. Nyquist retains the
positive interval, resistance, temperature, and Boltzmann domains of equation
(1), plus equal gas-bombardment and conductor noise with no completed kinetic
evaluation. Callen-Welton retains the positive-frequency quantum domain,
nonnegative dissipation, and an explicit generalized-force/extensive-variation
work relation. Kubo retains a nonzero weak force, ensemble and observed
response values, distinct isolated and isothermal admittances, an evaluated
zero-Planck kernel with a separate recovered-correlation value, a Markov
error budget, full-spectrum versus projected-band weights, and the
interaction-dependent density-fluctuation factor of the Einstein relation.
These non-implications do not depend on renamed feature labels or constant
propositions.
