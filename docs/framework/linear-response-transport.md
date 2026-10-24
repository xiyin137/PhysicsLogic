# Linear-Response Transport

`PhysicsLogic/Framework/LinearResponseTransport.lean` is independently
realized by Nakano 1956 and Kubo 1957.

Its narrower regular-kernel response interface is independently realized by
Nakano 1956 and Forster-Nelson-Stephen 1977. The latter does not supply the
full equilibrium-to-transport derivation described below.

## Computed Retarded Response

`RetardedLinearResponse.convolution` integrates
`F(s) K(t-s)` over `s <= t`. `NonvacuousConvolutionAt` requires that actual
integrand to be integrable and its integral to be nonzero. Almost-everywhere
agreement of past force histories preserves both integrability and readout;
future-only forcing gives zero present response. Differentiating the
amplitude-scaled force family gives the computed convolution coefficient.
Two integrable histories superpose. Their individual nonzero responses may
cancel; the combined response is not automatically nonvacuous.

An ideal impulse uses `Measure.dirac`, not a point-height function.
`NonvacuousImpulseResponseAt` requires a nonzero induced linearized response
and unequal source and response times. The integral then derives nonzero
amplitude, nonzero kernel, and strict past support, and realizes the neutral
`ResponseCausality` contract. It also supplies an actual amplitude derivative
and a distinction from the absent probe. The closed endpoint is an explicit
mathematical convention; the physical witness avoids coincident times.

`frequencyResponse` is the positive-time transform with `exp(+i omega t)`.
Its zero-frequency value is the ordinary kernel integral. A nonvacuous
frequency readout additionally requires integrability and nonzero value.
Nakano uses this to identify the static coefficient in equation (5); FNS
evaluates the bare exponential kernel and retains its `nu0 k^2-i omega`
denominator. Neither response contract implies detailed balance, a thermal
trace, a fluctuation-dissipation normalization, an observed experiment, or
a finite-drive nonlinear solution.

The independent regular-channel consumer computes a past-force response
`1/3`, static coefficient `1/2`, frequency-3 response `(2+3i)/13`, and impulse
response `4 exp(-4)`. It checks future insensitivity and both amplitude
derivatives and cancellation without importing paper modules or production
control examples. The component audit checks each reviewed result in the
positive conclusion of two independent paper theorems, rejects explicit
assumption of that same result, and checks framework ownership and imports.
Only these reviewed component clients are distinguished from the separate
full theory/world-transfer requirement.

## Shared Route

A selected system is valid in an equilibrium linear-response regime, an
admissible protocol applies a force, and a selected flux provides the
physical readout. The declared kernel sector must contain an actual argument.
Paper-local calculations establish causal response, an
equilibrium-correlation representation of the response kernel over a
declared sector, and extraction of a represented transport value from that
kernel family.

Here the retained framework field is accepted as a retarded response only
through the explicit composition theorem
`established_transport_with_retarded_response_semantics_realizes_retarded_response`.
It consumes a paper-local `ResponseCausalityContext` and a bridge from the
retained causal-response fact to `RetardedResponseAt`. That proposition
requires past-supported dependence and a real stimulus-response witness. The
shared framework never infers temporal ordering from the historical field
name.

The proof-free calculation model retains six physical indices plus every
route-used relation, value map, and calculation predicate, for 21 fields in
total. The established result is output-led: it retains exact selected
semantics together with the inhabited setup, all three supplied calculations,
causal response, the sector-wide equilibrium-kernel representation, and the
transport readout. The three implication-valued bridges and complete route
are reconstructed from those facts. It realizes eight shared claims: exact
selected semantics, setup, the three calculations, and the three established
outputs.

`NonvacuousLinearResponseTransportAt` directly retains the inhabited setup,
three calculation facts, causal response, the full sector-wide
equilibrium-correlation representation, and transport readout. Because
`ActiveKernelSector` is part of `Setup`, these facts also yield a concrete
represented kernel witness; an empty sector cannot satisfy the endpoint.

## Scoped Derivational Reduction

The same source-ordered route has a typed projection into
`Paradigm/ReductionAndEmergence`. Three proof-free role types prevent the
projection from collapsing unlike claims. The equilibrium description retains
the selected system, regime, temperature, protocol, force, flux, kernel sector,
and response-kernel family. The driven description retains the corresponding
system, regime, protocol, force, flux, and represented transport value. A
third type retains only the scoped transport behavior to be exhibited.

Realization requires the complete inhabited equilibrium linear-response setup.
Microscopic support requires all three paper-local calculations, all three
bridge laws, and the resulting causal-response and equilibrium-kernel facts.
Macroscopic exhibition requires the actual transport extraction and physical
transport-value representation. The derivation bridge therefore follows the
paper route from an exactly selected equilibrium response description to a
represented driven transport behavior; neither matching labels nor a terminal
transport assertion can establish it by itself.

`applicable_route_realizes_equilibrium_transport_derivational_reduction`
replays those source premises directly and does not consume the established or
nonvacuous transport wrapper. A separate theorem reconstructs the route from an
established endpoint when that direction is needed. Nakano and Kubo each expose
a source-shaped direct adapter. This is derivational reduction of one selected
transport calculation, not reduction of complete equilibrium and driven
theories, emergence, multiple realization, or recovery of a nonequilibrium
ontology.

The source-sensitive form replaces the equilibrium-response role with
`LinearResponseTransportDerivationSourceConstraint`, which retains a typed
paper-local derivation and its proposition-valued realization relation. Nakano
selects `pulseThermalKernelAndStaticConductivity`; Kubo selects
`canonicalResponseRelaxationAndCorrelationAdmittance`. Both source theorems
construct the shared route from paper-local inputs and then invoke the generic
source theorem. The common transport readout therefore does not identify a
time-domain pulse/thermal-trace calculation with a canonical-relaxation and
frequency-domain correlation calculation. The source reduction exposes its
derivation relation and conservatively entails the ordinary equilibrium-
transport reduction by erasing only that relation.

## Structural Explanation

The same raw route now has a separate projection into
`Paradigm/ExplanationModes`. The ordinary
`DirectStructuralLinearResponseTransportExplanationAt` uses the exact
proof-free equilibrium-response description as its constraint and the selected
scoped transport behavior as its phenomenon. Satisfaction requires the exact
calculation and complete raw route. Necessitation derives the direct
nonvacuous transport endpoint from setup, the three calculations, and their
three bridge laws; it does not consume either an established endpoint or the
derivational-reduction bundle.

`DirectSourceStructuralLinearResponseTransportExplanationAt` replaces the
ordinary constraint with the already proof-free
`LinearResponseTransportDerivationSourceConstraint`. Nakano's
`pulseThermalKernelAndStaticConductivity` and Kubo's
`canonicalResponseRelaxationAndCorrelationAdmittance` remain distinct typed
derivations with proposition-valued raw source relations. A source explanation
exposes its source relation and entails the ordinary explanation by forgetting
provenance only. It does not identify structural explanation with
derivational reduction, or either with retarded-response semantics.

Two finite countermodels delimit the projection. A represented transport
readout without the equilibrium-correlation kernel does not recover its
derivation. Conversely, an inhabited causal response with a represented
equilibrium kernel does not establish transport when kernel-to-transport
extraction is absent. The second model also shows directly that setup and
equilibrium representation are not already a macroscopic transport result.

A third countermodel starts with the complete technical result, reconstructs
the entire applicable route, and realizes the ordinary reduction. Its source
relation is false, so it cannot realize
`DirectSourceEquilibriumTransportDerivationalReductionAt`. Endpoint and route
completion do not manufacture source provenance.

The same completed model realizes the ordinary structural explanation but not
the source-sensitive structural explanation when its source relation is false.
Thus source provenance cannot be recovered from either a completed transport
endpoint, a reconstructed route, an ordinary reduction, or an ordinary
structural explanation.

## Paper Realizations

Nakano uses arbitrary-time electric forcing, current convolution, a thermal
current-correlation kernel, and static conductivity from an integral and
spectral sum. Kubo uses weak Hamiltonian perturbation, after-effect
superposition, stationary equilibrium correlations, and admittance from the
relaxation relation.

Kubo's shared adapter consumes `CorrelationTransportConclusion`, which ends at
the equilibrium correlation, relaxation-correlation relation, oscillator
factor, stationary-fluctuation representation, and observation qualification.
Its later zero-Planck selection, kernel-limit calculation, and classical
correlation bridge remain in the broader paper-local correlation conclusion
and controlled classical-recovery adapter. Thus Kubo's transport reduction
does not silently acquire a classical-limit premise that Nakano does not use.

Both adapters expose checked equalities for all six model indices. Nakano's
are its equilibrium conductor, regime, temperature, arbitrary-time field
protocol, electric field, and selected current. Kubo's are its selected
system, near-equilibrium regime, temperature, perturbation, generalized
force, and responding observable. Kubo additionally scopes its lifted
frequency-domain kernel and admittance relations to that force and regime;
this does not impose Kubo's indexing on Nakano's time-domain relations.

Both papers expose past response-kernel support, exact representation of the
dependence relation, and a nonvacuous kernel witness. The neutral paradigm
theorem derives retarded response from those imported calculation outputs.
Their technical adapters conjoin that checked result with the source-local
current convolution or after-effect claim. The new client theorems project
retarded response back out of the completed shared transport endpoint through
the generic composition theorem. Kubo's ensemble-to-observation bridge
remains separately unresolved.

Their named nonvacuity theorems also exercise the shared transport route on a
concrete kernel argument. Kubo uses his selected frequency. Nakano's
arbitrary-time response setup supplies an actual member of its selected time
sector. These witnesses feed the equilibrium-correlation relation used by the
same kernel family from which admittance or static conductivity is extracted.

Source-specific kernel dynamics, tensor structure, thermal normalization,
and analytic calculations remain paper-local. The regular scalar operations
in `RetardedLinearResponse` are shared separately from those inputs.

Nakano's paper-local boundaries are now witnessed at value level. A nonzero
earlier pulse satisfies the current-convolution equality while its thermal
current-correlation kernel equality fails. A positive exact static
conductivity retains both the positive-time kernel integral and the
`pi hbar/(kT)` spectral factor, yet an identically zero tail cannot approach
the positive exponential one-relaxation-time profile even with positive
amplitude and decay rate. Finally, two independent subsystem energies and a
nonzero pair interaction satisfy `H = H0 + H'` while the interaction exceeds
the declared perturbative fraction of `H0`. These are paper-local
countermodels, not new shared transport assumptions.

Kubo's paper-local formula boundaries are likewise numerical. Two distinct
frequencies show that a correlation-prediction equality at the selected
frequency need not hold throughout the declared sector. A positive named
symmetric spectrum and nonzero current insertion do not establish the
ordered density/current/current trace; conversely, a valid scalar trace does
not supply its `pi g^s` cosine and `pi(g^a/i)` negative-sine transforms. A
sector-wide typed predictor with positive inverse temperature and the correct
zero-`hbar omega` continuation still fails the explicit symmetric and
antisymmetric Theorem-5 tensor equations. No `Unit` truth table is used for
these distinctions.

## Original-Source Physical Controls

The neutral shared inference remains unchanged. Separate proof-free,
source-valued readouts retain Nakano's and Kubo's distinct physical formulas,
with typed paper, derivation, and branch selections rather than proposition
labels standing in for numerical content.

Nakano's branches retain strictly retarded pulse support, the actual current
convolution, `beta = 1/(k T)`, a positive partition-function trace, its
normalized thermal numerator, and the imaginary-time kernel. The static
branch separately retains the nondegenerate Boltzmann-weight energy-gap
quotient and the `pi hbar/(k T)` spectral-conductivity factor. A
single-relaxation-time description remains an explicitly assumed
approximation; the exact response formula does not by itself evaluate every
interacting model.

Kubo's classical branch retains the signed Poisson-bracket after-effect and
excludes a future pulse. The quantum branch retains the removable static
oscillator limit and both conductivity-tensor channels: the symmetric real
noise spectrum and antisymmetric imaginary spectrum, each with its original
`pi` factor. Frequency reflection makes the real part even and imaginary
part odd. Neither universal Markovianity nor strong-field transport follows
from the selected linear-response argument.

Seventeen inhabited mutations independently change causal support, current
convolution, inverse temperature, trace normalization, imaginary-time
integration, energy-gap and spectral factors, approximation status, Poisson
sign, static continuation, both tensor channels, frequency parity, and
Markovian or strong-field scope. Each changed readout fails its actual
source-facing physical predicate while the unrelated neutral transport
contract stays paper-independent.

## Grounding And Transfer

Both adapters construct a named context-derived model, prove that it retains
the paper's exact shared semantics, and consume that certificate before route
applicability. They state which paper theory uses that same model and which
physical system it represents. Their named transfer theorems expose actual
`theoryEntails` and `trueIn` judgments for every shared claim.

The generic theory/model and model/world relations require the exact selected
model and its complete equilibrium linear-response setup, including an active
kernel sector. A shared grounding
constructor consumes those premises, theory use, world representation, and
conditional transfer of the eight model claims. It consumes no response,
equilibrium-kernel, or transport calculation, no route bridge, and no
established result.

Nakano and Kubo both delegate to this constructor. Nakano supplies only his
arbitrary-field response setup. Kubo supplies `LinearResponseSetup` together
with the operational assessment that marks the observation identification as
unproved and its exact macroscopic condition as unknown. A false-setup model
is proved unable to supply grounding. A separate checked positive countermodel
has exact model selection and complete setup-grounding while the response
calculation and technical route are false.

A component-wise mutation audit changes each of the six indices and fifteen
semantic fields in turn and proves that every changed model fails exact
selection.

A separate active-route audit starts from one finite model satisfying the
entire route. It then changes all six selected indices, the kernel sector and
both value maps, and all twelve remaining relation and calculation families.
Every mutation falsifies `NonvacuousLinearResponseTransportAt`; the audit does
not rely only on whole-record inequality or vacuous implications.

An additional finite response-causality context has an occurring stimulus,
an occurring response, and an actual dependence, but its source time is later
than its response time. The complete technical transport route remains true
while `RetardedResponseAt` is false. This countermodel enforces that the
paper-local temporal-support bridge is logically indispensable.

## Exclusions

The framework defines no general retarded Green function, susceptibility,
analyticity theorem, dispersion relation, universal Green-Kubo formula,
reciprocity theorem, relaxation-time approximation, or Einstein relation.
