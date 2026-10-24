# Operational Error-Disturbance

`PhysicsLogic/Framework/OperationalErrorDisturbance.lean` is independently
earned by Heisenberg 1927 and Ozawa 2003, with a third independent
source-grounded realization from Bohr's original 1935 fixed-slit argument.

The component captures an apparatus-level route: a selected preparation is
explicitly connected to the state supplied to the measurement interaction;
the interaction picks measured and disturbed observables; paper-local
predicates represent error and disturbance; a paper-local calculation
establishes a quantitative tradeoff; and a separate scope predicate excludes
identification with prepared-state dispersion.

The proof-free model has sixteen physical indices and eleven relation families.
The context owns the complete index selection: description, system, three
state roles, preparation, intervention, procedure, apparatus, two observables,
record, error, disturbance, bound, and regime. Its unique
`selectedModel` is `modelAt` at exactly those values. A candidate model cannot
change any index and certify itself against a model reconstructed from its own
fields.

`NonvacuousOperationalErrorDisturbanceAt` states the complete physical route
directly on that proof-free model. It requires a valid description, selected
preparation, a preparation-to-interaction-input bridge, performed interaction,
both observable selections, both quantitative representations, the paper-local
tradeoff, retained operational scope, and the negation of identification with
prepared-state dispersion.
The final negation is part of the formal semantics rather than a prose label.
`EstablishedOperationalErrorDisturbanceAt` is exactly selected semantics plus
this direct proposition. The implication-valued calculation and scope
interfaces are reconstructed from those outputs; they are not stored as a
possibly vacuous established result.

The complete applicable route also realizes a typed structural explanation.
`OperationalTradeoffStructuralConstraint` retains all sixteen selected
physical indices. The distinct
`OperationalErrorDisturbanceTradeoffPhenomenon` retains only the system,
interaction-input state, procedure, apparatus, measured and disturbed
observables, error, disturbance, bound, and regime that identify the
quantitative result. It omits the preparation, intervention, record,
representations, calculation, and scope relations that do the explanatory
work.

`toStructuralExplanationContext` counts the constraint as satisfied only for
the exact selected model and regime with the complete applicable route,
including qualified operational scope and exclusion of prepared-state-
dispersion identification. The theorem
`applicable_route_realizes_structural_operational_tradeoff_explanation` uses
that route directly rather than an established or nonvacuous terminal bundle.
Heisenberg, Bohr, and Ozawa each expose a paper-local direct adapter.

The source-sensitive projection retains more than the common apparatus shape.
`OperationalErrorDisturbanceSourceConstraint` stores the exact model, a typed
paper-derivation token, and a proposition interpreting that token, without
storing a proof or output. `toSourceStructuralExplanationContext` requires
both the complete ordinary route and the realized source derivation. Thus
`SourceStructuralOperationalTradeoffExplanationAt` explains the same
quantitative phenomenon while remembering which derivation produced it.
The accessor
`source_structural_operational_tradeoff_explanation_exposes_derivation`
recovers that provenance, while
`source_structural_operational_tradeoff_explanation_entails_ordinary_explanation`
forgets only the provenance and retains the same apparatus-scoped route and
tradeoff phenomenon.

Heisenberg constructs that source route directly from eight paper-local
premises: microscope setup, corrected recoil mechanism, microscope
calculation, selected-Gaussian setup and transform, role assessment, and the
addendum setup and assessment. Ozawa independently constructs it from his
system-probe setup, rms-definition calculation, local commutator/correlation
setup and calculation, generalized setup and calculation, and the formulation
setup and assessment. Bohr constructs a third source route from the actual
fixed-diaphragm setup and calculation, prepared incident plane wave, recorded
slit passage, apparatus-versus-state-dispersion distinction, and original
p. 697 diffraction formula. No source theorem accepts a shared established or
nonvacuous result as a premise.

Two checked countermodels enforce the boundary. The first declares the
apparatus tradeoff while preparation is not connected to the interaction
input; the phenomenon obtains but the route and explanation do not. The
second retains the selected setup, both quantitative representations, and the
calculated tradeoff while identifying error and disturbance with prepared-
state dispersion. That result lies outside the shared operational scope and
therefore does not realize the explanation.
A third completes the selected tradeoff and the full ordinary route while
making the source-derivation relation false. The common phenomenon still
obtains, but no source-sensitive explanation exists; common outputs therefore
cannot manufacture or identify a paper derivation.

Heisenberg fixes a gamma-ray microscope run. Its prepared electron state is
identical to the interaction input; its error is position resolution, its
disturbance is uncontrolled momentum recoil, and its paper-local calculation
is the order-Planck microscope estimate only after the proof-stage
wave/corpuscular and beam-divergence correction is supplied, with qualitative
and microscopic scope retained separately. Bohr fixes a rigidly supported slit
and photographic detection. His prepared incident plane wave is the selected
interaction input; slit width represents transverse position uncertainty,
the incident de Broglie wavelength is smaller than that width,
`p_incident * lambda = h`, and transverse momentum spread equals the local
particle-diaphragm momentum exchange. The selected two-sided order-unity
bounds preserve exactly the printed `Delta p Delta q ~ h`, without inventing
an exact coefficient or identifying the apparatus tradeoff with prepared-state
dispersions. Ozawa fixes an object-probe
measurement instance. Its prepared object
state reaches the interaction only through an explicit object-probe product
input; its RMS noise and disturbance enter the operator-measurement universal
relation, while the correlation term and generalized inequality remain
paper-local.
The shared model has no route enum: the selected procedure, apparatus,
intervention, states, quantitative outputs, and exact tradeoff and scope
predicates preserve the distinction.

Each adapter builds its named model from the context's `selectedModel`, proves
exact retention before applicability and grounding, and transfers every
shared claim through explicit theory/model/world bridges. The sixteen index
mutations and eleven relation mutations each fail exact semantic retention. A
separate finite theorem changes each selected value and falsifies a relation
that directly consumes it.
Further countermodels separate preparation plus performance from the input
bridge, performance from representation, representation from calculation,
technical completion, and physical grounding. Grounding itself requires the
exact selected measurement setup: Heisenberg supplies the gamma-microscope
setup, Bohr supplies the incident-wave preparation, recorded slit passage, and
selected local position/recoil observables, and Ozawa supplies the general
object-probe setup. It does not require any paper's error or disturbance
representation, tradeoff result, or scope result.
A no-setup model cannot be grounded, while a setup-complete model can be
grounded with all quantitative outputs and the technical route still false.

The finite sensitivity model now realizes the entire route. Its
prepared-state-dispersion identification relation is false at the selected
apparatus instance, while the other ten physical relations hold. Direct
indexed theorems show that changing any of the sixteen selected values or any
of the eleven relation families destroys the model-level nonvacuous proposition;
the audit therefore does not rely only on record inequality or isolated
predicate observations.

Heisenberg's source-anchored realization consumes journal pp. 174-175 for the
microscope setup and provisional equation-(1) tradeoff, p. 198 for the
required corrected recoil-direction mechanism, p. 180 for the distinct
Gaussian role, and pp. 196-198 for the qualified scope. Ozawa's consumes original arXiv
v1 pp. 1-3 for the preparation/device distinction, equations (7)-(8), and
equations (14)-(15). Bohr's consumes original Physical Review p. 697 for the
prepared plane-wave, fixed-support, diffraction, diaphragm-exchange, and
photographic-record logic. The EPR particle does not occur in that local
adapter. The paper separately reconstructs the original p. 699 EPR
preparation: distinct narrow slits, short incident wavelengths, two incident
and outgoing transverse momenta, and the shared preparation diaphragm's
measured momenta before and after passage. Momentum conservation and slit
geometry fix `q1 - q2` and `p1 + p2`, while `q1 + q2` and `p1 - p2` remain
undetermined. The p. 697 local slit-induced state change also realizes the
independent `Philosophy.Measurement.StateChangeMeasurementContext.DisturbsAt`
contract. A joint theorem combines that actual local disturbance, the p. 699
source preparation, and the complete shared technical route with explicit
mechanical nondisturbance of the distant particle under either later EPR
arrangement. Their grounding constructors remain independent of the completed
quantitative and scope outputs while remaining bounded by the source-declared
measurement setups.

Bohr's separated-pair calculation also independently realizes
`Framework/RemoteCorrelationPrediction.lean`. Its alternative values are
`q2=q1-(q1-q2)` and `p2=(p1+p2)-p1`, arising from mutually exclusive local
procedures with no joint performance and no assumed common remote reality.
A composition theorem simultaneously exhibits local philosophical state
change, the nonvacuous fixed-slit operational route, the nonvacuous
remote-correlation route, and mechanical nondisturbance for both later
arrangements.

The component does not define Hilbert spaces, commutators, diffraction,
Compton scattering, Gaussian packets, quadrature transducers, or experimental
confirmation. Those mechanisms and calculations remain paper-local explicit
hypotheses.

The paper-local countermodels enforce that boundary with physical readouts.
Heisenberg separates positive Compton recoil from beam-divergence correction,
apparatus disturbance from a quantitative order relation, and a selected
Gaussian product from a universal state theorem; his later witnesses retain
normalized ensembles, interference amplitudes, packet spreading, grating
probabilities, finite timing windows, and coupled-system residuals. Bohr
rejects zero slit width, a de Broglie wavelength outside the original slit
regime, incorrect incident momentum, mismatched local diaphragm recoil, and
an out-of-range order-Planck product; two distinct physically valid readouts
refute an invented exact coefficient, and his independent fidelity matrix
separates valid local recoil from an incorrect exchange and qualitative
order-of-`h` control from exact equality.

The independent p. 699 preparation rejects insufficient slit separation,
excessive incident wavelength, incorrect position difference, wrong measured
diaphragm momentum, incorrect outgoing momentum sum, and either falsely
determined conjugate combination. A further inhabited witness retains both
nominal correlation values while failing the before/after diaphragm momentum
balance; another exhibits genuine local momentum-spread change with zero
remote impulse.

Ozawa separates a valid prepared-state dispersion relation from a failed device
product bound, noiseless follow-up from output unbiasedness, product-law
violation from the valid correlation and generalized inequalities, linearity
from object-independent intervention, and an optical proposal from a
completed trial. These are formula and numerical witnesses, not
apparatus-label truth tables.

## Governed Original-Source Values

The shared neutral route remains unchanged, but its separately governed
source-valued readouts now expose the original physical distinctions as Lean
propositions. Heisenberg's selected microscope has wavelength `2`, aperture
sine `1/2`, resolution `lambda/(2 sin alpha) = 2`, Planck constant `4 pi`,
photon momentum `2 pi`, and beam-divergence recoil `pi`. Its selected product
is `h/2`, but that numerical convention is not claimed to be a universal exact
coefficient. The independently prepared Gaussian has widths `4` and `1/4`, so
prepared-state spread is not silently identified with apparatus error.

Bohr's selected fixed-slit readout has slit width `4`, de Broglie wavelength
`1`, incident momentum `6`, transverse position uncertainty `4`, transverse
momentum uncertainty and local diaphragm exchange `3/2`, and Planck action
`6`. Positive order-unity factors `1/2` and `2` preserve the printed
qualitative relation. The same physical domain also accepts momentum
uncertainty `3/4` and `3`, producing products `3` and `12` instead of `6`;
therefore neither exact equality nor a later `hbar/2` dispersion theorem can
be recovered merely from the original formula.

The separate p. 699 EPR preparation has slit centers `0` and `5`, width `1`,
separation margin `4`, incident wavelengths `1/4` and `1/5`, wavelength margin
`2`, incident momenta `2` and `3`, outgoing momenta `3` and `5`, and measured
diaphragm momenta `7` before and `4` after passage. It therefore has known
`q1 - q2 = -5` and `p1 + p2 = 8`; neither the position sum nor the momentum
difference is marked as determined.

Ozawa's dependent-intervention witness has `epsilon = 0`, `eta = 1`,
`sigma(A) = sigma(B) = 1`, and `|<[A,B]>|/2 = 1`. The complete commutator
identity retains the noise-disturbance and both cross commutators; the
correlation-corrected and dispersion-corrected inequalities hold even though
the product-only inequality fails. A separate zero-disturbance branch and an
independent-intervention branch check the appropriate conditional limits.
Single-input zero noise does not establish apparatus precision for every
input. Missing aperture, recoil correction, second moment, cross commutator,
correlation, generalized cross terms, independence, or universal-precision
scope each has a checked negative witness.
