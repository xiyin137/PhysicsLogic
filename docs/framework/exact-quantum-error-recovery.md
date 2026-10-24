# Exact Quantum Error Recovery

`PhysicsLogic/Framework/ExactQuantumErrorRecovery.lean` is earned
independently by Calderbank-Shor 1996 and Steane 1996.

## Coherent State Realization

`CoherentQuantumRecovery` refines the carrier-polymorphic route with actual
complex codewords, two local recovery matrices, distinct apparatus records,
and an arbitrary Hilbert-space environment. `SupportedCoordinates` fixes a
tensor split into affected and spectator qubits. Its projectors and binary
X/Z actions define the supported noise expansion; the environment response
has no logical-state or spectator argument. The recovery matrices do not
depend on the noise response and never act on the environment.

`ComponentCalculationAt` states the codeword partition, first correction,
inverse Fourier expansion, and second correction as actual vector equations.
Linearity derives one residual vector, including both apparatus records,
that works for every complex logical superposition. The inverse Fourier
coefficient is `2^(-t)` times the binary character. Encoding and recovery
isometries, a norm-preserving coupling, and a normalized input then imply
normalization of the encoded state, recovered state, and residual vector.
The partial trace is a computed inner-product sum, so its equality to the
original pure density is a derived conclusion, not a freely assigned flag.
The same factorization now gives a computed reference-system result.
`encodeWithReference` and `recoverWithReference` keep the reference as an
untouched tensor factor. `NonvacuousReferenceRecoveryAt` retains the physical
operations, normalized joint input and output, normalized common residual
environment, exact joint density equality, and a positive normalized
recovered density matrix. The equality preserves all joint observable
expectations and separability in both directions; matching the two local
marginals is not a substitute.

The recovery-to-entanglement composition uses the actual output as its
parent and computes the reference-code reduction by partial trace.
`NonvacuousEntanglementPreservingRecoveryAt` combines normalized reference
recovery with the child's actual nonvacuous bipartite-entanglement result.
A positive partial-transpose witness on the encoded input is transferred
through the density equality and calibrated against actual convex product
decompositions. General separability preservation is not restricted to
states detected by that particular witness.

Calderbank-Shor's late calculation supplies the supported components and
Fourier identity, not completed restoration. Its final deduction retrieves
the first and second correction equations from their preceding source
results. Steane instead derives the complementary expansion from literal
author-TeX equation Cij and `NormalizedPrintedCosetCalibrationAt`.
The author explicitly suppresses overall normalization in section 2;
the bridge distinguishes those printed amplitudes from the normalized
physical vectors and reinstates `1/2^x`. Steane's final calculation supplies
only physical isometries and input/coupling normalization. The preceding
two-basis algebra supplies the factorization for every environment response.

Both certified exact-recovery routes expose the actual density equality
and normalized state-independent environment. The general classical-code
and Fourier calculations remain explicit mathematical inputs where not
proved locally; this is not an automated proof of arbitrary code existence.

Two concrete isometric controls preserve every computational basis density
but fail on the normalized superposition `(3/5, 4/5)`. A basis-recording
interaction removes its off-diagonal coherence and has no common residual
environment. A relative-phase interaction leaves apparatus probabilities
independent of every normalized input but reverses the off-diagonal entry.
Both controls retain actual input and output normalization.

The separate `tests/consumer/PhysicsLogicConsumer/QuantumInformation.lean`
client constructs its own three-qubit known-support code, recovery matrices,
and environment-recording dilation. First-stage repair alone leaves a
normalized state with missing codeword coherence; the second stage restores
the original density. This client uses no paper or production countermodel
declarations. It does not replace either original seven-qubit example and
does not claim to correct errors at unknown locations.

The client also prepares a reference qubit entangled with its logical input.
Both actual recovery stages preserve the normalized reference-code density
and a positive partial-transpose witness. Its independently constructed
logical-basis recorder is isometric, restores every basis density, and
preserves both local marginals of this input, yet leaves a separable
reference-code mixture instead of the original entangled state. That
recorder is not claimed to be noise on the declared correctable support.
Separate shared controls prove that an exactly factorized auxiliary
environment can coexist with reference entanglement. The two source clients
derive reference preservation from their component calculations as an
explicit corollary, not as a separately imported conclusion or a claim that
the original papers used partial-transpose diagnostics.

## Shared Route

The proof-free selected model retains twelve physical indices: a description,
code, logical state, encoded state, error family, error, two syndromes, two
recoveries, environment, and regime. It also retains all fifteen paper-local
relation families used by the route. For one selected encoded system, the
route requires:

1. a valid description and selected encoding of an arbitrary logical state;
2. an error from a declared correctable family acting on the encoded state;
3. an amplitude syndrome that identifies the relevant error without revealing
   the logical state;
4. an amplitude recovery that removes the identified component;
5. a complementary phase syndrome with the same non-revelation condition;
6. a phase recovery that removes the complementary component;
7. a paper-local calculation reducing arbitrary supported error through the
   two stages;
8. a paper-local restoration deduction returning the encoded state and
   decoupling it from the environment.

Applicability is the conjunction of exact selected semantics and the
technical route. Exact selected semantics states that the model is precisely
the unique model fixed by the paper-local context's twelve selected values
and fifteen relation families. It is not reconstructed from a candidate
model's own indices. The established result is output-led: it retains exact
selected semantics and the direct nonvacuous model-native recovery
proposition, rather than storing the implication-valued route. The complete
route is reconstructible from those outputs and realizes all sixteen exact
shared claims.
The amplitude, complementary-basis, and arbitrary-error-reduction stages are
output-led as well. Each stores its inhabited setup and direct physical
outputs; separate checked theorems reconstruct the corresponding
implication-valued calculation route.
Grounded transfer additionally requires separately established paper-local
theory/model/world grounding; that grounding is not part of applicability.

`NonvacuousExactQuantumErrorRecoveryAt` is the direct shared stopping point.
It requires all fifteen route-used relation families at one selected model:
encoding, declared error, both nonrevealing syndrome/recovery stages,
arbitrary-error reduction, restoration, and environmental decoupling. It does
not depend on an implication antecedent, and it does not add rates, noisy
fault tolerance, or asymptotic existence.

## Mechanistic Explanation

The direct result now projects to the mature
`Paradigm/ExplanationModes` contract through four typed roles. A
`TwoBasisRecoveryComponent` retains the selected code and complementary
syndrome channels. A `SupportedErrorRecoveryActivity` retains the two
corrections together with the supported error, encoded state, and environment
on which they act. An `EncodedRecoveryOrganization` retains the encoded
logical-state organization, and an `ExactRecoveryPhenomenon` retains the
error, restored encoded state, and separated environment.

These roles do not turn a recovery label into an explanation. Component
membership requires the selected code and actual encoding. The activity
requires the declared environment-coupled error and both nonrevealing
syndrome/removal stages. Organized production is the separately calculated
two-basis reduction of arbitrary supported error. Prediction is the distinct
final calculation of state restoration and environmental decoupling. The
complete mechanistic explanation therefore requires every relation in the
direct recovery endpoint.

`applicable_route_realizes_mechanistic_exact_recovery_explanation` is the
source-facing generic projection. It consumes an applicable technical route,
not an already established recovery endpoint, and derives the mechanistic
explanation from the route's direct encoding, syndrome, recovery, reduction,
restoration, and decoupling outputs. The older
`established_recovery_realizes_mechanistic_explanation` theorem remains the
compatibility projection for clients that already possess the terminal
output-led result.

The generic proof now makes that boundary explicit:
`applicable_route_exhibits_nonvacuous_exact_quantum_error_recovery` constructs
the direct endpoint from route applicability, and the mechanistic projection
uses this theorem rather than an established-result wrapper.

### Source-Sensitive Activity

The ordinary mechanism intentionally identifies common recovery behavior. It
does not identify how a paper derived that behavior.
`SupportedErrorRecoveryDerivationSourceActivity` therefore extends the
ordinary `SupportedErrorRecoveryActivity` with a typed paper-local derivation
and an independent proposition `derivationObtains`. The source-sensitive
context requires this proposition in `activityOf`; changing names cannot make
an unrealized derivation count as an activity.

`DirectSourceMechanisticExactRecoveryExplanationAt` is the resulting direct
explanation. The theorem
`source_derivation_and_applicable_route_realize_source_mechanistic_exact_recovery_explanation`
requires both an applicable shared route and a proof that the selected source
derivation obtains. The accessor
`source_mechanistic_exact_recovery_explanation_exposes_derivation` recovers
that proof from the explanation. Thus source provenance is a checked logical
input and output, not prose attached to the common endpoint. The checked
theorem
`source_mechanistic_exact_recovery_explanation_entails_ordinary_explanation`
forgets only provenance and recovers
`DirectMechanisticExactRecoveryExplanationAt` from the same code component,
supported-error recovery activity, encoded organization, reduction
production, and restoration/decoupling prediction.

Three finite countermodels guard these distinctions. Restoration and
environmental decoupling can both be predicted while every recovery activity
is absent; conversely, the complete organized reduction and state restoration
can hold while failed environmental decoupling blocks the prediction and the
explanation. Finally,
`completed_exact_recovery_route_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation`
retains exact selected semantics, the complete shared route, the direct
endpoint, and the ordinary mechanism while making the selected derivation
relation false. A common recovery result therefore cannot reconstruct either
paper's derivational provenance. The projection adds no collapse
interpretation, error ontology, noisy-operation model, fault tolerance,
threshold, or asymptotic claim.

## Source-Grounded Compatibility With No-Cloning

`NoCloningExactRecoveryHandoff` is a carrier-polymorphic production interface,
not a finite countermodel or a collection of Boolean status flags. It retains
one actual exact-recovery model and one independently selected
`LinearStateReplicationModel`, even when their descriptions, systems,
logical-state carriers, physical states, devices, outputs, and regimes differ.
Four proposition-valued relations identify the selected unknown states,
describe the distributed encoded codeword, and state whether encoding or
subsequent recovery creates an independent copy.

`SelectedNoCloningExactRecoveryCompatibilityAt` requires the same actual
encoding relation used by the recovery route, a distributed codeword, privacy
of both complementary syndrome channels, and absence of an independent copy
both before and after recovery. The nonvacuous composition retains this
comparison together with exact recovery and the actual deterministic
linearity/mismatch no-cloning obstruction.

`SourceSensitiveNoCloningExactRecoveryCompositionAt` additionally selects
both external contexts exactly and independently retains a source-sensitive
recovery mechanism, a source-sensitive no-cloning structural explanation,
and a third source derivation establishing compatibility of the particular
distributed encoding. Separate theorems recover all three derivations. The
physical output retains the no-cloning obstruction, restored encoded state,
environmental decoupling, and absence of an independent copied state.

Calderbank-Shor's handoff retains the nested dual codes, computational and
Fourier-basis expansions, and separate bit/phase syndrome ancillas. Steane's
handoff retains the selected coset, author-TeX equation Cij, and both
parity-check apparatus records. Neither paper is claimed to establish the
no-cloning premise: downstream integration obtains that independently from
Wootters-Zurek's polarization argument or Dieks's spin-multiplier argument.
One inhabited countermodel retains both completed child results while adding
an actual independently copied encoded state and therefore fails
compatibility. Another retains the completed composition and both sourced
child explanations while deleting the third compatibility derivation.

## Independent Realizations

Calderbank-Shor realizes the route with nested binary linear codes,
computational- and rotated-basis syndrome extraction, two ancillas, and a
decoding calculation for arbitrary decoherence on the declared support. In
the original decoding section, the two recoveries return the state
`|c_w>` and factor it from an ancilla/environment state independent of `w`.
`calderbank_shor_source_inputs_make_shared_recovery_route_applicable`
constructs the complete shared route directly by executing the nested-code
calculation, supported-decoherence setup, bit-syndrome calculation,
phase-syndrome calculation, and arbitrary-decoherence restoration calculation
in that order. The ordinary source theorem projects that route to the common
mechanism. The stronger
`nested_code_fourier_decoding_realizes_source_mechanistic_exact_recovery_explanation`
also proves `calderbankShorRecoveryDerivationObtains` for the typed derivation
`nestedCodesFourierBasisDecodingAndAncillaFactorization`. It accepts neither a
terminal paper recovery result nor a shared established or ordinary
mechanistic endpoint.

Steane realizes the route with the coset code of Theorem 5 and the two-basis
correction and environment-disentanglement calculation of Theorem 6. Its
proof performs correction in basis 1 and then basis 2, ending with the initial
computer state completely disentangled from apparatus and environment.
`steane_source_inputs_make_shared_recovery_route_applicable` executes the
coset-code construction, supported-defection setup, basis-one recovery,
basis-two recovery, and exact-restoration calculation in that order. The
ordinary source theorem projects that route to the common mechanism. The
stronger
`coset_parity_check_recovery_realizes_source_mechanistic_exact_recovery_explanation`
proves `steaneRecoveryDerivationObtains` for
`cosetParityChecksTwoBasisCorrectionAndFinalDisentanglement`. It retains the
source's important intermediate fact that basis-one correction can leave
residual environment entanglement; complete explanation requires the second
basis and final disentangling calculation. It likewise accepts no terminal
paper, shared recovery, or ordinary mechanistic endpoint.

Each paper assigns all twelve selected values in its context, obtains the
unique context-owned `selectedModel`, proves
`exact_recovery_model_retains_paper_semantics`, and supplies a direct
paper-local setup containing the actual encoding and declared
system-environment error action. Their completed routes establish the direct
nonvacuous shared proposition through
`exact_decoding_exhibits_nonvacuous_shared_exact_recovery` and
`theorem_six_exhibits_nonvacuous_shared_exact_recovery`.

The paper-local countermodels now retain the physical distinctions excluded
from the shared route. Calderbank-Shor use the seven-qubit nested-code
dimensions and distance-three bounds, supported-error, codeword, expansion,
and syndrome counts, then separate exact finite recovery from asymptotic
family counting, an actual binary-entropy counting bound from the abstract's
correctable-error formula, and noisy-recovery trials. Steane retain global
parity versus proper-subset visibility, equal-distance versus distinct-distance
families, the proved Hamming entropy bound versus the conjecture-qualified
general lower bound, numerical rate windows versus existence and noisy-channel
capacity theorems, two-basis correction and residual entanglement, and the
equation-Cij signed
syndrome amplitudes. No code-label, proposition-pair, or `Unit`-carrier truth
table replaces these distinctions.

## Original Seven-Qubit Realizations

The shared route remains carrier-polymorphic, but its separate finite
source-grounded witness now computes both papers' actual seven-qubit example.
`PhysicalSevenBitWord`, `PhysicalThreeBitSyndrome`, and GF(2) exclusive-or
and parity operations represent real binary data rather than code-status
labels. Calderbank-Shor's exact printed sixteen-word `[7,4,3]` Hamming table
is retained without duplicates. Its even-weight `[7,3,4]` dual is generated
using the printed words `0011101`, `0100111`, and `1001110`.

Steane's printed simplex generator instead has rows `0001111`, `0110011`,
and `1010101`; his displayed `H_C+` parity matrix has rows `0111100`,
`1011010`, and `1101001`. The matrices therefore are not silently identified.
An explicit coordinate permutation proves that their syndrome maps describe
equivalent codes in the papers' distinct coordinate conventions. Both dual
codes satisfy every selected parity check, have eight distinct codewords, and
are self-orthogonal; their two complementary logical cosets are disjoint.

The logical bases are also kept separate. Calderbank-Shor's two states each
have sixteen computational-basis terms of amplitude `1/4`; the second state
reverses the sign on the eight odd-weight words. Lean checks unit
normalization and zero overlap. Steane's computational-basis states instead
occupy complementary eight-word simplex cosets, represented by sector
coefficients `(1, 0)` and `(0, 1)`. Erasing the former relative phase or
mixing the latter supports invalidates the corresponding source contract.

For both source matrices, the eight possible zero-or-one-qubit errors have
distinct computed syndromes. Every word in either logical coset produces the
same syndrome for the same physical error, so the apparatus learns the error
location without learning the unknown encoded state. Syndrome-directed repair
restores every selected coset word. Amplitude and phase components may belong
to the same physical qubit and therefore have equal numerical syndromes, but
their records retain distinct computational and complementary basis tags.

The one-error boundary is checked dynamically: errors on the first two qubits
have the same syndrome as a sixth-qubit error in Calderbank-Shor's ordering
and a third-qubit error in Steane's ordering. Single-error decoding then
returns the opposite logical coset rather than the original state. This
finite counterexample does not assume independent qubit noise, does not
replace either paper's separate arbitrary-decoherence calculation, and does
not claim noisy fault tolerance.

## Independent Grounding

`theory_model_inputs_establish_grounding` constructs theory/model/world
grounding from one `SelectedRecoverySetupAt` witness, an explicit theory use,
an explicit world representation, and claim-by-claim conditional transfer to
theory and world. The setup already contains exact selected semantics, a valid
selected code, an actual encoded arbitrary logical state, and a declared error
acting with the environment. Exact selection is therefore not passed a second
time. The setup has no syndrome, recovery, arbitrary-error reduction,
restoration, or environmental-decoupling premise.

The Calderbank-Shor and Steane adapters expose direct paper-local
`SelectedExactRecoverySetup` propositions and map them to
`SelectedRecoverySetupAt` through
`paper_inputs_make_shared_selected_recovery_setup`; they do not accept an
opaque, already assembled grounding proposition. Each complete paper result
also exposes that setup, so the final grounded theorem combines setup-bounded
grounding with the separately established direct recovery outputs. Only then
does exhaustive claim transfer occur.

The typed countermodel
`theory_model_grounding_does_not_supply_recovery_route` exhibits an exactly
selected, setup-complete model with valid theory/world grounding but no
amplitude-syndrome calculation, direct nonvacuous recovery, or established
exact-recovery result. Grounding therefore cannot reconstruct omitted
decoding physics.
Conversely, `recovery_outputs_without_selected_setup_cannot_ground` gives a
model satisfying every direct recovery relation but selected under the wrong
context; those outputs cannot replace the selected setup or establish
grounding. `absent_recovery_setup_cannot_supply_theory_model_grounding` checks
the same boundary when setup relations are absent.

## Extraction Boundary

The carrier-polymorphic route does not require a particular Hilbert-space
representation. Its coherent refinement does supply complex vectors,
local isometries, arbitrary Hilbert environments, and reduced densities,
but not general stabilizer theory, a classification of channels, rates,
thresholds, or fault-tolerant computation. The separate source-specific
seven-bit witnesses retain the original words, parity equations, cosets,
syndrome decoding, and single-error controls; they are not silently
identified with the three-qubit independent consumer.

Calderbank-Shor's asymptotic existence and channel routes are not consequences
of exact recovery. Steane's interference interpretation, coding bounds,
general existence conjecture, stochastic model, and noisy-correction
obligation are not part of the shared result.

## Logical Cautions

- Encoding and a declared error family do not supply a syndrome calculation.
- Amplitude recovery does not supply complementary phase recovery.
- A syndrome that reveals the logical state does not realize this route.
- Naming two recovery stages does not prove arbitrary-error reduction.
- True code-inclusion and orthogonality flags do not supply actual parity
  rows or their GF(2) equations.
- A logical-privacy flag does not supply the recorded physical syndrome.
- Equal syndrome values in two bases do not identify their apparatus records.
- Sixteen computational-basis terms do not supply Calderbank-Shor's relative
  logical phase; eight terms do not guarantee Steane's disjoint cosets.
- A valid one-error syndrome can also arise from an unsupported two-error
  pattern, in which case single-error decoding flips the logical coset.
- State restoration without environmental decoupling is incomplete.
- Restoring every computational basis density need not restore a superposition.
- Input-independent apparatus probabilities do not fix relative logical phases.
- Unnormalized source notation cannot be inserted into physical norm equations
  without an explicit amplitude calibration.
- Predicted restoration and decoupling without syndrome/recovery activity do
  not constitute a mechanistic explanation.
- Organized two-basis reduction without environmental decoupling realizes the
  recovery mechanism but not the complete mechanistic explanation.
- A complete shared route and its ordinary mechanistic explanation do not
  establish either paper's source derivation.
- A complete technical route does not supply theory/model/world grounding.
- Theory/model/world grounding does not supply the technical route.
- Setup-complete grounding does not supply any recovery output or the
  output-led established result.
- Declaring every direct recovery output does not ground an unselected model.
- Theory and world declarations do not reconstruct omitted calculations.
- Changing any of the twelve selected indices or fifteen retained relation
  families refutes the original context's exact selected semantics, so none is
  semantically inert.
- Implication-valued calculations can hold vacuously when encoding is absent;
  they establish neither the direct nonvacuous recovery proposition nor the
  output-led established result.
- A separate finite direct model realizes that proposition, and changing any
  of its twelve selected indices or fifteen relation families destroys it.
