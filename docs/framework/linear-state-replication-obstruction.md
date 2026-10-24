# Linear State-Replication Obstruction

## Independent Primary-Paper Realizations

- W. K. Wootters and W. H. Zurek, *A Single Quantum Cannot Be Cloned*,
  Nature 299 (1982), 802-803.
- D. Dieks, *Communication by EPR Devices*, Physics Letters A 92 (1982),
  271-272.

Both papers independently use one narrow inference. A proposed device copies
two literally distinct selected states. Linearity fixes its output on a
nontrivial superposition that is literally different from each basis state.
Deterministic quantum evolution makes that output unique,
but the linear output differs from the complete output required to copy the
superposed state. The device therefore cannot copy every state in the
selected system.

## Retained Semantics

`Framework/LinearStateReplicationObstruction.lean` retains:

- the selected description, system, two basis states, superposed state,
  device, ready machine state, linear output, and regime;
- the complete required clone-output function;
- validity, state membership, state distinction, nontrivial superposition,
  device readiness, linear evolution, evolution output, and exact-copy
  relations;
- literal pairwise distinction of the two basis states and selected
  superposition, independently of the paper-local distinction predicates;
- exact selected-model semantics and an inhabited deterministic two-state
  setup before route applicability;
- the two basis-copy results, deterministic-output uniqueness, and the
  separate paper-local linear-output and required-output comparison
  calculations;
- the resulting linear output, output mismatch, and arbitrary-state
  replication exclusion as distinct shared claims; and
- separate technical establishment and theory/model/world grounding.

The substantive shared theorem derives the arbitrary-state replication
obstruction. It does not store the obstruction in the proof-free model or
obtain it from semantic declarations. The established result is output-led:
it stores exact selection, the physical setup and output uniqueness, the
actual linear output, the actual mismatch, and the exclusion. Lean
reconstructs both implication-valued calculations and the complete route from
those direct facts. Exhaustive transfer covers all twelve shared claims.

The context owns all nine selected indices. Its `selectedModel` is constructed
from those fixed indices together with the retained clone-output function and
relations, and exact semantics is equality with that context-owned model. A
candidate model therefore cannot select its own system, states, device,
machine state, calculated output, or regime.

## Structural Explanation

`LinearReplicationConstraint` retains the selected description, system, two
basis states, nontrivial superposition, device, ready state, actual linear
output, required clone output, and regime. Constraint satisfaction additionally
requires the inhabited copying setup, deterministic output uniqueness, the
actual linear superposition output, and its mismatch with the required clone
output. `ArbitraryStateReplicationExclusionPhenomenon` retains the selected
system, device, superposed state, required output, and regime.

The direct nonvacuous result realizes `StructurallyExplains`. Its necessity
proof does not assume the stored exclusion: for any satisfying model, a
hypothetical arbitrary replicator supplies the required-clone evolution;
deterministic uniqueness identifies that evolution with the actual linear
output; and the retained mismatch gives a contradiction. A finite converse
model keeps the actual output, mismatch, and arbitrary-replication exclusion
while invalidating the selected physical description. The phenomenon then
obtains without the satisfied constraint and is not structurally explained.
No EPR, signalling, spin, polarization, or causal conclusion is added.

`LinearReplicationSourceConstraint` strengthens that explanation with a typed
paper-local derivation and its proposition-valued realization relation. It
contains no proof, mismatch output, or exclusion conclusion. Satisfaction
requires the same substantive linearity constraint as above plus the realized
source derivation. The shared necessity theorem is factored once: a
hypothetical arbitrary replicator supplies the required-clone evolution,
deterministic uniqueness equates it with the linear output, and the mismatch
contradicts that equality. Checked eliminators now recover both the selected
derivation witness and the ordinary structural explanation from any
source-sensitive explanation, discarding no physical linearity or mismatch
content.

Wootters-Zurek instantiate the source relation with the six visible inputs of
the polarization argument on Nature p. 802: amplifier setup, output
uniqueness, linear output, apparatus-record cases, required clone expansion,
and mismatch. Dieks instantiate it with the five multiplier inputs on Physics
Letters A p. 272. Both raw routes realize source-sensitive structural
explanation without consuming the completed obstruction or nonvacuous result.

## Independent Composition With Exact Recovery

The separate exact-recovery framework can import the selected no-cloning
model without identifying replication with encoding. Its carrier-polymorphic
`NoCloningExactRecoveryHandoff` relates an arbitrary encoded logical state to
the independently selected no-cloning superposition, requires distributed
encoding and nonrevealing complementary syndromes, and separately excludes
an independent copy both in the encoded state and after recovery.

The sourced composition retains this framework's exact selected context and
source-sensitive structural explanation, the distinct error-recovery source
mechanism, and a third encoding-compatibility derivation. Independent
downstream clients pair Wootters-Zurek with Calderbank-Shor and Dieks with
Steane. No no-cloning paper is thereby claimed to prove error correction,
and no coding paper is claimed to derive no-cloning. Inhabited countermodels
exclude a genuinely copied encoded state and refuse to infer the separate
compatibility derivation from the two child explanations alone.

## Paper-Local Content

Wootters-Zurek retain their apparatus-record case split, mixed versus pure
photon output, tensor-square cross terms, conditional EPR communication
scheme, Stokes-parameter readout, selected-polarization exception,
all-quantum-system scope statement, and stimulated/spontaneous-emission
assessment.

Their selected apparatus physics remains paper-local: normalized complex record
vectors determine the actual overlap `<A_hor|A_vert>`, the complete
two-by-two reduced photon density matrix, and its `Tr(rho^2)` purity.
Physically distinct record rays have `|<A_hor|A_vert>|^2 < 1`; unequal
vectors related only by a global phase still represent the same physical ray
and preserve purity. Orthogonal records erase the off-diagonal coherence,
but partially distinguishable nonorthogonal records retain it. The generic
no-cloning framework imports none of this apparatus overlap, partial trace,
photon density matrix, phase convention, or EPR conclusion.

The common finite record-state reduction is now shared separately through
`FiniteQuantumState.TwoBranchRecordState` in `Entanglement`, with direct
nonvacuity witnesses from Zeh 1970 and Wootters-Zurek 1982. The latter retains
its symmetric `VV/HH` photon-pair embedding and traces only the apparatus.
The selected output and clone densities are explicitly identified; pair
mixedness and its exclusion from the pure tensor-square target are derived,
not supplied as free output predicates. This does not add photon semantics
or a framework import to the neutral replication-obstruction component.

Dieks retains the spin-zero EPR pair, the earlier commuting-observables
argument for repeated experiments, Herbert's one-run multiplier proposal,
the invalid half-split prediction, the actual all-equal branch statistics,
and the interpretation that linear dynamics is independently essential to
the causal analysis.

The neutral shared inference therefore does not define Hilbert spaces,
tensor products, orthogonality, spin, polarization, density matrices, EPR
correlations, measurement, or no-signalling. It is not a general
no-broadcasting theorem.

## Original-Source Physical Controls

Separate proof-free source readouts preserve the different physics while
leaving the shared obstruction unchanged. Wootters-Zurek retain a normalized
nontrivial polarization, including their explicit `sqrt(2)/2` forty-five-degree
example. The equal-apparatus-record branch has a pure output with diagonal
linear amplitudes and zero mixed-polarization coefficients. The
orthogonal-record witness has overlap `0` and reduced purity `337/625`.
The phase-equivalent witness instead has unequal vector representatives,
overlap `-1`, and purity `1`. A partially coherent distinct-record witness has
overlap `3/5`, off-diagonal coherence `36/125`, and reduced purity
`11017/15625`. The required two-copy state
instead has diagonal coefficients `alpha^2`, `beta^2` and two nonzero ordered
cross terms `alpha beta`; for the finite `alpha = 3/5`, `beta = 4/5` witness,
both cross terms equal `12/25`. The chosen rational amplitudes, overlaps, and
purities are logical witnesses, not historical measurement claims.

The Wootters-Zurek source adapter does not classify every unequal vector
pair as physically distinct rays. Its general density comparison applies
also to phase-equivalent representatives: the linear output has zero mixed-
polarization population and the clone target has positive population there.
The original equal-record coefficient argument and actual mixed-state
argument are retained with their respective hypotheses. Two additional
fidelity boundaries reject the non-exhaustive vector/ray partition and
check an actual pure, noncloning phase-equivalent pair.

The independent stimulated-emission branch retains equal stimulated and
spontaneous probabilities, random companion polarization, and the paper's
explicitly ongoing but unfinished experiment. Copying two selected orthogonal
polarizations remains possible; copying an arbitrary polarization does not.
The EPR signalling threat is conditional on the impossible universal cloner,
and the selected argument is not silently promoted to every possible
no-signalling theorem.

Dieks now has an actual electron-spin multiplier model with the orthogonal
`x+`, `x-` basis, a distinct `z+` superposition, spin-zero EPR preparation,
spacelike separation, and distinct remote `x`/`z` choices. Its coherent
branches retain the exact `sqrt(2)/2` amplitudes. The half-split occupation
sector is orthogonal to both all-equal branches. The signed amplitudes,
linear branch equations, orthogonality, and independent Born rule then prove
the exact probabilities `(1/2, 1/2, 0)` for either relative sign; those
numbers are no longer assumed in the raw statistics calculation. A finite
coherent, correctly normalized branch witness with assigned probabilities
`(1, 0, 0)` isolates why Born's rule is indispensable even when the assigned
probabilities are independently nonnegative and normalized. For an illustrative
`N = 4` countermodel,
the impossible independent-copy hypothesis predicts a nonzero half-split
probability `6/16 = 3/8`, whereas the actual linear burst gives zero. The
finite `N = 4` choice is a logical witness, not a value printed by Dieks.

The paper-local multiplier now uses explicit joint machine/occupation basis
states and actual three-sector amplitudes. Its off-diagonal joint coherence is
the signed product of the all-plus and all-minus branch amplitudes: 1/2 for
the positive source superposition and -1/2 for the negative superposition.
Both signed states have the same measurable occupation probabilities. The
half-split sector is orthogonal because its occupation numbers differ from
both all-equal sectors, whether the machine records are equal or distinct.
The source-specific shared audit separately checks the same real amplitude
equations and occupation-number inequalities. Boolean coherence and
orthogonality reports are accepted only when they agree with that physical
data. Controls with erased joint coherence, an altered sector amplitude, or
a falsely aliased occupation sector fail despite retaining positive reports.
The independent non-Born probability assignment remains normalized and does
not become a derived Born-rule claim.

Commuting spacelike observables exclude the repeated-experiment signal, but
they do not settle Herbert's single-run multiplier proposal without the
independent linear evolution and occupation-statistics argument. Thirty-two
inhabited mutations independently perturb normalization, apparatus records,
purity, tensor cross terms, emission noise, experimental status, singlet
spin, orthogonality, spacelike separation, remote choices, commutativity,
coherent amplitudes, occupation sectors, Born probabilities, conditional
multiplier realizability, and remote no-signalling scope.

## Countermodels And Audits

Checked finite countermodels show that:

- copying two basis states does not supply the superposition calculation;
- nominally true state-distinction and nontrivial-superposition predicates do
  not turn one state object into three distinct selected states;
- linear evolution plus deterministic-output uniqueness does not supply the
  comparison with the required clone output;
- linear evolution and output mismatch do not exclude arbitrary replication
  without deterministic-output uniqueness;
- the calculated output, mismatch, and exclusion do not reconstruct an absent
  physical setup;
- arbitrary-replication exclusion can obtain without the valid linearity
  constraint needed to structurally explain it;
- a completed obstruction, its reconstructed route, and the exclusion
  phenomenon can all obtain while a false paper-local derivation relation
  blocks source-sensitive explanation;
- a false physical setup cannot satisfy theory/model/world grounding;
- theory/model/world grounding does not supply the technical route;
- a completed technical obstruction does not manufacture grounding; and
- declaring every theory and world claim true does not reconstruct the
  omitted replication calculation.

Grounding requires exact selection, the two-state copying setup, and
deterministic output uniqueness, but no superposition calculation, calculated
output, mismatch, or obstruction. The exact-model sensitivity audit
independently changes all nine selected indices, the clone-output function,
and all eight retained relation families. A separate direct-endpoint audit
shows that every mutation destroys the nonvacuous physical obstruction.
