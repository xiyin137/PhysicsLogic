# Calderbank-Shor 1996

## Primary Source

- A. R. Calderbank and Peter W. Shor, *Good Quantum Error-Correcting Codes
  Exist*, Physical Review A 54 (1996), 1098-1105.
- DOI: `10.1103/PhysRevA.54.1098`.
- Original author version: arXiv `quant-ph/9512032v2`.
- `references/paradigm/quantum-information/calderbank-shor-1995/` contains
  the stable PDF, complete author TeX bundle, extracted TeX, searchable text,
  provenance, and checksums.

The formalization follows the original author paper, not a later CSS-code
review or textbook reconstruction.

## Target

Parse the paper's independent logical routes:

1. use nested binary linear codes and the basis-change calculation to define
   the selected quantum code structure;
2. extract a computational-basis syndrome and correct the supported amplitude
   error without learning the encoded codeword;
3. repeat the construction in the rotated basis to correct phase error without
   spoiling the first correction;
4. use the arbitrary-decoherence expansion and two-stage decoding calculation
   to restore the original encoded state and leave only a logical-state-
   independent ancilla/environment state;
5. retain the weakly self-dual counting argument as a separate,
   nonconstructive asymptotic existence route, including its printed
   binary-entropy counting bound and the abstract's distinct achievable
   correctable-error rate;
6. retain the memoryless independent-channel estimate as a separate
   model-conditioned high-fidelity route;
7. retain the noiseless-decoder and fault-tolerance limitations explicitly.

## Logical Cautions

- A code construction does not supply a decoding calculation.
- Bit-error correction does not supply phase-error correction.
- Two named recovery stages do not prove recovery from arbitrary decoherence.
- Exact recovery for a selected supported error does not prove asymptotic code
  existence.
- The asymptotic counting proof is nonconstructive.
- The memoryless-channel conclusion uses an independent channel model and
  probabilistic estimate.
- Noiseless recovery operations do not establish noisy fault tolerance.

## Lean Semantics

`PhysicsLogic/Papers/CalderbankShor1996.lean` defines paper-local code,
basis, error, support, syndrome, recovery, ancilla, environment, channel,
distance, rate, and regime data. General coding identities, expansions,
probability estimates, and counting proofs remain explicit theorem
parameters. The coherent recovery refinement uses actual complex vectors,
local recovery matrices, supported binary actions, and arbitrary Hilbert
environment vectors. The actual rate formulas are
value-level: `H_2(p) = -p log_2(p) - (1-p) log_2(1-p)`, the logical dimension
is `n - 2k` for classical weakly self-dual dimension `k`, the finite counting
bound is `R = (n - 2k)/n >= 1 - 2H_2(d/n)`, `2t < d` bounds corrected
support, and the abstract separately gives `1 - 2H_2(2t/n)`.

`CoherentSourceComponentInputAt` retains normalized input and norm-preserving
physical operations together with the supported component and complementary
Fourier equations. The bit and phase correction equations are retrieved
from their preceding established results. Linearity derives a common
ancilla/environment factor for every complex logical superposition, and
norm preservation derives the factor's normalization and the restored
reduced density. `ArbitraryDecoherenceRecoveryCalculation` no longer supplies
those completed restoration or decoupling outputs. The environment branches
need not be orthogonal or individually normalized. The certified exact
route retains these actual operator-level results.

The section-IV component inputs additionally yield
`source_component_calculation_restores_every_reference_input`: for any
normalized joint input with a finite untouched reference, the actual
reference-code density is restored. A separately supplied positive
partial-transpose witness gives
`source_component_calculation_preserves_reference_entanglement` and the
shared nonvacuous entanglement result. This is a derived corollary of the
common factor, not a new source claim about approximate channel capacity.
Two physical boundaries distinguish basis-density and local-marginal
agreement from joint entanglement preservation, and noise-environment
decoupling from reference-code separability.

The main deductions culminate in:

- `nested_codes_and_basis_change_establish_two_basis_code_structure`;
- `computational_basis_syndrome_corrects_bit_errors_without_reading_codeword`;
- `rotated_basis_syndrome_adds_phase_recovery_without_spoiling_bit_recovery`;
- `two_basis_decoding_restores_arbitrary_supported_decoherence`;
- `weakly_self_dual_counting_proves_nonconstructive_asymptotic_codes`;
- `independent_channel_errors_give_high_fidelity_encoded_transmission`;
- `recovery_existence_channel_and_scope_assemble_complete_result`;
- `calderbank_shor_source_inputs_make_shared_recovery_route_applicable`;
- `calderbank_shor_source_inputs_realize_mechanistic_recovery_explanation`;
- `nested_code_fourier_decoding_realizes_source_mechanistic_exact_recovery_explanation`.

`SourceMap.lean` records eight primary-source routes.
`Coverage.lean` interprets every source atom and proves a semantic realization
theorem for every route. Source-local setup and implication-shaped calculation
contracts are premise-free; each substantive result is reconstructed from the
exact checked premise map. The channel route separately names the
independent-qubit and single-fidelity assumptions that its calculation uses,
rather than accepting them as invisible free inputs.

## Shared Extraction

Together with Steane 1996, the exact two-basis decoding route earns
`Framework/ExactQuantumErrorRecovery.lean`.

The adapter exports only selected encoding, declared correctable error,
nonrevealing amplitude and phase syndromes, their recoveries, arbitrary-error
reduction, exact restoration, and environmental decoupling. Nested-code
construction, code distance, asymptotic existence, rate, channel fidelity,
and fault-tolerance scope remain local.

The original decoding section first corrects bit error in the computational
basis and then phase error in the rotated basis; its final factorization
returns `|c_w>` while the residual ancilla/environment state is independent
of `w`. The adapter assigns the paper's twelve corresponding selected values
to the Calderbank-Shor context, obtains its unique `selectedModel`, and proves
`exact_recovery_model_retains_paper_semantics`. The applicability theorem
consumes that certificate, so the model retains all twelve selected indices
and all fifteen Calderbank-Shor relation families used by the route.
`exact_decoding_exhibits_nonvacuous_shared_exact_recovery` projects the
completed decoder to the output-led direct model-native recovery proposition,
requiring
encoding, both private recovery stages, restoration, and environment
decoupling without importing asymptotic or channel claims.
`calderbank_shor_source_inputs_realize_mechanistic_recovery_explanation`
starts earlier: from the original source-stage inputs it executes nested-code
construction, supported decoherence, bit
recovery, phase recovery, and arbitrary-error restoration in paper order,
then realizes the shared mechanistic explanation. It assumes neither
`EstablishedExactSupportedDecoherenceRecovery` nor a terminal shared recovery
endpoint. The older `exact_decoding_realizes_mechanistic_recovery_explanation`
is retained as the compatibility adapter from the terminal paper result.
The stronger source-sensitive theorem
`nested_code_fourier_decoding_realizes_source_mechanistic_exact_recovery_explanation`
uses the same raw inputs to prove the independent relation
`calderbankShorRecoveryDerivationObtains` for the typed nested-code Fourier
decoding and ancilla-factorization derivation. It cannot be obtained from the
ordinary shared mechanism alone.

`nested_code_recovery_and_independent_no_cloning_realize_source_sensitive_compatibility`
also composes the actual selected recovery model with an independently
sourced no-cloning experiment over potentially different physical carrier
types. Its third paper-local handoff derivation retains the nested codes,
computational and Fourier codeword expansions, separate bit and phase
syndrome ancillas, selected unknown-state identification, distributed
encoding, and the distinct absence of an independent copied state after
encoding and recovery. A downstream integration client supplies the actual
Wootters-Zurek polarization source argument separately. Neither no-cloning nor
distributed-encoding compatibility is manufactured from the decoding output.

Independently,
`recovery_model_inputs_establish_shared_grounding` constructs
grounding from the direct paper-local `SelectedExactRecoverySetup`, explicit
theory use and world representation, and conditional transfer of each shared
claim. The setup already contains the exact semantic certificate and records
the actual unitary encoding and declared environment coupling, while consuming
no syndrome, decoding, restoration, or decoupling output. The completed decoder
exposes this setup, and the final grounded theorem combines it with the
separately established exact-decoding outputs.

## Non-Goals

- proving the classical coding lemmas or Hilbert-space identities;
- constructing an explicit asymptotically good code family;
- proving the binomial or channel-capacity estimates;
- formalizing general CSS, stabilizer, or fault-tolerant quantum computation;
- claiming that the memoryless channel model describes all physical noise.

## Acceptance

- The original paper PDF and author TeX are archived and source-audited.
- Every main route ends in a substantive checked Lean theorem.
- Construction, bit recovery, phase recovery, exact arbitrary recovery,
  asymptotic existence, channel fidelity, and scope remain distinct.
- Direct route dependencies are minimal and transitive closure is audited:
  descendants inherit terminal physical results, not predecessor setup or
  calculation contracts.
- `all_routes_are_semantically_realizable` constructs all eight route
  certificates from twelve raw paper-local inputs in dependency order.
- Nonconstructive and model-conditioned qualifiers survive semantic coverage.
- The shared technical adapter is downstream of the complete exact-recovery
  route, fixes all twelve paper-local selected values in its context, and
  certifies exact model semantics before applicability.
- The decoder also exhibits the direct nonvacuous shared recovery proposition;
  finite framework mutations make all twelve selected indices and fifteen
  relation families affect that proposition itself.
- The source-facing mechanistic theorem executes all five paper stages before
  any terminal recovery endpoint and preserves logical-state independence of
  the residual ancilla/environment state.
- The source-sensitive theorem independently realizes the typed nested-code
  Fourier-decoding derivation and consumes neither an established recovery nor
  the ordinary mechanistic explanation.
- `original_hamming_code_realizes_signed_private_bounded_recovery` retains
  the paper's exact sixteen printed Hamming words, its even-weight dual
  generated by `0011101`, `0100111`, and `1001110`, both orthogonal signed
  logical states with amplitudes `1/4`, actual source-dependent parity
  syndromes, logical-state privacy, and recovery of every one-error coset
  word. A first-plus-second-qubit error aliases the sixth-qubit syndrome and
  flips the logical coset, making the distance-three restriction substantive.
- Amplitude and phase errors can occupy the same physical qubit; identical
  syndrome values retain distinct computational and complementary apparatus
  records rather than implying independent error locations or one correction
  basis.
- The grounding adapter takes one selected encoded-state and declared-error
  setup containing exact semantics, plus use, representation, and
  conditional-transfer inputs, but no syndrome or recovery output; the final
  theorem combines it with the direct technical outputs before transferring
  every retained claim.
- The twelve independently audited fidelity boundaries retain the seven-qubit nested-code
  dimensions and distances, supported-error size, logical-codeword and
  syndrome counts, exact bit/phase recovery stages, asymptotic block-length,
  uniform-incidence and rate-bound counts, printed entropy-rate identities,
  and noisy-recovery trials. They separate code construction from decoding,
  selected exact recovery from asymptotic existence, a named rate from its
  actual entropy formula, the counting lower bound from the abstract's
  correctable-error formula, noiseless recovery from fault tolerance, true
  code-status labels from actual parity rows, privacy claims from the real
  syndrome record, equal syndrome values from distinct correction bases,
  bounded repair from explicit two-error logical failure, and unsigned
  sixteen-word support from the indispensable logical relative phase. Two
  additional normalized isometric controls distinguish coherent recovery
  from basis-density recovery and input-independent apparatus probabilities. No
  code-label or `Unit`-carrier truth table replaces these value-level
  distinctions.
- Source, policy, build, formal-logic, and axiom audits pass.
