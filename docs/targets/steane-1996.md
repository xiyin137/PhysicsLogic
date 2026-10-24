# Steane 1996

## Primary Source

- Andrew Steane, *Multiple Particle Interference and Quantum Error
  Correction*, Proceedings of the Royal Society of London A 452 (1996),
  2551-2577.
- DOI: `10.1098/rspa.1996.0136`.
- Final author version: arXiv `quant-ph/9601029v3`.
- `references/paradigm/quantum-information/steane-1996/` contains the stable
  PDF, complete final author TeX bundle and figures, searchable text,
  provenance, and checksums.

The formalization follows Steane's original paper rather than later
stabilizer-code terminology.

## Target

Parse the paper's distinct logical routes:

1. interpret multiple-particle interference through a global parity that is
   absent from every proper subsystem;
2. formalize Theorem 5 as a coset-code construction with explicit encoding
   and syndrome-extraction procedures;
3. correct supported defections in the first basis without reading the logical
   state;
4. use the complementary basis to reduce arbitrary supported defection to the
   two correctable components, retaining equation Cij as the signed finite
   syndrome sum for each selected coset;
5. formalize Theorem 6 as exact restoration of the quantum computer together
   with disentanglement from the environment;
6. retain the printed binary-entropy definition, two-distance Hamming upper
   bound, conjecture-qualified Gilbert-Varshamov lower bound, independently
   proved equal-distance case, and inverse-entropy distance window without
   conflating their epistemic status;
7. derive scalable reliability only under the stated stochastic independent-
   error model and noiseless correction;
8. retain noise introduced during correction as an open obligation.

## Logical Cautions

- The parity interpretation does not construct an error-correcting code.
- Theorem 5 does not by itself prove Theorem 6.
- One-basis correction does not repair arbitrary quantum error.
- Exact restoration and environmental disentanglement are separate outputs.
- A proof of the equal-distance case does not discharge the paper's general
  simultaneous-code conjecture.
- Exponential reliability is conditional on the selected error model and
  noiseless recovery operations.
- The paper does not analyze a fully noisy correction network.

## Lean Semantics

`PhysicsLogic/Papers/Steane1996.lean` defines paper-local interference,
classical-code, quantum-code, basis, coset, error, support, syndrome,
apparatus, environment, stochastic-model, distance, rate, and regime data.
Imported coding and probability calculations remain named propositions and
explicit theorem parameters.
The rate readout separately retains equations (35), (38)-(40):
`H(x) = x log_2(1/x) + (1-x) log_2(1/(1-x))`, `k_1 + k_2 = n + K`,
`K/n <= 1 - H(d_1/(2n)) - H(d_2/(2n))`, and the conjecture-qualified
`K/n >= 1 - H(d_1/n) - H(d_2/n)`. The imported equal-distance proof gives
equations (41)-(42), including `H^{-1}(1/2) <= d/n <= 2H^{-1}(1/2)`,
`H^{-1}(1/2)` approximately `0.110028`, and `d/n < 0.22006` in the
vanishing-logical-rate regime. The general conditional route depends on the
general existence conjecture; the equal-distance window demonstrably does not.
Separate general and equal-distance readouts prevent the proved special case
from restricting the general two-distance branch; both retain the selected
logical-qubit and correctable-defection counts.
The complementary-basis route now also retains author-TeX equation Cij as a
value-level complex-amplitude identity over a nonempty state-coordinate type.
For bounded logical-coset, subcoset, and syndrome indices, every selected
subcoset amplitude equals the finite sum of basis-two syndrome-error
amplitudes weighted by `(-1)^(wt(j and l))`; the Hamming-weight bound and
finite `2^x` syndrome range remain visible. The coding proof of that identity
remains an imported paper-local calculation.

The printed identity now feeds an actual coherent calculation, rather than
merely accompanying the result. `NormalizedPrintedCosetCalibrationAt`
retains the author's explicit convention of omitting overall normalization
and relates the printed coset amplitudes to normalized binary projections,
with the inverse Fourier factor `1/2^x`. The first and second recoveries are
actual local isometries with separate apparatus coordinates. The resulting
factorization is uniform in both logical superposition and environment
response. The final `ExactRestorationCalculation` supplies only operation,
coupling, and input normalization; reduced-density restoration and a
normalized common residual environment follow from the preceding algebra.
The two-basis and final certified routes expose these actual calculations.

The same algebraic and physical inputs additionally yield
`source_component_calculation_restores_every_reference_input` for a
normalized joint state with an untouched finite reference. Its full density
equality preserves reference-code separability in both directions, and a
positive calibrated witness gives
`source_component_calculation_preserves_reference_entanglement`.
These are corollaries of Theorem 6's state-independent environment factor,
not claims that the paper used partial-transpose tests. Isometric recording
with unchanged basis densities and local marginals can still destroy the
reference correlations. Conversely, exact noise-environment decoupling
does not remove entanglement inside the retained reference-code pair.

The main deductions culminate in:

- `global_parity_carries_interference_hidden_from_proper_subsets`;
- `theorem_five_constructs_coset_code_and_physical_correction_procedures`;
- `first_basis_correction_repairs_all_cosets_without_reading_logical_state`;
- `second_basis_correction_reduces_arbitrary_supported_defection`;
- `theorem_six_restores_computer_and_disentangles_environment`;
- `rate_analysis_retains_conjecture_and_equal_distance_proof_separately`;
- `stochastic_independent_errors_give_conditional_exponential_reliability`;
- `interference_recovery_rate_model_and_scope_assemble_complete_result`;
- `steane_source_inputs_make_shared_recovery_route_applicable`;
- `steane_source_inputs_realize_mechanistic_recovery_explanation`;
- `coset_parity_check_recovery_realizes_source_mechanistic_exact_recovery_explanation`.

`SourceMap.lean` records nine primary-source routes.
`Coverage.lean` interprets every source atom and proves a semantic realization
theorem for every route. Source-local setups, status inputs, and
implication-shaped calculation contracts are premise-free; each substantive
result is reconstructed from its exact checked premise map. The stochastic
route names the defection model, independent-qubit assumption, and
noiseless-correction assumption separately rather than hiding them in one
setup wrapper.

## Shared Extraction

Together with Calderbank-Shor 1996, Theorem 6 earns
`Framework/ExactQuantumErrorRecovery.lean`.

The adapter exports only the selected encoding, declared supported error,
nonrevealing two-basis syndrome and recovery stages, arbitrary-error
reduction, state restoration, and environmental decoupling. Parity
interference, coset construction, rate bounds, existence status, stochastic
reliability, and noisy-correction scope remain local.

Theorem 6 and its proof correct in basis 1 and then basis 2, returning the
initial computer state and completely disentangling it from apparatus and
environment. The adapter assigns the paper's twelve corresponding selected
values to the Steane context, obtains its unique `selectedModel`, and proves
`exact_recovery_model_retains_paper_semantics`. The applicability theorem
consumes that certificate, so the model retains all twelve selected indices
and all fifteen Steane relation families used by the route. The completed
route also projects to the direct model-native recovery proposition through
`theorem_six_exhibits_nonvacuous_shared_exact_recovery`, requiring
encoding, both private recovery stages, restoration, and environment
decoupling without importing rate or noisy-correction claims.
`steane_source_inputs_realize_mechanistic_recovery_explanation` begins with
the source-stage setup and calculation contracts. It executes the coset-code
construction, supported defection, basis-one recovery, basis-two recovery,
and exact restoration in paper order before producing the shared mechanistic
explanation. The route preserves residual environment entanglement after the
first basis and requires the second basis plus final calculation for complete
disentanglement. It assumes neither `EstablishedExactArbitraryDefectionRecovery`
nor a terminal shared recovery endpoint. The older
`theorem_six_realizes_mechanistic_recovery_explanation` remains the
compatibility adapter from Theorem 6's terminal result.
`coset_parity_check_recovery_realizes_source_mechanistic_exact_recovery_explanation`
uses the same raw contracts to prove the independent relation
`steaneRecoveryDerivationObtains` for the typed coset/parity-check,
residual-entanglement, and final-disentanglement derivation. The ordinary
shared mechanism cannot supply that provenance.

`coset_recovery_and_independent_no_cloning_realize_source_sensitive_compatibility`
further composes the selected coset-code recovery with an independently
sourced no-cloning experiment over potentially different physical carrier
types. Its third handoff derivation retains the actual coset encoding,
author-TeX equation Cij, both parity-check apparatus records, identification
of the selected unknown state, distributed encoding, and separate no-copy
judgments before and after recovery. An independent downstream client supplies
Dieks's x-basis multiplier, z-state linearity, and required-burst mismatch;
Steane's paper is not claimed to prove that independent no-cloning result.

Independently,
`recovery_model_inputs_establish_shared_grounding` constructs grounding from
the direct paper-local `SelectedExactRecoverySetup`, explicit theory use and
world representation, and conditional transfer of each shared claim. The
setup already contains the exact semantic certificate and records the actual
coset encoding and declared environment-coupled defection while consuming no
syndrome, correction, restoration, or disentanglement output. Theorem 6
exposes this setup, and the final grounded theorem combines it with the
separately established direct recovery outputs.

## Non-Goals

- proving the classical coding theorems or basis identities;
- replacing Steane's terminology with a later stabilizer formalism;
- proving the general simultaneous dual-code conjecture;
- proving a fault-tolerance threshold;
- treating independent stochastic errors as a universal noise model.

## Acceptance

- The original paper PDF and final author TeX are archived and source-audited.
- Every main route ends in a substantive checked Lean theorem.
- Parity, construction, first-basis recovery, two-basis reduction, exact
  restoration, rate/existence status, reliability, and scope remain distinct.
- Direct route dependencies are minimal and their transitive closure is
  audited: descendants inherit terminal physical results, not predecessor
  setup or calculation contracts.
- `all_routes_are_semantically_realizable` constructs all nine route
  certificates from twenty-three raw paper-local inputs in dependency order.
- Conjecture, imported proof, conditional model result, and open obligation
  retain their source-level epistemic status.
- The shared technical adapter is downstream of Theorem 6's complete route
  and fixes all twelve paper-local selected values in its context before
  certifying exact model semantics and applicability.
- Theorem 6 also exhibits the direct nonvacuous shared recovery proposition;
  finite framework mutations make all twelve selected indices and fifteen
  relation families affect that proposition itself.
- The complementary-basis result retains equation Cij as a literal
  amplitude-level finite syndrome sum; its countermodel keeps one defecting
  qubit, an admissible coset index, two syndrome amplitudes, and the Hamming-
  parity sign while assigning an inconsistent coset amplitude.
- The source-facing mechanistic theorem executes construction, both recovery
  stages, and restoration before any terminal endpoint, and does not erase the
  residual-entanglement intermediate state.
- The source-sensitive theorem independently realizes the typed coset and
  parity-check derivation and consumes neither an established recovery nor the
  ordinary mechanistic explanation.
- `original_simplex_code_realizes_private_complementary_coset_recovery`
  retains the original simplex generator rows `0001111`, `0110011`, and
  `1010101`, the displayed `H_C+` parity rows `0111100`, `1011010`, and
  `1101001`, two disjoint eight-word complementary cosets, every computed
  one-error syndrome, logical-state privacy, and exact syndrome-directed
  repair. Errors on the first two qubits alias a third-qubit syndrome and
  make the one-error decoder return the opposite logical coset.
- The grounding adapter takes one selected encoded-state and
  declared-defection setup containing exact semantics, plus use,
  representation, and conditional-transfer inputs, but no syndrome or
  correction output; the final theorem combines it with the direct technical
  outputs before transferring every retained claim.
- The seventeen independently audited fidelity boundaries retain a full-parity check with no
  proper-subset phase signal and no constructed code, a proved distance-three
  equal-distance family with an unproved distinct-distance pair, a named rate
  without its printed Hamming entropy formula, a conjectural numerical window
  without a general related-code existence proof, a rate interval without a
  noisy-channel-capacity theorem, exact two-basis recovery with zero residual
  entanglement but no noisy-correction trial, and the inconsistent finite
  signed syndrome amplitude. They additionally separate selected encoding
  from syndrome extraction, first-basis correction from complementary
  recovery, named stages from arbitrary-error reduction, theory grounding
  from an actual technical route, Boolean code certificates from the source
  parity matrix, privacy labels from the recorded syndrome, one-error
  decoding from explicit two-error logical failure, and eight-word support
  from disjoint logical cosets. Two actual normalized isometric controls
  preserve all basis densities but destroy or reverse a superposition's
  off-diagonal coherence; the latter also has input-independent apparatus
  probabilities. These controls have explicit foundational-axiom checks.
  No proposition pair or `Unit` truth table replaces these
  value-level distinctions.
- Source, policy, build, formal-logic, and axiom audits pass.
