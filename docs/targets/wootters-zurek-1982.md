# Wootters-Zurek 1982

## Primary Source

- W. K. Wootters and W. H. Zurek, *A Single Quantum Cannot Be Cloned*,
  Nature 299 (1982), 802-803.
- DOI: `10.1038/299802a0`.
- `references/paradigm/quantum-foundations/wootters-zurek-1982/` contains a
  complete institutional copy of the original article, extracted text,
  provenance, and checksums.

No author TeX is available. The formalization follows the original two-page
article rather than a later review of the no-cloning theorem.

## Target

Parse the paper's complete logical structure:

1. retain the selected vertical and horizontal photon polarizations, the
   nontrivial 45-degree superposition, their literal pairwise distinction,
   the amplifier, its ready state, and its records;
2. state exact copying of the two selected polarizations as a device setup;
3. expose unitary linear evolution and deterministic output uniqueness;
4. retain the branchwise output obtained by applying linearity to the input
   superposition, including the selected real-amplitude same-polarization
   coefficients and zero mixed coefficients;
5. retain normalized complex apparatus records, their actual inner product,
   the two-by-two reduced photon density matrix, and `Tr(rho^2)` purity;
   distinguish physically distinct record rays, which yield a mixed reduced
   photon state, from equal or phase-equivalent records, which retain purity;
6. retain the complete ordered tensor-square output required to clone the
   superposition, with coefficients `α²`, `αβ`, `αβ`, and `β²`;
7. derive that the selected amplifier cannot copy every polarization state;
8. keep the Stokes-parameter readout and conditional EPR signalling proposal
   as distinct paper-local routes;
9. derive failure of that selected signalling scheme from the replication
   obstruction without promoting the shared component to a no-signalling
   theorem;
10. preserve the exception for selected mutually orthogonal polarizations and
    the paper's all-quantum-system scope statement;
11. retain the separate one-incoming-photon stimulated/spontaneous-emission
    calculation, actual equal positive emission probabilities, spontaneous
    polarization independent of the original input, equal nonzero perfect-clone
    and random-companion counts, and the experiment-underway status.

## Logical Cautions

- Copying two selected states is not arbitrary-state replication.
- The selected coefficient witness is a normalized nontrivial real-amplitude
  sector explicitly tied to the selected superposed polarization; it does not
  claim to replace the paper's general complex
  Hilbert-space calculation.
- Linearity and an output mismatch require deterministic-output uniqueness to
  exclude another output for the same input.
- Unequal apparatus vectors related by a global phase represent the same
  physical record ray. Actual mixing requires
  `|<A_hor|A_vert>|^2 < 1`; raw vector inequality does not suffice.
- Distinct record rays need not be orthogonal. Orthogonal records erase the
  off-diagonal photon coherence, whereas partially overlapping records retain
  nonzero off-diagonal coherence despite reduced purity.
- The paper states the pure/mixed distinction but does not print the modern
  reduced density matrix or its purity formula; those are explicitly marked
  as reconstructed source logic, not direct quotations.
- The EPR discussion is conditional on an unavailable cloning device.
- Failure of one cloning-based protocol is not a general derivation of
  relativistic no-signalling.
- The stimulated-emission result is an imported calculation restricted to one
  incoming photon. Equal probabilities are not asserted to be one-half: other
  outcomes are not excluded by the original paper.
- Equality of stimulated/spontaneous probabilities, input-independent random
  polarization, and one random spontaneous photon per actual clone are three
  distinct physical claims. The companion prediction requires positive equal
  photon counts, so `0 = 0` cannot satisfy it.
- The proposed photon-replication experiment is deferred rather than reported
  as completed evidence.

## Acceptance

- The original paper is archived and source-audited.
- Every source route terminates in a substantive checked Lean theorem.
- The apparatus-record case split and tensor-square mismatch are explicit.
- The apparatus calculation retains the normalized complex record vectors,
  actual inner product `<A_hor|A_vert>`, and full reduced density matrix
  `((alpha^2, alpha beta overlap), (alpha beta conj(overlap), beta^2))`.
  The reported purity is both the actual `Tr(rho^2)` and
  `alpha^4 + beta^4 + 2 alpha^2 beta^2 |overlap|^2`.
- The phase-equivalent witness has distinct vectors, overlap `-1`, and purity
  `1`. The orthogonal witness has overlap `0` and purity `337/625`; the
  partially coherent witness has overlap `3/5`, a nonzero off-diagonal entry
  `36/125`, and purity `11017/15625`.
- The equal-record branch stores the same-polarization and mixed-polarization
  coefficients as real-valued Lean relations. The checked mismatch uses the
  nonzero `αβ` target cross coefficient. Physically distinguishable records
  retain a derived actual mixed-reduced-output versus pure-clone exclusion;
  unequal phase-equivalent records are covered by the actual density's
  zero mixed-polarization population versus the clone's nonzero population. The
  `OutputMismatchCalculation` input is now only the density representation
  of the required tensor-square clone, not an assumed output inequality.
- The actual equation-(4) ket has two photon coordinates and a separate
  apparatus coordinate. It vanishes in the `VH/HV` sectors and is invariant
  under exchange of the photon coordinates. The two-by-two readout is the
  `VV/HH` block, not either individual photon's marginal. The full pair
  density is obtained by tracing out only the apparatus.
- The shared `FiniteQuantumState.TwoBranchRecordState` API, independently
  required by Zeh 1970, derives positive unit-trace density, global purity,
  the actual reduced matrix, and overlap-dependent purity. The source case
  contract identifies the selected output density but no longer supplies
  a free `reducedPhotonOutputMixedAt` conclusion. That predicate is defined
  using positivity and trace-square purity of the represented pair density.
- Equal normalized records give actual pair purity. Distinguishable record
  rays give actual pair mixedness. The required clone's normalized tensor
  square is proved pure, so the mixed-versus-pure output exclusion is a
  checked deduction from the explicit representation inputs.
- The source input no longer forces every unequal pair of vector
  representatives to have squared overlap below one. Two added inhabited
  boundaries expose that non-exhaustive classification and prove that the
  phase-equivalent diagnostic is an actual pure, noncloning photon pair.
  The certified mismatch retains the original equal-record and mixed-state
  arguments while using the general density obstruction for the remaining
  records. This clarification is a reconstructed step, not a quotation.
- Three additional inhabited boundaries distinguish pair purity from
  individual-photon purity, pure correlated pairs from perfect clones, and
  single-photon diagonality from loss of pair coherence. The finite
  `3/5,4/5` identical-record diagnostic has a pure pair, single-photon purity
  `337/625`, zero single-photon off-diagonal entry, and nonzero `VV/HH` pair
  coherence. These are diagnostic choices, not a numerical claim in Nature.
- The shared context owns the paper's description, photon system, two basis
  polarizations, superposed polarization, amplifier, ready apparatus,
  calculated output, and regime; exact semantics identifies the shared model
  with that context-owned selection.
- Shared-framework use retains the basis-copying setup, deterministic output
  uniqueness, literal pairwise distinction of the three selected
  polarizations, the linear-output calculation, and the distinct
  required-output comparison.
- The output-led established shared result stores the inhabited deterministic
  setup, actual linear output, mismatch, and arbitrary-state replication
  exclusion; both implication-valued calculations and the complete route are
  reconstructed from those facts.
- The p. 802 argument derives the direct nonvacuous shared obstruction, whose
  finite witness makes all nine selected indices and all nine retained
  functions or relations active in the physical route.
- The same source route realizes a typed structural explanation. Its
  constraint contains the selected polarization roles, amplifier and ready
  state, actual linear output, required clone output, deterministic
  uniqueness, and mismatch; necessity rederives arbitrary-replication
  exclusion without assuming it. No EPR or signalling conclusion is imported
  into that explanation.
- An independently typechecked downstream client can pair this exact
  polarization-linearity source explanation with Calderbank-Shor's distributed
  encoding and error recovery; the comparison requires its own encoding and
  no-independent-copy derivation and does not attribute quantum error
  correction to the 1982 paper.
- All twelve shared claims transfer to the selected theory and represented
  experiment.
- All paper-specific EPR, polarization, readout, and emission claims remain
  paper-local.
- The p. 803 imported-emission calculation retains exactly one incoming
  photon, actual positive equal stimulated/spontaneous emission probabilities,
  two nonzero normalized spontaneous-polarization outcomes, and a universal
  input-polarization independence condition.
- The random-companion conclusion retains an actual clone and equality of the
  perfect-clone and randomly polarized spontaneous-photon counts; the
  experiment-underway claim is still not completed empirical confirmation.
- Every source claim and route has semantic coverage.
- Typed countermodels show that basis copying does not supply the linear
  output, linearity and uniqueness do not supply the clone-output mismatch,
  mismatch without uniqueness still permits replication, and completed
  outputs do not reconstruct an absent setup. A separate one-state
  countermodel shows that nominal distinction and superposition predicates
  cannot supply three literally distinct states.
- Five additional value-level emission countermodels distinguish the
  one-incoming-photon regime, equal probabilities from an unsupported `1/2`
  assignment, probability equality from input-independent random
  polarization, random emission from one-for-one companion counts, and a
  vacuous `0 = 0` count match from an actual clone-companion prediction.
- Seven independent apparatus countermodels distinguish normalized records
  from their actual inner product, that inner product from the reduced
  density matrix, that matrix from its reported purity, raw vector inequality
  from physical decoherence, physical distinguishability from orthogonality,
  distinguishable records from erased coherence, and matching populations
  from matching reduced-state purity.
- Grounding requires the selected two-state copying setup and unitary output
  uniqueness but no calculated superposition output, mismatch, route, or
  obstruction. Technical completion and grounding remain independent, and
  mutations of all eighteen retained model components directly fail both the
  exact selected-semantics certificate and the finite model's nonvacuous
  obstruction.
- Source, policy, build, formal-logic, and axiom audits pass.
