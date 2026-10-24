# Bell 1966 Hidden-Variable Formalization Target

## Primary source

J. S. Bell, *On the Problem of Hidden Variables in Quantum Mechanics*,
Reviews of Modern Physics 38 (1966), 447-452.

The archived original SLAC preprint is:

- `references/paradigm/quantum-foundations/bell-hidden-variables-1966/bell-hidden-variables-1966.pdf`

## Required formal content

`PhysicsLogic/Papers/Bell1966.lean` must distinguish:

1. quantum-state expectation values from values in hypothetical
   dispersion-free states;
2. recovery of quantum statistics by averaging from the stronger demand that
   each dispersion-free state obey every quantum expectation identity;
3. Bell's explicit two-dimensional spin-one-half construction, retaining
   equations (1)-(3): the entrywise Pauli observable, its two spectral
   values, the nontrivial rotated-component branch of the hidden-sign rule,
   and the uniform `lambda` average returning `alpha + beta_z`;
4. additivity for compatible observables from unrestricted additivity across
   incompatible experimental arrangements;
5. the mathematical von Neumann contradiction from Bell's physical rejection
   of its extra premise;
6. the Jauch-Piron projection argument from its cross-arrangement
   intersection rule;
7. the dimension-greater-than-two Gleason obstruction from the
   two-dimensional construction;
8. satisfaction of every compatible projector constraint from existence of
   one context-independent global value assignment;
9. Bell's artificial context-indexed projector construction from the
   noncontextual model excluded by Gleason;
10. deterministic contextual values separately from indeterminism;
11. Bohm's configuration distribution and deterministic guidance from the
    nonfactorability calculation producing distant apparatus dependence,
    retaining equations (8)-(9): the spin-indexed two-particle density,
    componentwise Schrödinger equation with both analyzing fields, and both
    configuration-space guidance velocities;
12. the exhibited nonlocal Bohm model from a proof that every hidden-variable
    completion must be nonlocal.

## Printed-Formula Domain Audit

The Bohm countermodel retains positive selected configuration-space density,
and the spin-half countermodel retains nonzero `beta` norm and direction,
while separately withholding Bell's printed equations. No constant
named-output predicate replaces these distinctions.

## Bohm Apparatus-Dependence Countermodel Audit

A proof-free reduced readout retains a real two-by-two two-spin amplitude
matrix, selected local and remote positions, the positive configuration
density as the sum of four squared spin amplitudes, two remote analyzing
field values, and the local guidance current and velocity at each remote
apparatus setting. The selected antisymmetric matrix has diagonal entries
zero and off-diagonal entries `1` and `-1`; its nonzero crossed determinant
proves that no product of one-particle spin amplitudes can reproduce it.

One checked witness retains this nonfactorizable wave, density `2`, distinct
remote fields, and the density-divided guidance law, but gives both settings
the same zero local current and velocity. Entanglement and a remote field
change therefore do not themselves establish a dynamical influence. A
second witness retains the same wave, density, and remote field values while
giving the two settings currents `0` and `2`, hence velocities `0` and `1`.
A general Lean theorem proves that distinct currents divided by the same
positive density imply distinct local velocities. The Bell conclusion
therefore depends on the actual equation-(8)/(9) current bridge rather than
an enum-to-Prop entanglement or influence label.

## Inhabited spin threshold, incompatible apparatus, and projector intervals

Bell's equation-(3) threshold is binary: the isolated zero of its argument
must still select one of the two Pauli eigenvalues. The earlier `Real.sign`
encoding produced `0`, contradicting the separately required eigenvalue
predicate and making the complete spin construction impossible. The corrected
`binaryThresholdSignValue` has an inhabited `alpha=0`, `beta=(0,0,1)`
spin-up model; the binary threshold `lambda=-1/2` returns `+1`, and its
literal uniform integral over `[-1/2,1/2]` is `1`.

The von Neumann route retains three distinct Stern-Gerlach arrangements:
`sigma_x=1`, `sigma_y=1`, and `sigma_x+sigma_y=sqrt(2)`. The Jauch-Piron
route retains projectors onto `(1,0)` and `(3/5,4/5)`, their noncommuting
matrices, separately certain hidden values, and their zero meet.

Bell's cumulative projector assignment has Born weight `1/2` in both
contexts, cumulative Born intervals `[0,1/2)` and `[1/2,1)`, and
deterministic values `1` and `0` at the same hidden parameter
`lambda=1/4`. Gleason's dimension-`>=3` restriction does not apply to the
inhabited dimension-two spin model. Distinct remote fields and positive
density do not establish distant influence without a current-coupling bridge;
one selected nonlocal mechanism does not prove universal nonlocality.

The independent certificate has **twenty physically inhabited Bell
boundaries**.

## Acceptance criteria

- The original paper anchors every substantive claim and inference step.
- Every declared route has a semantic realization theorem.
- The von Neumann, Jauch-Piron, and Gleason calculations occur as named
  proposition hypotheses with exact logical outputs.
- Source calculations, compatible additivity, the contextual construction,
  and Bohm setup/calculation inputs are premise-free contracts rather than
  conclusions manufactured from the antecedents they later analyze.
- The spin-half construction projects a separate source-formula claim whose
  selected readout is bridged to the chosen spin state, hidden state,
  observable, and apparatus context. The readout retains the 2-by-2
  `alpha + beta dot sigma` matrix, the exact two-value spectrum, Bell's
  piecewise `X` choice and sign formula, and the literal interval integral
  over `lambda`; a bare construction label cannot supply that package.
- Coverage reconstructs every nonempty-premise result from its exact checked
  `ClaimsHold` map. The von Neumann comparison consumes the retained
  conditional conclusion, and the final Bohm scope consumes the retained
  nonlocal-model result instead of replaying either calculation.
- `all_routes_are_semantically_realizable` constructs the complete six-route
  dependency graph from twelve raw paper-local inputs; the exhaustive theorem
  is a direct alias and does not assume completed route certificates.
- The contextuality adapter exposes the mature paradigm type in a checked
  theorem signature.
- The formalization does not infer dispersion freedom merely from satisfying
  context constraints.
- The Bohm route retains Bell's explicit statement that no universal
  nonlocality proof was supplied in this paper.
- The Bell nonfactorability countermodels contain an actual two-spin matrix,
  positive spin-summed density, remote analyzing-field values, guidance
  currents, and local velocities; absent current coupling blocks influence,
  while the explicit positive-density guidance bridge proves it.
- The Bohm trajectory calculation projects a separate selected formula claim
  before the nonlocality result. Its readout keeps the two-spinor wave
  components, `rho = sum |psi_ij|^2`, the componentwise equation-(8)
  Hamiltonian with explicit finite Pauli-field actions, and both equation-(9)
  density-divided currents; the wave, density, potential, analyzing fields,
  magnetic moments, and differential readout are tied to Bell's selected
  Bohm state and two arrangements.
- The shared complete-projector valuation component is used only through
  explicit paper-local bridges between Bell's real-valued projector
  constraints and the binary exactly-one rule independently required by
  Kochen-Specker 1967.
- Bell's reference-context premise and Gleason obstruction explicitly
  construct the shared model-indexed
  `ProjectorValuationObstructionRouteApplicableAt` proposition before the
  checked theorem establishes exclusion of a context-independent model.
  The reference premise retains both completeness and availability at each
  chosen context, and Bell's selected projector supplies the explicit
  inhabited complete-context witness.
- `bell_source_inputs_realize_structural_projector_contextuality` is the
  ordinary pre-endpoint explanation: it uses the applicable complete-projector
  route but no Bell derivation token.
- `bell_source_inputs_realize_source_structural_projector_contextuality`
  separately retains Bell's Gleason/apparatus derivation, including both
  real/binary coloring bridges, so ordinary shared contextuality cannot
  certify its own paper provenance.
- Bell constructs a named proof-free projector-valuation calculation model
  and proves exact retention of availability, complete contexts,
  context-indexed binary values, and reference-context choice. The route,
  established result, exhaustive claim theorem, and grounding all use that
  same model.
- `bell_reference_contexts_realize_shared_selected_projector_setup` constructs
  the pre-output grounding premise from Bell's selected projector and complete
  reference arrangements. Grounding does not assume the Gleason no-coloring
  output or the resulting no-go conclusion.
- A finite logical framework witness realizes the complete obstruction route
  and locally consistent contextual values. Direct activity theorems keep
  availability, completeness, assigned values, and reference choice logically
  distinct; the witness is not presented as Bell's Hilbert-space model.
- `bell_projector_route_exhibits_nonvacuous_shared_projector_obstruction`
  projects the established route to an inhabited complete projector context,
  complete reference coverage, the no-coloring result, and
  context-independent-model exclusion at the named model.
- The established Bell route exhaustively realizes all six shared claims:
  reference-context availability, no global exactly-one coloring, no
  context-independent model, the generic contextuality obstruction, and the
  explicit contextual-value consequence for every locally consistent model,
  together with the direct nonvacuous obstruction.
- Bell's contextual-hidden-state exclusion consumes that established shared
  result, whose named complete-route projection retains the exact reference
  and coloring inputs.
- `gleason_obstruction_forces_some_apparatus_dependent_value` turns that
  exclusion into a witnessed observable and two available apparatus contexts
  with unequal real-valued assignments, matching Bell's complete-apparatus
  qualification without identifying contextuality with indeterminism.
- The binary calculation, the dimension-greater-than-two quantum theory, and
  the represented projector-measurement situation are distinct Lean objects.
  Theory/world transfer requires the explicit Gleason-dimension and
  real/binary constraint bridges, but grounding does not require the Gleason
  no-coloring output or the established obstruction.
- A named grounded adapter transfers every shared claim to the selected
  dimension-greater-than-two theory and represented projector-measurement
  situation through those bridges.
- The shared framework rejects independent mutations of every retained
  projector-scenario family.
- A reduced formula countermodel keeps a named spin-half construction true
  while falsifying the selected Pauli-matrix entry, so equation retention
  cannot regress to prose or a calculation label.
- A second reduced formula countermodel keeps a named Bohm trajectory
  calculation true while assigning nonzero density to an identically zero
  spinor, so equations (8)-(9) cannot regress to a distant-influence label.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
