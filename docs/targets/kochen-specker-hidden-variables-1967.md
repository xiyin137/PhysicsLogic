# Kochen-Specker 1967 Hidden-Variable Formalization Target

## Primary source

Simon Kochen and E. P. Specker, *The Problem of Hidden Variables in Quantum
Mechanics*, Journal of Mathematics and Mechanics 17 (1967), 59-87.

The archived original publisher scan is:

- `references/paradigm/quantum-foundations/kochen-specker-1967/kochen-specker-1967.pdf`

The publisher DOI contains `1968`, while the article and Crossref print
metadata give the publication year as 1967.

## Required formal content

`PhysicsLogic/Papers/KochenSpecker1967.lean` must distinguish:

1. reproduction of quantum probability distributions from preservation of
   functional relations among observables;
2. the trivial product-space statistical construction from a successful
   classical reinterpretation;
3. functions of one observable from partial addition and multiplication of
   commeasurable observables;
4. the necessary commutative-embedding criterion from its finite
   obstruction;
5. the 117-direction graph construction from its exactly-one coloring
   output, including 117 distinct normalized real three-dimensional rays and
   the actual orthogonality of each selected frame;
6. the continuum or Gleason alternatives mentioned in the paper from the
   finite proof actually selected by the authors;
7. the abstract proposition obstruction from its spin-one realization,
   including the paper's displayed proposition that the selected spin
   component is **not** zero and the explicit complementary translation to
   the shared convention in which `true` means zero spin;
8. mathematical commutativity of squared orthogonal spin components from
   physical commeasurability and simultaneous measurement through the
   rhombic spin Hamiltonian, its actual angular-momentum commutators, all
   three displayed equation-(8) reconstruction polynomials, and its three
   distinct spectral outcomes;
9. the proposed orthohelium experiment, the fact that it had probably not
   been performed, and the separate related nickel-salt evidence with its
   fixed, non-switchable, non-rotatable crystalline field;
10. a global hidden prediction from the testable rhombic-field context that
    contradicts it;
11. a single-valued commutative embedding from the many-valued observable
    splitting objection and its homomorphic-relation reduction;
12. the spin-one no-go from the separate positive two-dimensional
    electron-spin model that fixes the scope of the obstruction;
13. preservation of compatible algebraic relations from von Neumann's
    unrestricted additivity across noncommuting observables;
14. reproduction of individual experiment probabilities from propagation
    of probabilities between experiments;
15. meaningful partial-Boolean substitutions from unrestricted classical
    substitutions;
16. the model-theoretic embedding theorem from the final exhibited
    classical tautology that is quantum mechanically refutable.

The pp. 71-73 source readout keeps the actual metastable orthohelium sector
`n = 2, l = 0, s = 1`, three-by-three complex spin matrices, their cyclic
angular-momentum commutators, `J_x^2 + J_y^2 + J_z^2 = 2 I`, commuting
squared-spin components, and the complementary projectors
`P_zero = I - J_alpha^2` and `P_nonzero = J_alpha^2`. Page 72 explicitly
describes its displayed proposition as "the component of angular momentum
in the direction alpha is not 0." The reusable exactly-one route uses the
complementary rank-one zero-spin projector; a proved matrix equation makes
that normalization explicit rather than identifying it with the original
nonzero proposition.

The physical measurement keeps distinct real coefficients and the actual
Hamiltonian `H_s = a S_x^2 + b S_y^2 + c S_z^2`. Each of its three squared
spin components is retained as the precise polynomial in `H_s` displayed in
equation (8). The separate spectral readout has lines `a+b`, `b+c`, `c+a`
and identifies exactly one zero squared-spin component on every outcome.
These are explicit source-calculation hypotheses, not silently claimed
Lean proofs of the paper's perturbation calculation.

Page 71 prints a `1/sqrt(2)` prefactor on `J_z` that conflicts with the
paper's own unit spin-one eigenvalues. A named theorem detects this
normalization error; the physical formalization uses a consistent
basis-equivalent spin-one representation and never assumes the printed typo
together with the incompatible source spectrum.

The source-map coverage layer treats the statistical construction, finite
coloring calculation, embedding and measurement bridges, spin-half model,
von Neumann no-go contract, and quantum-logic bridge as independent
source-facing propositions. Every nontrivial result step recovers its exact
atoms from the checked `ClaimsHold` premise map before applying a
paper-local theorem. Dependent embedding, spin-one, homomorphic-splitting,
von Neumann, and quantum-logic routes consume the exact transitive
`routeDependencyIds` bundle; route certificates establish predecessor
availability but are not mined for paper-local witnesses. The raw
`all_routes_are_semantically_realizable` theorem assembles all nine routes
from sixteen source-facing inputs and certifies `routedArgument.routeIds`;
the old exhaustive name is its checked alias.

## Shared-framework decision

Bell 1966 and Kochen-Specker 1967 independently require the same narrow
technical inference:

- projectors occur in complete compatible contexts;
- each complete context must receive exactly one selected binary value;
- a context-independent hidden state induces a global projector coloring;
- an explicit paper-local mathematical calculation excludes every global
  coloring.

This repeated inference is extracted in
`PhysicsLogic/Framework/ProjectorValuationObstruction.lean`. The paper's
reference-context premise and finite 117-direction calculation explicitly
construct the shared model-indexed route-applicability proposition before the
established shared obstruction excludes context-independent values. The named
proof-free calculation model exactly retains availability, complete contexts,
context-indexed binary values, and reference-context choice. The paper-local
exclusion consumes that established result through the shared projection, and
the complete route remains recoverable separately from its conclusion. The
pre-calculation `Finite117DirectionProjectorSetup` separately retains selection
of the 117-direction family and an actual available projector in a complete
context, matching the nonempty partial Boolean algebra on pp. 67-70. Together
with reference coverage it grounds the selected model without assuming the
finite no-coloring output.
The direct `NonvacuousProjectorValuationObstructionAt` proposition therefore
cannot be realized by an empty declared complete context. The
derived contextual-value theorem is implication-valued: if a model supplies
context-indexed values satisfying every complete context, at least one
projector varies between two available contexts. It does not claim that the
paper constructs such a model.

A separate finite logical witness realizes exact selection, route
applicability, the obstruction, local context satisfaction, and an explicit
contextual value. Direct activity theorems distinguish availability,
completeness, assigned values, and reference choice; this witness is not the
paper's 117-direction Hilbert-space construction.

The following remain paper-local:

- Bell's Gleason and ordered-apparatus constructions;
- Kochen and Specker's partial algebras, 117-direction graph, spin-one
  operator calculation, rhombic-field measurement, homomorphic relation,
  sphere-and-disk model, and quantum-logic formula;
- all Hilbert-space, graph-theoretic, perturbative, integral-equation, and
  model-theoretic proofs.

## Acceptance criteria

- Every substantive claim and inference step has a page anchor to the
  original 1967 article.
- Every declared route has a semantic realization theorem.
- Every nontrivial coverage step reconstructs its conclusion from the exact
  checked premise map; the implication-shaped von Neumann no-go calculation
  remains an independent source contract rather than a consequence of the
  positive spin-half model.
- Dependent route theorems consume exact computed dependency bundles, and the
  raw all-routes theorem constructs those bundles without assuming completed
  route certificates.
- The 117-direction construction occurs as an explicit proposition
  hypothesis with 117 actual distinct normalized rays, Euclidean
  orthogonality, and the exact no-global-coloring output used downstream.
- The physical no-go requires a separate rhombic-field measurement bridge.
- The paper's displayed nonzero-spin proposition and the shared rank-one
  zero-spin coloring proposition are explicitly complementary; their
  polarities are never silently identified.
- The spin-one readout retains actual complex matrices, cyclic commutators,
  commuting squared-spin components, idempotent complementary projectors,
  the spin-one Casimir, and the actual orthohelium quantum numbers.
- The measurement bridge retains distinct rhombic coefficients, the actual
  Hamiltonian, all three equation-(8) polynomial source hypotheses, and
  three distinct exactly-one-zero spectral outcomes.
- The printed `J_z` normalization typo is detected without creating an
  inconsistent physical assumption package.
- The related nickel-salt evidence does not become a claim that the proposed
  direct orthohelium experiment was performed or that the fixed crystalline
  field can be switched on, switched off, or rotated freely.
- Independently inhabited countermodels separate numeric direction labels
  from actual rays, quantum-number labels from operator algebra, zero from
  nonzero projector polarity, squared-spin relations from angular-momentum
  commutators, coefficients from Hamiltonians, Hamiltonians from spectra,
  degenerate branches from distinguishable lines, calculation from a
  measurement bridge, nickel evidence from adjustable-field control, and
  the printed longitudinal matrix from the physical spin-one component.
- The positive two-dimensional model is retained and used to diagnose the
  extra von Neumann premise.
- The shared projector framework is realized by both Bell 1966 and
  Kochen-Specker 1967 without identifying their mathematical calculations.
- `finite_coloring_source_inputs_realize_structural_projector_contextuality`
  is the ordinary pre-endpoint explanation from the applicable shared route.
- `finite_coloring_source_inputs_realize_source_structural_projector_contextuality`
  separately retains the finite-117-direction derivation token and reference
  contexts, so the ordinary explanation cannot stand in for the paper's
  finite coloring argument.
- `finite_coloring_calculation_exhibits_nonvacuous_shared_projector_obstruction`
  projects the established finite route to the inhabited complete-context,
  reference-coverage, no-coloring, and context-independent-model exclusion
  proposition at the named model.
- The established finite-coloring result exhaustively realizes all six
  shared claims: reference-context availability, no global exactly-one
  coloring, no context-independent model, and the generic contextuality
  obstruction, together with the explicit conditional contextual-value
  witness for every locally consistent model and the direct nonvacuous
  obstruction.
- `locally_consistent_projector_values_must_vary_between_contexts` retains the
  local-consistency premise and returns a projector plus two available
  contexts with unequal values; it does not promote the no-go theorem into an
  existence result for contextual hidden variables.
- The finite coloring calculation, the spin-one quantum theory, and the
  represented orthohelium measurement situation are distinct Lean objects.
- `finite_projector_setup_realizes_shared_selected_projector_setup` makes the
  exact pre-output boundary explicit: family selection, complete-context
  inhabitance, and reference coverage precede the coloring obstruction.
  Theory transfer retains the 117-direction and commutative-embedding bridge;
  world transfer separately retains the spin-one and rhombic-field bridges.
  Grounding uses the selected family condition, not the finite no-coloring
  output or established obstruction.
- A named grounded adapter transfers every shared claim to the selected
  spin-one theory and represented orthohelium measurement situation through
  those explicit bridges.
- The route, established result, exhaustive claim theorem, and grounding all
  use the same exactly retained calculation model, and the shared framework
  rejects independent mutations of every retained scenario family.
- The formalization contains no `sorry`, `admit`, or custom axiom.
