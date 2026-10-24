# Lieb-Robinson Finite-Velocity Target

## Primary Source

Elliott H. Lieb and Derek W. Robinson,
*The Finite Group Velocity of Quantum Spin Systems*,
Centre de Physique Theorique report `72/P.457` (April 1972), published in
*Communications in Mathematical Physics* **28** (1972), 251-257.

The complete original report scan and a searchable extraction are archived
under:

- `references/paradigm/condensed-matter/lieb-robinson-1972/`

## Formal Scope

`PhysicsLogic/Papers/LiebRobinson1972.lean` captures:

1. cubic-lattice quantum-spin kinematics, finite-dimensional site spaces,
   isotone local matrix algebras, the quasi-local norm completion, and spatial
   translations;
2. Hermitian, translation-invariant finite-range interactions and
   finite-volume Hamiltonians;
3. the imported construction of strongly continuous norm-preserving
   quasi-local time automorphisms;
4. reduction of arbitrary local observables to a finite one-site matrix basis;
5. the equations-of-motion differential inequality for local commutators;
6. positivity, analyticity, and commutator domination by the Green function;
7. the contour estimate giving a finite threshold velocity and exponential
   decay outside faster spacetime rays;
8. the paper's state-independent physical interpretation as finite
   information-propagation velocity;
9. the stated extension to an unspecified admissible class of exponentially
   decreasing infinite-range interactions, its omitted refinement
   calculation, and the independently qualified class of slower-decaying
   interactions whose commutator decrease is tail-linked and nonexponential;
10. the crude but computable upper bound, upper bounds at every proposed
    commutator-hierarchy truncation, the proposal to improve the estimate,
    and the open convergence question;
11. extension from strictly local to quasi-local observables by norm density;
12. the invariant-state representation, weak cone mean, compressed abelian
    algebra, and `G`-abelian conclusion;
13. unique barycentric decomposition of invariant states into extremal
    invariant states.

## Shared Framework Boundary

The source norm is now the norm of an actual translated Heisenberg
commutator in `QuantumSpinOperatorModel`. The setup requires isotone local
star subalgebras, disjoint-support commutation, norm density, and local
self-adjoint interaction terms. Finite-volume Hamiltonians and exponential
conjugation are constructed, while the infinite-volume convergence and local
analyticity remain explicit imported obligations. The certified dynamics route
can be constructed from those actual regularity conditions.

The original report's pp. 3-5 lattice data are now represented by
`CubicLatticeOperatorGeometry`: sites are equivalent to `Fin dimension -> Int`,
length is the Euclidean norm, spatial translations form an actual automorphism
group action, and local algebras transform with their supports. The setup
requires positive dimension, full `N^|X|` matrix algebras, disjoint tensor
generation, and a faithful spatial action. Finite range means exactly that
the union of nonzero interaction supports containing the origin is finite.
Translation invariance proves the corresponding neighborhood is finite at
every site. Covariance of finite-volume Hamiltonians and uniqueness of the
actual limiting dynamics derive spacetime covariance.

The certified dynamics route recovers those physical conditions directly.
The unbounded exterior domain follows from the lattice coordinates, rather
than an assigned displacement-size function. Infinite-integer-lattice scalar
controls satisfy the p. 9 two-body exponential estimate while having infinite
range, or have a finite origin neighborhood but fail uniform finiteness
without translation invariance. Their spatial operator action is explicitly
not faithful; they test the independence of interaction assumptions and do
not purport to realize the complete quantum-spin theorem.

A shared finite two-spin model has commuting equal-time tensor factors and
commutator norm `2 |sin(2t)|` after Hamiltonian evolution. It supplies a
physical countermodel to exact outside-cone vanishing, not a purported
realization of the original theorem's infinite exterior domain. The report's
asymptotic formula and Fourier-contour argument remain unchanged in scope.

Nachtergaele and Sims 2006 independently repeat the same narrow logical route:
a regime-valid metric local quantum system, controlled interaction, defined
dynamics, separated local observables, a paper-local commutator calculation,
state-independent exponential exterior-cone suppression, and a separate
finite-information-velocity interpretation. The repeated route is extracted
as:

- `PhysicsLogic/Framework/FiniteVelocityCommutatorCone.lean`

The existing `Paradigm.CausalLocality` module represents strict causal reach
and exact signal exclusion. Lieb and Robinson establish an asymptotically
exponentially small operator commutator outside an effective cone. Identifying
that result with exact microcausality would be inaccurate.

Accordingly, the shared finite-velocity context now owns only the
paper-required `localizedIn` relation, not a full exact-spacetime context.
Earlier placeholder values for spacelike separation, causal reach,
signalling, and compatibility have been removed. A separate checked
countermodel still shows that a completed approximate commutator-cone route
can coexist with failure of exact no-superluminal signalling.

The shared component therefore retains exponential suppression rather than
exact vanishing and finite information velocity rather than a universal light
speed. The 1972 Green-function and Fourier-contour calculation remains
paper-local, as do the interaction-tail refinements, quasi-local extension,
`G`-abelianness, and invariant-state decomposition.

The adapter binds all nine context selections to the exact paper objects and
defines `finiteVelocityCommutatorModel` as the resulting `selectedModel` with
the context's eleven semantic relation families.
`finite_velocity_commutator_model_retains_paper_semantics` proves exact
retention before setup, calculation, and interpretation establish the shared
route.

The terminal shared result is output-led: it retains exact selected semantics,
the inhabited setup, the calculated state-independent exterior-cone bound, and
the finite-information-velocity conclusion. The basis, differential,
Green-function, contour, and interpretation contracts are reconstructed from
those outputs when the shared claim vocabulary asks for the derivation route.

The original local-commutator route also directly realizes
`finite_velocity_inputs_realize_structural_information_propagation_explanation`.
Its typed constraint retains the exact local system, finite-range interaction,
two observables and regions, selected bound, and regime; the explained
phenomenon retains only the scoped finite-information-velocity content. The
adapter uses the source-anchored route inputs rather than the established cone
bundle. It therefore adds no exact signal exclusion or universal velocity.

The stronger source-sensitive theorem
`local_commutator_source_inputs_realize_source_structural_information_propagation_explanation`
retains the typed
`oneSiteDifferentialGreenFunctionAndContour` derivation. Its obtaining
relation requires the raw local setup, one-site basis reduction, differential
inequality, Green-function domination, Fourier-contour estimate, and separate
physical interpretation. The helper
`finite_velocity_source_inputs_make_shared_route_applicable` derives shared
applicability from those inputs without consuming the terminal cone result.

Theory/model/world grounding has an earlier boundary. It requires that exact
retention certificate and `LocalDynamicsSetupAt`: the selected dynamics,
controlled interaction, local observables, separated regions, and decay
regime. It does not require the Green-function/contour calculation, exterior
commutator suppression, or finite-information-velocity conclusion. The final
grounded theorem combines this independent model grounding with the complete
technical route.
Grounding without the local-dynamics setup is impossible, while a separate
setup-complete countermodel is grounded with every commutator-cone output
false.

## Logical Cautions

- Finite range does not itself supply the commutator estimate.
- Exponential two-body decay does not imply finite range.
- A finite origin interaction neighborhood needs translation invariance to
  imply finite neighborhoods everywhere.
- A lawful spatial group action need not be faithful, and a zero-dimensional
  lattice has no positive-velocity exterior domain.
- Exponential suppression is not exact commutator vanishing.
- The interaction-dependent group velocity is not a universal speed of light.
- A state-level weak correlation statement is not the state-independent
  operator-norm theorem.
- The strictly local result requires norm-density and isometry inputs before
  it extends to the quasi-local algebra.
- Asymptotic abelianness does not by itself supply the invariant-mean lemma.
- An upper bound at every hierarchy truncation and a proposal to improve the
  estimate do not establish convergence to the true propagation velocity.
- Exponential or slower decrease alone does not place an interaction in the
  unspecified classes for which the authors say their proof can be refined.
- The paper-local countermodels retain an unbounded exterior-cone sequence
  with nondecaying scaled commutator, vanishing interaction terms beyond a
  positive finite range, a positive exponentially suppressed commutator,
  distinct finite interaction velocities, zero state expectation with
  nonzero operator norm, and uniformly positive quasi-local approximation
  error.
- The two tail witnesses satisfy exponential and inverse-distance decay
  formulas but retain nonzero refinement-class residuals; the deferred route
  has an explicitly failed class/dynamics setup; the abelian witness retains
  a nonzero invariant-mean residual; and strictly improving hierarchy bounds
  retain a positive asymptotic gap above the true velocity.
- No proposition-valued existential, enum label, or vacuous truth table is
  used to represent these paper-local distinctions.
- The exponential-tail and slower-tail refinement contracts are stated but
  not calculated in the paper. Their class-membership, dynamics, contracts,
  direct outputs, and omitted-calculation scopes remain separate.

Semantic coverage now preserves the main spine without mining route
certificates for atom witnesses. Each nonempty step reconstructs its selected
inputs from a checked `ClaimsHold` map: the local commutator route builds the
full setup from the checked imported dynamics, then applies the one-site,
differential, Green-function, contour, interpretation, and scope contracts in
source order. The velocity-estimate and quasi-local routes recover the
finite-velocity output only from their checked step premises; the invariant
representation and decomposition routes do the same for the quasi-local and
G-abelian outputs. The exponential-tail and slower-tail remarks remain
independent qualified roots: they reuse a proof pattern, not the finite-range
theorem's conclusion. The complete synthesis reconstructs all eight
established outputs from its premise map. Local observable, norm-density,
invariant-state, and representation assumptions stay local to the stages that
introduce them.

## Acceptance Criteria

- Every main deductive route terminates in a substantive Lean theorem.
- Dependent routes recover dynamics, finite-velocity, quasi-local,
  G-abelian, decomposition, and final outputs from checked `ClaimsHold`
  premise maps rather than replaying them as setup or synthesis hypotheses.
- The local basis, differential inequality, Green function, contour estimate,
  invariant mean, and decomposition theorem have exact proposition-valued
  outputs used downstream.
- Every implication-valued calculation, imported theorem, and interpretive
  bridge is supplied independently; result steps apply it only after the exact
  selected setup and preceding calculated outputs are available.
- The source-map predecessor graph keeps the two tail extensions independent
  of the finite-range result while preserving the genuine downstream
  velocity-assessment, quasi-local, `G`-abelian, and decomposition edges.
- Tail-class membership, defined dynamics, nonexponential slower-tail output,
  and omission of both refinement calculations are retained explicitly.
- Every source-map atom has paper-local semantic content.
- Every named route has a checked semantic realization theorem.
- `all_routes_are_semantically_realizable` and
  `route_semantic_realization_is_exhaustive` construct all nine routes from
  twenty-four raw paper-local inputs rather than assuming completed route
  certificates.
- Epistemic status distinguishes imported dynamics, paper derivation,
  deferred tail refinements, physical interpretation, and open hierarchy
  convergence.
- `grounded_finite_velocity_result_transfers_every_shared_claim` transfers
  all ten shared claims, including exact selected semantics, through explicit
  theory and represented-world bridges for the named paper model.
- A checked countermodel rejects theory/model/world grounding when the local
  dynamics setup is false; a second permits setup-complete grounding while the
  commutator route and cone conclusion are false.
- The shared 20-component mutation theorem directly rejects every changed
  physical index or semantic relation under exact selected-model semantics.
- The source-anchored local-cone route establishes the model-level
  nonvacuous finite-velocity proposition.
- The same source-anchored inputs directly realize the typed structural
  explanation without consuming the established or nonvacuous cone result.
- The source-sensitive explanation additionally records the actual one-site,
  differential, Green-function, and contour derivation and cannot be obtained
  merely from an ordinary explanation with matching terminal outputs.
- Every one of the nine selected values and eleven relation families changes
  that completed proposition in the finite activity audit.
- Theory/model/world grounding remains independent of the completed cone
  calculation and finite-velocity interpretation.
- Countermodels enforce all listed non-identifications.
  The shared directional witnesses retain finite range, separated supports,
  exterior interaction norm, commutator norm/bound, propagation velocity,
  and interpretation residual; setup and calculation cannot be replaced by
  proposition-pair truth tables.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- constructing the local matrix algebras in Lean;
- proving the finite-volume thermodynamic limit;
- proving the differential inequality or Green-function estimate;
- evaluating the Fourier contour bound;
- calculating an optimal Lieb-Robinson velocity;
- proving the deferred infinite-range refinements;
- identifying the effective cone with relativistic light-cone causality;
- proving the invariant-mean or barycentric-decomposition theorems.
