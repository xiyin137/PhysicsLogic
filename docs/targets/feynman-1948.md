# Feynman 1948

## Primary Source

- R. P. Feynman, *Space-Time Approach to Non-Relativistic Quantum
  Mechanics*, Reviews of Modern Physics **20** (1948), 367-387, DOI
  `10.1103/RevModPhys.20.367`.
- `references/paradigm/quantum-dynamics/feynman-1948/` contains the APS
  version of record, extracted reading text, provenance, and checksums.

No author TeX exists. Source anchors use the original journal pagination.

## Target

Parse thirteen source-ordered routes:

1. distinguish coherent amplitude addition for unmeasured alternatives from
   probability addition after an intermediate measurement, retaining journal
   equations (3)-(5) as value-level relations over a nonempty duplicate-free
   list of alternatives;
2. state the ideal path-region and action-phase postulates, define the
   equation-(9) time-sliced regional amplitude, retain the explicit
   `exp(i S[path] / hbar)` contribution, retain equations (10)-(11) for
   action decomposition and classical segment action, separately combine the
   two postulates with equation (10) into equation (12)'s normalized
   exponential path integral, and interpret the regional squared magnitude;
3. use local action additivity to factor past and future path sums and define
   a predictive wave function;
4. under the stated quadratic-velocity and short-time restrictions, perform
   the normalization and expansion yielding the Schroedinger equation;
5. use finite-small-Planck stationary phase to obtain approximate classical
   orbit selection and effective-but-not-exact recovery;
6. separately take the Planck-constant-to-zero limit to recover Hamilton's
   principle and the Lagrangian equations;
7. define transition elements and derive the integration-by-parts, Newton,
   commutator, Hamiltonian, and momentum consequences;
8. retain transition amplitudes for a nonlocal-in-time action while recording
   the loss of an intermediate wave function;
9. eliminate a quadratic oscillator by Gaussian integration and retain the
   resulting history-dependent influence functional;
10. square the transition element to form the statistical density-matrix
    expression with separately tagged unprimed and primed history roles,
    two path histories, and action-difference phase, then separately sum over
    unspecified final oscillator states when applying oscillator elimination;
11. retain the formal spin interaction replacement, matrix-valued path
    coefficient, Pauli equation, four-coordinate path, periodic-parameter
    Klein-Gordon branch, distinct Klein-Gordon and Dirac-modified Lagrangian
    roles, and directly obtained squared Dirac operator;
12. preserve the unresolved functional measure, position-measurement scope,
    nonmanifest unitary invariance, and purely formal spin and relativistic
    extensions;
13. combine the routes without erasing postulated, calculated, approximate,
    expected, or open status.

## Logical Cautions

- The two path rules are postulates, not mathematical theorems proved here.
- Equations (3)-(5) retain regime-indexed amplitude and probability values:
  the coherent-unmeasured probability and disturbed-measured probability may
  differ even when they use the same selected probability handle.
- Segment modulus-square rules, coherent sum-before-square, and measured
  probability-product summation remain outputs of imported paper
  calculations, not internally proved quantum mechanics.
- An action phase alone supplies neither a path measure nor a normalized sum.
- Equations (9)-(11) do not by themselves supply equation (12); the latter is
  a separate imported combination calculation whose source-stated premises
  are the two postulates and equation (10), while equation (11) separately
  defines the segment action used in the completed formulation.
- The Schroedinger derivation requires a controlled short-time calculation
  and the paper's quadratic-velocity scope.
- Finite-small Planck constant supports approximate orbit selection, not the
  distinct zero-Planck-limit stationary-action conclusion.
- The checked shared limit-boundary witness retains finite Planck value
  `1/1000`, unit action scale, nonstationary variation `1/2`, cancellation
  and finite-stationarity residuals `1/1000`, tolerance `1/100`, and nonzero
  limiting Planck and stationarity residuals. Feynman p. 378 therefore
  realizes approximate classical-orbit selection without exact zero-limit
  stationarity.
- The classical action principle does not reconstruct the quantum path sum.
- A nonlocal transition amplitude does not imply an intermediate state wave
  function.
- Newton, commutator, Hamiltonian, and momentum consequences do not erase the
  integration-by-parts calculation that connects action variation to them.
- Eliminated oscillator coordinates do not by themselves retain the Gaussian
  integration calculation that produced the influence functional.
- Squaring a transition element does not by itself supply the two-history
  density-matrix phase or its unprimed/primed history-role assignment, and
  fixed final oscillator states do not supply the separate sum over
  unspecified final states.
- Replacing the spin interaction does not by itself supply the Pauli equation,
  and introducing a four-coordinate path does not by itself supply the
  squared Dirac operator.
- The doubled density-matrix slots are role-distinct without requiring the two
  selected path values to be unequal; diagonal matrix elements remain allowed.
  Likewise, the spin and relativistic replacements retain tagged expression
  roles instead of imposing a potentially false value-level inequality in a
  degenerate field configuration.
- Formal production of a relativistic wave equation does not provide the
  physical interpretation that the paper explicitly says is missing.
- The electromagnetic oscillator extension retains its deferred calculation
  status.

## Lean Semantics

`PhysicsLogic/Papers/Feynman1948.lean` defines paper-local measurements,
outcomes, configurations, paths, path regions, partitions, actions,
contributions, amplitudes, probabilities, wave functions, equations,
transition elements, operators, oscillators, influence functionals, and
density matrices.
The alternative route additionally carries a nonempty duplicate-free list of
intermediate outcomes together with regime-indexed complex transition
amplitudes, real transition probabilities, selected amplitude values, and
selected probability values. Journal equation (3) is encoded as segment and
endpoint squared-modulus equalities; equation (5) sums complex segment
products before `Complex.normSq`; equation (4) sums measured probability
products after the intermediate measurement.
Every imported integration, expansion, stationary-phase, and elimination
calculation is an explicit proposition consumed by a checked theorem.
The path-postulate route now also carries partition-indexed value-level
formulas for equation (9), the explicit action-phase exponential, equation
(10)'s segmented action sum, equation (11)'s minimum classical segment
action, and equation (12)'s normalized exponential regional path integral.
Their integral, limit,
minimization, and normalization operators remain imported mathematics; the
file does not pretend that a continuum functional measure has been proved.
Equation (12) is supplied by its own proposition-valued calculation contract,
which consumes equations (9), the action-phase exponential, and (10), rather
than being smuggled into either postulate.

The route interfaces distinguish paper-local setup from inherited physical
content. Path superposition consumes the certified measured/unmeasured
alternative result; wave-function factorization consumes the certified path
postulates; and the short-time Schroedinger route consumes the certified wave
factorization. The finite-small-h approximation, h-to-zero limit,
transition-element, and nonlocal-action routes each branch from the certified
path-amplitude result. The exact h-to-zero route does not inherit the
finite-small approximation, and the effective recovery route does not consume
the zero-limit result. Transition elements and nonlocal action likewise do
not inherit the wave or Schroedinger route merely because those topics appear
earlier in the article. Oscillator elimination consumes the certified
nonlocal-action result. The statistical-mechanics route separately consumes
the certified transition element to build the two-history density matrix,
then consumes the certified oscillator elimination only when it adds the
unspecified-final-state sum. The formal-equation route separately consumes
the certified path-amplitude result, then applies independent spin and
relativistic calculation contracts to retain the Pauli, Klein-Gordon, and
squared-Dirac outputs. In `Coverage.lean`, dependency certificates make
those predecessor claims available to the route, but each substantive result
is reconstructed from its checked step premise map instead of being extracted
from a route certificate or accepted as a duplicate theorem parameter.
`all_routes_are_semantically_realizable` constructs the certificate family
indexed by the declared source-route list directly from raw paper-local
inputs; `route_semantic_realization_is_exhaustive` is only its route-id
corollary.

The finite-small-h stationary-phase route directly realizes
`Paradigm/ClassicalQuantum.ClassicalRecoveryContext`. The selected quantum
description is the total path amplitude, the recovered classical description
is the representative path, and both uses of the regime are explicitly the
paper's finite-small-Planck approximation regime. Validity of the path
formulation, smallness of Planck's constant, nonstationary-phase cancellation,
the stationary-path calculation, and approximate classical-path selection
remain separate propositions. The adapter proves controlled structural
recovery, not prediction equivalence, exact stationary action, or a global
quantum/classical identification.

The exactness-aware adapter additionally keeps exact replacement of the path
sum by one classical path as a separate relation. Journal p. 378 supports a
paper-local bridge from finite-small-Planck approximate stationary selection
to failure of exact replacement. Its checked conclusion is therefore
effective-but-not-exact classical recovery, not merely a renamed
classical-limit claim. A separate `ClassicalLimitSetup` requires
`planckConstantTendsToZeroAt`; only that route supplies stationary action,
Hamilton's principle, and the Lagrangian equations.

The primary anchor is journal p. 378: nonstationary phases nearly cancel for
small Planck constant, stationary action approximately selects the classical
path before the zero-Planck limit, and Hamilton's principle yields the
Lagrangian equations of motion.

Together with Dirac 1933, the paper realizes
`Framework/ActionPhaseComposition.lean`. Only the action-phase composition
and stationary-action route is shared. The adapter context owns all ten
selected values and exposes one exact model, with the path contribution and
total amplitude remaining distinct selections. Those selected amplitudes,
rather than a nominal route mode, index the shared phase and composition
relations. Changing any selected value or any route-used relation fails exact
semantics for that context. The journal p. 371 and p. 378 adapter derives an
output-led established proposition: exact selected semantics plus
`NonvacuousActionPhaseCompositionAt`, so the selected phase, composition,
explicit `zeroParameterLimitAt` premise, zero-parameter-limit cancellation,
and stationary-action result hold directly at one model instead of only
behind implication-valued calculation contracts. The established result
stores no calculation or route proof; checked projections reconstruct them
from the direct relations.

The raw source chain now has ordinary and source-sensitive explanation
theorems. `feynman_source_inputs_realize_structural_stationary_action_recovery`
executes the shared route without requiring a source token. The stronger
`feynman_source_inputs_realize_source_structural_stationary_action_recovery`
adds Feynman's typed path-amplitude derivation from RMP pp. 368-378, exposes
that provenance, and entails the ordinary explanation when provenance is
forgotten. Neither theorem consumes the established action-phase endpoint.

`feynman_zero_parameter_limit_realizes_controlled_classical_recovery`
projects that terminal result into the neutral controlled-recovery contract.
It uses the zero-Planck branch and makes no exact-replacement judgment. The
existing finite-small-Planck `EffectiveClassicalRecoveryResult` remains a
separate effective-but-not-exact statement rather than a premise of this
shared projection.

Grounding separately consumes the narrow
`SharedActionPhaseGroundingSetup`. It contains only validity, system,
endpoint/history/partition, and h-to-zero premises. `PathPostulateSetup` and
`ClassicalLimitSetup` prove this narrow proposition in a separate theorem;
the grounding signature itself contains no phase, path-sum, cancellation, or
stationary-action conclusion.
Probability postulates, wave functions, the Schroedinger equation, operator
algebra, nonlocal actions, oscillator elimination, statistical density
matrices, Pauli/Klein-Gordon/Dirac formal constructions, and formal extensions
remain Feynman-local.

Every remaining paper-local countermodel is now a physical readout rather
than an enum truth table. Journal pp. 368-371 separates measured
square-then-sum from unmeasured sum-then-square with two explicit complex
contributions, and separates normalized local `exp(i S / hbar)` phase from
the independently supplied endpoint-composition value. Pages 374-378 retains
positive mass and time step, slice count and total interval, per-slice and
accumulated errors, wave-equation residual, action variation, and
phase-cancellation tolerance: a correct local phase or zero classical action
derivative does not supply the controlled short-time or quantum-cancellation
calculation. Pages 380-385 keeps the integration-by-parts boundary term and
action-derivative insertion separate from Newton/commutator/Hamiltonian/
momentum residuals, and uses nonzero temporal-memory and action-additivity
defects to show why a nonlocal transition amplitude does not define an
intermediate wave function. Pages 385-387 separately retains initial and
remaining oscillator-coordinate counts, quadratic/Gaussian/influence
values, the two tagged history slots and `exp(i (S-S') / hbar)` density
phase, inclusive final-state probability, spin-matrix dimension and Pauli
residual, four-coordinate/periodic-parameter and squared-Dirac residual,
calibrated-observable count, and position-measurement/new-prediction scope.
The resulting non-implications distinguish a formal setup from the missing
calculation or interpretation without asserting that the relevant
mathematics or physics has been proved.

`SourceMap.lean` records fifty-two atoms in thirteen routes. `Coverage.lean`
interprets every atom and certifies every route.

## Printed-Formula Domain Audit

The short-time countermodel retains positive mass, Planck, step, and expansion
scales with nonzero normalization. The path-postulate countermodel retains a
positive time slice, nonempty segmentation, nonzero normalization, and
explicit amplitude/action slots while withholding equations (9)-(11). No
constant named-output predicate or `Bool` status replaces these distinctions.

## Acceptance

- The original APS paper is archived and checksum-audited.
- Every claim and substantive step has a journal-page anchor.
- All thirteen routes terminate in checked semantic certificates.
- Downstream setup steps have empty source-map premise lists; predecessor
  physics enters through calculation and result steps, not hidden inside a
  setup alias.
- Coherent/measured alternative calculations, path postulates, wave and
  short-time derivations, classical bridges, transition calculations,
  nonlocal and oscillator assessments, statistical density-matrix and
  final-state calculations, spin and relativistic formal-equation
  calculations, and scope assessments are independent
  implication-valued contracts applied only at their result steps.
- The distinction between coherent amplitude addition and measured
  probability addition is a separate source-mapped premise consumed by the
  alternative-superposition result, not a hidden theorem parameter.
- Checked projection theorems retain equations (3), (4), and (5) after the
  alternative-superposition result is packaged.
- Checked projection theorems retain equation (9), the explicit
  `exp(i S[path] / hbar)` contribution, and equations (10)-(12) after the
  path-postulate result is packaged.
- A countermodel separates named path-postulate predicates from the displayed
  equations (9)-(11).
- A reduced value countermodel separates equations (9)-(11) from the
  additional normalized equation-(12) combination.
- A concrete two-alternative value countermodel makes coherent
  sum-then-square equal four and measured square-then-sum equal two, blocking
  any collapse of the two rules.
- Early and late result-step guards check the exact setup, predecessor, and
  contract premises used by each substantive conclusion.
- Coverage applies every substantive result theorem to the checked premise
  map declared by its source step; it does not precompute inherited outputs
  from route certificates, ignore premise maps, or restate predecessor
  physics as a fresh theorem input.
- The raw-input route-family theorem constructs all thirteen route certificates
  from paper-local setups, calculations, bridges, assessments, and postulates
  rather than assuming already-certified routes; the exhaustive theorem only
  projects that checked family to an arbitrary route identifier.
- The source map checks that path, wave, Schroedinger, finite-small
  approximation, classical, transition, nonlocal, oscillator, statistical,
  formal-equation, and complete conclusions rely on the certified predecessor
  outputs required by the paper's logical structure.
- The source map checks that the effective finite-small-h conclusion is
  independent of the h-to-zero setup and that the h-to-zero classical result
  does not borrow the finite-small approximation result.
- Postulates, deferred calculations, controlled approximations, author
  expectations, and open obligations remain explicit.
- The established transition-element route retains integration by parts
  together with Newton, commutator, Hamiltonian, and momentum consequences.
- The established nonlocal, oscillator, and scope routes retain the qualified
  generalization, Gaussian integration, position-measurement limitation, and
  no-new-predictions clause directly rather than only through implication-
  valued assessment wrappers.
- The statistical-mechanics route retains the squared transition element,
  tagged unprimed/primed history slots, two path histories, action-difference
  phase, and unspecified-final-state oscillator sum as separate checked
  outputs.
- The formal-equation route retains the spin interaction replacement,
  tagged vector-potential and Pauli-replacement roles, matrix-valued
  coefficient, Pauli equation, four-coordinate path, periodic-parameter
  Klein-Gordon branch, tagged Klein-Gordon and Dirac-modified Lagrangian
  roles, and squared Dirac operator as separate checked outputs while leaving
  their physical-understanding limitation to the scope route.
- The shared adapter context owns its exact model, proves retention of all
  selected values and relations, derives the direct nonvacuous shared route,
  and does not flatten Feynman's path postulate into Dirac's
  transformation-function analogy.
- The source-certified finite-small-h route establishes the shared
  controlled-recovery proposition only in the selected approximation regime;
  it does not assert global correspondence or exact stationary action.
- The same route separately establishes effective-but-not-exact recovery from
  an explicit exactness bridge, and its source-map claim retains both
  controlled-approximation and interpretive status.
- Source, policy, build, formal-logic, and axiom audits pass.
