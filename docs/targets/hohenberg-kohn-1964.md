# Hohenberg-Kohn 1964

## Primary Source

- P. Hohenberg and W. Kohn, *Inhomogeneous Electron Gas*, Physical Review
  136 (1964), B864-B871.
- `references/paradigm/condensed-matter/hohenberg-kohn-1964/` contains the
  original APS journal article, provenance, and checksum.

The formalization follows the original eight-page paper rather than a later
density-functional-theory textbook formulation.

## State Representation Obligation

Part I, B865, uses a nondegenerate ground state in the strict variational
argument, equations (5)-(8). Nondegeneracy means one physical ray, not one
literal normalized wavefunction. The current paper API assumes exact
`NondegenerateGroundStateUniqueness` and strictness for unequal state labels.
These contracts therefore require ray-valued or consistently phase-fixed
labels. They cannot be instantiated by unrestricted normalized wavefunctions.

The independent three-site consumer now proves that its zero eigenspace is
one complex line and its normalized ground vectors form exactly one orbit
under a single complex scalar of unit norm-square. A global sign change
preserves the ground equation, normalization, density and energy while changing
the vector. This tests the representation boundary, not the continuum HK
potential-uniqueness theorem. The complete framework now has a conditional
quotient adapter in `HohenbergKohn1964/GroundStateQuotient.lean`. Density,
kinetic and Coulomb energies, and ground predicates descend under explicit
invariance inputs. Strict variation and nondegeneracy are assumed up to the
specified equivalence, not as literal representative uniqueness. The original
HK argument establishes nonempty exact determination on classes; its
variational argument also applies with exactly the same representable-density
domain. An actual unit-modulus global-phase setoid is constructed on a supplied
wavefunction domain. Normalized two-component controls distinguish global from
relative phase despite identical site probabilities. The
[quotient review](../review/HKGroundStateQuotient.html) exposes the complete
constructor and joint premises. Concrete continuum normalization, operator
domains and phase invariance remain open; the conditional transport does not
discharge them.
The [interactive review](../review/DensityVariational.html) exposes both
statements and their definitions. Human semantic review remains pending.

For the exact density-determination route, start with the
[ten-field core review](../review/HKExactDetermination.html). The four original
public comparison/determination theorems now call that core, rather than
duplicating its proof. The full model projects the same energy, fixed-number
domain and source laws, with checked equalities and equivalences. Omitted
response and approximation fields are neither discarded from the paper nor
given placeholder values. The bridge view retains the complete model.

## Target

Parse the paper's main logical structure:

1. fix an interacting electron gas in an external potential and retain the
   paper's nondegenerate-ground-state assumption;
2. formalize the strict-variational reductio showing that equal ground-state
   densities force the external potentials to differ only by a constant;
3. derive determination of the nondegenerate many-particle ground state by
   its density on the stated admissible class, and expose this as restricted
   strict microreduction rather than a global reductionist claim;
4. use the theorem-I density-determination result through an explicit bridge
   to construct the universal functional from the fixed kinetic operator and
   mutual Coulomb repulsion, with no external-potential argument in either
   internal term;
5. prove that the correct density makes the density functional equal the
   physical ground-state energy and minimizes it at fixed particle number
   over every density represented by a ground state of an external
   potential;
6. retain the full footnote-12 representability boundary: the inability to
   establish every positive normalized density globally, the positive
   first-order realization statement for normalized uniform-density
   perturbations, and the author belief for generic nonpathological
   densities without conflating their statuses;
7. separate the classical Hartree energy from the residual universal
   functional;
8. derive the nearly uniform expansion and identify its kernel through the
   exact uniform-gas polarizability, then retain the equation-(36)
   dielectric definition and equation-(37) rewrite on their common
   nonzero-denominator domain; retain equations (38)-(40) as the small-`q`
   polarizability series, derivative singularity at `2 k_F`, and `q^-4`
   large-momentum decay, then transfer that response block through an
   explicit calculation to equations (44)-(46)'s kernel series, derivative
   singularity, and `q^2` large-momentum growth; retain equation (47)
   as a distributional position-space kernel acting on test functions and
   equation (48) as the explicit `G[n]-G[n0]` gradient formula with
   perturbation-square and gradient-square integrals;
9. derive the two-Fermi-momentum nonanalyticity and Friedel oscillations;
10. prove the obstruction preventing a finite analytic gradient expansion
    from reproducing those oscillations;
11. represent the slowly varying gradient expansion as an explicit
    assumption, reduce its form by rotational invariance and divergence
    freedom, encode equation (63)'s one second-order and three fourth-order
    scalar invariants plus its sixth-order remainder and equation-(64)
    integral bridge, retain both necessary scale conditions from equations
    (81)-(82), and match its coefficients to uniform response functions;
12. preserve the author expectation that the nonconvergent series is
    asymptotically useful only in the declared regime;
13. encode equation (83) itself as a three-dimensional local residual-energy
    formula: the uniform-gas term, the local-density kernel multiplying the
    two opposite half-displacement density differences, the qualified
    divergence/higher-order remainder, and equation (64)'s integration back
    to the global residual functional; encode equation (84)'s kernel as the
    positive-volume, nonzero-denominator, summable reciprocal-momentum
    dielectric Fourier series; only then represent the partial summation as
    exact in the two established limits while retaining its untested status
    for actual systems.

## Logical Cautions

- The slow-gradient series is now paper-local actual data: coefficients
  `a_j(x)` and a scale-dependent partial-energy-density readout. Its finite
  sums are `S_N(r0,x) = sum_{j=0}^N a_j(x)/r0^j`. Fixed-scale convergence
  means existence of a limit of `S_N` as `N` grows, not equality of that
  limit with the physical readout. Nonconvergence denies pointwise order
  convergence across all positions at the selected finite scale.
- The author's expected asymptotic usefulness means, at each fixed position
  and order, `r0^N [g(r0,x)-S_N(r0,x)] -> 0` as `r0 -> infinity`.
  Conditional deductions provide eventual orderwise error budgets, not a
  uniform-in-order or uniform-in-position bound, an explicit threshold, or
  measured accuracy. The expectation remains an explicit source hypothesis.
- The source calculation identifies the same density shape at scaled
  positions, the actual energy-density readout, and the fourth-order sum
  with the retained formula minus its sixth-order remainder. Absence of the
  fifth-order coefficient is explicit. These identifications and the
  expectation yield `r0^6 remainder - a_6(x) -> 0`; no separate numerical
  remainder estimate or termwise spatial-integration theorem is inferred.
- Three additional actual-series boundaries and a nine-theorem independent
  client replace the retired shared Boolean status examples. The geometric
  diagnostic diverges at scale one while having all-order large-scale
  asymptotics; it is not the electron-gas series and does not establish the
  paper's finite-scale nonconvergence claim. A nonzero exponential correction
  leaves every coefficient unchanged, so even a convergent asymptotic series
  need not sum to the target readout.
- The actual fourth-order error bound now realizes the previously earned
  shared `TruncationAssessmentContext`, with an inhabited sufficiently-large
  scale regime. This result is conditional on the source expectation and
  identification calculation. It holds independently of the empirical
  assessment parameter and does not claim empirical adequacy. Only the
  series-specific vocabulary is kept local pending a second source.

- Response and kernel nonanalyticity now mean actual `AnalyticAt Real`
  failure, derived from the source's negative and positive derivative
  divergences on punctured neighborhoods. They are not separately supplied
  predicates. A finite isotropic gradient kernel is a polynomial in `q^2`,
  from which Lean derives analyticity at the actual `2 k_F` point.
  A direct obstruction theorem excludes agreement with the exact singular
  kernel on any neighborhood of that point. It does not depend on a named
  capture predicate or the separate Fourier-tail calculation, and does not
  claim a numerical error bound for finite approximations.
- The equation-(49) asymptotic display is interpreted by
  `r^3 [K(r) - A cos(2 k_F r + phase)/r^3] -> 0`, with positive `k_F` and
  nonzero amplitude. This entails the equivalent scaled envelope limit and
  is meaningful at cosine zeros. It does not assert exact equality or use
  a pointwise ratio through the leading profile's nodes. The Fourier step
  selecting this tail remains an explicit calculation input.
- Five inhabited boundaries and an eight-theorem independent client test
  actual continuity versus analyticity, finite-polynomial behavior, a
  nonzero inverse-fourth-power correction, positive-radius nodes, and the
  distinction between oscillatory and nonoscillating inverse-cube decay.
  These are response-level diagnostics, not microscopic electron-gas
  constructions or a new proof of the Fourier asymptotics.
- The 1964 theorem assumes nondegenerate ground states.
- External potentials are determined only up to an additive constant.
- The comparison varies only the external potential. The kinetic operator and
  mutual Coulomb interaction remain fixed, which is essential to the
  universality of `F[n]`.
- Theorem II is not independent of theorem I in the original argument: the
  passage from the ground state as a functional of density to `F[n]` is an
  explicit bridge, not a silent definition.
- Universally quantified laws and implication-shaped calculations are source
  contracts, not already-applied conclusions. In particular,
  `NonconstantPotentialsGiveDistinctGroundStates` is not inferred from the
  selected same-density setup alone; the selected reductio applies that
  independent contract together with the setup.
- The selected theorem-I certificate only supplies the universal-functional
  construction in its fixed-particle-number sector. A global construction may
  be restricted to that sector, but the local route does not promote one
  sector into all sectors.
- Density determination is restricted to the admissible ground-state class;
  it is not a claim that every normalized density is ground-state
  representable.
- The strict-reduction adapter takes ground states as microdescriptions and
  their densities as macrodescriptions. Its unique recovery theorem is
  conditional on the same nondegeneracy, particle-number, variational, and
  additive-constant premises as the paper's density theorem.
- The density function is a mathematical representative of the selected
  physical ground state. Mathematical admissibility, the representation
  relation, and physical ground-state possibility are separate propositions;
  only the paper-local soundness theorem connects them.
- The variational minimum is established over densities arising from other
  external potentials. The paper explicitly says arbitrary representability
  was not proved.
- Footnote 12 is not only negative. It also says that densities of the
  declared uniform-plus-perturbation form are externally realizable to first
  order, while generic nonpathological representability is only an author
  belief. Neither statement upgrades the other.
- The correct density itself is explicitly retained as admissible in the
  selected fixed-particle-number domain; otherwise minimum-over-domain could
  become vacuous.
- Being a global minimizer does not by itself identify the value of the
  minimum with the physical ground-state energy. Equation (10)'s attainment
  statement is derived separately from the ground-state energy equation and
  the universal-functional construction.
- The shared adapter separates the evaluated density-functional model from
  theory and physical-world roles. The paper uses its actual
  `DensityFunctionalFramework` as the theory object and a structured
  nondegenerate ground system as the represented world. Equation (10)'s
  attainment and the scoped minimum establish the model conclusions; a
  separate paper-local interpretation and grounding theorem prove their
  theory and world meanings. The technical route alone cannot perform that
  transfer.
- The shared proof-free model retains the selected state, potential, density,
  particle number, density and particle-number maps, ground-state and
  admissible-density predicates, and all three route-used energy functions.
  The shared context owns the state, potential, and particle number, derives
  the density from that state, and exposes their unique `selectedModel`.
  Applicability requires exact equality with that model. Model use and
  representation require the paper-local
  `SharedGroundDensityGroundingSetup`, which adds the actual nondegenerate
  ground-state, derived-density, fixed-particle-number, and representability
  premises but no attainment or minimum. The generic grounding theorem
  consumes its `SelectedGroundDensitySetupAt` image; technical outputs are
  supplied only by the separate variational route. Mutation countermodels
  show that changes to every retained component fail the original context's
  exact semantics.
- The shared claim language separately retains exact selected semantics, the
  selected ground-state setup, the selected variational calculation,
  applicability, physical-energy attainment, scoped minimum, combined
  variational principle, and established route. The paper adapter transfers
  all eight claims to both theory and represented-world meanings.
- The nearly uniform and slowly varying classes are distinct. A density may
  vary substantially while varying slowly.
- The slowly varying gradient expansion is called a basic assumption, with
  no general proof and no strict finite-scale convergence.
- A name such as "gradient expansion" does not supply equation (63). The Lean
  proposition retains the local density, gradient vector, Laplacian, one
  second-order gradient-square coefficient, three distinct fourth-order
  coefficients, the `O(grad^6)` remainder, and the spatial integral
  relating the reduced local energy density to the global expansion value.
- Its validity input is not one generic smoothness label. The paper separately
  requires the relative-density-gradient wave number and the
  gradient-curvature wave number to be parametrically smaller than the local
  Fermi wave number; either condition alone is insufficient.
- Friedel oscillations arise from a nonanalytic response feature and lie
  outside every finite analytic gradient truncation.
- Equations (38)-(46) are not represented by a bare nonanalyticity label.
  The response lane retains the small-`q` expansion of `alpha`, its
  derivative divergence at `2 k_F`, its `q^-4` large-`q` decay, the
  corresponding small-`q` expansion of `K`, its derivative divergence, and
  its `q^2` large-`q` growth. Passing from the polarizability block to the
  kernel block remains an explicit paper-local calculation contract.
- Equations (47)-(48) are not represented by the phrase "gradient
  expansion." Equation (47) retains the exact position kernel as a
  distribution acting on every test function, the origin-supported delta,
  the distributional Laplacian, the shared `c2`/`c4` coefficients, and the
  higher-gradient remainder. Equation (48) retains the uniform reference
  density, `n(r)-n0`, the perturbation-square integral, the
  gradient-square integral, and its own higher-gradient remainder.
- The phrase "captures Friedel oscillations" must expose both pieces of the
  paper's mechanism: nonanalytic momentum-space behavior at `2 k_F` and an
  oscillatory inverse-cube position-space tail. Agreement at a single
  momentum or a bare success label is insufficient.
- Exactness in two limits does not establish quantitative accuracy for atoms,
  molecules, or solids.
- A name such as "partial summation" does not supply equation (83). The Lean
  proposition exposes the three-dimensional position and displacement
  variables, evaluates the kernel at the local density, retains both
  half-displaced density differences, carries the paper's possible divergence
  and higher-order remainder terms, and connects the resulting local energy
  density to the global residual functional by an explicit spatial integral.
- A name such as "local-density kernel" does not supply equation (84). The
  Lean proposition keeps the positive box volume, a countable enumeration of
  reciprocal modes, nonzero `q^2` and dielectric denominators,
  summability of the Fourier series, and the complex
  `exp(-i q . r')` factor explicit.
- The paper-boundary witnesses retain physical values rather than truth
  labels: the two gradient wave-number inequalities are independent; distinct
  degenerate states share a potential, particle number, density, and energy;
  positive normalization need not supply an external-potential witness;
  unobstructed first-order response does not establish generic exact
  representability; positive density and box volume do not supply a displayed
  formula or exclude a zero reciprocal mode; and two exact limits do not
  establish actual-system accuracy.

## Lean Semantics

`PhysicsLogic/Papers/HohenbergKohn1964.lean` defines paper-local potentials,
ground states, densities, energy data, response regimes, and approximations.
Its Hamiltonian semantics separates kinetic, external-potential, and mutual
Coulomb-repulsion energies. The internal energy is definitionally the sum of
the first and third terms, both independent of the external-potential
argument. The universal-functional construction and all downstream
variational proofs use this exact sum. A countermodel shows that if the
purported internal energy changes with external potential at unchanged
density, no single density functional can represent it in both systems.
The reductio no longer imports equations (6)-(7) as a bundled calculation.
Lean derives both strict inequalities from the ground-state energy equation,
the strict nondegenerate variational principle at fixed particle number, and
the potential-energy difference equation. It independently derives
antisymmetry of the potential-difference integral and then checks the
contradiction. State uniqueness is composed from additive-constant
ground-state transport and nondegenerate ground-state uniqueness. The density
minimum is universally quantified over the paper's representable-density
domain. Lean separately proves that the functional at the correct density is
exactly the physical ground-state energy, then combines attainment and
minimality into the semantic output for equation (10).
The source map now guards every exact, response, gradient, and partial-
summation contract as an independent hypothesis before a result step applies
it to selected states, potentials, densities, or approximations. Coverage
reconstructs each routed conclusion from the claim values supplied by that
step's premise map; it does not certify a route by replaying a precomputed
global conclusion. The finite-gradient theorem therefore consumes the
explicit analytic Friedel obstruction alongside finite-series analyticity,
the inherited nonanalytic kernel, and the inherited inverse-cube tail.
For equation (63), the divergence-reduced local readout keeps
`grad n . grad n`, `(laplacian n)^2`,
`(laplacian n)(grad n . grad n)`, and
`(grad n . grad n)^2` as separate scalar terms with their own
density-dependent coefficients, followed by an explicit sixth-order
remainder. Equation (64) then ties that local energy density to
`slowlyVaryingGradientExpansionValue`. The slowly varying route
derives this displayed formula before it may infer the global gradient
expansion equality.
For equation (83), the paper-local readout uses positions and displacements
in `Fin 3 -> Real`, so the integrand literally contains
`n(r+r'/2)-n(r)` and `n(r-r'/2)-n(r)` multiplied by
`K_{n(r)}(r')`. The formula also retains the possible divergence and
higher-order remainder channels and an equation-(64) integral bridge from
the local resummed energy density to `partialSummationValue`. The
equation-(84) proposition separately fixes `K_{n(r)}(r')` by a
summable countable reciprocal-momentum series with its positive-volume and
nonzero-denominator domain conditions. The partial-summation calculation
first yields both displayed formulas; only a later route step may specialize
them to derive two-limit exactness.
The variational route now consumes the certified theorem-I determination
output through a paper-local
`DensityDeterminationSuppliesUniversalFunctionalAt` bridge before it obtains
`UniversalFunctionalConstructionAtParticleNumber`; it cannot introduce the
universal functional as an independent route premise or silently promote one
particle-number sector to every sector.
The shared adapter now constructs a named exact `GroundDensityModel`, proves
its `SelectedGroundDensitySemanticsAt` certificate, and instantiates the
global paper derivation as a selected `VariationalCalculationAt`.
`GroundDensityVariationalRouteApplicableAt` then requires that certificate,
the nondegenerate-ground-state setup, explicit representability of the
selected density at the fixed particle number, and the selected calculation. Lean
derives `EstablishedGroundDensityVariationalAt`, retaining the exact route,
attainment, and minimization as one checked result. The flattened variational
conclusion is obtained only through a named projection. The generic framework
contains a countermodel showing why an implication-valued calculation alone
would be vacuous if no selected state satisfied the setup.
The same B865 inputs directly realize
`DirectStructuralGroundDensityVariationalExplanationAt`. The typed
constraint is the selected state, potential, density, and fixed particle
number; applying equations (9)-(13) necessitates exact ground-energy
attainment and minimization on the representable domain. This theorem does
not pass through the established shared result, and the framework separately
refutes energy attainment without minimization as an explanation.
The paper now also realizes
`SourceStructuralGroundDensityVariationalExplanationAt` through the typed
token `universalFunctionalAndWavefunctionVariationalPrinciple`. Its source
relation retains the selected nondegenerate setup, ground-energy equation,
universal-functional construction, and wavefunction variational principle as
separate raw premises. It contains neither the established shared result nor
the ordinary explanation. The shared finite converse proves that those
outputs alone cannot reconstruct this original-derivation provenance.
The same established result now projects to
`NonvacuousGroundDensityVariationalAt`, where selected-density
representability, exact attainment, and scoped minimization hold directly at
one model. A route-shaped finite witness and exhaustive direct mutations make
all four selected indices and seven retained semantic families matter to that
proposition itself.
The grounded route additionally realizes and transfers the complete shared
claim vocabulary. Energy is represented as exact attainment of the
distinguished physical ground energy, not as an unconstrained numerical
label. Grounding consumes the named exact-model certificate but neither the
wavefunction variational calculation nor the established variational result.
The footnote-12 boundary is now a separate checked scope route with three
different propositions. It defines the stronger entailment from positivity
and integer normalization to exact ground-state representability and refutes
that entailment with a concrete relation-level countermodel. It separately
retains first-order external realizability for normalized uniform-density
perturbations and generic exact representability only under both positive
normalization and a nonpathological-density qualification, with the latter
tagged as author expectation. A second countermodel shows that the local
first-order result cannot establish that broader expectation. This does not
assert that the paper exhibits a physical nonrepresentable electron density;
it proves only that the stated normalization conditions do not supply
representability by logic alone.
The neutral mathematical-representation adapter sharpens the same point.
Actual ground-state density is proved to be a physically sound
representation from ground-state membership and positive normalization, but
the countermodel proves that positive normalization does not establish the
strong principle that every admissible density has a physically possible
represented ground state.

The file also proves a checked paper-local adapter to the neutral restricted-
determination paradigm by constructing `DeterminationContext` directly from
the paper's density map and admissible nondegenerate ground-state class. This
adapter is not part of the shared density-functional framework, because
Kohn-Sham reuses only the variational principle. The neutral proposition is
nonvacuous: the B865 setup supplies a selected
nondegenerate ground state in the fixed-particle-number sector, and the
reductio supplies injectivity of density on the entire admissible class. The
source-map realization step consumes both pieces; universal uniqueness over
an empty domain is not accepted as density determination. The same result is
also checked as the equality special case of equivalence-qualified
classification; this does not replace the distinct conclusion that external
potentials are fixed only up to an additive constant. It also proves
the nearly uniform response consequences, the finite-gradient Friedel
obstruction, the conditional slowly varying route, and the two-limit partial
summation. The two limiting expansions and the partial summation are explicit
real-valued approximations to the residual universal functional `G[n]`;
exactness is equality of those values rather than an opaque status predicate.
Equation (63)'s local fourth-order gradient formula is a separate source
claim consumed before the slowly varying equality is inferred.
Equation (84)'s Fourier kernel is a separate source claim consumed before
that equality is inferred.
The response lane likewise now contains momentum-dependent polarizability and
kernel data. Equation (35) is the explicit checked equality
`K(q) = (2 pi / q^2) (1 / alpha(q) - 1)` whenever the
momentum-square and polarizability denominators are nonzero. Equation (36)
defines `epsilon(q) = 1 / (1 - alpha(q))`, and Lean checks the
paper's equation-(37) rewrite
`K(q) = (2 pi / q^2) (1 / (epsilon(q) - 1))` on the common
defined domain. This dielectric rewrite is not silently identified with
equation (84): the later partial-summation subseries has its own local-density
kernel and explicitly uses `1 / epsilon_n(q)`.
Equations (38)-(40) are separately retained as a positive-small-momentum
series with an `o(q^4)` remainder, a derivative tending to negative infinity
at the punctured `2 k_F` neighborhood, and a nonzero large-momentum
coefficient for `q^4 alpha(q)`. A separate calculation transfers equation
(35) and that response block into equations (44)-(46): the kernel has its
`o(q^2)` small-momentum expansion, a derivative tending to positive infinity
at `2 k_F`, and a nonzero large-momentum coefficient for `K(q)/q^2`.
The next paper-local calculation turns that kernel block into equation (47)'s
distributional formula
`K(r)=2 pi[-c2+(c2^2-c4)nabla^2+...]delta(r)` on every test function
and equation (48)'s residual-functional formula
`G[n]=G[n0]+2 pi[-c2 integral n~^2+(c2^2-c4) integral |grad n~|^2+...]`.
The exact radial position kernel appearing here is the same one used by the
later Friedel-tail statement; it is not replaced by a second unnamed kernel.
Nonanalyticity is therefore not a free label: it includes the derivative
singularity and failure of the declared analyticity relation at `2 k_F`.
Equation (49) is represented by a nonzero-amplitude profile
`A cos(2 k_F r + delta) / r^3` together with the paper-local asymptotic
equivalence relation.

The slowly varying route now includes the paper's separate proposition that
the gradient series does not strictly converge at finite `r0`. The route then
derives the author-qualified asymptotic-usefulness proposition from its
declared slow-density, expansion-assumption, validity, and expectation
inputs. The paper-local series semantics retain both actual limits without
converting either claim into the other: finite-scale nonconvergence is a
paper-derived input, whereas usefulness retains `authorExpectation` status.
The previous shared two-predicate adapter was retired because it lacked a
second independent primary-paper client and actual series semantics.
The validity proposition itself is now the conjunction of the two source
conditions from equations (81)-(82): the wave number represented by
`|grad n|/n` and the wave number represented by
`|grad grad n|/|grad n|` are each parametrically smaller than `k_F(n)`.
The qualitative scale relation remains paper-local and is only constrained to
imply strict ordering, because the original paper gives no numerical cutoff.
A countermodel blocks replacing this conjunction by its first condition.

Finite-gradient approximations have their own momentum- and position-space
kernels. To count as capturing the Friedel structure they must possess both
the nonanalytic `2 k_F` feature and the oscillatory inverse-cube tail. The
failure theorem now returns the exact target structure together with the
checked impossibility of capture by the analytic finite-gradient kernel; it
does not accept a separate conclusion-supplying obstruction hypothesis.
Countermodels separate normalized density from representability, minimization
from identification of the physical ground-energy value, and two-limit
exactness from actual-system accuracy. A further countermodel shows why equal
density does not identify distinct degenerate ground states without the
paper's nondegeneracy restriction.

`SourceMap.lean` records seven routes with original journal-page anchors,
including the independent unresolved-representability scope route.
`Coverage.lean` interprets every atom and proves
`RouteSemanticallyCertified` for every route. The finite-gradient and partial
summation certificates consume certified predecessor outputs through the
route dependency graph. In the density-variational route, the theorem-I
certificate makes restricted determination available as a dependency claim,
but the universal-functional step reconstructs that claim from its checked
premise map before applying the paper-local bridge; it does not extract and
replay a theorem-I output from the certificate. The exhaustive coverage
theorem builds all seven route certificates from raw paper-local assumptions.
Each dependent theorem now receives the exact transitive
`routeDependencyIds` bundle declared by the source graph, and
`all_routes_are_semantically_realizable` certifies the declared
`routedArgument.routeIds` list rather than relying on an unscoped case split
over route names.

## Non-Goals

- proving the many-body variational principle;
- proving density representability for arbitrary positive densities;
- constructing the exact universal functional;
- proving electronic response or polarizability formulas;
- proving convergence of the gradient expansion;
- importing later Kohn-Sham orbitals or exchange-correlation
  approximations into the 1964 argument.

Each omitted mathematical or physical calculation has an exact proposition
and appears as an explicit theorem hypothesis where used.

## Acceptance

- The original APS article is archived and source-audited.
- The exact density-determination and variational routes terminate in checked
  Lean theorems.
- The variational route proves both exact attainment of the ground energy and
  a bound against every representable fixed-particle-number density; a single
  selected competitor is not accepted as the route's semantic conclusion.
- The shared route retains the correct density as an admissible selected
  domain member and derives the direct nonvacuous variational proposition.
- The original B865 equations (9)-(13) directly realize the typed structural
  explanation of ground-energy attainment and fixed-number minimization;
  energy attainment alone is rejected by a checked countermodel.
- The shared context fixes the selected nondegenerate state, external
  potential, and particle number before constructing `selectedModel`; every
  retained-field mutation fails that context's exact semantics.
- Arbitrary positive-density representability, first-order perturbative
  realizability, and expected generic nonpathological representability are
  separate route outputs, while the exact density minimum remains auditably
  independent of all three.
- The representation adapter and its concrete physically sound ground-density
  theorem are axiom-audited; a relation merely named as representation cannot
  supply physical possibility without the explicit soundness bridge. The
  unresolved converse remains paper-local as
  `PositiveNormalizationEntailsGroundStateRepresentability`.
- Equations (6)-(7), potential-difference antisymmetry, the reductio, and
  additive-constant state transport are distinct checked inference steps;
  theorem I does not depend on a deferred-calculation wrapper.
- Restricted density determination requires an explicit admissible
  fixed-particle-number nondegenerate ground-state witness in addition to the
  universal uniqueness calculation; an empty admissible sector cannot satisfy
  the shared conclusion.
- Nondegeneracy, additive constants, particle number, and representability
  remain explicit.
- The universal functional exposes fixed kinetic plus Coulomb content rather
  than an opaque internal-energy field, and potential-dependent internal
  energy is excluded by a checked countermodel.
- The shared `DensityPotentialGaugeDetermination` realization keeps paired
  nondegenerate ground states and external potentials, the fixed particle
  number, the original strict double-variational reductio, and classification
  only up to an additive constant; its source-sensitive explanation exposes
  the ground-energy, potential-difference, strictness, constant-transport,
  and nondegenerate-uniqueness inputs separately.
- This static gauge-determination result remains distinct from the separate
  `DensityFunctional` ground-energy minimum and from Runge-Gross's
  fixed-initial-state time-dependent gauge branch.
- Nearly uniform, slowly varying, finite-gradient, and partial-summation
  claims remain separate.
- Polarizability, exact and approximate kernels, `2 k_F` nonanalyticity, and
  the inverse-cube Friedel profile are explicit data and definitions rather
  than truth-status fields.
- Equations (38)-(40) and (44)-(46) retain their actual small-momentum,
  `2 k_F`, and large-momentum limit content, including `alpha(q) ~ q^-4`
  and `K(q) ~ q^2`; the kernel block is reached through an explicit
  response-to-kernel calculation.
- Equations (47)-(48) retain the distributional position-space kernel and
  the explicit nearly uniform residual-functional gradient formula, with the
  same `c2`/`c4` data and a checked dependency on equations (44)-(46).
- Unproved, approximate, expected, and untested claims retain their
  epistemic status.
- Every claim and step has a primary-source anchor and semantic realization.
- Countermodels use value-level source-shaped witnesses. No Hohenberg-Kohn
  countermodel predicate may be defined as constant `True` or `False`, and
  label-only density, state, regime, or approximation enumerations may not
  replace the retained scale, energy, normalization, representability, and
  formula data.
- Coverage reconstructs every substantive result from its checked premise
  map, never by extracting a predecessor output from a route certificate; its
  exhaustive theorem starts from raw paper-local assumptions rather than
  assuming finished route certificates.
- The density-variational, finite-gradient, and partial-summation coverage
  theorems consume exact certified dependency bundles; the raw all-routes
  theorem alone assembles those bundles for the declared route list.
- All active policy, build, formal-logic, and axiom audits pass.
