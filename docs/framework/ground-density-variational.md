# Ground-Density Variational Semantics

`PhysicsLogic/Framework/DensityFunctional.lean` contains the exact
ground-density variational component derived by Hohenberg-Kohn 1964 and
explicitly imported by Kohn-Sham 1965.

## Shared Route

A selected physical ground state has a selected density in a declared
fixed-particle-number sector, and that selected density is explicitly
admissible in the same sector. A paper-local implication-valued calculation
establishes two distinct conclusions: that density attains the physical ground
energy, and it minimizes external-potential plus universal internal energy
over the declared density domain.

Attainment and minimization remain separate claims because minimization alone
does not identify the distinguished physical energy.

Applicability requires all three of:

- exact equality with the context-owned `selectedModel`;
- the selected ground-state, density, particle-number, and selected-domain
  admissibility setup;
- the selected variational calculation.

A globally quantified paper theorem may be used to instantiate the selected
calculation, but the global implication is not itself route applicability.

## Structural Explanation

`GroundDensityVariationalConstraint` is a proof-free typed record of the
selected state, external potential, density, and particle-number sector.
`GroundDensityEnergyMinimumPhenomenon` records the selected potential and
density, the same particle number, and the distinguished physical ground
energy. The structural-explanation context accepts the constraint only for
the exact selected model with an applicable variational route. The phenomenon
obtains only when the selected functional value equals the distinguished
physical energy and is no greater than every admissible density in that
fixed-number sector.

`applicable_route_realizes_structural_ground_density_variational_explanation`
executes the calculation on the inhabited setup and proves that the complete
constraint necessitates the phenomenon. It does not consume
`EstablishedGroundDensityVariationalAt` or another output-led wrapper.
Hohenberg-Kohn exposes this explanation from its ground-energy equation,
universal-functional construction, and wavefunction variational principle;
Kohn-Sham exposes it from the exact Hohenberg-Kohn foundation stated before
its orbital approximation. A finite countermodel attains the declared
physical energy while an admissible competitor has lower energy, proving that
attainment alone neither supplies minimization nor structurally explains the
selected density minimum.

## Source Provenance

`GroundDensityVariationalSourceConstraint` adds a proof-free typed source
token and a paper-local proposition interpreting that token. The
source-sensitive context accepts the token only when its interpretation is
realized together with the complete ordinary variational route. It retains
the same direct energy-minimum phenomenon, so provenance changes the account
of why the result holds rather than changing the numerical result.

Hohenberg-Kohn's token is realized by the selected nondegenerate ground-state
setup, the ground-energy equation, construction of the universal functional,
and the wavefunction variational principle used in B865 equations (9)-(13).
Kohn-Sham's distinct token is realized by its selected interacting setup and
the explicitly imported Hohenberg-Kohn variational foundation quoted at A1133
equation (2.1). The latter is therefore formalized as reuse, not as a second
derivation of the Hohenberg-Kohn theorem.

`source_derivation_and_applicable_route_realize_source_structural_ground_density_variational_explanation`
consumes only the realized source relation and raw applicable route. It does
not consume an established result or ordinary explanation. Every resulting
source-sensitive explanation exposes that relation and conservatively entails
the ordinary fixed-particle-number variational explanation after forgetting
only provenance. A finite converse
retains the complete route, established result, ordinary explanation, and
direct phenomenon while making the source relation false; source-sensitive
explanation is then impossible. This prevents extensional agreement at the
minimum from erasing derivational provenance.

## Exact Model

`DensityFunctionalContext` owns the selected state, external potential, and
particle number. Its `selectedModel` derives the selected density from that
state. `GroundDensityModel` is proof-free and additionally retains the density
map, particle-number map, ground-state predicate, admissible-density predicate,
external-potential energy, universal internal energy, and physical ground
energy.

The shared context deliberately has no admissible-ground-state class or
density-to-ground-state determination adapter. Hohenberg-Kohn proves its
nondegenerate determination result paper-locally, with the required potential,
particle-number, variational, and additive-constant premises. Kohn-Sham reuses
the variational principle but does not independently realize that stronger
inference.

`SelectedGroundDensitySemanticsAt` requires equality with this one
`selectedModel`, not with `modelAt` reconstructed from a candidate's own
fields. Mutation countermodels show that changing the state, potential,
derived density, particle number, or any of the seven retained maps,
predicates, and energy functions fails the original context's exact semantics.

The established result also projects to
`NonvacuousGroundDensityVariationalAt`: ground-state selection, density and
particle-number consistency, selected-density admissibility, exact energy
attainment, and minimization hold directly at one model. A false setup can
still satisfy the implication-valued calculation contract, but it cannot
satisfy this proposition. The retained finite witness realizes the direct
route, and exhaustive mutations make every selected index and every retained
map, predicate, or energy function destroy it.

## Mathematical Representation

The same selected setup now projects to
`Philosophy/Representation.MathematicalRepresentationContext`. The external
potential is the represented system, the selected ground state is the physical
state, its density is the mathematical representative, and particle number is
the regime. `DirectPhysicallySoundGroundDensityRepresentationAt` therefore
requires three independent facts: the selected density belongs to the declared
admissible domain, it is exactly the density of the selected state with the
selected particle number, and that state is physically a ground state for the
selected potential.

Hohenberg-Kohn and Kohn-Sham each expose this result directly from their exact
selected setup, without requiring the energy calculation or variational
outputs. Two finite countermodels separate its clauses: admissibility and
exact state-density correspondence can hold when the state is not a physical
ground state, while a physical ground state and exact correspondence can hold
when the selected density is outside the declared admissible domain. The
projection is pointwise and does not assert converse representability,
representation completeness, density uniqueness, or determination of the
ground state by the density.

## Grounding And Transfer

Each paper constructs a context at its theorem-level state, potential, and
particle number, uses that context's `selectedModel`, and proves a
semantic-retention certificate before route applicability. Each uses its
actual paper framework as the theory and a structured physical ground system
as the represented world. The same fixed context parameterizes the paper
interpretation. The adapters separately prove grounding and then transfer all
eight shared claims through `theoryEntails` and `trueIn`.

Hohenberg-Kohn derives the selected calculation from its ground-energy
equation, universal-functional construction, and wavefunction variational
principle and explicitly witnesses that its correct density lies in the
representable fixed-particle-number domain. Kohn-Sham consumes its explicitly
imported Hohenberg-Kohn foundation, now retaining the same selected-density
admissibility premise before its orbital machinery. This is repeated semantic
use, not two independent derivations.

## Exclusions

The component defines no general density-functional theory. Density
determination, density representability, nondegeneracy, response formulas,
gradients, Kohn-Sham orbitals, exchange-correlation approximations,
finite-temperature occupations, spin response, and rapid-oscillation
corrections remain paper-local.

## Paper-Boundary Countermodels

The two clients now use value-level witnesses for the physical distinctions
outside the shared exact minimum. Hohenberg-Kohn's gradient witness retains
the relative-density-gradient, gradient-curvature, and local-Fermi wave
numbers, so its first scale inequality can hold while the second fails. Its
degeneracy witness keeps two different state indices in the same potential,
particle-number, density, and ground-energy sector. Representability models
retain positivity, normalization, external-potential witnesses, perturbative
order, linear-response obstruction, and pathology separately. The response
and partial-summation witnesses keep positive density and box volume while a
displayed formula or its nonzero-mode domain fails, and the two approximation
limits remain value-level alternatives to an actual-system error.

Kohn-Sham's paper boundary similarly retains distinct gradient and
high-density scales and a surface error. Its ground-state realization now
uses complex spin orbitals, actual Coulomb integrals and density variations,
orthogonality, weak kinetic domains, and a lowest-occupied noninteracting
reference. Comparing actual fixed-number Euler variations derives the
potential relation up to a constant, then transfers the reference orbital
equations. Integrating those equations derives local and exact total-energy
identities. Nonlocal Fock exchange has an actual density-matrix action and
energy, while its variational correspondence, contraction, and selected
kinetic/exchange identifications remain explicit inputs. The exact route
requires a derivative of the same `G - T_s` functional, not a known explicit
formula. Source-status nonavailability is recorded separately, not inferred
mathematically from functional existence.

The local and nonlocal solutions retain actual functional domains. External,
Hartree, and local correction integrals exist at the selected density and
along every admitted variation in a positive neighborhood of zero. The
scalar local potential is a genuine derivative of density times energy per
particle. The nonlocal Fock action on occupied orbitals and its inner/outer
exchange integrals are also integrable. This excludes replacing physical
energy or operator existence by Lean's totalized integral/derivative values;
the additional component derivatives and Fock contraction remain separate.

Actual finite quantum controls distinguish normalization from orthogonality,
density from arbitrary-state kinetic energy, stationarity from a minimum,
and ground-state updating from self-consistency or convergence. A repulsive
Hartree model has a genuine two-cycle despite an actual self-consistent
global minimum, with every update proved to be a ground state against all
normalized complex candidates. Separate values expose the failure of a
nonselfconsistent eigenvalue-energy substitution and the necessary Hartree
subtraction even at the fixed point. One energy readout also fails to fix a
functional derivative. These diagnostics are not continuum Coulomb solutions.

The rapid-oscillation semantics exposes
equation (A2.2)'s one-half-weighted double integral of the exchange-correlation
kernel times the squared two-point density difference, including the paper's
correction to Hohenberg-Kohn equation (83). A checked witness keeps a
nonzero density contrast and kernel while falsifying that formula; a separate
witness keeps the formal kernel correction but violates the small-density-
modification condition and the first-order energy equality. None of these
paper-specific clauses is promoted into the shared ground-density component.

## Independent Quantum Consumer

`tests/consumer/PhysicsLogicConsumer/CondensedMatter.lean` independently
constructs a three-site complex-wave model with kinetic operator `3 I - J`.
On nonnegative densities of total mass one it proves that
`T_s[rho] = 3 - (sum_j sqrt(rho_j))^2` is the constrained minimum over all
normalized complex waves with that density, attained by the positive square
roots. The uniform density realizes the ground energy zero. Changing one
phase preserves that density but raises the kinetic energy to `8/3`; the
minimum is not the energy of every wave with the same density. A totalized
negative functional value at density `(4,0,0)` is outside the admitted sector.

This client imports no paper or production countermodel. Its own physical
setup and variational proof feed the public applicability, established
principle, nonvacuous minimum, and arbitrary-admissible-candidate bound.
The four calls are registered in the external consumer's elaborated proof
audit. They test actual shared-library use without promoting the new finite
model into a general continuum representability theorem.
