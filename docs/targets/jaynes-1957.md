# Jaynes 1957 Information-Theoretic Statistical Mechanics Target

## Primary sources

Formalize the logic of both parts of E. T. Jaynes's original 1957 program:

1. *Information Theory and Statistical Mechanics*, *Physical Review* 106,
   620-630 (1957), DOI `10.1103/PhysRev.106.620`;
2. *Information Theory and Statistical Mechanics. II*, *Physical Review* 108,
   171-190 (1957), DOI `10.1103/PhysRev.108.171`.

Complete original reprints, local OCR search aids, checksums, and provenance
are archived in
`references/paradigm/statistical-mechanics/jaynes-1957/`. Printed journal
pages anchor every substantive claim and inference.

## Paper-local target

The active Lean formalization must distinguish and connect these routes:

1. **Maximum-entropy inference** (I, pp. 620-623 and Appendix A): partial
   expectation-value information underdetermines a distribution; Shannon's
   consistency conditions select the entropy functional up to scale; and a
   constrained maximization selects the least-committal distribution without
   excluding possibilities not ruled out by the information. The uniqueness
   and optimization mathematics remain named calculation inputs. The selected
   finite possibility enumeration must retain the printed equations
   (2.1)-(2.3) as value-level propositions: the known expectation is
   `sum_i p_i f(x_i)`, the same nonnegative probability values normalize to
   one, and the entropy functional is `-K sum_i p_i log p_i` with `K > 0`.
   The zero-probability boundary is represented explicitly by the standard
   `0 log 0 = 0` contribution rather than hidden in a totalized logarithm.
2. **Canonical statistical mechanics** (I, pp. 623-624): applying that rule
   to enumerated energy levels and a mean-energy constraint yields the
   canonical exponential distribution and partition-function relations. The
   selected finite state enumeration must retain the printed p. 623
   equations (2.4), (2.6), and (2.7): each selected state has weight
   `exp(-lambda - mu E_i)`, `lambda = log Z(mu)`, and
   `Z(mu) = sum_i exp(-mu E_i)`, with positive selected partition value.
   This route is statistical inference conditional on the physical state
   enumeration, not a microscopic dynamical derivation. Its shared
   `CanonicalGibbsNormalization` realization proves both the actual pointwise
   normalized Boltzmann probability and the finite-state probability sum,
   while retaining constrained maximum-entropy inference and the explicit
   epistemic, nondynamical source scope. The energy multiplier need not be
   positive; a source-valued witness has `mu=-1`, partition `3`, and
   probabilities `1/3` and `2/3`.
3. **Macroscopic prediction and physical diagnosis** (I, pp. 625-627; II,
   pp. 171-172): a broad distribution licenses no sharp experimental claim;
   a sharp macroscopic prediction needs macroscopic uniformity or
   concentration among appreciably weighted microstates; and failure of such
   a sharp prediction diagnoses missing states or constraints in the physical
   description rather than a failure to maximize entropy.
4. **Generalized conjugacy and temperature** (I, pp. 627-629; II, pp.
   176-177): all constrained quantities have statistical conjugates, while
   energy becomes thermodynamically special only through a heat bath,
   thermal contact, thermometer calibration, conservation, weak coupling,
   and factorization. Equality of thermodynamic and information-theoretic
   formulas is retained only through this physical dictionary. The resulting
   identification is scoped to the selected canonical density, macrostate,
   and equilibrium regime; it is not promoted to a universal equality for
   every density and regime.
5. **Rotational nuclear polarization** (I, pp. 629-630): angular-momentum
   exchange with a rotating environment and the generalized ensemble yield
   the stated polarization prediction without supplying a microscopic
   polarization mechanism. The partition-function calculation is explicit.
6. **Density-matrix representation and entropy** (II, pp. 172-175): arrays
   of possible pure states determine density matrices and single-time
   expectation probabilities; many arrays can share one density matrix; for a
   candidate state in a minimal array, its array weight is fixed by the
   density matrix and candidate state, is no smaller than its measurement
   probability, and equals that measurement probability exactly for a
   density-matrix eigenstate; the orthogonal array minimizes array entropy;
   and this yields `-Tr(rho log rho)`. The matrix and minimization
   calculations remain named inputs.
7. **Statistical complementarity** (II, pp. 174-176): sufficiency is
   experiment-relative, completeness requires the enlarged correlated
   system, and empirically verifiable repeated-trial probabilities require a
   restricted density matrix that relinquishes predictions of mutual
   properties. The author argument must not be recast as a theorem that all
   quantum probabilities are objectively or subjectively interpreted.
8. **Quantum maximum-entropy inference** (II, pp. 176-177): constrained
   noncommuting expectation values select the exponential density matrix;
   direct-product factorization transfers thermometer and other bath
   information without treating noncommuting constraints as exclusive.
9. **Information loss and the subjective H theorem** (II, pp. 177-180 and
   Appendix A): exact unitary evolution preserves von Neumann entropy;
   removing coherences or correlations loses predictive information; and
   averaging over unknown unitary perturbations yields entropy no lower than
   the initial value and no higher than initial entropy plus signal
   uncertainty. The inequality does not say entropy is temporally monotone.
10. **Information game and temporal insufficiency** (II, pp. 180-182): the
    order of entropy increase follows information transfer, not time order;
    two observers can share a density matrix at one time and the same list of
    perturbations yet make different temporal predictions because one has
    lost array-perturbation correlations. This supplies a direct witness that
    the instantaneous density matrix is not generally complete for temporal
    prediction.
11. **Step relaxation** (II, pp. 182-183): repeated mixing maps make entropy
    converge; a unique unit-modulus mode erases the initial distribution and
    reaches the maximally mixed state, while additional unit-modulus modes
    retain information. Neither case by itself establishes finite-temperature
    thermal equilibrium.
12. **Stationary stochastic perturbations and Markov approximation** (II,
    pp. 183-184): weak perturbations, short correlation time, and an
    intermediate coarse time step license an approximate composition law and
    sometimes a local rate equation. Exact evolution remains a functional of
    the perturbation history and therefore has no general state-local
    differential law.
13. **Exact dephasing and approximation warning** (II, pp. 184-186): a
    commuting Gaussian perturbation leaves populations fixed and damps
    coherences; repeated correlation removal can relax more slowly than the
    exact solution, so an approximation may inject false information rather
    than merely discard information.
14. **Perturbative rates and finite-temperature scope** (II, pp. 186-189):
    second-order and secular approximations produce rate equations only in
    declared time-scale and spectral regimes; semiclassical perturbations
    give symmetric rates and generally a maximally mixed limit; unequal rates
    and a finite-temperature Boltzmann limit require a quantum heat bath. The
    fuller treatment announced for a later paper remains open here.
15. **Reduced prediction for an additive observable** (II, pp. 189-190): if
    a global calculation establishes a sharp total-observable distribution,
    subsystem projections exactly recover its mean even in the presence of
    correlations, but a one-subsystem density matrix alone does not reveal
    the reliability of that prediction.
16. **Qualified completion**: combine the routes while retaining the
    subjective/objective distinction, the physical-state-enumeration input,
    the macroscopic-uniformity bridge, every approximation regime, and the
    deferred quantum-bath treatment.

## Shared-layer exercise

Use existing neutral philosophy and paradigm interfaces only where their
contracts match exactly, especially probability roles, entropy distinctions,
description completeness, and controlled approximation. Keep maximum-entropy
optimization, Jaynes arrays, statistical complementarity, and the information
game paper-local until an independent paper demonstrates the same semantics.
Do not create a generic information-theoretic statistical-mechanics framework
from these two papers by the same author alone.

The selected thermodynamic dictionary must directly realize
`EntropyInformationContext.EntropyAsInformationAt`: a related physical and
information description plus quantitative entropy agreement. It must not be
represented merely by supplying the stronger all-state
`ThermodynamicInformationBridge` as an extra hypothesis. The former
hypothetical adapter taking that bridge has therefore been removed from the
active paper formalization; it did not encode a Jaynes derivation.

## Route-semantics discipline

The source map separates three logically different roles:

1. Paper-local calculation, interpretation, scope, and approximation
   contracts are premise-free atoms. Their Lean meanings already state the
   hypotheses under which they may be applied, usually as implications.
2. A dependent setup step may consume only the terminal result exported by
   its declared predecessor route plus the new physical inputs named at that
   step. In particular, the Markov short-memory regime is an independent
   approximation hypothesis, not a consequence of exact history dependence.
3. A result step must rebuild its conclusion only from the atoms in its
   declared premise list. The thermodynamic result therefore consumes both
   the generalized-conjugacy setup and its calculation contract; it may not
   recover that setup from an external route certificate.

The coverage theorem `all_routes_are_semantically_realizable` starts from raw
paper hypotheses and constructs all sixteen route certificates in dependency
order. The compatibility name `route_semantic_realization_is_exhaustive` is
only an alias of that raw-input theorem, not a wrapper that assumes the route
certificates it is meant to establish.

## Required countermodels

- a maximum-entropy epistemic assignment does not establish objective chance
  or observed frequency;
- a named maximum-entropy predicate does not by itself supply the literal
  equations (2.1)-(2.3);
- a named canonical-exponential relation does not by itself supply the
  literal equation-(2.4) state weight;
- a non-eigenstate candidate's minimal-array weight need not equal its
  measurement probability;
- the same numerical entropy formula does not identify thermodynamic and
  information entropy without a physical bridge;
- maximum entropy alone does not supply macroscopic concentration or a sharp
  empirical prediction;
- equilibrium inference does not provide time-dependent dynamics;
- exact unitary evolution does not increase fine-grained entropy;
- an entropy bound around a specified time does not imply temporal
  monotonicity;
- the same instantaneous density matrix need not determine the same temporal
  predictions;
- an approximate composition law need not be an exact group law;
- a fitted local rate equation does not establish exact state-local dynamics;
- symmetric semiclassical rates do not establish finite-temperature
  equilibrium;
- exact recovery of a reduced mean does not establish prediction reliability;
- technical completion does not erase the deferred quantum-bath obligation.

The sixteen checked countermodel theorems now retain value-level distinctions
rather than `Unit`-carrier truth tables. The maximum-entropy witness keeps
two probability and constraint values, a selected expectation, entropy scale,
and Shannon expression, while its probabilities sum to two; the canonical
witness keeps `p=0`, `lambda=mu=E=0`, and therefore falsifies
`p = exp(-lambda-mu E)`. The non-eigenstate witness uses valid unequal
probabilities `1/2` and `3/4`: with mixing amplitude `s`, the measurement
probability is `1/2 + s^2/4`, and Lean proves equality with the array weight
exactly when `s=0`. The epistemic witness has probability `1/2`
and zero physical trials, and the entropy witness keeps distinct values two
and one at a common unit scale. The broad maximum-entropy witness has two
equally weighted observable values zero and one, mean `1/2`, and variance
`1/4`, so neither uniformity nor sharpness follows. The equilibrium witness
has normalized equal weights and a unit dynamical-response residual.

The dynamical witnesses are equally explicit. A normalized pure two-level
population is unitarily exchanged while its fine-grained Shannon entropy is
unchanged; the bounded entropy sequence `1, 2, 3/2` is above its initial
value but not monotone. Two histories share instantaneous density `1/2` and
the same admissible perturbation modes but have rates zero and `1/4`. The
short-memory propagator witness has ordered times `0 < 1 < 2`, correlation
time `1/10`, coarse step one, and a composition residual `1/20`, so the
approximate law is not exact. Equal positive transition rates at nonzero
inverse temperature and energy gap violate the Boltzmann detailed-balance
ratio. Four subsystems keep the same recovered mean while uncorrelated and
fully correlated global variances are four and sixteen across a reliability
threshold of eight. Finally, a completed symmetric semiclassical rate
calculation has quantum-bath order zero and nonzero full-regime residuals.
No proposition pair, status enum, or `Unit`-carrier truth table replaces
these physical distinctions.

## Original thermometry, rotating spin, and quantum information

The Part I thermodynamic route now retains equations (5.4)-(5.10) as
value-bearing Lean propositions inside the actual thermometer calculation
and its result. The selected heat bath has submacroscopic level spacing, no
independent mechanical variation, weak interaction with both subsystems,
and energy-only contact. Its source witness has `Z_system=2`, `Z_bath=2`,
`Z_joint=4`, normalized marginal probabilities `1/2`, joint probability
`1/4`, and `lambda=dS_bath/dE_bath=1/T=1/2` at `T=2`.
Lean separately rejects an uncalibrated conjugate `3/4`, non-energy
transfer, strong interaction, and normalized marginals with a correlated
joint value `1/2`.

The original p. 629 nuclear-spin route now retains equations (5.12)-(5.17),
including `beta=1/(kT)`, `lambda=-hbar omega/(kT)`, the normalized
`m=-1/2,+1/2` weights, and both the weighted spin mean and the proved
printed result `<m>=-(1/2)tanh(lambda/2)`. A nonzero rotating witness has
`omega=1`, `lambda=-1`, degenerate spin energies, zero spin-energy transfer,
and zero applied magnetic field. Its Larmor-equivalent response therefore
does not establish a magnetic mechanism, and rotating-bath setup alone does
not manufacture the source angular-momentum conjugate.

The Part II density route retains real two-state instances of equations
(7.2) and (7.5)-(7.9). The orthogonal array `(1,0),(0,1)` and the different
normalized array `(3/5,4/5),(-4/5,3/5)`, each with weights `1/2`, give the
same density diagonals `(1/2,1/2)` and zero off-diagonal entry. Lean derives
unit trace and rejects identifying a density matrix with one particular
array. A separate positive density witness has identical diagonal
observable predictions but coherence `1/4` versus zero.

The source information-loss route also retains equations (11.3)-(11.5):
the correlated joint distribution `(1/2,0,0,1/2)` has two uniform reduced
marginals, while their product is `(1/4,1/4,1/4,1/4)`. Both states give
additive mean one, but their connected correlations are `1/4` and zero.
Exact unitary entropy remains `log 2`, whereas replacing the correlated
joint state by the product increases entropy from `log 2` to `2 log 2`.
The independent fidelity certificate now checks twenty-five inhabited
physical boundaries; the earlier sixteen-theorem baseline is retained, not
replaced.

## Acceptance checks

- Every route ends in a substantive Lean theorem.
- Every source-map atom has proposition-valued paper-local semantics.
- Every source route has a checked realization theorem and source anchor.
- Mathematical and physical calculations occur as exact theorem parameters.
- Source-local implication contracts are introduced without fake predecessor
  premises, while dependent setup steps consume only selected route outputs.
- Every result step is certified by extracting exactly its declared premise
  atoms; no route certificate is mined for an undeclared semantic input.
- The source map audits exact predecessor closure, terminal outputs, local
  contracts, dependent setup inputs, and result-premise maps.
- Exhaustive coverage is constructed from raw paper hypotheses rather than
  assumed route certificates.
- The maximum-entropy route separately retains the selected finite
  possibility enumeration, nonnegative probability values, equations (2.1)
  and (2.2) as source constraints, and equation (2.3) as the output of the
  Shannon-uniqueness calculation; a named maximum-entropy predicate cannot
  substitute for them.
- The density-matrix route separately retains candidate-array weight,
  measurement probability, their order relation, and the exact eigenstate
  equality criterion.
- The canonical route separately retains the selected energy-state
  enumeration and equations (2.4), (2.6), and (2.7) as value equalities; a
  named exponential-form predicate cannot substitute for them. Its shared
  `CanonicalGibbsNormalization` result uses the actual finite state sum and
  the independently supplied maximum-entropy derivation rather than
  Metropolis's configuration-space integral or sampling argument.
- Author interpretations, controlled approximations, and open obligations
  remain visible in theorem dependencies.
- No desired conclusion is stored as a proof field or projected from a
  source-assumption wrapper.
- The formalization compiles with no `sorry`, custom axiom, or hidden global
  physics assumption, and all repository completion checks pass.
