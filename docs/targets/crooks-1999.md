# Crooks 1999

## Primary Source

- G. E. Crooks, *The Gallavotti-Cohen Fluctuation Theorem and the
  Nonequilibrium Work Relation for Free Energy Differences*, original arXiv
  submission (1999).
- `references/paradigm/statistical-mechanics/crooks-1999/` contains the
  original v1 PDF, source archive, extracted author TeX, provenance, and
  checksums.

The formalization follows the original author submission rather than a later
review or reformulation.

## Target

Parse the paper's main logical routes:

1. derive the finite-time forward/reverse entropy-production relation from
   stochastic microscopic reversibility, the trajectory entropy definition,
   reversal oddness, admissible involutive reversal transport, and explicit
   path and distribution calculations;
2. integrate that relation to obtain the exponential entropy identity, then
   separately derive nonnegative mean entropy production through convexity,
   while keeping that ensemble statement distinct from pathwise
   nonnegativity;
3. specialize to exchanged equilibrium endpoint ensembles, derive
   `omega = -beta Delta F + beta W`, the work fluctuation relation, the
   nonequilibrium work identity, and the mean-work bound;
4. specialize to a time-symmetric periodically driven steady state and derive
   the self-reverse fluctuation relation;
5. retain the long-time heat replacement and Gaussian
   fluctuation-dissipation statement as controlled approximation routes.

## Logical Cautions

- Microscopic reversibility is a path-level condition, not state-level
  detailed balance.
- Crooks compares a forward trajectory with its reversed trajectory under
  the reversed driving protocol. State detailed balance instead compares
  opposite transitions under one unchanged protocol. A genuine finite
  counterexample must use the same underlying state-transition probabilities
  for both comparisons, with positive normalized forward and reverse Markov
  kernels and a normalized state population.
- A three-state stationary cycle can satisfy microscopic path reversibility
  while its clockwise and counterclockwise probabilities 1/2 and 1/6 produce
  a nonzero stationary probability current 1/9. A separately normalized
  symmetric process satisfies both microscopic reversibility and state
  detailed balance, so the former neither implies nor excludes the latter.
- Positive transition weights are not automatically a normalized Markov
  kernel; a normalized reverse kernel need not have positive support for
  every forward path; and normalized state populations need not be stationary.
- Microscopic reversibility alone does not make path reversal an admissible,
  involutive change of path-integration variable.
- The exact fluctuation relation permits negative entropy-production
  trajectories.
- The integrated exponential identity does not reconstruct the pointwise
  forward/reverse relation.
- Equality of actual entropy measures determines density versions only almost
  everywhere. A checked null-set mutation preserves the probability laws but
  changes an arbitrarily selected pointwise density. A valid fluctuation
  representative can be chosen; continuous versions on a full-support
  reference measure recover the printed pointwise relation.
- The original v1 equation (9) prints `exp(-Delta F + beta W)`, whereas
  substitution of equation (8) gives `exp(-beta Delta F + beta W)`. Both
  expressions are retained. Their factors agree exactly when
  `(beta - 1) Delta F = 0`; an inhabited positive-temperature control rejects
  their unconditional identification.
- A path-average label is not a probability measure. The shared work setup
  requires an actual normalized path measure and an integrable exponential
  work weight; finite ordinary mean work is a separate Jensen premise.
- The exact entropy theorem does not justify replacing entropy production by
  heat at finite times.
- Time-symmetric driving alone does not establish a reversal-invariant steady
  state.
- Gaussianity and weakly correlated increments are additional long-time
  assumptions, not consequences of the exact theorem.

## Lean Semantics

`PhysicsLogic/Papers/Crooks1999.lean` defines paper-local paths, protocols,
ensembles, densities, entropy production, work, heat, and reversal data.
The joint path weight is the actual initial density times the conditional path
probability. Supported reference measures, measurable reversal, positive
endpoint densities, and normalized forward and reverse experiments are
explicit. Lean derives weighted reversal, pushes it through the actual entropy
observable, and integrates the resulting measure identity. Canonical endpoint
densities and the first law then derive the entropy-work substitution. The
same measures push forward to scaled work, with opposite forward and reverse
free-energy shifts. Approximation calculations and any remaining density-version
regularity assumptions stay explicit.

The exact finite-time route now keeps the path-integral change of variables
honest. `GeneralFluctuationSetup` retains `ReversalTransport`: an admissible
forward path reverses to an admissible path of the reverse protocol, a
reverse-admissible path returns to the forward domain, and reversing the
selected protocol and path twice recovers them. The source route has a checked
constructor for the distribution-pushforward calculation from this transport,
the actual measure presentation, and continuous density versions. The
measure-level work identity and shared average-work result require no density
presentation or imported integration/Jensen conclusion. A countermodel shows why equation (2)-style
microscopic reversibility alone cannot supply that reversible path-domain
transport.

The separate source distinction in author-TeX lines 233-248 now has its own
reviewed source claim and checked premise-aware deduction from the selected
microscopic-reversibility premise. Its paper-local
DrivenThreeStateMarkovReadout retains three physical states, both
protocol-indexed transition matrices, positive inverse temperature,
state energies, bath heat, and three actual state populations. Every row of
both selected matrices sums to one, all nine entries of each matrix are
strictly positive, the populations sum to one, and their weighted inflows
prove stationarity. Forward clockwise and reverse counterclockwise
probabilities both equal 1/2; the opposite same-protocol probability is 1/6.
The selected stationary clockwise population current is proved to equal 1/9,
so reversed-protocol microreversibility and same-protocol state detailed
balance are not conflated. A second, equally admissible symmetric model
satisfies detailed balance and has zero current. Additional inhabited
countermodels separately remove kernel normalization, reverse support,
correct protocol reversal, or population stationarity.

The source-sensitive shared nonequilibrium-work audit independently retains
the same real transition probabilities, normalized kernels, stationary
population, and reversed-protocol equations. Its Boolean detailed-balance
summary is accepted only when it agrees with the physical current equation.
The common Crooks fluctuation predicate no longer incorrectly requires
detailed balance to fail: the normalized balanced and circulating controls
both realize its source-specific equilibrium route. Jarzynski's independent
Hamiltonian client does not consume any of this Crooks-only Markov data.

The source map keeps the integrated equation-(1) route separate from the
later Jensen route. The equilibrium-work route consumes the exact integrated
identity but does not inherit the mean-second-law conclusion that Crooks
discusses later in the long-time section. A checked countermodel shows why a
bare unit exponential average does not supply a nonnegative independently
labelled mean until the mean-definition and convexity bridge are provided.

The paper now directly realizes
`Paradigm.FluctuationsAndArrow.ProductionFluctuationContext`. Its trajectory
type is a protocol-path pair, so reversal changes both the path and its
protocol exactly as equations (2)-(6) require. The adapter proves that the
generic ensemble law is precisely Crooks's nonnegative mean-production claim
and that the generic pathwise law is precisely pathwise nonnegative entropy
production. Reversal admissibility and entropy-production oddness establish
the generic directed forward/reverse production pairing. That pairing is not
identified with Crooks's microscopic-reversibility premise: the latter remains
the paper-local path-probability-ratio equation (2) and is consumed separately
by the fluctuation-theorem route. A checked mutation theorem confirms that the
generic production context is unchanged under arbitrary replacement of the
path-probability assignment. If a negative-production trajectory is explicitly
present, the exponential identity and Jensen route establish the ensemble law
while the sign-separation theorem refutes only the pathwise law.

The exponential-work identity and mean-work-bound route realizes
`Framework.NonequilibriumWorkIdentity`, independently of Jarzynski 1997.
The paper's `pathAverage` is now the integral against its selected
`ClassicalWorkEnsemble`. `NormalizedExponentialWorkEnsembleAt` supplies the
probability and exponential-moment domain, while `MeanWorkDefinition`
separately requires integrability of `workOnSystem`.
`normalized_path_ensemble_derives_work_jensen` discharges the imported
work-convexity calculation using Mathlib's Jensen theorem. A shared inhabited
mass-two countermodel rejects the inference from correct scalar work values
to a normalized physical path ensemble.
Crooks's adapter derives the shared identity through the paper-local
forward/reverse path, entropy-production, distribution-pushforward, and
entropy-work calculations. Those structures and the steady-state,
long-time-heat, and Gaussian routes remain local because Jarzynski does not
independently require them.

The same forward/reverse inputs now realize ordinary and source-sensitive
structural explanations of the selected mean-work bound. The ordinary adapter
uses the raw shared `MeanWorkBoundRouteApplicableAt` route and exhibits the
direct nonvacuous identity-and-bound phenomenon without consuming an
established shared endpoint or a derivational-reduction wrapper. The
source-sensitive adapter reconstructs that raw route from
`CrooksForwardReverseAverageWorkDerivationObtains`, retaining equilibrium
endpoints, microscopic reversal, path-weight and distribution calculations,
entropy-work transfer, mean definition, and Jensen. The shared phenomenon is
therefore the same one reached by Jarzynski while Crooks's fluctuation-route
provenance remains formally distinct.

The shared paradigm adapter now contains only the exact ensemble identity and
average bound. Pathwise work inequalities, finite-sampling reliability,
constant-bath coupling, and time-symmetric driving remain paper-local
relations and are not dummy payload in the common context.

The adapter constructs a named proof-free model retaining the selected
protocol, inverse temperature, path-work and path-average assignments,
free-energy-difference and mean-work assignments, and all five setup
predicates. The context owns that protocol, so replacing it fails exact
semantics. A checked retention theorem is an explicit premise of shared route
applicability and theory/model/world grounding. The output-led established
framework result is exact selected semantics plus the direct
`NonvacuousNonequilibriumWorkIdentityAndBoundAt` proposition,
requiring the setup, exact identity, mean-work definition, and bound at one
process. It stores neither the fluctuation identity calculation nor Jensen
bridge; checked theorems recover those contracts from direct outputs. A
false-setup countermodel keeps implication-valued calculation contracts true
without exhibiting it or satisfying grounding. A finite witness realizes it, and
direct mutation theorems show that every retained datum and relation destroys
the direct complete route itself.

Grounding consumes positive temperature, the general finite stochastic setup,
equilibrium endpoints, and the exponential-work-average definition. It does
not consume microscopic reversibility, the work identity, Jensen calculation,
mean-work definition, or bound.

`SourceMap.lean` records six routes and their primary-source anchors.
`Coverage.lean` interprets every source-map atom and proves a semantic
certificate for every route.

## Non-Goals

- constructing measure-theoretic stochastic processes or path integrals;
- proving microscopic reversibility from mechanics;
- proving canonical normalization or Jensen's inequality locally;
- proving the central-limit or Gaussian approximations;
- replacing the paper's qualified long-time statements by exact claims.

## Acceptance

- The original PDF and author TeX are archived and source-audited.
- Every main route terminates in a substantive Lean theorem.
- The integrated entropy identity is certified before the distinct
  mean-second-law route, and the equilibrium-work route depends only on the
  former.
- Exact, equilibrium-specialized, steady-state, and approximate routes remain
  distinct.
- The directed-path adapter retains the reverse protocol and proves exact
  ensemble/pathwise semantic equivalence rather than merely importing the
  paradigm module.
- The exact distribution route retains admissible involutive reversal
  transport separately from microscopic reversibility.
- The original distinction between path microreversibility and state
  detailed balance is a separately reviewed source claim derived from the
  checked microscopic-reversibility premise, rather than a disconnected
  commentary or an unnormalized state-transition truth table.
- The selected finite Markov model retains positive forward and reverse
  transitions, normalized rows, three positive normalized stationary
  populations, reversed-protocol trajectory equality, the actual
  same-protocol detailed-balance equation, and the nonzero 1/9 probability
  current. Its separate balanced control realizes the same valid
  microscopic-reversibility route with zero current.
- Independent inhabited boundaries distinguish path reversal from state
  detailed balance, path reversal from prohibition of detailed balance,
  positive reversible weights from kernel normalization, reverse-row
  normalization from positive support, unchanged-protocol substitution from
  path reversal, normalized populations from stationarity, and stationary
  circulation from pairwise detailed balance.
- The shared source-specific readout ties its detailed-balance report to
  actual population-weighted transition probabilities; the common
  finite-time fluctuation contract contains neither an assumption of state
  detailed balance nor an assumption that detailed balance fails.
- The generic production-pairing projection is not promoted to involutive
  trajectory reversal, law time-reversal invariance, or Crooks's
  probability-ratio definition of microscopic reversibility.
- Arbitrarily mutating path probabilities leaves the generic production
  projection unchanged, while the paper-local equation (2) continues to own
  those probabilities.
- Every source claim and step has a semantic interpretation and source anchor.
- The grounded work-identity adapter transfers every retained shared identity,
  exact-model, setup, mean-work-definition, convexity, and average-work-bound
  claim to the selected stochastic theory and represented forward/reverse
  process.
- The granular fluctuation-relation, entropy-work, mean-definition, and Jensen
  route directly realizes `DirectAverageWorkDerivationalReductionAt`. The
  reduction reaches only the ensemble mean-work inequality from the exact
  work identity. It does not promote Crooks's later steady-state heat
  discussion, an ensemble entropy statement, or a pathwise prohibition into
  the shared framework.
- The same raw fluctuation-route inputs directly realize
  `DirectStructuralNonequilibriumWorkExplanationAt`, and the typed
  forward/reverse derivation token directly realizes
  `DirectSourceStructuralNonequilibriumWorkExplanationAt`. Neither adapter
  consumes an established endpoint or an ordinary derivational reduction, and
  the source-sensitive theorem retains Crooks's
  forward/reverse/path-weight/entropy-work/Jensen order.
- The shared framework mutation audit detects independent changes to all six
  selected data components and all five route-used setup relations.
- Countermodels preserve the major non-implications, including that a bare
  exponential identity does not determine the mean second law and that a bare
  path does not determine protocol-indexed entropy production, and that
  microscopic reversibility does not determine reversal transport.
- The reversal countermodel retains positive protocol-indexed weights for
  every finite test path and the zero-bath-entropy microscopic path relation,
  while its collapsed reverse map fails involutivity. Admissible reversal
  transport is therefore value-level rather than a constant proposition.
- Policy, build, formal-logic, and axiom audits pass.

## Finite Work Window and Endpoint Entropy

The finite-state realization follows the original canonical formula and
entropy/work substitution, together with the finite active driving window
and Figure 1. Canonical initial laws and actual stochastic transitions
produce normalized forward and reverse path laws. Local canonical detailed
balance is a sufficient microscopic construction. Separate pure control
and fixed-energy heat events make actual work and heat odd under reversal.

The paper adapter preserves canonical reverse preparation, actual
conditional path probabilities, controlled work, and endpoint free energies.
It also binds both endpoint-state functions and the time-even state reversal,
then derives endpoint exchange and involutive history reversal. This does not
supply source protocol-label involutivity or admissible-domain transport.
It does not equate the actual forward terminal law with the final canonical
reference law, or equate actual finite-window entropy production with
`beta (W - DeltaF)` without the endpoint correction. The original
equilibrium-entropy route still retains relaxation outside the driving
window. Time-odd variables and the original v1 equation-(9) coefficient
qualification are not erased by the finite time-even specialization.

Three new fidelity boundaries distinguish finite work validity from final
equilibration, reversed combined-step order from physical work reversal,
and canonical reference entropy from actual finite-endpoint entropy.
