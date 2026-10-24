# Entropy, Irreversibility, and Arrows

This note records source anchors for the Lean semantics. It is not a substitute
for the formalization.

## Primary-source anchors

### Fermi, Pasta, and Ulam 1955

The original LA-1940 report studies a finite nonlinear oscillator chain from
specified initial conditions. It anticipated progressive sharing of energy
among modes, but reports near-return of energy to the initially excited mode
and cautions against assuming universal rapid mixing or thermalization.

Formal use:

- `EvolutionReturnContext.NearRecursAt` with a paper-local modal-energy
  neighborhood;
- separation of a selected history from an equilibration theorem;
- no shared entropy, stationarity, attraction, or equipartition inference.

The report is not used as a proof of exact recurrence, universal Poincare
recurrence, or asymptotic nonergodicity.

### Jarzynski 1997

The original TeX distinguishes work on each trajectory from averages over an
ensemble of repeated preparations. Its exact exponential identity yields an
average work inequality through convexity. It also states a weak-coupling
scope condition and warns that exact convergence can be impractical when work
fluctuations are large.

Formal use:

- `NonequilibriumWorkContext.exactExponentialIdentity`;
- `ConvexityTransfersIdentityToAverageBound`;
- a shared context containing only the exact identity and average bound.

The trajectory-by-trajectory bound, rare-event sampling obstruction, and
weak-coupling scope remain paper-local. They are source-important but are not
premises or outputs of the shared convexity inference.

Source: `source-v1/iden1.tex`, especially lines 45-99, 132-152, 350-389, and
560-594.

### Crooks 1999

The original submission defines microscopic reversibility by a relation
between a path and its time reverse, explicitly distinguishes this from
detailed balance, and derives a forward-reverse entropy-production
distribution relation. It derives nonnegative mean entropy production from an
exact ensemble identity, while the fluctuation relation retains trajectories
with negative entropy production.

Formal use:

- `ProductionFluctuationContext` instantiated on protocol-path pairs, so path
  reversal also retains the reverse protocol;
- the paper-local `MicroscopicReversibilityEquation`, which is Crooks's
  forward/reverse path-probability ratio;
- `ProductionFluctuationContext.ForwardReverseProductionPairing`, a narrower
  projection obtained from reverse-path admissibility and entropy-production
  oddness rather than a redefinition of the probability-ratio premise;
- explicit reverse trajectories and opposite production;
- `EnsembleSecondLaw` versus `PathwiseSecondLaw`.

Crooks's time-symmetric driving and steady-state qualifications remain
paper-local. The paper does not realize the former generic boundary-selected
macroscopic-arrow contract.

Source: `source-v1/fluct.tex`, especially lines 65-168, 182-248, 250-319,
399-472, and 630-740.

## Logical distinctions checked in Lean

- a physical-system/information-description relation does not supply
  quantitative entropy agreement;
- numerical entropy agreement does not identify an information interpretation
  without the description relation;
- exact recurrence yields neighborhood recurrence only for a reflexive
  neighborhood;
- neighborhood recurrence need not be exact state recurrence;
- an ensemble second law does not make every trajectory nonnegative;
- a negative-production trajectory refutes a pathwise nonnegative-production
  law only through an explicit bridge separating the negative and
  nonnegative sign predicates;
- a fluctuation relation is compatible with negative-production trajectories;
- a directed forward/reverse production pairing does not imply that reversal
  is involutive;
- an exact exponential identity does not supply an average bound without the
  convexity bridge, and an average bound does not reconstruct the identity.

Pathwise work bounds, practical finite-sample estimability, and coupling scope
remain distinct in Jarzynski and Crooks themselves. They are no longer fields
of the shared two-relation work context.

The former combined `EntropyContext` bundled microscopic reversal,
coarse-grained entropy, stationarity, maximality, typicality, attraction, and
an all-state entropy-information bridge. No active primary paper realized that
combined contract. It is retained only under `deprecated/paradigm-prototypes/`
and is not part of the active shared semantics.

The former `FluctuationContext` additionally bundled the production core with
time-reversal invariance, initial and final boundaries, boundary asymmetry,
and a macroscopic-arrow predicate. No primary-paper adapter consumed that
extension. It and the former five-field nonequilibrium-work union are archived
at
`deprecated/paradigm-prototypes/PhysicsLogic/Paradigm/BroadFluctuationsAndArrow.lean`.
Reintroducing boundary-arrow semantics requires independent source-grounded
paper routes that fix the scope of the boundary and arrow predicates.
