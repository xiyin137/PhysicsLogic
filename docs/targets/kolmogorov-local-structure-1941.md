# Kolmogorov 1941 Local-Turbulence Formalization Target

## Primary Source

A. N. Kolmogorov, "Local structure of turbulence in an incompressible
viscous fluid for very large Reynolds numbers," *Doklady Akademii Nauk
SSSR* **30** (4), 1941.

The exact Russian primary text is archived as:

`references/paradigm/fluid-physics/kolmogorov-1941-local-structure/kolmogorov-1941-local-structure-russian-reprint.pdf`.

The publisher-hosted English translation is archived beside it. Source
anchors cite both the Russian reprint pages 476-481 and the corresponding
English pages 734-736. The Russian text is authoritative; the extracted
English text is search-only.

## Required Formal Content

`PhysicsLogic/Papers/KolmogorovLocalStructure1941.lean` must distinguish and
connect:

1. an actual measurable random velocity field on a selected spacetime
   region, with spatial partial differentiability and finite, locally bounded
   second moments of velocity components and their spatial derivatives;
2. a fixed base event, velocity-dependent moving coordinates, computed
   velocity differences, and finite-dimensional conditional kernels
   reconstructing the actual joint laws;
3. local homogeneity as independence of those increment laws from base
   position, base time, and base velocity while all sampled events remain in
   the selected region;
4. local isotropy as local homogeneity plus invariance under rotations and
   mirror reflections of the spatial axes;
5. the distinction between Taylor's whole-flow isotropy and Kolmogorov's
   local increment-law isotropy;
6. the high-Reynolds-number, small-region, short-time, interior and
   nonsingular scope in which the general local-isotropy hypothesis is called
   plausible and approximately applicable, keeping an exactly isotropic
   retained model distinct from its selected correspondence with the actual field;
7. the nested-ripple and energy-transfer sketch as heuristic motivation for
   the hypothesis, not as a proved cascade theorem;
8. actual first- and joint second-moment integrals, with the zero first
   moment, tensor reduction, and longitudinal/transverse forms supplied as
   explicit outputs of the source's moment calculation;
9. the additional incompressibility relation between longitudinal and
   transverse second moments and the selected mean dissipation calculation;
10. the first similarity hypothesis: selected locally isotropic distribution
    laws are universally determined by kinematic viscosity and mean energy
    dissipation in the stated local regime;
11. the dimensional coordinate rescaling, the viscous length and velocity
    scales, the viscous time scale, and the resulting universal normalized
    longitudinal second-moment function, with equations (17)-(20) retained as
    value-level formulas rather than named calculation predicates;
12. the second similarity hypothesis: for separations large compared with
    the viscous scale but still inside the local region, the selected laws are
    determined by dissipation and separation and are independent of
    viscosity;
13. the separate scaling calculation yielding the universal two-thirds
    longitudinal second-moment law, with an unspecified absolute constant and
    the paper's asymptotic `~` qualifier retained;
14. the incompressibility consequences relating transverse and longitudinal
    second moments asymptotically by `4/3` in the inertial range and by
    `2` in the small-separation viscous range; and
15. the epistemic assessment: the broad hypotheses are not rigorously proved
    in the paper, but their calculated consequences are offered for
   case-specific experimental testing.

## Actual Statistical Semantics

The relative event uses the source's moving coordinates
`y = x-x0-U0(t-t0)`, `s = t-t0`. Before conditioning, the sampled base
velocity is random. A finite conditional kernel is constrained by
`Law(U0,W_q) = Law(U0).compProd K_q`; it is not a quotient by the
probability of a single velocity. The formal data chooses a version of these
finite-dimensional kernels, without requiring a conditional law on the
whole sample space.

The named increment family is the actual sample-dependent moving family in
that joint law. Its fixed sampled-event representation is proved only under
the selected base-velocity premise. The source roles cannot denote one
random variable while the conditional kernel describes another.

The actual field satisfies `RegularOn`, including pointwise almost-sure
spatial partial differentiability, square integrability, and local moment
bounds. The retained relative-velocity field has its own normalized measure,
zero origin, finite squared moments, and guarded origin derivatives. Its
finite-point laws are exactly base-independent and are assumed orthogonally
covariant. This ideal description is not asserted to reconstruct a single
globally conditionally homogeneous absolute-velocity field.

`SelectedLawCorrespondence` supplies a selected measurable-event error
bound with `0 <= delta < 1`. This is an additional formalization input:
the original paper supplies neither this metric nor a numerical tolerance.
A retained event with probability greater than that error has positive
actual probability. `SelectedMomentCorrespondence` separately supplies
integrability and a squared-moment error bound. When the selected relative
point equals `(r e0,0)`, the checked paper result gives an actual
conditional longitudinal-moment interval around its computed retained
profile. No moment bound is inferred from event-probability accuracy alone.

The retained tensor is `B_ij(y,z) = E[w_i(y) w_j(z)]`. Its longitudinal
and transverse profiles, their actual radial derivatives, and the symmetric
gradient-strain integral supply the mathematical quantities in equations
(5)-(14). The original moment and incompressibility calculations remain
explicit theorem inputs about those quantities, not arbitrary labels or
new claims that all their mathematics has been proved here.

## Printed Scale Consistency

Equation (14) fixes `epsilon = 15 nu a^2`, with `a^2` the actual
retained longitudinal gradient mean square. Equation (17) visibly prints
`lambda = sqrt(nu/a)`. The archived Russian equation (18) then has
`sigma = (1/a) sqrt(nu/epsilon)`, with no visible equality sign
between the inverse gradient and the root.

`LiteralProductScaleReading` treats the juxtaposition as multiplication.
`EqualityChainTimeReading` separately represents a possible omitted
equality sign; positive gradient dissipation excludes that conjunction.
`InverseGradientScaleFragment` retains the first fragment, not the
whole literal time formula. Its numerical control gives `nu'=1`,
`epsilon'=15`. A separate literal-product control with `nu=1`,
`epsilon=15`, `a=lambda=1`, `sigma=sqrt(1/15)` gives both
transformed values `sqrt(1/15)`, not one.

The checked unit-normalization theorem derives `sigma=sqrt(nu/epsilon)`
from equation (16) and positive scales with `nu'=epsilon'=1`.
That is the main route's selected normalization, not a silent restoration
of missing typography. Its actual gradient moment also rejects the
inverse-gradient time reading. The original source files remain unchanged.

The p. 478 text prints `T=U/L`. The formalization retains this ratio
separately from the crossing time `L/U`. A selected time-coordinate
rescaling `t'=2t`, `U'=U/2` distinguishes their transformation
properties. This is a consistency audit of the printed expressions, not a
claim that the paper stated a corrected formula or proved a quantitative
high-Reynolds error estimate.

## Logical Routes

The source map and coverage module must realize seven routes:

1. random-field, relative-coordinate, increment-law, local-homogeneity, and
   local-isotropy definitions;
2. high-Reynolds interior applicability plus the explicitly heuristic
   nested-ripple motivation;
3. first- and second-moment consequences of local isotropy and
   incompressibility;
4. first similarity, dimensional normalization, and the universal viscous-
   scale second-moment form;
5. second similarity, viscosity independence, and the inertial-range
   two-thirds law;
6. longitudinal/transverse ratio consequences in the inertial and viscous
   ranges; and
7. a complete scoped assessment retaining definitions, hypotheses,
   calculations, testability, and nonestablishment.

Every dependent route must recover predecessor results from its checked
`ClaimsHold` premise map. Route certificates establish only transitive
availability; they may not be mined for semantic witnesses, and a predecessor
conclusion may not be accepted again as an unrelated theorem parameter.

## Epistemic Boundaries

- Local isotropy is not identified with whole-flow Taylor isotropy.
- Approximate local applicability at high Reynolds number is not global or
  exact validity.
- The nested-ripple picture motivates the hypotheses but does not prove them.
- A similarity hypothesis is not stored as a theorem or silently reclassified
  as a paper derivation.
- Universality concerns selected normalized increment distributions and
  moments, not identity of complete turbulent flows.
- Viscosity independence is restricted to the intermediate separation
  regime; it is not asserted at the dissipative scale.
- The universal constant is left unspecified by the paper's dimensional
  argument.
- The paper contains neither the later `-5/3` energy-spectrum formulation nor
  Kolmogorov's four-fifths law. Neither may be attributed to this source.
- Experimental testability is not empirical confirmation or rigorous proof.

## Shared-Layer Decision

This is the first dedicated turbulence benchmark. It may instantiate existing
neutral scale/regime, cross-realizer agreement, epistemic-status, and
theory/model/world interfaces. It does not earn a shared turbulence technical
framework by itself.

It does independently realize the narrower
`IncompressibleVelocityCorrelation` framework with
Forster-Nelson-Stephen 1977. The Russian original p. 479 equation (12) is
retained as actual value-level Lean data:

```text
r B_LL'(r) = 2 (B_NN(r) - B_LL(r)).
```

The shared adapter keeps the positive admissible local separation, nonzero
longitudinal moment, isotropic increment tensor, incompressible viscous
fluid, high-Reynolds local regime, and independently supplied radial
differential calculation output. Its derivative is computed from the retained
longitudinal moment, and its tensor is an actual joint-moment integral.
Forster's selected Fourier projector is a distinct
representation branch in an incompatible infrared regime. No shared
inertial exponent, shell RG, proved cascade, whole-flow isotropy, or
ultraviolet turbulence control is inferred.

Kadanoff 1966 and Forster-Nelson-Stephen 1977 use explicit coarse-graining or
renormalization-flow calculations. Kolmogorov 1941 instead postulates local
similarity and derives dimensional consequences. The common vocabulary of
scale and universality is philosophical/paradigmatic; the technical
inference routes are not interchangeable.

Kolmogorov does independently realize the narrower
`Paradigm/DimensionalAnalysis` contract together with Bekenstein 1973. Its
selected inputs are dissipation and separation, its selected constraints are
the intermediate-scale scope and viscosity independence, and its output is
the two-thirds second-moment form with an admissible but numerically
undetermined absolute constant. The adapter must not turn the unproved
second-similarity hypothesis into physical establishment or promote the
selected form to global validity.

## Value-Level Countermodels

The independent fidelity matrix includes actual-law controls alongside the
retained scale, heuristic, experiment, and grounding readouts. It has 25
inhabited boundaries. The normalization witness has
`nu=epsilon=1`, `lambda=2`, `sigma=1`, selected separation and normalized
coordinate one, and a zero longitudinal moment against a unit universal
profile, so named scale relations do not supply equations (17)-(20). The
inertial witness keeps positive dissipation and separations with unit
absolute constant but zero profile/moment values and transverse ratios one,
falsifying the printed `2/3`, `4/3`, and `2` relations.

The increment-law controls use actual probability measures. The retained
deterministic relative field `w(y)=y0^2 e0` has base-independent
finite-point laws but fails both an explicitly determinant-one half-turn
and a determinant-minus-one reflection. This is a retained-law control,
not a conditionally homogeneous absolute-velocity reconstruction.

The regular incompressible drift `U=e0` has zero increments and correct
locally isotropic conditional kernels, but its absolute velocity law fails
a proper rotation. The regular incompressible random shear `U_z=z x0 e1`,
with equal probabilities for `z=+1` and `z=-1`, has identical
unconditioned moving-increment laws at every base. The selected increment
event has conditional probabilities `1/2` and `1` at two bases.
Their conditioning events have positive mass, and the kernels reconstruct
the actual joint laws. These are definition controls, not fully developed
high-Reynolds turbulence models.

An incompressible rigid rotation `U_z=z(-x1 e0+x0 e1)` with the same
two-sign law tests the moving-coordinate binding. At base `(e0,0)`,
relative point `(0,1)`, and selected base velocity `e1`, the actual
moving increment is `-z^2 e0`, whereas the frozen-point difference is
`-z e0`. The selected conditioning event and the disagreement event
both have probability `1/2`. Agreement at the selected conditioning
sample does not establish an unconditional, even almost-sure, identity.

The same nonzero-variance shear rejects exact independence of its centered
increment from both endpoint velocities. A normalized finite-tail law is
within `1/100` of a rest law on every event but has second moment
`100`, rather than zero. An oblique incompressible but anisotropic
shear has computed `B_LL(r)=B_NN(r)=r^2`; an assigned derivative zero
satisfies the selected scalar equation, while its actual derivative at
`r=1` equals two and does not. This does not refute the isotropic source
calculation. Separate controls cover both printed scale discrepancies above.

The high-Re witness has `R=10^6 > 10^4` with a small region but zero boundary distance.
The ripple witness has nested lengths `4,2,1`, decreasing velocities, and
positive transfer/dissipation while energy-balance and convergence residuals
are one, keeping the cascade heuristic distinct from a proof.

The first-similarity witness compares viscosities one and two at common
dissipation and an above-viscous separation but retains unequal increment-law
values; the range witness has `lambda=1`, `r=L=2`, so the missing upper bound
blocks an inertial range. Two distinct flows agree on a normalized increment
law while their mean velocities and total energies differ. A selected
two-thirds second moment is compatible with zero five-thirds spectrum and
zero third moment, and two positive constants one and two remain compatible
with the same exponent. An experiment with 100 samples, predicted exponent
`2/3`, measured exponent zero, and uncertainty `1/10` is testable but neither
confirmed nor proved. Finally, a completed two-sample technical route has no
world evidence, while a represented flow can still have unit dimensional-
calculation residual. No proposition pair, status enum, or truth table
replaces these distinctions.

## Remaining Depth Work

The actual conditional-law and moment refinement does not by itself complete
the paper's regime and similarity interfaces. Reynolds-number and scale-window
predicates need further numerical and geometric bindings. Full similarity-law
transformations, asymptotic paths and orders, and independent fluid-consumer
reuse remain separate tasks. No high-Reynolds turbulent realization is inferred
from the kinematic countermodels above.

## Acceptance Criteria

- The exact Russian primary text and authorized translation are archived and
  checksum-audited.
- Every substantive claim and inference step has a primary-text anchor.
- Every main route terminates in a checked substantive Lean theorem.
- Local homogeneity and local isotropy are proposition-valued definitions,
  comparing actual finite probability measures, not labels or moment-only tests.
- The local/Taylor comparison retains two axes: extra time stationarity for
  local laws but a restriction only on increments, with no blanket ordering.
- Conditional kernels reconstruct actual joint laws; the retained model and
  its selected probability and moment correspondences stay separate.
- Named increment values are the same moving random variables used by the
  conditional kernel; fixed source points require the selected conditioning premise.
- Spatial and radial derivatives are computed operations with differentiability
  guards, and the shared adapter consumes those same moments and derivatives.
- The source's printed scale discrepancies are represented and checked without
  adding inconsistent equalities to the deductive routes.
- The first and second similarity hypotheses are explicit theorem premises.
- Mathematical moment and dimensional calculations remain explicit named
  premises with exact logical outputs.
- Equations (17)-(20) expose real-valued viscosity, dissipation, length,
  time, velocity, dimensionless-coordinate, profile, and universal-function
  readouts; the selected result must retain
  `lambda = nu^(3/4)/epsilon^(1/4)`,
  `sigma = sqrt(nu/epsilon)`, the induced velocity scale, and
  `B_dd(r) = sqrt(nu epsilon) beta_dd(r/lambda)`.
- Equations (22)-(25) retain their displayed `2/3`, `4/3`, and `2` values as
  formal asymptotic propositions, not as prose or predicate names.
- Definitions, local range setups, similarity hypotheses, calculations,
  heuristic motivation, testability, and non-global scope remain independent
  source inputs; only result steps apply them to checked predecessor claims.
- High-Reynolds, small-region, short-time, interior, incompressible, and
  separation-scale qualifications remain visible where used.
- Countermodels enforce every epistemic boundary above.
- Countermodels separately reject replacing the printed normalization,
  inertial, or ratio formulas by named relations alone.
- Existing neutral paradigm adapters are exact and context-owned.
- The inertial-range result realizes a nonempty scoped dimensional form and
  an open coefficient, while a checked theorem rejects fully normalized
  physical establishment from the paper's explicitly unproved hypothesis.
- No shared fluid or turbulence framework is extracted from one paper.
- Every nonempty-premise step reconstructs its conclusion from the exact
  checked premise map, and every route uses the computed transitive dependency
  list.
- `all_routes_are_semantically_realizable` constructs the checked route-id
  list from raw paper inputs; `route_semantic_realization_is_exhaustive` is
  only its compatibility alias.
- Source, policy, build, formal-logic, and axiom audits pass.
