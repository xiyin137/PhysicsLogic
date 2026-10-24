# Source-Qualified Metric, Connection, and Contracted Curvature

`PhysicsLogic/Framework/MetricConnectionCurvature.lean` formalizes exactly the
contracted-curvature construction independently used by Einstein's 1916
general-relativity paper and Rosen's 1940 formal flat-space reformulation.

## Selected Physical Contract

The shared proof-free context retains a selected gravitational metric,
connection or connection difference, contracted curvature, regime,
nondegeneracy witness, source branch, and background status. A nonvacuous
result requires:

1. validity of the selected gravitational description;
2. a nonzero metric-nondegeneracy witness;
3. actual selected metric-connection and contracted-curvature representation;
4. compatibility between the original derivation branch and background
   interpretation;
5. equality of the reported and independently calculated contracted-curvature
   component;
6. an original metric-connection calculation;
7. a separate original contracted-curvature calculation.

Neither calculation is stored as a proof in the context. The source-sensitive
structural explanation additionally retains a typed original derivation.

## Einstein 1916 Direct Branch

Original journal p. 800 equation (43) is retained component by component:

`B^rho_(mu sigma tau) = -d_tau{mu sigma;rho} + d_sigma{mu tau;rho}`
`- sum_alpha {mu sigma;alpha}{alpha tau;rho}`
`+ sum_alpha {mu tau;alpha}{alpha sigma;rho}`.

The separate journal p. 801 equation (44) supplies
`B_mu_nu = R_mu_nu + S_mu_nu`. Journal p. 802 equation (45) is
`Gamma^tau_(mu nu) = -{mu nu;tau}`: the original Christoffel bracket places
the two lower indices before the upper index.

A physical value witness has a nonzero metric determinant `-1`, bracket `2`,
connection `-2`, derivative values `3` and `1`, quadratic values `2` and `5`,
Riemann component `-3 + 1 - 2 + 5 = 1`, and separate contraction
`R + S = 2 + (-1) = 1`.

## Rosen 1940 Formal-Flat Branch

Original Part I pp. 147-148 equations (7)-(10) retain:

`{lambda}_{mu nu} = Gamma^lambda_(mu nu) + Delta^lambda_(mu nu)`,

`Delta^lambda_(mu nu) = (1/2) sum_alpha g^(lambda alpha)`
`  * (g_(mu alpha,nu) + g_(nu alpha,mu) - g_(mu nu,alpha))`,

the signed flat-covariant Ricci rewrite, and

`kappa = sqrt(g / gamma)`.

The physical witness has gravitational determinant `-4`, flat determinant
`-1`, gravitational connection `3`, flat-coordinate connection `1`,
connection difference `2`, inverse-metric component `1`, metric derivative
values `2`, `4`, and `2`, rewritten Ricci value `1`, and `kappa = 2`. Flat
curvature does not require the flat connection to vanish in arbitrary
coordinates.

The auxiliary metric is formal in Part I. Physical flat geometry requires the
separate Part II reinterpretation and is neither used nor inferred here.

## Rejected Collapses

The `FiniteMetricGeometry` namespace now provides a second, fully computed
realization of the same shared contract. Its proof-free rational metric
two-jets contain the metric, inverse, and first and second coordinate
derivatives. Coherence checks symmetry and the inverse identity. A separate
Lorentzian-signature predicate requires a nonsingular real change of frame
to signature `(-,-,-,+)`; Lean proves that the Euclidean identity metric
fails this condition even though it is coherent and flat.

The implementation computes inverse-metric derivatives, Christoffel symbols,
their derivatives, full Riemann curvature, the original last-index
contraction, log-volume derivatives, and Einstein's `R + S` decomposition.
It separately computes Rosen's connection difference and auxiliary-covariant
derivatives. A generic adapter turns those computations into the existing
nonvacuous shared contract. Rosen's paper also constructs its actual
equations-(7)-(10) readout from these values.

Three kernel-checked controls carry the physical distinctions:

- Rosen's equation-(28) flat spherical metric at `r=1`, `theta=pi/2` has
  Christoffel component `{theta theta;r}=-1`, but its full curvature vanishes.
  Its determinant is `-1` at the point, while `R_00=2`, `S_00=-2`, and the
  radial log-volume derivative is `2`.
- A coherent normal-coordinate Lorentzian vacuum two-jet has zero contracted
  curvature and tidal components `(-2,1,1)`. Its connection vanishes at the
  selected point, not its curvature.
- A constant-sectional-curvature two-jet has source Ricci component
  `B_33=-3`. The formal flat-auxiliary rewrite preserves this value; neither
  the rewrite nor connection construction imposes vacuum. Using the curved
  metric itself as auxiliary fails the rewrite that omits auxiliary Ricci.

These are pointwise geometry witnesses. They do not establish a global
solution of the vacuum equations, a global coordinate chart, or an empirical
interpretation of Rosen's auxiliary metric.

Concrete countermodels reject:

- replacing Einstein's direct route by Rosen's flat-difference branch;
- replacing Rosen's formal background by a physically assigned background;
- a zero gravitational determinant;
- an incorrect selected contracted-curvature component;
- omission of either independent source calculation;
- an incorrect equation-(43) derivative sign;
- permutation of the upper Christoffel index;
- omission of the `S_mu_nu` contraction contribution;
- an incorrect flat connection difference, metric derivative, Ricci sign,
  or determinant factor;
- silently setting the flat-coordinate connection to zero;
- deriving vacuum or sourced field equations from curvature construction;
- deriving physical flat geometry or background independence from Rosen's
  formal tensor rewrite.
