# Rosen 1940 Formalization Target

## Primary Sources

Nathan Rosen, *General Relativity and Flat Space. I* and *General Relativity
and Flat Space. II*, *Physical Review* **57** (1940), 147-153.

The original APS articles are archived as:

- `references/paradigm/spacetime/rosen-1940/rosen-1940-part-i.pdf`;
- `references/paradigm/spacetime/rosen-1940/rosen-1940-part-ii.pdf`.

No author TeX is available. `SOURCE.md` records the publisher locations and
SHA-256 checksums. Source anchors use original journal pagination and keep
Parts I and II distinct.

## Required Formal Content

`PhysicsLogic/Papers/Rosen1940.lean` must distinguish and connect:

1. the Part I introduction of a flat metric beside the gravitational metric;
2. the explicitly formal status of that flat metric in Part I and Rosen's
   denial that it then adds a physical postulate;
3. the calculation establishing covariant law form in the two-metric
   notation;
4. the connection-difference tensor, curvature rewrite, gravitational-energy
   tensor, and covariant total-conservation calculation, with Part I
   equations (7)-(10) retained as selected component formulas:
   `{lambda}_{mu nu} = Gamma^lambda_{mu nu} + Delta^lambda_{mu nu}`,
   the finite-index metric-derivative expression for
   `Delta^lambda_{mu nu}`, the Ricci rewrite from `Delta` and its
   flat-metric derivatives, and `kappa = sqrt(g / gamma)`;
5. exact supplementary covariant conditions and their restriction of the
   coordinate form of a solution;
6. the Part II interpretive change assigning physical geometry to the flat
   metric and treating the gravitational metric as a field;
7. provisional retention of Einstein's field equations;
8. the resulting coexistence of a fixed physical flat metric and a dynamical,
   field-equation-governed gravitational metric;
9. the flat-interval rewrite of particle motion, variable proper mass, the
   exact Part II p. 151 formulas `m=m_0*d_sigma/ds=m_0/w` and
   `m=m_0*sqrt(gamma_44/g_44)`, the separately sampled weak-field
   approximation `m approximately m_0*(1-phi)`, equality of inertial and
   gravitational mass without constant mass, and field-equation
   consistency;
10. agreement with Einstein's theory on the three crucial tests and
    gravitational redshift, restricted to the paper's selected regime;
11. Rosen's qualification that equivalence applies to coordinates, not to
    the geometrical interpretation of intervals;
12. the absolute-frame and ether-drift prediction that distinguishes the two
    interpretations;
13. the qualified suggestion that this effect may explain Miller's result,
    separately from the explicitly deferred analysis;
14. the flat-space reinterpretation of the cosmological term, expansion,
    homogeneity, and geometrization of gravity;
15. the Part I open investigation of alternative field equations and the
    Part II open construction from independent postulates.

## Logical Routes

The source map and coverage module must realize nine routes:

1. formal two-metric covariance;
2. tensor and energy reformulation;
3. exact covariant supplementary conditions;
4. physical flat-space reinterpretation and the fixed-background result;
5. flat-interval motion and variable mass;
6. scoped empirical agreement;
7. discriminating absolute-frame predictions and Miller qualifications;
8. cosmological consequences;
9. a complete assessment retaining both open foundational programs.

Every dependent route must recover predecessor physics from its exact checked
`ClaimsHold` premise map. Route certificates establish only transitive
availability; they may not be mined for semantic witnesses, and a predecessor
result may not be restated as a fresh theorem parameter.

Implication-valued calculations and interpretive assessments remain
independent source inputs. In particular, Part II's physical reinterpretation
is not manufactured by Part I's formal result, and Rosen's two open
future-work programs are not consequences of earlier technical routes.

## Shared-Layer Decision

The paper directly realizes two separate shared contracts:
`Philosophy/Covariance.LawCovarianceContext` and
`Paradigm/SpacetimeAndBackground.BackgroundStructureContext`:

- law-form covariance is supplied by the Part I calculation;
- the physically reinterpreted flat metric is fixed independently of source;
- the gravitational metric remains physical, dynamically relevant, and
  governed by field equations;
- the fixed flat metric blocks background independence even though a
  dynamical structure is present.

It does not construct a source-response context: source presence and changed
models are not used by Rosen's fixed-background conclusion.

Rosen also independently realizes the formal-flat-difference branch of
`Framework/MetricConnectionCurvature.lean`. Einstein 1916 realizes its
distinct direct Christoffel/Riemann/contraction branch, so the only shared
technical content is a selected nondegenerate gravitational metric, actual
metric-connection construction, a separately calculated contracted curvature
component, and its source-specific original formula. Rosen's adapter uses
the Part I formal auxiliary metric and equations (7)-(10); it does not consume
or infer the Part II physical reinterpretation. Supplementary conditions,
variable-mass dynamics, ether-drift proposals, physical flat geometry, and
cosmological reinterpretation remain paper-local.

## Printed-Formula Domain Audit

The Part I source domain retains nonzero determinants for both the
gravitational and flat metrics, together with a nonnegative determinant
ratio. A separate degenerate-metric countermodel satisfies the old
square-root-only domain and even the four displayed scalar identities while
failing gravitational-metric nondegeneracy; equation (8) cannot meaningfully
use an inverse metric in that model. The existing formula countermodel keeps
both determinants nonzero while withholding equation (7). The
scoped-agreement countermodel retains explicit perihelion, light-deflection,
and redshift values shared by the two interpretations without identifying
them. No constant named-output predicate or `Bool` status replaces these
distinctions.

## Computed Metric Geometry

The paper's `PointwiseGeometry.partIReadout` now obtains every component in
equations (7)-(10) from shared metric two-jets. In particular, its comma
derivatives are computed auxiliary-covariant derivatives, not independent
ordinary-derivative labels. The generic realization theorem requires two
coherent Lorentzian metrics, nonzero determinants, a valid determinant ratio,
flat auxiliary curvature, and the actual connection-difference and Ricci
identities. It proves both the original paper's formula package and the
shared nonvacuity contract.

The equation-(28) spherical flat metric has a computed nonzero connection and
zero full Riemann tensor. A separate curved gravitational metric beside a
flat auxiliary retains source Ricci component `-3`, showing that formal
rewriting supplies neither a vacuum equation nor a flat gravitational metric.
Using a curved metric as its own auxiliary makes the connection difference
zero, but does not justify omitting the auxiliary curvature from equation (9).
These four additional physical boundaries bring the independent certificate
to sixteen. They make no claim of global solution existence or new Part-I
physical geometry.

## Printed Part II Motion and Interpretation Audit

The physical motion readout is tied to Rosen's actual selected gravitational
metric, flat metric, particle, and mass. Its exact equation-(6) interval
ratio, equation-(10) scalar factor, and equation-(12) rest-frame metric
ratio must agree at the same selected field configuration. Equation (13) is
evaluated at a separately declared weak-field sample: it is not asserted as
an exact equality with the strong-field proper mass.

The positive source-valued witness has reference mass two, flat temporal
metric one, gravitational temporal metric four, interval ratio one half,
scalar factor two, and equal proper, inertial, and gravitational masses one.
Its independent weak-field sample has potential `1/4` and approximate mass
`3/2`. A second two-configuration witness has proper masses two and one while
preserving equality of inertial and gravitational mass at each configuration.
An equal-mass-label witness that violates the rest-frame formula cannot
substitute labels for the printed source equation.

Further inhabited physical countermodels retain covariant law form with a
fixed physical flat background and a dynamical but nongeometrized
gravitational field; identical coordinates with different intervals; zero
local force with nonzero potential and a proposed absolute-frame light-drag
effect; and expanding matter in fixed flat space without expanding physical
geometry. Rosen's Miller discussion remains a historical suggestion and
deferred calculation, not established evidence.

## Acceptance Criteria

- Both original papers are archived and every substantive claim and step has
  a primary-page anchor.
- Part I formal auxiliary status is not treated as physical geometry.
- Part II physical geometry is not inferred from Part I without an explicit
  interpretive assessment.
- Covariance is not identified with background independence.
- A dynamical gravitational metric does not erase the fixed flat background.
- Background independence requires both a dynamical witness and absence of
  fixed dynamically relevant physical structure.
- Calculations occur as exact proposition-valued theorem inputs used by
  downstream checked deductions.
- The tensor route retains Part I equations (7)-(10) as a selected
  four-coordinate value package tied to Rosen's gravitational metric, flat
  metric, connection-difference tensor, and rewritten curvature. The
  inverse metric in equation (8) and the square-root factor in equation (10)
  require nonzero gravitational and flat determinants plus a nonnegative
  ratio; neither Lorentzian determinant is falsely required to be positive
  separately. These conditions make `kappa` strictly positive.
- A well-defined square-root ratio alone does not supply a nondegenerate
  gravitational metric; the checked zero-determinant countermodel satisfies
  equations (7)-(10) while failing the actual metric domain.
- A named tensor-reformulation predicate cannot supply the printed
  connection-difference, metric-derivative, curvature, or kappa
  formulas; the checked reduced countermodel falsifies equation (7).
- Part II's physical assessment, later motion/agreement/discrimination and
  cosmology contracts, and both open-foundation statements are introduced as
  premise-free source inputs; result steps alone apply them to predecessor
  outputs.
- Every nonempty-premise step reconstructs its conclusion from the exact
  checked premise map, and every route uses the computed transitive dependency
  list.
- The tensor source route exposes the equations-(7)-(10) formula claim only
  after the checked formal result and independent tensor calculation are
  recovered, and the established tensor result consumes that checked formula
  rather than obtaining it from a name-only tensor output.
- The motion source route exposes the equations-(6), (10), (12), and (13)
  formula claim only after the checked Part II physical result and the
  independently sourced motion calculation are applied.
- Equal inertial and gravitational mass does not imply constant mass, and a
  weak-field approximation cannot be substituted for the exact rest-frame
  relation in a different gravitational field.
- A fixed physical flat background remains fixed when the nongeometrized
  gravitational metric responds dynamically; shared coordinate motion does
  not identify the two physical intervals.
- Force-free nonzero potential does not exclude Rosen's proposed
  absolute-frame light-drag discriminator, and expansion of a matter
  distribution in flat space does not expand the physical geometry.
- `all_routes_are_semantically_realizable` constructs the checked route-id
  list from raw paper inputs; `route_semantic_realization_is_exhaustive` is
  only its compatibility alias.
- Agreement on selected tests does not identify the two physical
  interpretations.
- The absolute-frame prediction, Miller suggestion, and deferred Miller
  analysis retain distinct epistemic status.
- Cosmological claims remain consequences of the physical flat-space
  interpretation rather than of the formal Part I rewrite alone.
- Alternative field equations and independent postulates remain open
  obligations.
- Every route has a semantic realization theorem and the exhaustive route
  theorem covers the complete declared route family.
- The active source, policy, build, formal-logic, and axiom audits pass.
