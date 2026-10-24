# Thin Viscous Boundary-Layer Reduction

`PhysicsLogic/Framework/ThinViscousBoundaryLayerReduction.lean` is the narrow
technical contract separately realized by Prandtl 1904 and Blasius 1908.
These are not independent historical discoveries: Blasius explicitly imports
Prandtl's small-friction program and develops his own order counting from it.
It is not a general ontology of viscous flow and it does not prove a
Navier-Stokes asymptotic limit.

## Shared physical content

The proof-free model selects a fluid, full viscous flow, wall-layer flow,
boundary, thin layer, full momentum and incompressibility equations, reduced
momentum and continuity equations, outer pressure, wall and scaled-normal
velocity profiles, friction, layer thickness, and a regime. Eleven
proposition-valued relations state that:

1. the full momentum equation governs the selected full flow;
2. the fluid adheres to the boundary;
3. tangential velocity matches the wall;
4. the transition layer is thin;
5. thickness scales with friction;
6. normal velocity is lower order;
7. transverse pressure variation is negligible;
8. outer pressure is imposed on the layer;
9. reduction yields the selected momentum equation;
10. reduction yields the selected continuity equation; and
11. the reduced equations are coupled on the selected layer flow.

The governing-equation relation is essential. Without it, `fullFlow` was
retained by exact model equality but had no role in any physical route.
Each paper adapter also selects a dedicated scaled-normal velocity profile;
it no longer reuses the tangential wall profile or outer tangential profile as
an unrelated normal-velocity datum.

## Logical route

`PhysicalSetup` contains the governing equation and the seven wall-layer and
scaling relations. `ReductionCalculation` remains an explicit
implication-valued imported calculation. When applied to that setup, it yields
the momentum reduction, continuity reduction, and their coupling. The checked
theorem `applicable_route_establishes_reduced_equations` records only that
deduction.

`NonvacuousThinViscousBoundaryLayerReductionAt` states all eleven route-used
relations directly. It cannot be obtained merely from a vacuously true
calculation implication. `EstablishedReductionAt` is now exactly selected-model
semantics plus this direct proposition; it does not store the implication-valued
route. The complete route can be reconstructed from the direct setup and
outputs when a downstream proof needs it.

`BoundaryLayerVelocityMatchingReadout` separately retains real-valued
tangential and normal layer velocities, both wall-velocity components, and
the selected outer tangential velocity. `HasWallTangentialMatchingAt` and
`HasWallNormalMatchingAt` impose the two independent physical wall conditions;
`HasOuterTangentialMatchingAt` expresses outer-flow recovery as a genuine
far-field limit. The general `HasVelocityBoundaryConditionsAt` permits a
moving wall, as in Prandtl's original statement.
`HasStationaryNoSlipAndOuterMatchingAt` adds the stronger stationary-wall
specialization used by Blasius, and its checked theorem explicitly exposes
`u(x,0)=0`, `v(x,0)=0`, and the far-field condition.

`VelocityMatchedBoundaryLayerReductionAt` combines the actual eleven-relation
reduction with all three value-level boundary conditions without identifying
paper-specific coefficient or derivative conventions.
`StationaryWallVelocityMatchedBoundaryLayerReductionAt` strengthens it with a
stationary wall and conservatively entails the general velocity-matched
endpoint. Prandtl realizes the general endpoint; Blasius realizes the
stationary refinement from his general thin-layer reduction, independently of
the later flat-plate similarity boundary-value problem.

The output-led endpoint now also projects to
`Paradigm/ReductionAndEmergence.RealizationContext`. Three proof-free role
records keep the selected full viscous flow, reduced boundary-layer
description, and coupled reduced-equation behavior distinct. Realization
requires the complete physical thin-layer setup. Micro support requires both
the momentum and continuity reductions. Macro exhibition requires those
reduced equations to be coupled on the selected layer flow. The direct
`DirectBoundaryLayerDerivationalReductionAt` proposition additionally requires
one actual selected realization, support witness, and exhibited behavior, so
the universal bridge cannot succeed vacuously.

The source-led route does not need to pass through that endpoint.
`applicable_route_realizes_boundary_layer_derivational_reduction` applies the
selected `ReductionCalculation` to the selected `PhysicalSetup` and directly
constructs realization, micro support, and macro exhibition. Policy forbids
this theorem from consuming either `EstablishedReductionAt` or the model-level
nonvacuous endpoint. The older output-led projection remains useful, but it is
no longer the only route to derivational reduction.

The stronger
`source_derivation_and_applicable_route_realize_source_boundary_layer_derivational_reduction`
uses `ThinBoundaryLayerReductionSourceConstraint` as its micro side. In
addition to the physical setup and two equation reductions, micro support now
requires the selected paper-local derivation token and its proposition-valued
realization relation. Macro exhibition still requires the selected coupled
equations. Prandtl instantiates this with his original thin-wall-layer scaling
and systematic omissions; Blasius instantiates it with the explicitly imported
Prandtl program and his own order-counting calculation. Equal coupled equations
therefore do not identify the two derivational histories. Each source
reduction exposes its derivation relation and conservatively entails the
ordinary boundary-layer reduction after erasing only provenance.

The complete physical route now separately supports ordinary structural
explanation. A `ThinBoundaryLayerReductionConstraint` retains the exact
selected full and reduced descriptions but no derivation token, while a
`CoupledBoundaryLayerReductionPhenomenon` retains the two reduced equations
and their coupled action on the selected layer flow.
`applicable_route_realizes_structural_boundary_layer_reduction` therefore
establishes `DirectStructuralCoupledBoundaryLayerReductionExplanationAt`
without appealing to paper provenance.

The source-sensitive refinement wraps that ordinary constraint in
`ThinBoundaryLayerReductionSourceConstraint`, adds one typed paper-local
derivation and its proposition-valued realization relation, and yields
`DirectSourceStructuralCoupledBoundaryLayerReductionExplanationAt`. The
checked source theorem exposes its derivation and entails the ordinary
explanation after provenance is forgotten. A finite countermodel retains the
established output-led result, reconstructs the route, and realizes the
ordinary explanation while making the source-derivation relation false;
neither the source-sensitive derivational reduction nor the source-sensitive
structural explanation can be recovered from those outputs alone.

This is a regime-scoped derivation of the selected reduced equations. It is
not a uniform error estimate, a rigorous Navier-Stokes singular limit, an
exact identity of full and reduced flows, or an explanation of separation.

`SelectedBoundaryLayerReductionSetupAt` fixes the exact selected model and
requires the eight physical-setup relations, but no momentum reduction,
continuity reduction, or equation coupling. Both `modelOf` and `represents`
require this setup. The generic grounding theorem therefore cannot ground an
empty or wrong wall-layer model, while a setup-complete countermodel with all
three reduction outputs false still grounds successfully and fails both the
nonvacuous and established endpoints.

## Actual Fields And Controlled Omission

The additional `BoundaryLayerFieldReduction` namespace supplies a concrete
differential interpretation without replacing the source-local reduction
calculation. Its proof-free `Data` contains density, viscosity, the actual
fields `u(t,x,y)`, `v(t,x,y)`, `p(t,x,y)`, and the outer profiles
`P(t,x)` and `U(t,x)`. The operators `dt`, `dx`, `dy`, `dxx`, and
`dyy` are computed using Lean's real derivative. `RegularAt` requires the
relevant derivatives to exist, rather than using the totalized derivative
operation without its physical regularity conditions.

The local Cartesian full-flow contract requires positive density and
viscosity, both momentum balances, and continuity. In particular,

```text
A_u = u_t + u*u_x + v*u_y
R_full = rho*A_u + p_x - k*(u_xx + u_yy)
R_ret  = rho*A_u + P_x - k*u_yy
R_ret  = R_full + k*u_xx + (P_x - p_x)
```

The final line is a checked algebraic identity between evaluated differential
operators, not an imported truncation conclusion. With `R_full = 0`,
`|u_xx| <= M`, and `|p_x - P_x| <= delta`, it gives
`|R_ret| <= |k|*M + delta`. If `k = epsilon^2*mu` and `mu >= 0`, the
viscous contribution becomes `epsilon^2*mu*M`.
`NonvacuousControlledReductionAt` additionally retains both full momentum
equations, exact continuity, and `k*u_yy != 0`. Its factory consumes those
primitive balances and bounds; it does not assume the desired residual bound.

Small pressure values and small pressure gradients are separate claims.
The explicit leading-coordinate normal-balance input is

```text
N = rho*(v_t + u*v_x + v*v_y) - k*(v_xx + v_yy)
N + p_y + rho*kappa*u^2 = 0
|rho*kappa*u^2| <= K, |N| <= epsilon*N0
    imply |p(y)-p(epsilon)| <= epsilon*(K + epsilon*N0).
```

Here `kappa` is signed curvature in that selected balance. The estimate
requires actual differentiability and the bounds along the whole transverse
interval. It is second order when `K = 0`, but may be first order for a
fixed nonzero curvature force. This input is not a derived general
curvilinear Navier-Stokes equation.

Streamwise matching instead requires a bound on the actual mixed derivative
`|partial_y partial_x p| <= B` along the interval and a separate edge
calibration `|p_x(epsilon)-P_x| <= delta_edge`. The mean-value estimate gives
`|p_x(y)-P_x| <= epsilon*B + delta_edge`, and therefore

```text
|R_ret| <= epsilon^2*mu*M + epsilon*B + delta_edge.
```

The bounds and edge calibration are explicit sufficient inputs. They are not
claimed to be rigorous uniform estimates established by either original
paper. A filter theorem transfers a vanishing actual discarded-term budget
to a vanishing equation residual. It makes no conclusion about convergence,
uniqueness, stability, or wall/outer matching of solutions.

Prandtl's actual steady fields embed into this API with zero time
derivatives. His printed momentum and continuity pair is equivalent to zero
retained residual and continuity on his selected patch. The established
source equation requires that patch to be nonempty and lie in `y >= 0`.
Blasius instead supplies actual unsteady fields, an inhabited spacetime
patch, and a selected-time identification with the earlier velocity and
pressure readouts. His main reduction calculation and established result
both retain the actual unsteady equations. The independently stated outer
Euler condition `rho*(U_t + U*U_x) + P_x = 0` derives his printed
outer-acceleration form. Dropping `u_t` requires an additional steady
specialization.

Five analytic diagnostics distinguish these commitments:

- An actual pressure-driven planar flow has `k = epsilon^2`,
  `u = y^2/epsilon^2`, `v = 0`, and `p = P = 2*x`; its retained normal
  diffusion is `k*u_yy = 2`.
- The profile `u = x^2/epsilon^2` has small viscosity but the discarded
  streamwise term is `2`. It is not asserted to solve the coupled equations.
- `p = epsilon*y*sin(x/epsilon^2)` differs uniformly from its edge value by
  at most `epsilon^2`, but the streamwise gradient mismatch at the wall is
  `1`. This pressure-only diagnostic is not an asserted full-flow solution.
- The harmonic potential flow `u = x^2-y^2`, `v = -2*x*y`,
  `p = -(x^2+y^2)^2/2` solves both full planar equations and continuity.
  With `k = epsilon^2` and the selected edge pressure, its retained residual
  at `x=0, y=epsilon` is the nonzero value `2*epsilon^2`.
- The unsteady no-slip flow `u = 1000*y^3 + 60*t*y`, `v=p=P=0`,
  `k=1/100` solves the full equations. Its time and viscous accelerations
  are both `6` at `y=1/10`, so the retained unsteady balance does not
  supply the steady balance.

These are local differential tests, not solutions of the complete physical
wall/far-field boundary problem. The separate external consumer constructs
its own `u = exp(-t)*sin(10*y)` flow and a curvature-pressure diagnostic,
checks actual derivatives, and invokes seven public API theorems without
importing these witnesses or the paper modules.

## Source realizations

- Prandtl 1904, original proceedings pp. 486-487, supplies the governing
  viscous equation, adherence, thin-layer scaling, pressure inheritance,
  systematic omission, and coupled reduced equations. Its adapter defines a
  source-native selected setup, applies the paper calculation, bridges only
  the common setup and outputs to the shared route, and realizes derivational
  reduction before constructing any output-led endpoint. Its typed source
  derivation requires the established regime split, short-wall-path scope,
  and systematic omission calculation.
- Blasius 1908, original pp. 4-5, explicitly begins from Prandtl's imported
  small-friction program and supplies its own order counting, wall and outer
  conditions, pressure inheritance, and coupled reduced equations. Its typed
  source derivation therefore requires the imported program and the new
  thin-layer order-counting calculation. It builds the shared applicable
  route without consuming its completed thin-layer result.

Both adapters independently realize the ordinary explanation and then invoke
the source-sensitive reduction and explanation theorems, so the common
equation endpoint cannot erase which source route was used.

Prandtl's streamline-curvature omission, marching interpretation, wall
singularities, separation, and suction experiment remain paper-local. In
particular, his p. 488 necessary separation condition is separately
formalized using the actual flow-oriented inequality
`u_outer * partial_x p > 0` and a higher-pressure downstream probe; it is
neither imposed on this shared thin-layer reduction nor promoted to a
sufficient or quantitatively evaluated separation criterion.
Blasius's retained curvature contribution, matched profiles, error bounds,
separation expansions, unsteady starts, and cylinder calculations also remain
paper-local.

## Independence and activity

Countermodels show that physical setup does not perform the reduction,
momentum reduction does not supply continuity or coupling, a vacuous
calculation implication does not make the route applicable, and technical
completion and theory/model/world grounding are independent. In particular,
grounding consumes the complete selected setup but does not consume or imply
any reduced-equation output. The derivational projection has two further
separation tests: a complete physical setup without equation reductions
realizes the selected full/reduced pair but supplies no micro support, while
both equation reductions without their coupling supply micro support but no
macro exhibition.
Correct reduction outputs, an ordinary derivational bridge, and an ordinary
structural explanation likewise do not reconstruct a missing source
derivation, its source-sensitive reduction, or its source-sensitive
explanatory role.

A nonvacuous stationary-wall witness satisfies both no-slip components and
recovers a nonzero outer velocity. Separate real-valued profiles retain
tangential matching and outer recovery while penetrating the wall; retain
both wall conditions while failing outer recovery; retain impermeability and
outer recovery while slipping tangentially; and satisfy all general matching
conditions at a genuinely moving wall. The three velocity conditions and
the stationary-wall specialization therefore cannot be recovered from their
names, from the reduced equations, or from one another.

The two clients also retain source-shaped countermodels for their
paper-local cautions. Prandtl keeps initial/boundary/final vorticity, the
displayed momentum and continuity derivative values, pressure rise and wall
shear, an actual shrinking suction family without uniform outer-velocity
convergence, observed streamline
features, numerical error, and removed-water fraction. Blasius keeps
friction and wall-velocity jump, reduced-equation values, inherited pressure
acceleration and wall shear, actual pressure-gradient/outer-flow direction,
actual near-wall/outer-flow velocity signs, flat-plate boundary data, near/far
matching and constant bounds, the omitted pressure term, wake extent,
convergence radii, two-friction thickness/drag comparisons, and flow-figure
error. A positive chart derivative can oppose the physical flow, and zero
wall shear alone need not reverse the near-wall velocity. These
countermodels make the invalid converses meaningful under renaming while
leaving separation, suction, similarity, matching, and wake physics outside
the shared reduction component.

The finite Boolean witness realizes the complete physical route with distinct
full and layer flows, full and reduced equations, and wall and scaled-normal
velocities. Fifteen data mutations and eleven relation mutations are checked
separately. Every mutation destroys the directly stated nonvacuous route, so
all 26 retained components affect route-used semantics rather than only exact
record identity.

## Source-Valued Physical Audit

`PhysicalBoundaryLayerSourceReadout` keeps source-specific fluid values and
qualification flags outside the reusable reduction model. Its Prandtl witness
retains viscosity `1/100`, layer thickness `1/10`, zero wall velocity,
positive outer velocity, a genuinely short admitted wall path, inherited
outer pressure, omitted streamline curvature, the printed
`rho (u partial_x u + v partial_y u) + partial_x p = k partial_y^2 u`
balance, and the independent `partial_x u + partial_y v = 0` condition.
Its source-specific separation branch begins with zero initial vorticity,
creates positive boundary and final vorticity, requires positive adverse
pressure and zero wall shear, and explicitly refuses to treat adverse pressure
as sufficient. A zero limiting layer thickness coexists with nonzero global
flow change in this algebraic source-readout fixture; those assignments do
not construct a velocity-field limit. The separate paper-local
`Prandtl1904/SingularLayerLimit.lean` now supplies actual full viscous fields
and distinguishes fixed-point, uniformly-away-from-wall, and global uniform
velocity convergence. Its parameter-dependent suction boundary is not the
original impermeable-wall separated wake, whose transfer remains an input.

Prandtl's suction branch requires a performed intervention and a positive
removed-fluid fraction, not merely an available intervention. The selected
cylinder has nonzero wall shear afterward, while the surrounding wall still
has zero shear. The original source therefore supports local suppression on
the cylinder, not elimination of separation throughout the apparatus.

Blasius's order-counting witness retains his explicit import of Prandtl's
program, its independent scaling calculation, viscosity `1/400`, thickness
`1/20`, lower-order normal velocity, omission of streamwise viscous diffusion,
and the nonzero normal-curvature term that Prandtl's selected planar
treatment omits. Its separate flat-plate branch retains zero pressure
gradient, wall conditions, the original far-field derivative `2`, the
printed `zeta zeta'' = -zeta'''` profile relation, and near-wall/far-field
series matching through the second derivative.

The matched drag branch retains the original `1.326 <= alpha <= 1.327` bound
and `alpha = 1.3266` witness, the positive-coordinate wall stress, the one-
face integral, the exact two-face doubling, and the separately rounded `1.327`
two-sided report. The reported drag is strictly greater than the exact
alpha-based value for the retained witness. A second viscosity witness keeps
the same reduced separation root but has different thickness and drag.

Blasius's selected `0.65` separation root and `11%-12%` offset remain tied to
the truncated first/third-order pressure expansion; quantitative wake
accuracy and convergence of every selected series remain false. A zero-
duration impulsive start and a finite-duration uniformly accelerated start
are retained as different branches. Scope contexts explicitly leave improved
separation and a rigorous uniform zero-viscosity limit open while refusing
global inviscid equivalence, sufficient adverse pressure, globally effective
suction, identical curvature treatment, an exact rounded coefficient,
universal body drag, exact separated wakes, universal convergence, a universal
separation offset, and viscosity-independent thickness or drag.
