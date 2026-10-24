# Blasius 1908 Boundary-Layer Target

## Derived similarity reduction

Original pp. 7-8 now have a deductive route from the selected physical
similarity fields to the printed profile problem. `SimilarityReductionCalculation`
supplies only field/profile identification, positive density, dynamic viscosity
and outer speed, one-sided profile regularity, the reduced momentum equation,
stationary wall adherence, and outer matching. It does not supply the finished
ODE, stream-function identities, continuity, or field regularity.

The exact residual is
`R_ret = -rho*U^2/(8*x) * (zeta*zeta'' + zeta''')` for `x,y > 0`.
Its vanishing is equivalent to the original interior ODE. The equation extends
to the wall using the actual one-sided derivative limit. Physical wall values
are equivalent to `zeta(0)=zeta'(0)=0`, and `u(infinity)=U` is equivalent
to `zeta'(infinity)=2`, with the same positive parameters.

Selection of this ansatz remains explicit. A stationary linear shear family
is closed under the source scaling and satisfies local full/reduced equations
and wall adherence, but a selected nonzero shear is not self-similar. That
control fails constant outer matching and is not a counterexample to uniqueness
of the full Blasius problem. The exponential trial profiles now also reject
the actual interior momentum equation. A distinct nonunit trial retains
`rho=3`, `k=2`, `U=6`, actual wall/outer matching, regularity and continuity,
but has strictly negative momentum residual at `(x,y)=(1,4/3)`.

An independent shared-library client constructs the different steady suction
layer `rho=5`, `k=3`, `u=7*(1-exp(-2*y))`, `v=-6/5`. It satisfies both full
momentum equations and the exact reduced equation, but fails impermeability
and source self-similarity despite tangential no-slip and constant outer
matching. No mathematical existence, uniqueness, numerical constant, or
full-to-reduced solution-convergence theorem is inferred from these controls.

## Actual flat-plate force

Original pp. 7-8 fix `xi=sqrt(rho*U/k)*y/(2*sqrt(x))`,
`psi=sqrt(k*U/rho)*sqrt(x)*zeta(xi)`, `u=U*zeta'(xi)/2`, and the
corresponding normal velocity. Those are computed fields, not freely assigned
readouts. The similarity route derives the stream-function identities and
continuity, while its physical momentum equation and far-field matching
remain inputs for the selected solution.

The p. 15 input contains positive physical parameters, the source-claimed
`1.326 <= alpha <= 1.327`, calibration `alpha=zeta''(0)`, and the printed
rounded two-face report. Wall stress and one-face force are definitions from
the actual field and are then derived as
`tau=(alpha/4)*sqrt(k*rho*U^3)/sqrt(x)` and
`D_one=(alpha/2)*b*sqrt(k*rho*L*U^3)`. Here `k` is dynamic viscosity.
The leading-edge singularity is integrable, and doubling is restricted to
two identically loaded faces. The comparison with the printed 1.327 report
is conditional on the numerical bracket; Lean does not certify that bracket
or the simultaneous realizability of all original calculation inputs.

Constructed exponential profiles have actual no-slip and far-field
normalization, incompressible similarity velocities, and positive finite
drag, but deliberately fail the profile ODE. Four new boundaries distinguish
these conditions from an ODE solution, a reported coefficient from an
independently chosen wall slope, rounded force from exact force, and
integrability from bounded stress. They are diagnostic controls, not numerical
solutions attributed to Blasius.

## Reported separation accuracy

The signed printed pp. 34-35 values are `C_early=-2.34` and
`C_corr=-2.08` for `t^2 w'(x)`. The comparison namespace treats these
as rounded reports, not exact roots. Their difference is `0.26`; relative
to the corrected and earlier magnitudes it is respectively `1/8` and
`1/9`. Thus the prose appraisal of about ten percent is not a strict
`<= 1/10` bound against the corrected result, much less the exact flow.
For a common negative gradient, the squared-time ratio is `9/8`, not
the time ratio. A separate corrected-to-target control is required before
the shared composition theorem gives total squared-time error
`(0.26+e)/|w'(x)|`. The paper's symmetry, start, and thin-layer scope
remain in their existing source routes.

## Primary source

Formalize the logic of Heinrich Blasius's original *Grenzschichten in
Fluessigkeiten mit kleiner Reibung*, printed as his 1907 Goettingen
dissertation and published in *Zeitschrift fuer Mathematik und Physik* 56
(1908), pp. 1-37. The 1950 NACA translation is a reading aid. Original printed
pages anchor every substantive claim and inference step.

## Paper-local target

The active Lean formalization must distinguish and connect these routes:

1. **Problem and inherited small-friction regime** (pp. 1-2): retain the
   potential-theory failures to satisfy adherence, generate boundary
   vorticity, or explain observed separation; separately retain Helmholtz's
   nonanalytic joining of jet and still-water potential flows, its
   zero-pressure boundary assumption, the nonzero and variable physical
   boundary pressure, and its own adherence/vorticity failure; then retain the
   imported Prandtl reduced-equation program and the claim that arbitrarily
   small friction does not restore the complete potential flow after
   separation.
2. **Thin-layer reduction** (pp. 2-4): retain two-dimensional scope, the
   tangential and normal scalings, the friction-thickness relation, omitted
   streamwise diffusion, the retained curvature contribution to normal
   momentum, negligible transverse pressure variation, outer-pressure
   inheritance, the reduced momentum and continuity equations, and the
   printed p. 4 general boundary conditions `u(x,0)=0`, `v(x,0)=0`, and
   `u(x,infinity)=U(x)`. Both no-slip components and the outer-velocity
   limit must have value-level semantics tied to the selected layer and
   outer profiles. The differential reduction remains an
   explicit implication-shaped calculation hypothesis; the established
   reduction consumes the inherited program together with that contract.
3. **Qualitative separation mechanism and limitation** (pp. 4-6): retain the
   common pressure acceleration across the layer, an actual differentiable
   pressure increase in the direction of the selected outer flow, earlier
   wall-flow reversal represented by opposite-sign near-wall and outer
   velocities, the printed one-sided wall-normal derivative condition
   `du/dy = 0` at `y = 0`, and the non-ad-hoc contrast with Helmholtz jets.
   Also retain Blasius's warning that displacement and wake feedback make the
   prescribed potential pressure quantitatively insufficient, requiring
   measured pressure data.
4. **Steady flat-plate calculation** (pp. 6-15): retain zero pressure gradient
   and the expectation of no separation, mechanical similarity, reduction to
   the printed third-order profile equation
   `zeta zeta'' = -zeta'''` on the nonnegative similarity coordinate, the
   wall conditions `zeta(0) = zeta'(0) = 0`, the far-field condition
   `zeta'(infinity) = 2`, matched power and asymptotic expansions, explicit
   upper/lower error control, the bounded numerical constant, and the
   resulting two-sided plate-drag law.
   The plate geometry and pressure conditions are a local setup; the
   previously certified thin-layer reduction is a separate explicit input to
   the similarity route. Series algebra, matching, and numerical evaluation
   remain named inputs; the p. 15 wall-stress, one-face integral, coefficient
   bracket, and rounded two-sided drag output remain visible as a separate
   real-valued formula readout.
5. **Steady body-separation calculation** (pp. 15-21): retain the local outer
   velocity expansion, truncation to its first and third powers, separate
   coefficient calculations, zero-wall-shear criterion, the dimensionless
   separation point and its position after the pressure minimum, and the
   stated uncertainty in both the truncation and departure-angle calculation.
6. **Impulsive-start calculation** (pp. 22-27): retain initial potential flow,
   diffusion-dominated first response, convective correction, the small-time
   expansion, its separation-time condition for arbitrary cross section, and
   the restriction of the thin-layer equations to the onset rather than the
   developed separated region.
7. **Uniform-acceleration calculation** (pp. 28-34): retain the physical
   objection to impulsive starting, the constant-acceleration replacement,
   the first two pressure terms, the next separation coefficient computed by
   a Green-function calculation, the corrected zero of the separation
   equation, and the paper's roughly ten-percent appraisal of the lower-order
   approximation.
8. **Circular-cylinder applications** (pp. 35-37): keep steady, impulsive,
   and accelerated cases distinct. Retain only the paper's qualified steady
   separation estimate; its onset times and travel distances; the stated
   small-friction parameter independence; the accelerated-cylinder pressure
   and friction resistance decomposition; and the reduced-variable flow
   picture.
9. **Qualified completion**: combine the routes without asserting a rigorous
   Navier-Stokes limit, convergence of every series, quantitative accuracy of
   the cylinder separation angle, validity past initial separation, measured
   pressure data that the paper does not supply, turbulent-wake dynamics, or
   a modern exact value for the Blasius constant.

## Shared-layer exercise

Blasius explicitly repeats and uses Prandtl's small-friction boundary-layer
reduction. Compare the exact paper-local contracts. Extract only the narrow
technical relation that both papers independently realize, with exact
paper-local adapters and mutation tests. Differences must remain visible:
Blasius retains a curvature contribution in normal momentum, develops much
more detailed series calculations, and gives separate steady and unsteady
separation programs. Do not create a generic fluid-mechanics ontology or
move the Blasius profile, separation coefficients, or cylinder calculations
into the shared layer.

Together with Prandtl 1904, the established thin-layer result now realizes
`DirectBoundaryLayerDerivationalReductionAt`: the complete physical setup
realizes the selected full/reduced descriptions, both explicit equation
reductions supply micro support, and coupling on the layer flow supplies macro
exhibition. The adapter does not export Blasius's profile error bounds,
flat-plate similarity, drag, separation coefficients, unsteady starts, or a
rigorous singular-limit claim.

The same checked general reduction now also realizes
`StationaryWallVelocityMatchedBoundaryLayerReductionAt`. Its dedicated
projection exposes zero tangential wall velocity, zero normal wall velocity,
and recovery of the selected outer tangential velocity without appealing to
the later flat-plate similarity equation. Independent physical witnesses
distinguish tangential no-slip from wall impermeability, stationary wall
matching from outer-flow recovery, and impermeability plus outer matching
from tangential no-slip.

The imported small-friction program and Blasius's explicit order-counting
calculation also realize `DirectSourceBoundaryLayerDerivationalReductionAt`
with the typed imported-program derivation. This source-sensitive theorem does
not consume the ordinary reduction, structural explanation, or any completed
paper/shared endpoint. It therefore preserves the difference from Prandtl's
shorter original omission route even when the reduced equations agree.

The same raw route separately realizes
`DirectStructuralCoupledBoundaryLayerReductionExplanationAt` without a source
token. Blasius's typed imported-program derivation then refines it to
`DirectSourceStructuralCoupledBoundaryLayerReductionExplanationAt`; forgetting
that provenance recovers the ordinary explanation, while the converse is
blocked by the shared finite countermodel.

The flat-plate route separately exercises the paradigm-level
`EffectiveTheory.TruncationAssessmentContext`. Its matched power and
asymptotic expansions constitute the selected calculation, and the explicit
upper/lower profile bounds establish remainder control. This earns
`ControlledAt` for that one flat-plate profile truncation without creating a
shared fluid technical framework. The accelerated-start ten-percent
comparison is not used as remainder control: it computes one correction and
only appraises the quality of the lower-order approximation. Its separate
`AcceleratedApproximationAssessment` is meaningful only when the selected
separation-time sector contains a corrected-description target prediction;
an empty sector no longer satisfies the shared controlled-approximation
contract.

The flat-plate similarity branch now also keeps the original p. 8
boundary-value problem paper-local. `PrintedFlatPlateBoundaryValueProblemFormulaAt`
ties a real-valued dimensionless profile to the selected profile object,
uses regular within-domain derivatives on the nonnegative similarity domain
so the wall slope is one-sided, retains `zeta zeta'' = -zeta'''`, and
represents the condition at infinity as a far-field limit. It is exposed from
the checked similarity result rather than substituted for the separate
matching and drag calculations.

The flat-plate drag branch now separately keeps original p. 15 literal
content. `FlatPlateDragFormulaReadout` stores the selected profile constant,
viscosity, density, free-stream speed, plate width and length, local wall
stress, one-face drag, and reported two-sided drag. Its source formula retains
`1.326 <= alpha <= 1.327`, the positive-coordinate wall-stress law
`X_y(x) = (alpha / 4) sqrt(k rho ubar^3) / sqrt(x)`, the one-face integral
`(alpha / 2) b sqrt(k rho l ubar^3)`, and the printed rounded two-face law
`1.327 b sqrt(k rho l ubar^3)`. A checked theorem doubles the one-face
integral to the exact alpha-based two-face expression, and another uses the
coefficient bracket to prove that the rounded reported value bounds it. The
source map exposes this formula before the established drag result consumes
it; a finite countermodel blocks a named drag calculation from manufacturing
the formulas.

## Required countermodels

- a small friction coefficient does not make friction globally irrelevant;
- potential-theory adherence and vorticity failures do not supply the distinct
  Helmholtz pressure-boundary objection;
- wall adherence and layer thinness do not perform the reduced-equation
  calculation;
- outer-pressure inheritance does not calculate a separation point;
- a positive pressure derivative in an arbitrary coordinate chart need not
  represent pressure rise in the actual direction of the outer flow;
- a zero wall-normal velocity derivative does not by itself supply an actual
  reversed near-wall velocity;
- zero pressure gradient does not by itself supply the flat-plate profile;
- a named flat-plate similarity result does not by itself supply the printed
  profile equation and three boundary conditions;
- a similarity reduction does not supply the matched numerical constant;
- a truncated local pressure expansion need not be quantitatively exact;
- zero wall shear is an onset criterion, not a model of the developed wake;
- impulsive and uniformly accelerated starts are not interchangeable;
- a corrected separation zero does not prove every series converges;
- parameter-independent reduced onset does not imply parameter-independent
  boundary-layer thickness or resistance;
- a calculated streamline picture need not be a quantitatively accurate
  separated-flow prediction;
- technical completion does not transfer to theory or world without explicit
  grounding.

## Printed-Formula Domain Audit

The drag countermodel retains positive profile, fluid, and plate scales, and
the similarity countermodel retains a nonzero far-field slope, while
withholding the printed drag and boundary-value formulas. No constant
named-output predicate replaces these distinctions.

## Acceptance checks

- Original pp. 4-5 retain an unsteady tangential equation, continuity, and
  outer Euler acceleration. Both the general reduction calculation and its
  established result now include these actual derivatives on an inhabited
  physical spacetime patch.
- The selected-time slice uses the same density, viscosity, layer velocities,
  and outer profiles as the earlier source readouts. The unsteady result is
  not identified with the later steady or flat-plate specializations.
- Positive viscosity and actual full planar balances can yield a controlled
  but nonzero reduced residual. Streamwise second derivatives, transverse
  mixed derivatives of pressure, and edge-pressure calibration are distinct
  sufficient inputs, not consequences of a small coefficient alone.
- The retained normal curvature force is quadratic in tangential velocity.
  Its explicit leading-coordinate balance gives a potentially first-order
  pressure-value variation; the planar second-order estimate cannot be
  substituted without the extra curvature restriction.
- Inhabited analytic fidelity controls reject omission based on viscosity
  alone, pressure-value-to-gradient inference, controlled-to-exact reduction,
  and unsteady-to-steady specialization without a steady input. They do not
  establish a full singular limit or a complete wall/far-field solution.
- Every route terminates in a substantive Lean theorem.
- Every source-map atom has proposition-valued semantics.
- Every declared route has a checked semantic realization theorem.
- Local setups, implication-shaped calculations, assessments, and open scopes
  remain independent hypotheses, while downstream established results consume
  checked predecessor outputs from `ClaimsHold` together with those contracts
  explicitly. Route certificates establish ancestor availability only and are
  not mined for semantic witnesses.
- Imported physics, reductions, series manipulations, numerical evaluations,
  approximations, interpretations, and open obligations are named theorem
  parameters or propositions.
- Potential theory and Helmholtz jets remain distinct selected description roles;
  Helmholtz's nonanalytic zero-pressure construction and the physical nonzero,
  variable boundary pressure remain visible before the small-friction program
  is imported.
- No conclusion is stored as a proof field or projected from a source wrapper.
- Original pages anchor substantive claims and inference steps.
- The shared technical extraction, if earned, is paper-free and has exact
  adapters from both Prandtl and Blasius.
- The shared model uses the full viscous momentum equation and full flow in a
  proposition-valued governing relation, and the established Blasius route
  realizes all eleven shared physical relations nonvacuously.
- The paper adapter exposes the eight source-native setup relations, checks
  their bridge to the shared setup, and constructs the shared established
  endpoint directly; grounding requires that setup and no reduction output.
- The raw pp. 4-5 inputs realize source-sensitive derivational reduction
  without recovering provenance from the common coupled-equation endpoint.
- The same raw inputs realize ordinary structural explanation and a distinct
  source-sensitive refinement with the typed imported-program derivation.
- The finite shared audit directly detects route-semantic changes to all
  fifteen selected data and eleven relation families.
- The flat-plate matched-profile result realizes the shared controlled-
  truncation proposition from its explicit error bound, while the
  accelerated-start appraisal is not promoted to omitted-remainder control.
- The established flat-plate similarity result retains the real-valued
  printed p. 8 boundary-value problem, and the source route exposes it from
  that result rather than accepting a name-only equation predicate.
- The established flat-plate drag result retains the original p. 15
  coefficient bracket, wall-stress law, one-face integral, and rounded
  two-sided drag formula; the source route exposes this formula from the
  similarity, matching, and drag-calculation premises before the final drag
  result consumes it.
- The paper-local countermodels retain physical values rather than truth-value
  tokens: small positive friction and a nonzero wall-velocity jump can retain
  a global flow change; an adhering thin layer can falsify both reduced
  equations; equal outer/layer pressure acceleration can retain nonzero wall
  shear; a positive coordinate pressure gradient can oppose a negative outer
  velocity; zero wall shear can coexist with forward near-wall flow; and zero
  pressure gradient need not satisfy the printed flat-plate boundary-value
  problem. A valid similarity boundary problem can still fail
  second-derivative matching and the constant bound; an explicit omitted
  quintic pressure term breaks quantitative exactness; zero wall shear need
  not produce a developed wake; a corrected separation zero can lie outside
  one selected convergence radius; equal reduced onset at two friction values
  can coexist with unequal thickness and drag; and an inhabited flow figure
  can fail its numerical-error bound.
- The checked shared friction-contrast witness retains friction `1/400`,
  layer thickness `1/20`, wall jump `2`, outer second derivative `1`, outer
  effect `1/400`, wall effect `2`, tolerance `1/200`, and global-flow
  difference `2`; it satisfies `delta^2 = friction`, both viscous scaling
  relations, outer negligibility, and wall significance. The introduction
  witness retains potential/physical wall velocities `1,0`, potential/observed
  boundary vorticities `0,1`, and equal Helmholtz/physical boundary pressures
  `0,0`, so the potential failures do not manufacture the separate
  pressure-boundary objection. The start witnesses retain a unit speed jump
  in zero duration and, separately, unit acceleration over unit duration to
  unit speed. No introduction or start-protocol enum truth table replaces
  these value-bearing distinctions.
- `all_routes_are_semantically_realizable` and
  `route_semantic_realization_is_exhaustive` construct all ten routes from
  twenty-two raw paper-local inputs rather than accepting completed route
  certificates.
- All repository completion checks pass.
