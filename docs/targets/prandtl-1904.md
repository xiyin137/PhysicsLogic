# Prandtl 1904 Boundary-Layer Target

## Actual wall-force realization

The p. 487 flat-plate route uses `u(x,y)=f(y/sqrt(x))` with the same
positive dynamic viscosity, density, and free-stream speed as its physical
fields. An explicit numerical/analytic input supplies their selected-flow
representation, reduced momentum and continuity equations, outer matching,
wall regularity, no penetration, and positive actual wall slope. The force
itself is not supplied as an input.

The shared component derives `tau(x)=k*f'(0)/sqrt(x)` and
`D_one=2*b*k*f'(0)*sqrt(L)`. Two identically loaded faces have twice this
force; identifying an arbitrary total load with that doubling is not licensed.
The original prints `1,1...`, not an exact 1.1 or a stated accuracy interval.
No precision or equality to the actual computed force is invented for that
incomplete numerical report.

The actual sensitivity control is
`f_e(y)=1-exp(-y)+e*sin(y/e^2)*exp(-y)`, with baseline `f_0=1-exp(-y)`.
At `k=3`, width 2, length 5, uniform velocity error is at most `e` for
`e>0`, but the actual one-face force difference is `30/e`. Both profiles
have wall adherence, outer recovery, continuity, and nonzero finite drag.
These are incompressible snapshots, not asserted steady Prandtl solutions.

## Primary source

Formalize the logic of Ludwig Prandtl's original 1904 paper, "Ueber
Fluessigkeitsbewegung bei sehr kleiner Reibung," from the original German
proceedings pages 484-491. The official NACA translation is a reading aid and
supplies a legible copy of the separately bound photographic plate.

## Paper-local target

The active Lean formalization must distinguish and connect these routes:

1. **Small-viscosity regime and failed globalization** (pp. 484-485): retain
   the incompressible viscous equations, the inertia-dominated technological
   regime, the local reason for neglecting viscosity, the observed failure of
   the globally inviscid sphere solution, and the claim that arbitrarily small
   viscosity can disturb that initial motion.
2. **Vorticity and cumulative effects** (pp. 485-486): retain boundary-origin
   vorticity, accumulation in periodic or cyclic motion, and the imported
   closed-streamline calculation. Do not identify irrotational admissibility
   with dynamically preserved irrotational flow. This general branch forks
   from the small-viscosity regime result; it is not a hidden premise of the
   wall-layer reduction.
3. **Boundary-layer reduction** (pp. 486-487): retain agreement of both fluid
   velocity components with the possibly moving solid wall and recovery of
   the selected outer tangential velocity, the thin transition layer only
   within Prandtl's not-too-long path-along-the-wall scope, the
   second-order/first-order scaling, outer-pressure inheritance,
   systematic omissions, the reduced equations, initial-section data, and
   wall singularities. The displayed steady planar pair is retained at value
   level as
   `rho (u partial_x u + v partial_y u) + partial_x p = k partial_y^2 u`
   and `partial_x u + partial_y v = 0`, with actual real derivatives,
   regularity, positive density and viscosity coefficient, and selected
   velocity/pressure fields tied to the layer flow and value-level wall and
   outer-flow matching. The mathematical
   reduction remains an explicit implication-shaped calculation hypothesis;
   the established reduction consumes the regime split, this separate
   surface-path scope, and that contract, not the logically separate
   cyclic-vorticity result.
4. **Flat-plate calculation** (p. 487 and Fig. 1): retain the similarity
   reduction and numerical report, bind the actual profile to the selected
   physical fields, and derive wall traction and its integral under explicit
   profile-calculation inputs. Do not claim the original numerical profile
   or its accuracy has been proved.
5. **Separation and the singular limit** (pp. 487-489 and Figs. 2-8): retain
   externally selected separation, shed vorticity and global flow change, the
   viscosity-dependent layer thickness with retained flow figure, and
   adverse pressure rise as an actual necessary condition. The pressure
   profile is differentiable at the selected separation coordinate,
   `u_outer * partial_x p > 0`, and a positive-time probe traveling along
   `u_outer` reaches an actually higher pressure. Necessity is the implication
   from separation to this flow-directed condition, not an opaque label or
   an assertion that `partial_x p > 0` in an arbitrarily oriented chart.
   A reversed-flow countermodel keeps that distinction inhabited. The required
   quantitative pressure threshold remains deferred, the condition is not
   promoted to sufficiency, and the kinetic-energy account remains only
   Prandtl's plausible interpretation. This is where the wall-reduction and
   general-vorticity branches explicitly rejoin.
6. **Coupled descriptions** (p. 489): retain the mutually dependent free-fluid
   and transition-layer descriptions. The free flow supplies pressure to the
   layer; the layer alters the free flow through emitted vorticity.
7. **Qualitative visualization** (pp. 489-491, Figs. 3-10, photographs 1-10):
   retain obstacle, curved-channel, and cylinder observations while preserving
   the author's explicit disclaimer of quantitative accuracy for the drawn
   streamlines.
8. **Suction intervention** (p. 491, photographs 11-12): retain the targeted
   interception of one cylinder boundary layer, the very small removed-water
   fraction, suppression of separation on that side, and relocation of
   separation to the widening outer-wall channel. Retain the intervention as
   actually performed rather than merely available. Any causal or mechanistic
   conclusion must consume explicit performance, intervention-control, and
   mediation premises. This route is independent of the earlier qualitative
   visualization route; the two records join only in the qualified completion.
9. **Qualified completion**: combine the routes without claiming a modern
   convergence theorem, a sufficient adverse-pressure criterion, a computed
   separation threshold, quantitative accuracy for the sketches, universal
   turbulence theory, or a globally valid inviscid approximation.

## Shared-layer exercise

The paper should exercise existing neutral semantics where the source warrants
them:

- `Paradigm.ScaleAndRegime.ValidityContext` for bulk versus wall-layer
  validity;
- `Paradigm.Idealization.TranslatedDeidealizationContext` for the selected
  retained flow figure, with source and target both explicitly in the
  separation regime, not for total-description equivalence;
- `Paradigm.Causality.PerformedInterventionContext` and
  `Paradigm.ExplanationModes.CausalExplanationContext` for the suction route;
- `Philosophy.Evidence.ModelExclusionContext` for model discrimination and
  explicit exclusion by the visual and intervention records;
- `Philosophy.EpistemicStatus` for established qualitative conclusions and
  explicitly deferred quantitative claims;
- `Philosophy.TheoryModel.TheoryModelContext` for model/theory/world transfer.

No new shared technical boundary-layer framework is permitted from this first
client. Boundary-layer equations, wall adherence, adverse pressure, drag,
separation, and vortex-sheet production remain paper-local unless a second
independent primary paper repeats the same logical contract.

Blasius 1908 now supplies that independent repetition. The earned shared
component additionally projects Prandtl's established thin-layer setup,
explicit momentum and continuity reductions, and coupled equations to
`DirectBoundaryLayerDerivationalReductionAt`. This is only a scoped derivation
of the selected reduced equations. The not-too-long surface-path qualifier,
Prandtl's coordinate-level displayed p. 487 formula, separation route, suction
mechanism, singular-limit interpretation, and any uniform approximation claim
remain paper-local.

The paper's actual completed reduction also realizes
`VelocityMatchedBoundaryLayerReductionAt`: wall tangential matching, wall
normal matching, and outer tangential recovery are separate real-valued
propositions. The source permits a moving wall, so no stationary-wall
condition is imposed. Independent physical witnesses distinguish tangential
wall adherence from impermeability, both wall conditions from outer-flow
recovery, and general wall matching from a stationary surface.

The raw regime split, short-surface-path scope, and systematic-omission
calculation also realize `DirectSourceBoundaryLayerDerivationalReductionAt`
with Prandtl's typed thin-wall-layer derivation. This source-sensitive theorem
does not consume the ordinary reduction, structural explanation, or any
completed paper/shared endpoint. It therefore preserves the difference from
Blasius's later imported-program order counting even when the reduced equations
agree.

The same raw route separately realizes
`DirectStructuralCoupledBoundaryLayerReductionExplanationAt` without a source
token. Prandtl's typed derivation then refines it to
`DirectSourceStructuralCoupledBoundaryLayerReductionExplanationAt`; forgetting
that provenance recovers the ordinary explanation, while the converse is
blocked by the shared finite countermodel.

## Required countermodels

The active file must check at least these failures:

- small viscosity does not imply globally negligible viscous effects;
- an inviscid equation solution need not be the zero-viscosity limit selected
  by viscous evolution;
- irrotational admissibility does not imply dynamically preserved
  irrotationality;
- wall adherence and thinness do not perform the reduced-equation calculation;
- abstract momentum and continuity reduction outputs do not supply the
  displayed steady planar equation pair;
- small viscosity and wall adherence do not supply Prandtl's short
  surface-path scope;
- an adverse pressure rise is necessary but need not be sufficient for
  separation;
- an actual shrinking viscous layer can recover the outer velocity at each
  fixed positive distance, without uniform recovery on the positive half-line;
  the source's stronger separated-flow-pattern claim remains independent;
- transfer of one selected flow pattern does not identify the complete
  idealized and viscous descriptions;
- a qualitative streamline sketch is not a quantitative prediction;
- an established qualitative visualization does not establish that the suction
  intervention was performed;
- an observed association without controlled intervention does not establish
  the boundary layer's causal role;
- availability of the suction intervention does not establish that it was
  performed;
- suppressing cylinder separation does not establish absence of separation
  elsewhere;
- a completed paper-local model does not transfer to theory or world without
  explicit grounding.

## Acceptance checks

- The original pp. 486-487 order counting is distinguished from sufficient
  quantitative residual controls. The selected steady field patch is
  inhabited and contained in the physical half-plane, rather than silently
  making the source PDE a global assertion.
- The displayed momentum and continuity pair is equivalent to the evaluated
  shared retained operators on that same patch. The steady embedding derives
  zero time derivatives from the actual fields.
- Exact full-flow balance, a streamwise second-derivative bound, and separate
  pressure-gradient matching bound the discarded-term residual. Positive
  viscosity and nonzero retained normal diffusion remain explicit.
- The planar normal-balance estimate gives second-order pressure-value
  variation only with the stated regularity and uniform transverse controls.
  Mixed-derivative and edge-gradient inputs are separate requirements.
- Actual analytic fidelity controls reject small-viscosity-only omission,
  inference of gradient matching from small pressure values, and promotion of
  a controlled full-flow residual to an exact reduced equation.
- Every route terminates in a substantive Lean theorem.
- Every source-map atom has proposition-valued semantics.
- Every declared route has a checked semantic realization theorem.
- One dependency-aware route helper covers roots and descendants, and
  `all_routes_are_semantically_realizable` assembles all nine routes from raw
  paper-local regime, reduction, separation, visualization, suction, and
  epistemic-scope inputs; the exhaustive theorem assumes no completed route
  certificate.
- The source map checks that the suction route has no qualitative-visualization
  dependency and that its result consumes observation, mediation, and the
  explanation bridge directly.
- The source map checks that the boundary-layer reduction forks directly from
  the regime split, that general vorticity rejoins only at separation, and
  that downstream routes consume certified predecessor outputs.
- The source map separately checks that the root small-viscosity setup is
  premise-free and that every nonempty result step has its exact selected
  premise list.
- Implication-shaped calculations, interpretations, evidence assessments, and
  scope assessments are introduced as independent hypotheses; only established
  outputs consume their selected antecedents together with those contracts,
  recovered from `ClaimsHold`. Route certificates establish predecessor
  availability only.
- Coverage policy rejects certificate-output extraction, output-membership
  helper lemmas, premise-ignoring step helpers, and ignored premise maps.
- Calculations, numerical steps, physical principles, interpretations, and
  open obligations remain explicit theorem parameters or named propositions.
- The p. 486 not-too-long surface-path qualification remains visible in the
  paper-local boundary-layer result and is not promoted into the shared
  two-paper reduction contract.
- The p. 487 steady planar momentum and continuity formulas remain visible in
  the established paper-local reduction, with derivative regularity and
  positive physical coefficients. The original shared adapter exports the
  repeated abstract reduction contract; the additional actual-field adapter
  retains the evaluated operators and finite-error semantics separately.
- The p. 487 equation pair is also a separate source-map output. Coverage
  reconstructs it from the checked boundary-layer reduction, and the existing
  finite countermodel shows that abstract reduced-equation names do not supply
  the displayed coordinate-level formula.
- The paper-local countermodels retain physical values rather than truth-value
  tokens: zero initial vorticity with a nonzero boundary flux yields nonzero
  final vorticity; an adhering thin layer with positive density and viscosity
  can still falsify the displayed momentum and continuity equalities; a
  positive adverse-pressure rise can retain nonzero wall shear; an actual
  full-balance suction family retains a nonzero velocity defect at a point
  moving inward with its vanishing thickness; and an inhabited
  streamline record can fail a numerical-error bound or coexist with zero
  removed-water fraction. These witnesses separately protect dynamical
  preservation, reduction, separation sufficiency, the singular limit,
  quantitative accuracy, and performed suction.
- The checked shared friction-contrast witness retains friction `1/100`,
  layer thickness `1/10`, wall jump `1`, outer second derivative `1`, outer
  effect `1/100`, wall effect `1`, tolerance `1/100`, and global-flow
  difference `1`; it satisfies `delta^2 = friction`, both viscous scaling
  relations, outer negligibility, and wall significance. The remaining
  paper-local witnesses retain zero inviscid residual with unit wall slip and
  limiting-flow difference, zero abstract momentum/continuity residuals with
  a false displayed equation pair, viscosity `1/100` and zero wall velocity
  on surface length `2` beyond maximum `1`, equal pattern values with unequal
  drag/vorticity, and suction fraction `1/10` with nonzero cylinder shear but
  zero outer-wall shear. No region, flow-description, reduction, path, or
  boundary enum truth table replaces these value-bearing distinctions.

## Actual Singular-Layer Diagnostic

`SingularLayerLimit.lean` replaces the former independently assigned zero
thickness and unit flow difference. In nondimensional variables the family
has density 1, viscosity `epsilon^2`, tangential velocity
`U*(1-exp(-y/epsilon))`, normal velocity `-epsilon`, and zero pressure.
Lean checks genuine derivatives, both full steady momentum balances,
continuity, bounded positive-speed profiles, and tangential wall adherence.
Viscosity and wall shear tend to zero, while the inner viscous acceleration
at `y=epsilon` is `-U*exp(-1)`. Outer-velocity convergence is uniform a fixed
positive distance away from the wall but fails even on the open half-line.

This is a permeable suction diagnostic with normal boundary data varying
with epsilon, not Prandtl's impermeable flat plate, a fixed-data inviscid-limit
theorem, or a construction of his separated wake. The main source route and
its explicit flow-pattern transfer input are unchanged. An independent
nonunit-speed, half-thickness client writes its own physical fields and
checks the same public deductions without production countermodel witnesses.
- No desired conclusion is stored as a proof field or projected from a
  proof-carrying registry.
- Original pages anchor both substantive claims and inference steps.
- The shared model uses the full viscous equation and full flow in a
  proposition-valued governing relation, and the established Prandtl route
  realizes all eleven shared physical relations nonvacuously.
- The paper adapter exposes the eight source-native setup relations, checks
  their bridge to the shared setup, and constructs the shared established
  endpoint directly; grounding requires that setup and no reduction output.
- The raw pp. 486-487 inputs realize source-sensitive derivational reduction
  without recovering provenance from the common coupled-equation endpoint.
- The same raw inputs realize ordinary structural explanation and a distinct
  source-sensitive refinement with the typed thin-wall-layer derivation.
- The finite shared audit directly detects route-semantic changes to all
  fifteen selected data and eleven relation families.
- `scripts/check_sources.py`, `scripts/check_policy.py`, `lake build
  PhysicsLogic`, and `lake env lean scripts/CheckFormalLogic.lean` pass.
