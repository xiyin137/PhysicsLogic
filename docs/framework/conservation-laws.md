# Balance Equations and Conservation

`PhysicsLogic/Framework/Conservation.lean` is shared technical infrastructure
extracted from two independent primary-paper reconstructions:

- Noether 1918 interprets the on-shell multidimensional equations
  `Div B = 0` as conservation laws.
- Einstein 1916 obtains a covariant matter balance equation and recovers
  ordinary matter energy-momentum conservation only where the gravitational
  exchange channel is absent.

## Coordinate Currents

`CoordinateCurrent` now supplies one actual coordinate-derivative and divergence
API for both papers, alongside the interpretation contexts below. A current
is a function of the coordinate point; `SourceBalanceOn` requires diagonal
differentiability and equates its divergence to the source at that same point.
`LocalBalanceOn` is the zero-source case. `NonvacuousLocalBalance` additionally
requires positive dimension and a nonempty domain.

Checked rules subtract regular currents, specialize a vanishing source,
cancel a nonzero scalar coefficient, and restrict a law to an inhabited
subdomain. Four controls show that local balance need not imply pointwise
constancy, nonzero sources cannot be discarded, zero coupling cannot be
cancelled, and empty domains do not establish nonvacuity.

The two paper helpers export the common operations under their existing
names. Noether retains corrected variations and `B = A - f delta x`; Einstein
retains the metric identity, the nonzero gravitational coupling, and the
ordinary coordinate matter-plus-gravity complex. Their positive-result
component witnesses derive shared nonvacuous balance from these distinct
inputs, without assuming the shared endpoint. Neither asserts a tensor
transformation law or boundary-independent charge conservation.

The source-only external consumer constructs density `1+(x-2t)^2` and flux
twice that density. It checks the continuity equation and positivity, retains
time-varying density at a fixed location, and restricts the law to future
times. Adding `t` to the density gives a positive profile with unit production,
which the shared API distinguishes from conservation. Subtracting a constant
background uses the shared regularity and divergence rules. Its elaborated
audit requires six actual public-API proof uses and forbids paper or
production-countermodel dependencies.

## Interpretation Contexts

The shared context keeps three propositions distinct:

1. a balance equation holds for a physical quantity;
2. the selected system and regime are in the scope where that equation can be
   interpreted as conservation;
3. the quantity is conserved in that scope.

The proof-free `BalanceModel` retains three selected indices--the quantity,
system, and regime--and the three relation families above.
`ConservationContext` owns those three indices and builds their unique
`selectedModel` through `modelAt`. `SelectedConservationSemanticsAt`
requires equality with that fixed model, rather than reconstructing selection
from a candidate's own fields.

`BalanceToConservationBridgeAt` is the explicit mathematical and physical
bridge connecting the first two propositions to the third at one selected
quantity, system, and regime. `BalanceToConservationBridge` is the stronger
paper-local principle supplying that bridge throughout the represented
context. The framework does not identify a divergence equation with
conservation by definition.

`ConservationRouteApplicableAt` records exact selected semantics, the first
two propositions, and the selected `BalanceToConservationBridgeAt`. It
therefore says that the complete selected paper-local inference is available,
while still excluding the conservation conclusion itself. The checked theorem
`applicable_route_establishes_conservation` applies the retained bridge and
derives the full result. `ConservationEstablishedAt` is output-led: it stores
`SelectedConservationSetupAt` and the direct selected conservation output,
not the implication-valued bridge. Named eliminators reconstruct the bridge
and complete route from those direct facts.

The complete route also projects to
`Paradigm/ExplanationModes.StructuralExplanationContext`. Distinct typed
objects represent the selected balance-and-scope constraint and the conserved
quantity phenomenon. A candidate satisfies the constraint only when it is the
exact selected model and its full balance, scope, and interpretation route is
applicable. The phenomenon obtains only when the selected quantity is
conserved for the selected system and regime. Thus the projection records a
necessitating structure without identifying the balance equation with the
conservation conclusion.

Noether and Einstein independently export this structural result directly
from source inputs through `ConservationRouteApplicableAt`. Noether supplies
multidimensional scope, on-shell `Div B = 0`, and its conservation-law
interpretation; Einstein supplies covariant matter balance, absence of
gravitational exchange, and the reduction to ordinary matter conservation.
Neither source-facing theorem consumes `ConservationEstablishedAt` or the
nonvacuity endpoint. The older projections from terminal shared conservation
remain checked compatibility paths. Noether's richer paper-local theorem
continues to derive why its balance relations arise from variational symmetry;
the shared projection does not impose that origin on Einstein.

The ordinary structural projection intentionally forgets derivational
provenance. `BalanceConservationDerivationConstraint` strengthens the same
balance constraint with a typed source derivation and a proposition-valued
`derivationObtains` relation; it stores no proof of the balance, scope,
bridge, or conclusion. Noether supplies
`onShellMultidimensionalDivergenceLaws`, while Einstein supplies
`covariantMatterBalanceWithAbsentGravitationalExchange`.

`source_derivation_and_applicable_route_realize_source_structural_balance_conservation_explanation`
requires both the realized paper-local relation and the applicable common
route. It consumes neither an established endpoint nor the ordinary
explanation. Its accessor recovers the derivation from the explanation, while
`source_structural_balance_conservation_explanation_entails_ordinary_explanation`
forgets only that provenance and retains the same applicable balance route
and conserved-quantity phenomenon. A finite countermodel retains route
applicability, established conservation, and the ordinary structural
explanation while making the source relation false, proving that the shared
conclusion cannot reconstruct its origin.

The framework also imports `Philosophy/TheoryModel.lean` and
`Paradigm/ExplanationModes.lean`. It keeps the
mathematical `BalanceModel`, a paper-local theory object, and a paper-local
physical world as distinct Lean types. A `ConservationInterpretation`
explicitly supplies the relations between them. In the induced
`TheoryModelContext`:

1. every model entailment is guarded by exact selected semantics;
2. the paper-local interpretation identifies which theory uses the model and
   which physical case it represents;
3. theory-level and world-level conservation claims are paper-local
   predicates rather than aliases of `conservedAt`.

`theory_model_inputs_establish_grounding` constructs grounding from the exact
selected model, an actually realized balance equation and conservation scope,
the paper-local theory/world identifications, and conditional claim-transfer
bridges. It consumes neither the balance-to-conservation bridge nor the
conservation output. The technical route likewise does not establish this
grounding automatically.
`established_conservation_and_grounding_establish_theory_model_grounded_conservation`
combines an established conservation route with a separately proved
`TheoryModelGroundingAt`. Thus importing the philosophy vocabulary does not
make balance equations physically meaningful or sound by definition.

The checked theorem
`balance_scope_and_bridge_establish_conservation` constructs the complete
route and returns the selected setup together with its conclusion. Named
projections reconstruct the exact route and an interpretation bridge.
Countermodels show that a balance equation alone, a scope condition alone, or
both premises without the interpretation bridge do not make the route
applicable. A vacuous implication-valued bridge without either premise also
does not make the route applicable or establish conservation. A conservation
conclusion obtained for an independent reason does not reconstruct either
premise or realize the structural balance explanation. A further countermodel
shows that failure of the selected scope makes
this route unavailable but does not negate conservation obtained by another
route. Foundation-level countermodels additionally show that a completed
technical conservation result need not satisfy a proposed theory/world
interpretation, that the selected balance-and-scope setup can be grounded
while the bridge and output remain false, that a conservation output without
that setup cannot be grounded, and that declared theory/world conservation
claims do not reconstruct the balance route.
The source-provenance countermodel separately shows that even a completed
balance route and ordinary explanation do not determine which original
derivation obtained.

A separate mutation audit fixes one context and changes each retained
component in turn. Changing the quantity, system, regime, balance, scope, or
conservation relation breaks `SelectedConservationSemanticsAt` for the
original context. Thus none of the six retained fields is semantically inert.

The paper adapters remain deliberately local:

- Noether fixes one problem, group, current-family count, and represented
  physical history. The context owns a `VariationalCurrentFamily` containing
  the first three values as its selected quantity and owns the history as its
  selected system. The paper interpretation inspects both model fields rather
  than recovering their values from closures. Its scope
  predicate is multidimensionality, and its bridge is exactly the paper's
  multidimensional conservation interpretation. Its adapter constructs
  `selectedConservationModel`, proves
  `conservation_model_retains_paper_semantics`, and consumes that certificate
  together with `Div B = 0`, multidimensionality, and the interpretation
  bridge before exposing the resulting
  `ConservationEstablishedAt` proposition. A separate interpretation names
  the invariant variational system and represented physical history; a named
  grounding theorem consumes
  `multidimensional_balance_realizes_shared_selected_conservation_setup`,
  which contains exact model retention, the selected `Div B = 0` equations,
  and multidimensionality, but no conservation bridge or output. It proves
  transfer and world soundness before the
  adapter constructs the grounded result. Its independent
  variational-symmetry adapter remains Noether-specific.

  The named
  `selected_conservation_model_retains_problem_group_count_and_history`
  theorem exposes all four fields. The balance, scope, and conservation
  relations require the selected current family but still quantify over
  arbitrary histories, preserving Noether's interpretation theorem.
- Einstein fixes one matter tensor and situation as the shared model's
  selected quantity and system; only the unused regime index remains `Unit`.
  Its balance predicate is
  covariant divergence freedom, its scope predicate is absence of the
  gravitational field, and its bridge is the stated reduction to ordinary
  conservation. Its adapter constructs `selectedMatterConservationModel`,
  proves `matter_conservation_model_retains_paper_semantics`, and consumes
  that certificate before route applicability and
  `ConservationEstablishedAt`. Its separate interpretation names
  general relativity and the represented matter-energy situation; a named
  grounding theorem consumes
  `absent_exchange_balance_realizes_shared_selected_conservation_setup`,
  which contains exact model retention, covariant matter balance, and absence
  of the gravitational exchange channel, but no reduction bridge or ordinary
  conservation output.
  It proves transfer and world soundness before the grounded result is
  constructed. It is not classified as a
  variational-symmetry route.

  The named
  `selected_matter_conservation_model_retains_energy_and_situation` theorem
  exposes both retained fields. The balance, scope, and conservation relations
  also require their quantity and system arguments to equal those selected
  values, so the universal bridge cannot obtain content for an unrelated
  tensor or situation through closure capture.

Both adapters expose a named certificate for every one of the eight
`ConservationClaim`. Policy now requires those theorems to contain the actual
`theoryEntails` and `trueIn` conclusions produced by
`grounded_conservation_transfers_every_shared_claim`, rather than accepting a
claim-indexed theorem whose physical transfer is not visible in its type.

The shared component does not identify Noether currents with stress-energy,
does not define a divergence operator, and does not claim that every local
balance equation yields an integrated conserved charge. Those stronger
structures require further independent primary-paper use.

Einstein's paper-local converse witnesses now keep the conservation boundary
value-level. Two nonsingular coordinate charts carry distinct ordinary
divergence residuals for the total energy complex; a positive-density,
normalized fluid tensor can still have nonzero covariant divergence; and a
vanishing electromagnetic force-balance residual can coexist with nonzero
charge density, so the free-charge reduction is unavailable. These witnesses
preserve the distinction between coordinate-scoped total conservation,
covariant matter balance, and the additional physical scope required for
ordinary matter conservation.

Noether's fourteen algebraic witnesses keep the conservation
boundary value-bearing as well. The finite witness has two Euler-expression
components, one nonzero generator variation, and an explicit equation-(13)
pairing; an off-shell residual of one therefore gives a sourceful current
divergence of one rather than `Div B = 0`. A distinct on-shell history has
zero Euler expressions but no declared divergence relation and a nonzero
current divergence, so finite invariance and multidimensional scope do not
manufacture the philosophy-layer Noether bridge. The one-dimensional witness
uses two distinct histories and two conserved first-integral values `2` and
`4`, retaining the nonlinear relation `I_2 = I_1^2`; it supplies no
multidimensional conservation scope. Finally, a conserved current of value
one with zero Euler-built and remainder pieces fails the improper-current
decomposition even though its divergence vanishes. No `Unit`-carrier truth
table replaces these distinctions.

Four additional finite-current witnesses use configuration functions and
actual derivatives: an off-shell kinetic history need not conserve its
current; raw field variation cannot replace the corrected variation; changing
the sign in `B = A - f delta x` changes the divergence; and one conserved
nonzero current does not put every Euler expression on shell. These are
paper-local controls. They now use the shared coordinate-current API. The
separate interpretation contexts still abstract the physical scope and the
relation between model predictions and represented systems.
