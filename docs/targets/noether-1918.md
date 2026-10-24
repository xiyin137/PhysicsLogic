# Noether 1918

## Primary Source

- E. Noether, *Invariante Variationsprobleme*, Nachrichten von der
  Gesellschaft der Wissenschaften zu Goettingen,
  Mathematisch-Physikalische Klasse (1918), 235-257.
- `references/paradigm/symmetry/noether-1918/` contains the original German
  article digitized by the Goettingen State and University Library, source
  provenance, and a checksum.

The formalization follows the original article, not a later textbook slogan
or a modern reformulation.

## Target

Parse the paper's complete main logical architecture:

1. state the invariant variational problem and first-variation identity;
2. derive the infinitesimal invariance equation;
3. for a finite group with `rho` essential parameters, derive `rho`
   independent combinations of Euler-Lagrange expressions that are
   divergences, retaining equation (13) as
   `sum_i psi_i delta u_i^(lambda) = Div B^(lambda)` for every essential
   generator;
4. retain both directions of theorem I's distinct limiting case of infinitely
   many parameters without arbitrary-function dependence, yielding an
   infinite independent divergence-relation family rather than theorem-II
   identities and reconstructing the corresponding invariant group under
   explicit integration and admissibility hypotheses;
5. retain the converse reconstruction of finite-group invariance and its
   qualifications;
6. for an infinite group depending on `rho` arbitrary functions through
   derivatives of order `sigma`, derive `rho` identities among
   Euler-Lagrange expressions and their derivatives, retaining equation (15)'s
   arbitrary-function-weighted alternating sum and equation (16)'s vanishing
   alternating coefficient for each function generator;
7. retain the converse reconstruction of the arbitrary-function group;
8. distinguish off-shell divergence relations and differential identities
   from both the sourceful field-equation balance
   `Div B = Σ T_i δu_i` and the on-shell equations `Div B = 0`;
9. derive the sourceful field-equation balance and the on-shell divergence
   equations as separate theorem-I consequences, then represent
   multidimensional conservation laws, one-dimensional first integrals, and
   dependence among Euler-Lagrange equations as separate routes, retaining
   Noether's warning that nonlinear dependencies may remain among the
   one-dimensional first integrals;
10. represent mixed groups as producing theorem-II identities together with
    divergence relations independent of those identities;
11. formalize the criterion that a finite group's divergence relations are
    improper exactly when it embeds in an infinite group leaving the
    integral invariant;
12. specialize this criterion to translations and energy relations.

## Logical Cautions

- A finite-dimensional symmetry gives divergence relations, not the
  arbitrary-function identities of theorem II.
- Infinitely many independent parameters are still not arbitrary functions.
  Noether treats that intermediate case as a limit of theorem I, not as
  theorem II.
- In a mixed group, the finite-parameter divergence relations are stated to
  be independent of the arbitrary-function identities. Their coexistence
  alone does not encode that claim.
- A divergence relation is off shell. It becomes a conservation equation
  only after the Euler-Lagrange equations are imposed.
- Identifying the Euler expressions with field equations gives the sourced
  balance `Div B = Σ T_i δu_i`; it is not already the on-shell equation
  `Div B = 0`.
- Bare variational invariance does not itself supply the philosophy-layer
  Noether bridge. The bridge must consume theorem I's established finite
  divergence relations, then the on-shell reduction and dimensional
  interpretation.
- Theorem II does not require assuming every Euler-Lagrange equation before
  establishing dependence. Its identities let selected equations follow when
  the remaining equations hold.
- The equation `Div B = 0` is the common on-shell output. Calling it a
  multidimensional conservation law and integrating it to `B = const` in one
  dimension are distinct, dimension-scoped steps.
- First integrals are the one-dimensional specialization; they are not the
  generic multidimensional conclusion.
- The `rho` off-shell divergence relations are linearly independent, but the
  resulting one-dimensional first integrals may still have nonlinear
  dependencies. Existence of the first-integral family does not erase that
  qualification.
- The converses require the paper's group-integration and regularity
  qualifications.
- Improper energy relations are a structural classification of how the
  current is assembled from Euler expressions, not a claim that energy is
  numerically zero or physically meaningless.
- More precisely, every current in the finite family must be assembled from
  Euler-Lagrange expressions and their derivatives, up to a term whose
  divergence vanishes identically. Merely obtaining an on-shell conservation
  equation does not establish this stronger structural property.
- General covariance is not used as a synonym for every symmetry. The
  Hilbert criterion specifically requires an infinite invariant group
  containing the relevant finite subgroup.

## Lean Semantics

`PhysicsLogic/Papers/Noether1918.lean` defines paper-local variational and
group predicates, exact interfaces for the imported calculations, and checked
theorems for both forward and converse directions. It also proves the
infinitely-many-parameter limiting clause of theorem I while explicitly
excluding arbitrary-function dependence, including its qualified converse
reconstruction. A countermodel keeps that
intermediate group type distinct from theorem II.
For the finite theorem-I route, `EquationThirteenFiniteDivergenceFormulaAt`
is a value-level proposition: for each retained essential generator it sums
the selected Euler-expression values times the corresponding infinitesimal
field-variation values and equates that sum with the selected current
divergence. The coefficient-extraction calculation retains this formula
alongside the independent-relation predicate, and
`finite_symmetry_retains_equation_thirteen_divergence_formula` projects it
from the same checked source inputs.
For theorem II, `ArbitraryFunctions.lean` represents corrected variations
and boundary currents by finite differential operators on smooth test
functions. The adjoint differentiates coefficient times the same history's
Euler expression, reversing the coordinate-derivative word with sign
`(-1)^k`. Matching the operator expansion to the corrected variation,
first variation, infinitesimal invariance, and equation (14) now derives
equation (15) for every compactly supported smooth test family. Lean proves
that all test jets vanish outside their support, hence the boundary flux
vanishes. An explicit integrable Gauss formula then gives zero weighted
integrals; Mathlib's fundamental lemma and continuity give the pointwise
equation (16). Neither equation (15) nor (16) is supplied by
`InfiniteArbitraryFunctionCalculation` anymore.

The existence predicate also requires a regular inhabited history and a
positive number of constant-coefficient-independent adjoint operators.
This independence concerns operators on trial Euler fields, not the zero
evaluations on the selected problem. Stronger differential irreducibility
and group reconstruction remain separate obligations. Equation elimination
now has an explicit operator reconstruction interface, described below;
it is not a theorem about arbitrarily chosen subsets of field equations.
An independent kinetic gauge model `L=(u'-v)^2/2`,
`delta u=p`, `delta v=p'` exercises the full new derivation off shell.
Actual derivative countermodels reject on-shell inference and a missing
adjoint minus sign.
It also proves the
sourceful field-equation current balance, the on-shell divergence equations,
their separate multidimensional-conservation
and one-dimensional-first-integral consequences with possible nonlinear
dependencies, the mixed-group result,
generalized Hilbert criterion, translation-energy specialization, and a
scoped adapter to the philosophy layer's variational-symmetry bridge. The
adapter now consumes both the on-shell reduction and the multidimensional
interpretation before recovering the paper-local conservation law.
The same route realizes `Framework.ConservationContext`: `Div B = 0` is the
balance equation, multidimensionality is the conservation scope, and the
paper-local interpretation supplies the explicit bridge. The adapter first
constructs a `VariationalCurrentFamily` retaining the selected problem,
symmetry group, and parameter count as the shared quantity, while the selected
system is the represented physical history. It then defines
`selectedConservationModel` as that context's
`selectedModel`. It proves
`conservation_model_retains_paper_semantics`, and constructs
`ConservationRouteApplicableAt` from that certificate, the equation, scope,
and interpretation bridge; the shared theorem then derives the conservation law
while retaining the exact selected setup and direct conservation output in the named
`multidimensional_balance_realizes_shared_conservation` result.
The derived theorem
`multidimensional_balance_exhibits_nonvacuous_conservation_route` records
that the selected balance equation, multidimensional scope, interpretation
bridge, and conservation conclusion are jointly active for the retained
current family and history. It uses no premise beyond that established route.
The same applicable route now yields
`multidimensional_balance_realizes_theory_model_grounded_conservation`:
the model separately retains `Div B = 0`, multidimensional scope, the
interpretation bridge, applicability, the conservation conclusion, and the
established route, while
`selectedConservationInterpretation` identifies the invariant variational
system and the same context-selected physical history rather than a history
read back from a candidate model. The named
`noether_balance_model_inputs_establish_theory_model_grounding` theorem
separately proves theory transfer and world soundness from exact selected
model semantics, the selected `Div B = 0` equations, and multidimensionality.
The named
`multidimensional_balance_realizes_shared_selected_conservation_setup`
theorem supplies that exact pre-output boundary. Grounding does not take the
multidimensional conservation bridge, the conservation conclusion, or an
established result as an input. This grounding is distinct
from the paper's separate variational-symmetry adapter.
The complete paper route additionally proves exhaustive transfer of all eight
shared claims to both theory and represented-history meanings.
The named
`selected_conservation_model_retains_problem_group_count_and_history`
theorem exposes all four selected values. Balance, scope, and conservation
are guarded by equality to that current family, while remaining genuinely
universal over histories as required by the paper's multidimensional
interpretation. Theory use and world representation inspect the same retained
current family and history rather than recovering them from closures.

The finite route also realizes the neutral structural-explanation pattern in
`Paradigm/ExplanationModes.lean`. The calculated independent divergence
relations, multidimensional scope, and on-shell status form the selected
constraint. The reduction and interpretation bridges prove that every
history satisfying that constraint obeys the corresponding conservation
law. The adapter therefore consumes the forward symmetry calculation; it
does not treat an observed conservation law as its own structural
explanation.

The theorem
`noether_source_inputs_realize_structural_balance_conservation_explanation`
now realizes the narrower structural explanation built into
`Framework/Conservation.lean` directly from multidimensionality, the on-shell
divergence equations, and their conservation-law interpretation. The selected
balance equation and multidimensional scope form a typed constraint
necessitating the typed conservation phenomenon; no established or
nonvacuous conservation endpoint is consumed. The terminal-result projection
remains a compatibility theorem. This route remains distinct from the richer
theorem above, which explains why the balance relations arise from
variational symmetry.

`NoetherBalanceConservationDerivation` names the source route as
`onShellMultidimensionalDivergenceLaws`.
`noetherBalanceConservationDerivationObtains` requires multidimensional
scope, the selected on-shell divergence equations, and Noether's
conservation-law interpretation. The theorem
`on_shell_multidimensional_divergence_laws_realize_source_structural_balance_conservation_explanation`
combines that proposition-valued relation with the applicable shared route.
It does not infer source provenance from an established conservation result
or from the ordinary structural explanation.

The philosophy-layer adapter now receives the certified theorem-I finite
relation output directly and preserves its selected `rho` parameter count.
Its source-map route depends on `finiteForward`; it no longer repeats the
variation and coefficient calculations as a second independent root.

The Hilbert lane no longer treats `improper` as an opaque status predicate.
`ImproperDivergenceRelations` quantifies over the finite group's declared
relation count and requires Noether's Euler-expression/derivative construction
and identically divergence-free remainder for each current. The criterion
also consumes the finite-group and invariant-integral premises explicitly.

The infinite-group equation-dependence route uses `EulerDependence.lean`.
An injective selection names actual Euler expressions; the remaining
equations mean that every unselected Euler expression vanishes throughout
the same regular domain. The mathematical reduction requires an identity
on **all smooth trial Euler fields**: each selected expression is recovered
from the formal-adjoint residual, the unselected expressions, and explicit
initial or boundary jets. The recovery maps must preserve zero on the
domain; the required initial jets must actually vanish. This interface does
not return the desired selected equations. Lean proves those equations from
the reconstruction, certified theorem-II identities, and remaining equations,
and then proves that both sets of equations put the history on shell.
The source certificate exposes the zero of the exact selected Euler
expression on the exact selected history.

These are explicit sufficient conditions for the dependence statement on
journal p. 239, marked as a reconstructed step, not additional assumptions
claimed to be stated verbatim in Noether's paper. Differential dependence
must not be confused with unconstrained deletion of any chosen equation.
The independent model has identity `psi_u - D psi_v = 0`. Setting `psi_v=0`
on an open region yields `psi_u=0` without initial data. Conversely,
`psi_u=0` only fixes `psi_v` to a constant on the real line; an explicit
initial value is needed to set that constant to zero. The history `u=t,v=0`
has `psi_u=0,psi_v=-1`, satisfying the identity but not the second equation.
The history `u=t^2,v=0` has `psi_v(0)=0` yet `psi_u(0)=-2`: vanishing at
a single point cannot replace vanishing on a neighborhood. Both controls
are included in the twenty-four-boundary fidelity matrix. The independent
client constructs the first recovery on arbitrary trial fields, verifies
a nonconstant on-shell history, and tests initial-value propagation using
Mathlib's derivative-zero constancy theorem on the connected real line.

The one-dimensional consequence now uses `FirstIntegrals.lean` to derive
the constancy of each actual selected current `B=A-f delta x`. Its remaining
input is an open connected history domain; it does not supply integral
values or an existence predicate. The coordinate-current regularity and
zero divergence give an actual scalar zero derivative, and Mathlib's mean
value theorem gives a single constant for each current on that domain.
The result retains a positive parameter count and a regular nonempty
history, and the source certificate equates current values at arbitrary
points of the same history. Connectedness is an explicit reconstructed
scope condition for journal p. 245, not a verbatim extra premise attributed
to Noether. A piecewise-constant current on the punctured real line shows
why one cannot drop it; an empty history does not realize the result.

Possible nonlinear dependence is no longer a supplied predicate imposed on
every physical system. For `L=(q')^2/2`, the formalized family
`q(t)=q0+v t` has independent space and time translations and actual currents
`P=-v`, `E=v^2/2`, obeying `2E=P^2` for all initial positions and velocities.
Here `P` is the negative canonical momentum under the paper's `B` convention.
Their constants vary between different histories. Thus the first-integral
result asserts neither functional independence nor compulsory dependence.
The independent harmonic-oscillator client uses `q=cos(t)` and
`L=((q')^2-q^2)/2`: the boundary term `sin(t)^2` and density both vary,
while the library derives constancy of the corrected current with value
`1/2` from the actual variational identity and on-shell condition.

Concrete countermodels show that finite invariance does not supply
arbitrary-function identities or an infinite invariant extension, that an
infinitely-parameterized theorem-I group need not be an arbitrary-function
group, that simultaneous mixed-group relations and identities do not by
themselves establish their independence, that an
independent-divergence-relation label does not supply equation (13)'s
Euler-expression/generator-variation/current-divergence formula, that an
Euler-Lagrange-identity label does not supply equation (16)'s alternating
vanishing formula, that an
off-shell divergence relation is not yet an on-shell divergence equation,
that a sourceful field-equation current balance is not already an on-shell
zero-divergence equation,
that finite invariance and multidimensional scope do not supply the selected
Noether bridge without established finite divergence relations,
and that on-shell status without a theorem-I relation does not supply a
divergence equation. They also show that divergence relations plus on-shell
conservation do not by themselves establish Noether's structural notion of
impropriety, that a one-dimensional first integral
does not supply multidimensional scope or a multidimensional conservation
law, that existence of the first-integral family is compatible with retained
nonlinear dependencies, and that the remaining equations do not supply the
dependent equations without the theorem-II identity bridge.

The fourteen algebraic witnesses retain the source's value-level distinctions.
The finite relation witness has two Euler-expression values, one nonzero
generator variation, and an explicit equation-(13) pairing; the named-only
case has pairing one but current divergence zero. The theorem-II witness has
one arbitrary function and the order-zero/order-one alternating coefficient:
its weighted equation-(15) remainder is one while the equation-(16)
coefficient is nonzero. The infinitely-many-parameter witness uses injective
positive modes `n + 1` for both parameters and relations while retaining zero
arbitrary functions. The mixed witness keeps both outputs but gives their
two coefficient signatures zero determinant. The off-shell history has
Euler/field-equation source one and current divergence one; a separate
on-shell history has zero Euler expressions but no declared relation and a
nonzero divergence, so finite invariance plus multidimensionality cannot
supply a Noether bridge. The one-dimensional witness retains two distinct
histories and first-integral values `2` and `4`, with `I_2 = I_1^2`. The
extension witness has no arbitrary-function generator and nonzero subgroup
and invariance residuals. The conserved-current witness has value one but
zero Euler-built and divergence-free-remainder pieces, so it is not improper.
The equation-dependence witness has one remaining residual zero, one
dependent residual one, and identity-bridge residual one. No proposition
pair, status enum, or `Unit`-carrier truth table replaces these value-level
distinctions.

`SourceMap.lean` records fourteen routes with original journal-page anchors.
The infinite-parameter route is distinct from both the finite-parameter and
arbitrary-function routes, and its forward and converse directions are
certified separately.
The finite on-shell divergence route consumes the certified theorem-I output
and is itself a declared dependency of the multidimensional and
one-dimensional routes. The infinite equation-dependence route likewise
consumes the certified theorem-II output. Thus neither consequence route can
duplicate or bypass the paper's forward theorem.
The philosophy bridge is also a declared dependent route: it consumes the
finite-forward divergence relations together with multidimensional scope,
on-shell reduction, and conservation interpretation.
`Coverage.lean` interprets every atom and proves
`RouteSemanticallyCertified` for every route.
Route certificates now establish only inherited availability. Every
nonempty-premise step recovers its exact proposition-valued inputs from the
checked `ClaimsHold` map: theorem-I relations for the sourceful
field-equation-balance, on-shell, and philosophy routes; the certified
`Div B = 0` equation for both dimensional consequences; theorem-II identities
for equation dependence; and each forward, converse, mixed-group, and
Hilbert result from its own declared local inputs. The named all-routes
theorem starts with forty-four raw setup, calculation, reconstruction, scope,
and interpretation inputs and constructs all fourteen route certificates in
dependency order; its exhaustive corollary accepts no completed route
certificate.
Policy forbids route-certificate atom extraction and ignored-premise result
rules, while source-map theorems pin the exact dependency graph, every
premise-free raw input family, and every result step's semantic inputs.

## Non-Goals

- proving the calculus-of-variations integrations by parts;
- constructing Lie transformation groups;
- proving analytic regularity or the fundamental variational lemma;
- identifying a specific modern Lagrangian or conserved current;
- replacing the paper's finite/infinite group distinction with a generic
  symmetry slogan;
- extracting a shared mechanics framework before a second independent paper
  demonstrates the same reusable semantics.

Each omitted mathematical derivation has an exact proposition and appears as
an explicit theorem hypothesis where used.

## Acceptance

- The original article is archived and source-audited.
- Both theorems and both converses terminate in checked Lean theorems.
- `finite_symmetry_retains_equation_thirteen_divergence_formula` retains the
  finite-generator equation-(13) sum rather than only a named divergence
  relation.
- `infinite_symmetry_retains_equation_fifteen_integrated_by_parts_formula`
  and `infinite_symmetry_retains_equation_sixteen_euler_identity_formula`
  retain theorem II's weighted alternating relation and its vanishing
  identities.
- The infinitely-many-parameter limit of theorem I remains distinct from
  arbitrary-function theorem II, with both its forward and converse routes
  checked.
- Off-shell and on-shell claims remain distinct.
- The sourceful field-equation balance remains distinct from the on-shell
  zero-divergence equation.
- On-shell divergence equations, multidimensional conservation laws, and
  one-dimensional first integrals remain distinct.
- The one-dimensional result retains possible nonlinear dependencies among
  its `rho` first integrals.
- Remaining and identity-dependent Euler-Lagrange equations remain distinct.
- Equation-of-motion consequences inherit theorem-I and theorem-II outputs
  through certified route dependencies.
- Every nonempty-premise coverage step reconstructs its output from its
  declared `ClaimsHold` list, and the all-routes theorem constructs route
  certificates from raw paper-local inputs rather than assuming completed
  routes.
- Finite-parameter, infinite-parameter, arbitrary-function, and mixed groups
  remain distinct.
- A countermodel blocks a named independent-divergence-relation predicate
  from supplying equation (13)'s value-level formula.
- A countermodel blocks a named Euler-Lagrange-identity predicate from
  supplying equation (16)'s value-level formula.
- All eighteen countermodels use value-bearing Euler expressions, generator
  variations, derivative coefficients, relation and function counts,
  histories, current decompositions, or equation residuals; none restores a
  proposition-valued truth table.
- Mixed-group divergence relations explicitly retain independence from the
  theorem-II identities.
- The Hilbert energy criterion is represented as an equivalence.
- Its impropriety side exposes the defining current construction rather than
  storing a truth label.
- The selected finite Noether route consumes the shared
  variational-symmetry-to-conservation bridge.
- The selected philosophy bridge consumes the certified finite theorem-I
  relation at the same retained parameter count; it does not recompute a
  one-generator surrogate route.
- The same complete finite route realizes structural explanation only after
  deriving the necessitating divergence-relation constraint.
- The source-input balance route separately realizes the shared typed
  balance-to-conservation explanation used also by Einstein 1916; this does
  not erase the Noether-specific variational origin or consume the terminal
  conservation result.
- The source-sensitive balance route retains the on-shell multidimensional
  divergence-law derivation as a typed value whose realization is exposed by
  the resulting explanation.
- The grounded balance-law adapter transfers every shared conservation claim
  to the selected invariant theory and represented physical history.
- The multidimensional route establishes nonvacuous model-level balance,
  scope, bridge, and conservation content; it cannot be discharged through a
  false balance equation or inactive interpretation bridge.
- The shared context owns the selected history before constructing
  `selectedModel`; changing any retained index or relation fails that
  context's exact semantics.
- Every claim and step has a primary-source anchor and semantic realization.
- Finite-generator currents now use actual coordinate-dependent configuration,
  density, Euler expressions, and transformations on the same selected history.
  Equation (9) defines the fixed-coordinate variation; equation (12) constructs
  `B = A - f delta x`. The variational identity and infinitesimal invariance
  imply the actual divergence identity through a checked derivative subtraction.
- The on-shell and sourceful routes consume the inherited equation-(13)
  identity, not only the independent-relation label. Their reduction inputs
  supply regularity of a nonempty current family, not the desired conservation
  or source-balance result. Substitution of the same history's Euler equations
  is proved in Lean. The multidimensional conclusion is local conservation,
  with dimension greater than one, not global charge conservation.
- Four actual-current controls distinguish an off-shell kinetic history from
  conservation, the corrected variation from the raw coordinate transformation,
  the original minus sign from a reversed transport term, and conservation of
  one nonzero current from all Euler equations. An independent two-dimensional
  scalar client checks gradient energy, the negative Laplacian, and a nonzero
  nonconstant conserved current without reusing production diagnostics.
- The actual coordinate-current operations are shared with Einstein 1916
  through `Framework/Conservation.lean`, while the corrected variation and
  variational identity remain local. A selected-generator theorem exports
  the shared nonvacuous balance only after deriving the paper's on-shell law.
- Arbitrary-function identities now follow from explicit variation,
  integration-by-parts and Gauss inputs, with a checked fundamental-lemma
  step. First integrals follow from actual current balance on connected
  open one-dimensional domains. Group reconstruction, general differential
  irreducibility, and the full improper-current/Hilbert characterization
  retain separate mathematical obligations; these upgrades do not establish
  boundary-independent global charges.
- All active policy, build, formal-logic, and axiom audits pass.
