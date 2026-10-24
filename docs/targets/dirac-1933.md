# Dirac 1933

## Primary Source

- P. A. M. Dirac, *The Lagrangian in Quantum Mechanics*, Physikalische
  Zeitschrift der Sowjetunion **3** (1933), 64-72.
- `references/paradigm/quantum-dynamics/dirac-1933/` contains the original
  journal-page facsimile, the exact university download, local OCR,
  provenance, and checksums.

No author TeX exists. Source anchors use the original journal pagination.
The twelve pages of later course notes bundled after the university
facsimile are excluded from the source scope.

## Target

Parse eight source-ordered routes:

1. derive the ordered mixed-representation identities and identify the
   transformation-function phase generator as the quantum analogue of a
   classical contact-transformation generator;
2. specialize to endpoint dynamics and obtain the finite and infinitesimal
   action-phase correspondences;
3. divide an interval, retain the selected binary intermediate-coordinate
   integral in equation (11), and compose the endpoint transformation
   function;
4. take finite extremely small Planck constant, apply near-cancellation, and
   obtain approximate stationary-configuration selection;
5. separately make Planck's constant tend to zero and recover the classical
   action principle;
6. generalize the Lagrangian-density action and composition law to field
   regions and common-boundary data;
7. distinguish the conditional probability reading available for separated
   spacelike boundary surfaces from the general relative-a-priori reading;
8. combine these routes without turning analogies, expectations, controlled
   limits, or interpretations into exact identities.

## Logical Cautions

- The exponential action relation is a correspondence or quantum analogue,
  not an unqualified equality of a transformation function and a phase.
- Operator well ordering is required by the contact-transformation route.
- The finite action-phase correspondence does not by itself supply the
  separately scoped infinitesimal endpoint-Lagrangian form.
- An action phase does not itself supply integration over intermediate
  configurations.
- The value-level equation-(11) proposition is the selected one-intermediate
  composition instance; it is not a later arbitrary-path functional measure.
- Finite-small-h stationary dominance does not itself supply the distinct
  h-to-zero action principle.
- The checked shared limit-boundary witness retains finite Planck value
  `1/100`, unit action scale and nonstationary variation, cancellation and
  finite-stationarity residuals `1/100`, tolerance `1/100`, and nonzero
  limiting Planck and stationarity residuals. Dirac pp. 68-70 therefore
  realizes approximate intermediate-configuration selection without the
  exact zero-limit action principle.
- Stationary classical action does not reconstruct the quantum composition
  or phase-cancellation calculation.
- The field-region construction is stated as the expected analogue and must
  retain that epistemic status and the claim that its boundary functional is
  not generally an ordinary transformation function.
- A conditional time-ordered probability interpretation requires the
  paper's separated-spacelike-boundary restriction; the generalized
  relative-a-priori reading does not.
- The paper does not formulate Feynman's later sum over arbitrary paths,
  derive the Schroedinger equation, or define a functional measure.

## Lean Semantics

`PhysicsLogic/Papers/Dirac1933.lean` defines paper-local systems,
configurations, momenta, representations, transformation functions,
generators, actions, intervals, field regions, boundary data, and
probabilities. The contact, finite-action, infinitesimal-action, selected
binary-composition, and stationary-action parts now also carry value-level
real and complex semantics: positive Planck scale, `Complex.exp` phases,
an `intervalIntegral` for the finite action, a `MeasureTheory.integral` over
the selected intermediate coordinate, and `deriv = 0` for the selected
composed action. Every external operator, composition, stationary-phase, and
interpretive step remains an explicit proposition used by a checked theorem.
The established endpoints retain the ordered mixed-representation
calculation, literal equation (7), finite and infinitesimal equations
(8)-(9), the selected equation-(11) integral, finite-small-h
near-cancellation and approximate stationary selection, the separate h-to-zero
action principle with its derivative-zero formula, the expected but
non-transformational field boundary functional, and the guarded versus general
boundary-probability readings directly.

The route interfaces keep local setup facts separate from inherited physics.
Each implication-valued calculation or bridge is an independent source
contract; only its result step applies that contract to the exact setup and
certified predecessor outputs it needs. The contact route now source-maps the
p. 67 analogy bridge separately from the ordered mixed-representation
calculation, rather than leaving it as a hidden theorem parameter. The
finite/infinitesimal action result applies the certified contact analogy;
interval composition applies the certified action-phase result; and both
finite-small stationary selection and the h-to-zero action-principle route
independently apply the certified composition result. Neither classical branch
consumes the other. Field generalization remains independent. The probability
route is the first rejoining point: its result applies both the certified
contact-transformation result for the ordinary transformation function and the
certified field result for the generalized boundary functional.
`Coverage.lean` reconstructs every nonempty result step from its exact
`ClaimsHold` premise map. Route certificates establish predecessor
availability only; they do not extract semantic atoms or precompute result
claims.

Together with Feynman 1948, the paper realizes
`Framework/ActionPhaseComposition.lean`. Only endpoint selection, a selected
history and partition, action assignment and additivity, local action phase,
intermediate composition, endpoint amplitude, and stationary-action limit
are shared. The adapter context owns all ten selected values and exposes one
exact model, with Dirac's transformation function occupying both the local
and composed amplitude positions. The transformation function itself, rather
than a nominal route mode, indexes the phase and composition relations.
Changing any selected value or any route-used relation fails exact semantics
for that context. The journal pp. 68-70 adapter derives an output-led
established proposition: exact selected semantics plus the direct
`NonvacuousActionPhaseCompositionAt` result, so its setup, composition,
explicit `zeroParameterLimitAt` premise, h-to-zero cancellation, and
stationary-action result hold together at the
selected model rather than only through implication contracts. The established
result stores no calculation or route proof; checked projections reconstruct
them from the direct relations.

The raw source chain now has two explanation theorems with different logical
strength. `dirac_source_inputs_realize_structural_stationary_action_recovery`
executes the shared route to give the ordinary explanation without requiring
a source token. The stronger
`dirac_source_inputs_realize_source_structural_stationary_action_recovery`
adds Dirac's typed transformation-function derivation from journal pp. 65-70,
exposes that provenance, and entails the ordinary explanation when provenance
is forgotten. Neither theorem consumes the established action-phase endpoint.

`dirac_zero_parameter_limit_realizes_controlled_classical_recovery` projects
that terminal result into the neutral controlled-recovery contract. The
phase/composition chain remains the quantum description, the explicit
`h -> 0` premise is the control condition, and the stationary-action result is
the classical behavior. Dirac's finite-small-`h` approximation cannot supply
this theorem and remains paper-local.

Grounding separately consumes the narrow
`SharedActionPhaseGroundingSetup`. It contains only validity, system,
endpoint/history/partition, and h-to-zero premises. The broader paper-local
`ActionPhaseSetup`, `TransformationCompositionSetup`, and
`ClassicalLimitSetup` prove this narrow proposition in a separate theorem;
the grounding signature itself contains no phase, composition, cancellation,
or stationary-action conclusion.
Field-boundary semantics and probability interpretations remain Dirac-local.

The countermodels are now value-bearing rather than finite enum truth tables.
Journal pp. 65-67 separates the exact generator phase from well ordering and
the two momentum-derivative equations, including the opposite final-momentum
sign. Pages 68-70 supplies three further separations: a normalized local
action phase does not supply the independently calculated intermediate
composition, a finite action phase does not supply the distinct
infinitesimal endpoint-Lagrangian phase, and zero action derivative does not
reconstruct cancellation of nonstationary quantum phases. The shared
composition readout retains positive Planck value, action, nonzero complex
normalization, local and endpoint amplitudes, and the intermediate-integral
value; the counterexample sets the phase to one but makes endpoint and
composition values zero and one. Pages 71-72 keeps four-dimensional boundary
phase, boundary-component count, spacelike margin, time separation, and the
two modulus-square readings explicit: a two-component spacelike boundary can
support an ordinary transformation interpretation, whereas a one-component
general boundary supports the relative-a-priori reading without supplying
the conditional later-given-earlier probability. Finally, phase/composition
and stationarity residuals are independent of a bounded theory/observation
comparison, so technical completion and theory/world grounding are checked
in both directions without proposition-valued status labels.

`SourceMap.lean` records twenty-six atoms in eight routes. `Coverage.lean`
interprets every atom, certifies every route, uses conclusion-only lookup
only for premise-free setup and supply steps, and applies all eight nonempty
result rules through checked premise maps.

The route boundary is now uniform as well: every route is certified through
its declared dependency closure, and
`all_routes_are_semantically_realizable` constructs the complete eight-route
graph from eighteen raw setup, calculation, bridge, and interpretation
propositions. The final exhaustive theorem delegates to that constructor
rather than accepting finished route certificates as independent premises.

## Acceptance

- The original paper is archived and checksum-audited.
- Every claim and substantive step has a journal-page anchor.
- All eight routes terminate in checked semantic certificates.
- `routes_have_exact_predecessor_graph` fixes the direct branch/rejoin
  structure, and the whole-graph coverage theorem rebuilds its transitive
  closure from raw paper-local inputs.
- Downstream setup steps are local: predecessor physics enters through
  result steps rather than being hidden in setup aliases.
- The contact-analogy bridge is an explicit journal-p. 67 source claim and
  step, not a hidden parameter of the semantic route theorem.
- Contact, action, composition, stationary-phase, field, and probability
  calculations and bridges are independent implication-valued contracts
  applied only at their substantive result steps.
- Early and late result-step guards check the exact setup, predecessor, and
  contract premises used by each conclusion.
- The source map checks the contact-to-action-to-composition chain, the
  independent finite-small and zero-limit descendants, the independent field
  branch, their probability rejoining, and the complete synthesis through
  certified predecessor outputs.
- The source map checks that the finite-small result does not consume the
  h-to-zero setup and that the h-to-zero result does not borrow the
  finite-small approximation.
- The action-phase correspondence, controlled limit, expected field
  extension, and probability interpretations retain their source status.
- The established contact, action, composition, and classical endpoints keep
  their load-bearing calculations and scope premises instead of retaining
  only the final analogy or classical-action labels.
- Equations (7)-(9), the selected binary equation-(11) integral, and the
  selected stationary-action derivative are checked value-level propositions
  retained by the classical-limit route.
- The field endpoint retains both the expected-analogue qualification and the
  fact that the generalized boundary functional is not generally an ordinary
  transformation function.
- The probability endpoint retains ordinary and generalized modulus-square
  routes separately, makes the generalized conditional reading depend on the
  separated-spacelike-boundary premise, and keeps the generalized
  relative-a-priori reading unguarded while preserving the earlier-observation
  disturbance qualification.
- The shared adapter context owns its exact model, proves retention of all
  selected values and relations, derives the direct nonvacuous shared route,
  and does not attribute a modern path integral to Dirac.
- Source, policy, build, formal-logic, and axiom audits pass.
