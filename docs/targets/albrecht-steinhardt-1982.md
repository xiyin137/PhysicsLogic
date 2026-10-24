# Albrecht-Steinhardt 1982 Formalization Target

## Primary Source

Andreas Albrecht and Paul J. Steinhardt,
*Cosmology for Grand Unified Theories with Radiatively Induced Symmetry
Breaking*, Physical Review Letters 48 (1982), 1220-1223.

The archived source is the original APS article:

- `references/paradigm/cosmology/albrecht-steinhardt-1982/albrecht-steinhardt-1982.pdf`

## Included Logic

The active Lean formalization must represent:

1. the homogeneity, flatness, and monopole diagnoses for hot big-bang
   cosmology;
2. the finite-temperature phase structure of CW and near-CW models, retaining
   the printed one-loop potential equation (1);
3. the vacuum-dominated Friedmann equation (2), its approximate exponential
   scale-factor consequence, the actual `T^4 exp(-F_bubble/(kT))`
   steepest-descent rate, and the bubble-nucleation route whose connected
   coalescence fails when expansion is sufficient;
4. breakdown of the steepest-descent approximation before completion of the
   transition;
5. formation of approximately constant-field fluctuation regions with actual
   order-one `phi ~ T` and `R_initial ~ 1/T` relations, extreme potential
   flatness, the full `phi_ddot + 3 H phi_dot + V' = 0` Klein-Gordon drag
   relation, and `N = H tau`;
6. the flat-space classical-field `R_final = R_initial exp(N)` radius
   calculation, explicit `delta_H < 3.6e-11` parameter tuning,
   curvature-coupling bound, and observed-region containment;
7. the paper's scoped homogeneity, flatness, nonthermal-monopole,
   domain-wall, and entropy conclusions, preserving the explicitly allowed
   small thermal monopole population and globally possible domain walls;
8. the explicit deferral of curvature effects, thermal-equilibrium evolution,
   and baryon-asymmetry production.

## Epistemic Boundaries

- Equation (1)'s finite-temperature potential is retained as a value-level
  family over represented positive temperatures, with its Coleman-Weinberg
  terms, thermal integrand, positive-half-line integral, and integrability
  premise. Its evaluation and the remaining nucleation, field-evolution, and
  radius calculations remain explicit theorem hypotheses.
- Equation (2)'s squared-Hubble relation, false-vacuum density term,
  GUT-temperature approximation, expansion-timescale definition, and
  approximate exponential scale factor are retained over a nonempty
  vacuum-dominated supercooling-time domain. Differentiability is explicit;
  the approximation signs remain paper-local relations rather than exact
  equalities.
- The old-inflation failure calculation consumes the selected first-order
  phase structure before sufficient expansion and bubble-growth dominance; it
  is not a free-standing claim about expansion alone.
- A quantitative connected-percolation threshold is independently imported;
  the original paper does not derive a universal numerical threshold. A
  positive nucleation rate and a `9/10` new-phase volume fraction still do
  not imply a connected bubble network.
- The steepest-descent expression remains evaluable after its approximation
  ceases to be trustworthy. The breakdown occurs above the strong-coupling
  scale and introduces multiple fluctuation paths, not an automatically
  trusted dominant saddle.
- Steepest-descent breakdown is not itself slow roll or successful inflation.
- A near-flat potential is not itself the Hubble-drag equation, the full
  Klein-Gordon evolution does not imply the acceleration-free slow-roll
  truncation without an additional negligible-acceleration premise, and
  slow field velocity does not supply a sufficiently long evolution time.
- Even sixty e-foldings satisfying the exact exponential radius law do not
  imply containment: `R_initial = 1`, `N = 60`, `R_final = exp(60)`, and
  `R_observed = exp(61)` give an inhabited physical counterexample.
- The radius result is qualified by the paper's flat-space approximation and
  explicit `delta_H < 3.6e-11` parameter restriction.
- The final cosmological interpretation requires explicit bridges from patch
  expansion to homogeneity and flatness targets.
- Eliminating expected nonthermal monopoles does not rule out the small
  thermally produced population expressly allowed on p. 1223; unobservable
  domain walls need not be absent from the total universe.
- Future curvature, thermalization, and baryogenesis analyses remain open
  obligations. A complete primordial perturbation spectrum is not claimed.
- Source-map result steps recover every selected setup, calculation contract,
  and inherited predecessor output from their checked premise maps before
  applying the corresponding paper theorem.

## Shared Framework Test

Comparison with Guth 1981 earns two narrow, independent components:

- `PhysicsLogic.Framework.InflationaryPatch`;
- `PhysicsLogic.Framework.BubbleTransitionCompletion`.

The shared component contains:

- admissibility of the selected model at the selected initial condition;
- applicability of the fluctuation-expansion mechanism there;
- one initially homogeneous region;
- accelerated expansion of that region;
- containment of the observed region;
- explicit paper-local bridges to homogeneity and flatness production.

The paper first proves the complete shared route-applicability proposition.
The output-led established shared result retains exact selected setup and the
direct expansion, containment, homogeneity, and flatness outputs. Both
paper-local implication bridges and the complete route are reconstructed from
those facts rather than stored in the result.
The adapter defines `inflationaryPatchModel` for the selected initial
condition and fluctuation region and proves
`inflationary_patch_model_retains_paper_selected_data` before applying the
shared deduction. Its proof-free model retains the paper's exact
admissibility, mechanism-applicability, mechanism-production, fluctuation
homogeneity, continued-expansion, and observed-containment relations.

The raw fluctuation-region route plus distinct target roles must also realize
`DirectStructuralInflationaryPatchExplanationAt` before establishment. A typed
`AlbrechtSteinhardtInflationaryPatchDerivation.homogeneousFluctuationRegionExpansionAndProblemTransfer`
relation must retain admissibility, mechanism applicability, homogeneous
fluctuation region, continued expansion, observed-region containment, the two
target bridges, and distinct targets.
`homogeneous_fluctuation_region_source_inputs_realize_source_structural_inflationary_patch_explanation`
must use that relation plus the raw route, not an established patch,
standard-bubble failure, or deferred curvature/reheating calculation.

The fluctuation-region calculation, the new-inflation theory using it, and
the represented expanded physical region remain distinct Lean objects.
`inflationary_patch_model_inputs_establish_theory_model_grounding` uses only
the named `fluctuation_inputs_realize_selected_inflationary_patch_setup`
adapter, the selected theory and world roles, and conditional claim transfer.
That setup contains exact retention, admissibility, mechanism applicability,
initial homogeneity, and distinct target roles. It does not consume continued
expansion, observed-region containment, either target bridge, or either
produced target. The adapter proves exhaustively that an
established fluctuation patch realizes every
shared claim. The final grounded route combines that technical result with the
independent grounding certificate and transfers all twelve claims, including
exact selected data, scope, patch facts, interpretation bridges, target
production, target distinctness, and the direct nonvacuous endpoint. Deferred
curvature, thermalization, baryogenesis, and global viability are not
transferred.

The established fluctuation patch additionally realizes the philosophy
layer's nonvacuous `SolvesAt` proposition for the selected homogeneity and
flatness targets. It records admissibility and applicability at the same
initial condition and does not infer the universal `Solves` proposition from
one expanded region. Its shared framework contains only the exact solution
contract; consequence and side-effect semantics are absent from that type.

The opening hot-big-bang diagnosis also realizes the philosophy layer's
nonvacuous fine-tuning proposition in
`hot_big_bang_flatness_diagnosis_realizes_shared_fine_tuning`. Journal p. 1220
describes the required early-universe conditions as special, but the adapter
does not make `specialInitialFlatnessRequired` definitionally equal to fine
tuning. `SpecialInitialFlatnessNaturalnessBridge` explicitly supplies an
admissible special target realization, an admissible natural baseline, and
exclusion of the flatness target throughout the naturally judged class. The
checked theorem consumes that bridge after deriving the paper-local special-
condition claim, preserving the interpretive step instead of hiding it in the
calculation.

It does not contain scalar fields, effective potentials, tunneling, bubbles,
phase transitions, reheating, monopoles, domain walls, or graceful-exit
semantics.

The bubble-transition component contains:

- a bubble-mediated first-order transition;
- expansion sufficient for the intended cosmological role;
- a separate calculation that expansion dominates bubble production and
  growth and connected coalescence fails;
- a separate bridge from failed completion to the incomplete-transition
  side effect.

This component contains only the exact viability contract. It has no target
type, naturalness judgment, or target-production relation. The paper-local
solution and viability adapters share the intended model/initial/mechanism
scope while retaining the fluctuation-expansion and standard-bubble
mechanisms as distinct selected mechanisms.

The paper separately proves the complete
`BubbleCompletionRouteApplicableAt` proposition before deriving the shared
old-inflation obstruction. Its established result has a named exhaustive
theorem realizing all nine shared bubble claims, including exact selected
calculation data and the direct model-native nonvacuous obstruction.
`old_inflation_exhibits_nonvacuous_shared_bubble_completion_obstruction`
projects the journal p. 1221 standard-bubble failure to that direct endpoint:
the first-order setup, sufficient expansion, expansion dominance, failed
coalescence, and selected incomplete-transition side effect hold together on
the named old-inflation model after the paper-local contracts are consumed.
The established result stores those direct facts, not the implication-valued
failure calculation or interpretation bridge; checked projections reconstruct
both contracts.

The paper-local `toBubbleTransitionInterpretation` further distinguishes the
standard bubble calculation from the old-inflation theory using it and the
represented cosmology. The adapter constructs a named proof-free model that
retains six physical indices and all five shared relation families, then
proves `old_inflation_inputs_realize_shared_selected_bubble_setup` from exact
identity, the selected first-order phase result, and cosmologically sufficient
expansion. Grounding uses that inhabited setup and the selected paper-local
theory/world roles, but no expansion-dominance, noncoalescence, or
incomplete-transition output. The final grounded theorem combines this
setup-bound certificate with the separately completed old-inflation route and
transfers every shared claim to both theory and world.

It does not contain the Coleman-Weinberg potential, steepest-descent
approximation, nucleation-rate calculation, rare-bubble conclusion,
high-entropy assessment, fluctuation replacement mechanism, or model
viability.

The old-inflation obstruction becomes `FailsViabilityAt` only with explicit
applicability of the standard bubble mechanism and an explicit judgment that
incomplete transition is unacceptable. A combined theorem retains this
failure alongside the scoped success of the fluctuation-expansion mechanism.
The two selected mechanism roles remain separate; the adapter neither equates
them nor attributes the old mechanism's failure to the replacement route.

`fluctuation_patch_and_old_bubbles_realize_source_sensitive_composed_inflation_comparison`
makes this distinction part of the formal composed argument. It separately
retains the homogeneous fluctuation-region derivation, the standard-bubble
failure derivation, and a third typed comparison derivation that explicitly
requires unequal mechanisms. The comparison also retains the first-order
failure calculation, actual expanded fluctuation region, observed-region
coverage, and independent homogeneity/flatness interpretation bridges. Exact
selection of both child contexts is required, and no reheating, baryogenesis,
completed new transition, or global viability is inferred.

## Acceptance Checks

- All seven source routes have substantive semantic realization theorems.
- Exact direct dependencies, transitive dependency closure, and the selected
  outputs intentionally exported by each route are separately audited.
- Dependent routes recover certified predecessor outputs through the checked
  premise map of the step that uses them.
- Every source-map atom has an exhaustive Lean interpretation.
- Implication-valued calculation contracts are independent source hypotheses;
  result steps apply them to their named setup or certified predecessor
  outputs rather than treating the contracts themselves as downstream facts.
- Coverage uses one premise-aware step helper and one dependency-aware route
  helper, forbids ignored-premise certification and certificate-side
  route-output extraction, and constructs all seven route certificates from
  raw paper-local inputs.
- The standard nucleation route separately names its steepest-descent setup,
  imported calculation contract, and selected dominant-path/rate result.
- Homogeneity and flatness target distinctness is a named source premise of
  the final interpretation, and the full deferred-physics assessment is an
  independent scope premise rather than a consequence of region containment.
- The main cosmological theorem consumes the shared patch framework through
  explicit paper-local interpretation bridges.
- The shared patch adapter proves route applicability explicitly, and its
  established result retains model admissibility, mechanism applicability,
  and all six physical relation families in the exact selected calculation
  model.
- The fluctuation-region route separately exposes
  `paper_bridges_exhibit_nonvacuous_shared_inflationary_patch` from the
  established route plus explicit homogeneity/flatness target distinctness.
- The fluctuation-region adapter defines its named inflationary-patch model
  and proves exact retention of the selected indices and relations.
- The fluctuation-region adapter proves a separate theory/model/world
  grounding theorem and a grounded inflationary-patch theorem.
- The grounding theorem requires exact paper-local model identity and selected
  theory/world roles, but no patch-expansion premise or conclusion.
- The fluctuation-region adapter proves and transfers every shared patch
  claim, including selected-data identity, both transfer bridges, target
  distinctness, and the direct nonvacuous endpoint, not only the final
  homogeneity and flatness conclusions.
- Framework countermodels prevent a completed patch calculation from supplying
  its own grounding, prevent exact grounding from supplying the patch route,
  and prevent declared theory/world patch claims from reconstructing the
  technical route. A separate sensitivity theorem proves
  that changing the context-selected model, initial condition, region,
  mechanism, either target, or any retained physical relation directly fails
  exact selected semantics. Each paper-local patch context owns all six
  indices. The framework additionally supplies a completed finite route with
  distinct homogeneity and flatness targets, rejects a coincident-target route
  and vacuous implication bridges, and directly proves that all six indices
  and relation families matter to the nonvacuous endpoint; this audits the
  shared semantics without adding a paper claim.
- The old-inflation failure route realizes the shared bubble-transition
  obstruction while retaining its first-order phase result, expansion
  dominance premise, and paper-local failure calculation as explicit inputs.
- The thermal-potential setup retains equation (1) as a literal
  positive-temperature family; its countermodel keeps positive coupling,
  symmetry-breaking scale, temperature, field magnitude, coefficients, and
  thermal-integral data while assigning a potential value inconsistent with
  the printed formula.
- The old-inflation expansion setup retains equation (2) and its approximate
  exponential scale-factor consequence as a nonvacuous supercooling-time
  family; its countermodel keeps positive vacuum density, scale factor, and
  expansion derivative while refuting the printed Friedmann rate.
- The paper-local fidelity matrix has **33 independently inhabited physical
  boundaries**. Its source-valued witnesses retain the complete radiative
  logarithm and thermal integral; exact versus near-CW quadratic coefficients;
  positive and subcritical bubble rates; independently supplied percolation;
  `9/10` converted volume without connectivity; rapid completion without
  adequate inflation; exact exponential expansion; saddle breakdown and
  multiple fluctuation paths; the full
  `phi_ddot + 3 H phi_dot + V' = 0` drag equation and its separately assumed
  overdamped limit; short versus long evolution; exactly sixty exponential
  e-foldings without
  observed containment; the source tuning restriction; distinct flatness;
  allowed thermal monopoles; globally present but unobserved domain walls;
  and independently open thermalization, baryogenesis, curvature, and
  perturbation-spectrum calculations. Each new source theorem has an explicit
  axiom-ledger check. No `Unit` truth table replaces these value-level
  non-implications.
- The bubble-transition adapter proves its complete applicability route
  separately. The shared output-led result retains setup and direct outputs,
  then reconstructs the competition calculation and incomplete-transition
  bridge.
- The raw standard-bubble route also realizes the ordinary
  `DirectStructuralBubbleCompletionObstructionExplanationAt` before an
  established endpoint is consumed. Its typed
  `AlbrechtSteinhardtBubbleCompletionDerivation` source relation retains the
  first-order phase, sufficient expansion, expansion dominance, and the
  paper-local old-inflation failure calculation. The source-sensitive adapter
  reconstructs the raw route and derives
  `DirectSourceStructuralBubbleCompletionObstructionExplanationAt` without
  borrowing the established obstruction or the distinct fluctuation-region
  patch route.
- The adapter defines a named exact bubble-transition model and proves
  retention of the selected model, initial condition, bubble-nucleation rate,
  broken phase, mechanism, consequence, and all five relation families.
  `bubble_transition_model_retains_all_physical_indices` exposes all six
  selected values directly. Expansion sufficiency, expansion dominance, and
  connected completion are scoped to that rate and phase rather than applying
  at arbitrary anonymous indices.
- Its theory/model/world grounding theorem requires the named exact selected
  first-order/expansion setup and selected theory/world roles, with no
  old-inflation competition calculation or output.
- The established bubble obstruction realizes all nine shared claims, and
  the grounded adapter transfers every claim to the selected theory and
  represented cosmology.
- The paper adapter separately exposes the direct nonvacuous bubble
  obstruction; changing any one of the six selected objects or five retained
  relation families destroys that endpoint in the framework audit.
- Scoped explanatory success is nonempty and initial-condition-relative; it
  is not promoted to a global solution.
- The hot-big-bang flatness diagnosis realizes shared fine tuning only through
  an explicit interpretation of `special` conditions that includes a
  nonempty natural baseline; the label alone is not the shared conclusion.
- The old standard-bubble failure and fluctuation-expansion solution retain
  their separately selected mechanisms and explicit unacceptability premise.
- The source-sensitive patch/bubble composition retains both independently
  sourced child routes and an explicit replacement comparison requiring
  unequal mechanisms; a missing-handoff countermodel rejects provenance
  inferred from the child explanations alone.
- The selected calculation, containing old-inflation theory, and represented
  cosmology are distinct, with checked theory/world transfer.
- Framework countermodels prevent the technical route from supplying its own
  grounding, prevent exact grounding from supplying the bubble route, and
  prevent declared theory/world claims from reconstructing it. A mutation
  audit detects changes to every selected index and retained relation through
  the exact selected-data predicate. Each old-inflation context owns its
  initial condition, selected bubble-nucleation rate, and broken phase. A
  finite framework witness additionally realizes the whole obstruction and
  scoped viability failure and directly checks all six selected objects and
  five retained relations without adding an Albrecht-Steinhardt premise.
- No `sorry`, `admit`, custom axiom, or proof-carrying source wrapper occurs.
- All repository source, policy, build, formal-logic, and axiom checks pass.
