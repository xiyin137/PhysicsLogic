# Wilson 1974 Formalization Target

## Primary source

Kenneth G. Wilson, *Confinement of Quarks*, Physical Review D 10 (1974),
2445-2459.

The archived original is:

- `references/paradigm/limits/wilson-1974/wilson-1974.pdf`

## Required formal content

`PhysicsLogic/Papers/Wilson1974.lean` must distinguish:

1. the finite-spacing Euclidean lattice construction from a continuum gauge
   theory;
2. compact angular link variables, including the selected-link equation-(3.4)
   gauge-potential transformation, equation-(3.6) finite-spacing rescaling,
   equation-(3.8) oriented plaquette phase, the plaquette action, and exact
   local gauge invariance;
3. the gauge-invariant closed-loop observable and the explicit
   representative-to-physical interpretation bridge;
4. the compact functional integral without a gauge-fixing term;
5. the extension from the Abelian example to compact non-Abelian groups;
6. the transfer-matrix construction, its Hermiticity, and the unresolved
   positive-spectrum condition for the Hamiltonian definition;
7. the strong-coupling expansion in which nonzero terms tile lattice
   surfaces bounded by the selected loop;
8. the leading minimal-area power and the full sum over spanning surfaces;
   the leading inverse-coupling exponent must be an explicit natural-number
   equality with the selected minimal surface's plaquette count `A/a^2`,
   rather than a label-only predicate; the selected scalar readout must also
   retain Wilson's printed leading
   `I_N(P) ~ (g^2)^(-A(P)/a^2)` behavior and its equivalent
   exponential area factor without promoting the source asymptotic to an
   exact equality;
9. area-law suppression separately from the physical bridge excluding a
   finite-mass isolated-quark threshold, retaining Wilson's small-hopping
   scope where quark vacuum loops are neglected; equation (4.7)'s normalized
   `I(P)=Z^-1 I_N(P)` factorization and equation (4.8)'s
   `c(P,g^2)=A(P)f(g^-2)+O(P)` correction must remain explicit,
   with equation (4.8) retained as Wilson's expectation rather than an
   established calculation;
10. the nearby-vacuum-loop shielding caveat: an isolated-loop area law and a
    separated-loop setup do not by themselves establish confinement when
    vacuum loops are not negligible;
11. the combined quark-loop and spanning-surface expansion, with structural
    resemblance to string models kept distinct from continuum equivalence;
12. the incomplete weak-coupling Gaussian analysis;
13. the expected strong/weak phase transition, the untrustworthy mean-field
    first-order suggestion, and the unestablished transition order;
14. confinement at finite lattice spacing separately from continuum
    confinement and recovered Euclidean or Lorentz invariance.

## Acceptance criteria

- The original paper anchors every substantive claim and inference step.
- Every route has a semantic realization theorem.
- Imported field-theory calculations occur as named proposition hypotheses.
- The finite lattice setup is exported as a source-map output and is the
  only upstream lattice context consumed by the transfer-matrix,
  strong-coupling, weak-coupling, and quark-loop stages.
- Coverage retains that inheritance in explicit route-local propositions:
  transfer, strong-coupling, quark-loop, and weak-coupling inputs pair their
  local content with the checked lattice premise, while the regulated
  continuum calculation pairs its local content with the checked finite
  confinement result.
- Implication-valued gauge, transfer, surface, area-law, binding, string,
  weak-coupling, and phase-comparison contracts remain independent named
  hypotheses. They are applied only by result steps together with their
  selected local inputs, rather than being falsely derived from an earlier
  route output.
- The strong-coupling surface route exports its selected setup and surface
  calculation as well as its conclusion, so the confinement result consumes
  the setup and calculation from the checked premise map of the result step
  that actually requires them.
- The surface calculation retains a typed plaquette-area count and leading
  inverse-coupling exponent; positive tiled area alone does not manufacture
  their equality.
- The strong-coupling scalar readout is tied to the exact selected lattice
  description, loop, minimal surface, coupling, spacing, plaquette count,
  and leading power before any printed formula package can be consumed.
- The surface package retains the numerical-factor-qualified
  `I_N(P) ~ (g^2)^(-A/a^2)` behavior through an explicit source
  asymptotic relation; Lean does not turn the tiling calculation into an
  exact evaluation of the full loop integral.
- The area-law package retains equation (4.7)'s normalized loop identity and
  equation (4.8)'s area-plus-perimeter correction inside an explicit
  author-expectation proposition; the latter is not promoted to a proved
  correction law.
- Source-map formula atoms are recovered from the exact strong-setup,
  surface-calculation, and area-calculation premises before the surface and
  confinement result steps consume them. A finite countermodel keeps a named
  strong-coupling output true while falsifying the printed leading formula.
- The finite-gauge calculation retains typed selected-site/link data and the
  displayed equation-(3.4), equation-(3.6), and equation-(3.8) value formulas.
  The selected finite-gauge coupling is upstream of the later strong/weak
  split, projection theorems expose all three formulas, and countermodels
  block named transformation, angular-link, or plaquette-action predicates
  from supplying those formulas by themselves.
- Every result step reconstructs its selected setup, inherited output, and
  independent contract from a checked premise map; coverage forbids
  ignored-premise certification and certificate-side output extraction.
- `all_routes_are_semantically_realizable` constructs the declared
  `routedArgument.routeIds` list from raw paper-local inputs; the preserved
  exhaustive name is a checked alias of that stronger statement.
- Transfer, surface, confinement, string, phase, and continuum coverage
  theorems consume exact transitive `routeDependencyIds` bundles. The raw
  all-routes theorem alone assembles those bundles from independently
  reconstructed predecessor routes.
- Gauge invariance does not silently become physical-state identification.
- An area-law predicate does not silently become confinement.
- The no-free-quark inference consumes the small-hopping,
  negligible-vacuum-loop scope; a nearby vacuum loop can otherwise shield a
  large loop, so the scope is not inferred from the area law.
- The strong-coupling lattice result does not silently become continuum QCD.
- The string-model resemblance does not become continuum string equivalence.
- Mean-field evidence does not establish the transition order.
- The nine directional paper-local countermodels are value-bearing: the
  selected gauge pair has zero orbit residual while equation (3.4) fails, the
  compact angular link and phase-one plaquette action respectively withhold
  equations (3.6) and (3.8), and the tiled-area witness retains `A/a^2=4`
  against leading power three. The normalized isolated loop is `1/2`, while a
  unit-separation nearby vacuum loop shields area four down to one; hopping
  and vacuum-loop weights one withhold the no-free-quark inference. Positive
  strong tension, zero weak tension, and an uncontrolled mean-field jump do
  not establish transition order, while nonzero scaling, Euclidean, and
  Lorentz residuals withhold continuum confinement. No proposition-pair or
  finite-gauge status truth table replaces these Wilson distinctions.
- The paper-local lattice construction, strong-coupling expansion, transfer
  matrix, quark-path semantics, and continuum discussion remain local.
- The narrower finite-regulator gauge-invariance component may be shared with
  Creutz 1980: finite spacing, compact integration, action and closed-loop
  invariance, and the no-gauge-fixing bridge remain explicit.
- The finite-spacing setup, calculation, and bridge prove a separate shared
  route-applicability theorem before the finite-regulator gauge conclusion is
  derived.
- The quantity-invariance and compact-integration adapters reconstruct the
  paper-local lattice setup from the shared finite-regulator setup before
  rerunning Wilson's calculation; the shared setup is not accepted and then
  ignored.
- The established finite-regulator result is output-led: it retains exact
  selected setup, action and loop invariance, and the no-gauge-fixing output.
  Named theorems reconstruct Wilson's calculation, compact-integration bridge,
  and complete route.
- The finite-spacing construction derives the direct
  `NonvacuousFiniteRegulatorGaugeInvarianceAt` proposition, so the finite
  setup, action and loop invariance, compact integration, and no-gauge-fixing
  output all hold at the selected model rather than only through
  implication-valued route fields.
- The raw finite-spacing route also realizes
  `DirectStructuralFiniteRegulatorGaugeInvarianceExplanationAt` for the exact
  selected action-and-loop phenomenon; the explanation requires exact selected
  model identity, not just the same spacing, action, and loop indices.
- `WilsonFiniteRegulatorGaugeDerivation.angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration`
  records the original journal pp. 2449-2450 angular-link gauge
  transformation, plaquette action, closed-path product, compact periodic
  integral, and no-gauge-fixing route. Its source-sensitive theorem
  reconstructs raw shared applicability before producing
  `DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt`; it
  does not consume the established shared endpoint or ordinary explanation.
- A named proof-free finite-regulator model retains the selected description,
  spacing, action, loop quantity, and all nine shared semantic relation
  families. The context owns all four indices and the named model is its
  `selectedCalculation`; its exact-retention theorem is checked before route
  completion.
- Representative-independent physical values still require an actually
  represented physical configuration and the separate orbit-completeness
  hypothesis.
- The finite-spacing calculation is kept distinct from the compact lattice
  gauge theory and the represented gauge-related configuration pair.
  Theory/model and model/world bridges ground the exact model together with
  its actual finite-spacing setup, without assuming the invariance calculation,
  no-gauge-fixing conclusion, or established route.
- The selected original and transformed configurations must explicitly
  be gauge related and represent the same physical configuration in the
  model/world grounding theorem.
- The final grounded result separately combines the independent grounding with
  Wilson's complete technical route and transfers all ten base claims.
- Representative-independent action and loop values transfer only in the
  stronger theorem that consumes the selected represented configuration and
  additionally assumes orbit completeness; that theorem transfers all
  fourteen extended claims.
- The narrower loop-area-to-linear-potential-to-confinement inference may use
  shared technical infrastructure only because Creutz 1980 independently
  realizes the same logical pattern.
- The loop-area adapter consumes Wilson's established finite-spacing gauge
  construction only after a separate paper-local admissibility theorem uses
  the controlled strong-coupling setup to validate the selected loop regime.
  Exact gauge invariance by itself supplies no area law or confinement claim.
- The strong-coupling loop, spanning surface, source configuration, positive
  tension, calculation, and interpretation bridges prove a separate shared
  route-applicability theorem. The established result is output-led: exact
  selected setup, area law, linear potential, and confinement. Checked
  eliminators reconstruct the surface-expansion calculation and both binding
  interpretation bridges.
- Wilson's small-hopping and negligible-quark-vacuum-loop premise remains
  paper-local. It is consumed before his binding bridge realizes the shared
  linear-potential and confinement bridges, rather than being promoted into
  the generic loop-area framework or silently omitted.
- The complete strong-coupling route derives
  `NonvacuousLoopAreaConfinementAt` at Wilson's named selected model, so the
  regulated regime, loop, spanning surface, source configuration, tension,
  area law, linear potential, and confinement all hold directly rather than
  only through implication-valued bridge fields.
- `WilsonLoopAreaConfinementDerivation.strongCouplingSpanningSurfaceExpansionAndBinding`
  is a proof-free source token for Wilson's journal pp. 2453-2455 derivation.
  `WilsonLoopAreaConfinementDerivationObtains` requires the lattice and gauge
  construction, strong-coupling and spanning-surface calculation, minimal-area
  law, small-hopping vacuum-loop scope, separated source loop, positive
  tension, and binding bridge. It does not absorb Wilson's later weak-coupling,
  string-resemblance, phase, or continuum claims.
- `strong_coupling_inputs_realize_source_structural_loop_area_confinement_explanation`
  combines that exact source relation with the raw applicable route. It does
  not appeal to the established confinement theorem or the ordinary structural
  explanation as a shortcut.
- `strong_coupling_inputs_realize_source_gauge_and_loop_area_explanations`
  retains both source-sensitive stages: Wilson's finite angular-link gauge
  construction and his later spanning-surface confinement route. The
  conjunction records the upstream dependency without making gauge invariance
  imply confinement.
- The source-order route also derives
  `NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt`, retaining
  the direct finite-spacing gauge child, established gauge route,
  admissibility bridge, loop setup, and direct confinement endpoint together.
- A named proof-free loop-area model retains the selected description, regime,
  loop, surface, quark-path configuration, tension, and all seven shared
  relation families. The context owns all six indices and the named model is
  its `selectedCalculation`; its exact-retention theorem is checked
  independently of the strong-coupling setup and route.
- The regulated loop calculation is not identified with either the
  finite-spacing gauge theory or the represented quark-antiquark
  configuration. Explicit theory/model and model/world bridges ground the
  exact selected model and actual strong-regime loop/surface/source/tension
  setup without assuming the lattice construction, surface-expansion
  calculation, area law, binding interpretation, or established route.
- The final grounded shared theorem separately combines that independent
  grounding with Wilson's complete strong-coupling route and transfers all eleven
  finite-regime claims but no continuum claim.
- Countermodels ground exact selected setup while withholding the area law and
  reject grounding from confinement outputs when selected setup is false. A complete six-index,
  seven-relation mutation audit are checked in the shared component; every
  mutation directly fails exact selected semantics.
- The shared loop-area component also contains a direct finite witness: every
  one of its six indices and seven relation families changes the realized
  nonvacuous confinement route itself.
- The finite-regulator shared component also contains a direct finite witness:
  every one of its four indices changes the realized base route, and every one
  of its nine relations changes an actually represented physical-value lane.
- The source-sensitive regulated-gauge/confinement composition preserves
  independent compact-link gauge and strong-coupling loop explanations plus
  Wilson's actual joining history: equations (3.4), (3.6), and (3.8),
  minimal-surface tiling, the complete spanning-surface sum, the selected
  leading-area and normalized-loop formulas, equation (4.8) only as an
  expectation, the small-hopping negligible-vacuum-loop scope, and selected
  quark-antiquark binding. It neither uses Creutz's SU(2) Monte Carlo fit nor
  promotes finite-spacing confinement to a continuum theorem.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
