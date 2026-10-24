# Haxel-Jensen-Suess 1949 Formalization Target

## Primary Source

O. Haxel, J. H. D. Jensen, and H. E. Suess, *On the "Magic Numbers" in
Nuclear Structure*, *Physical Review* **75** (1949), 1766. The original APS
PDF is archived at
`references/paradigm/nuclear/haxel-jensen-suess-1949/haxel-jensen-suess-1949-original.pdf`.

## Required Formal Content

The paper-local Lean semantics must distinguish:

1. the isotropic-oscillator first approximation;
2. the paper's definition of an isotropic-oscillator level by three
   orthogonal coordinate quantum numbers, encoded nonvacuously as
   `r = r1 + r2 + r3` for every occurring oscillator state in every
   group; the literal printed source-coordinate convention must remain
   distinct from actual zero-based Cartesian occupations
   `N = nx + ny + nz`, because Table I starts the `l = 0` ground shell at
   `r = 1`, so physical states instead satisfy `r = nx + ny + nz + 1`;
3. the printed oscillator groups `r = 1,...,7`, the complete group
   multiplicities `2, 6, 12, 20, 30, 42`, and cumulative totals
   `2, 8, 20, 40, 70, 112` through `r = 6`, with actual spatial degeneracies
   `1, 3, 6, 10, 15, 21`, two nucleon spin states,
   `2 * spatial_degeneracy = r * (r + 1)`, each group occupancy equal to
   `spin_states * spatial_degeneracy`, the closed cumulative equation
   `3 * cumulative = r * (r + 1) * (r + 2)`, and explicit addition of the
   actual group occupancy to its physically successive predecessor; the
   conventional zero-based excitation number is separately reconstructed as
   `N = r - 1`, yielding `N = 0,...,6`,
   `2 * spatial_degeneracy = (N + 1) * (N + 2)`, and
   `3 * cumulative = (N + 1) * (N + 2) * (N + 3)`; the first shell has
   exactly the physical occupation `(0,0,0)`, the three occupations
   `(1,0,0)`, `(0,1,0)`, and `(0,0,1)` belong to `r = 2`, and `r = 4`
   contains exactly ten physical `N = 3` Cartesian occupation triples;
4. anharmonic splitting by orbital angular momentum together with the
   paper's explicit opposite-parity rule between orbital `l` and oscillator
   quantum number `r`, encoded as a quantified modulo-two relation over
   orbital terms that occur in oscillator groups; under the reconstructed
   zero-based convention, `l % 2 = N % 2` rather than `l % 2 = r % 2`;
5. the selected Yukawa spin-orbit interaction;
6. splitting into `j = l +/- 1/2` terms, with the marked `d`, `f`, `g`,
   `h`, and `i` orbital values `l = 2,...,6`, doubled total-angular-momentum
   values `2j = 5,7,9,11,13`, and actual distinct level capacities
   `2j + 1 = 6,8,10,12,14`, rather than capacities inferred from names;
7. marked separation of the next group's highest-`j` member, with actual real
   energies satisfying `E_completed < E_high-j < E_residual-parent`, the
   checked successor-group relation, and the explicit rule that it joins the
   completed preceding group to close a shell;
8. the five explicit table-count equalities
   `8 + 6 = 14`, `20 + 8 = 28`, `40 + 10 = 50`,
   `70 + 12 = 82`, and `112 + 14 = 126`, together with the displayed
   closures 14, 28, 50, 82, and 126;
9. an explicit assembly bridge from the five closed-shell counts to the
   displayed pattern, followed by a checked erase-`14` projection to the
   common higher-closure pattern used by the Mayer/HJS shared adapter;
10. the projected calculated common higher-closure pattern, the observed
   pattern, and their empirical agreement as distinct propositions;
11. the qualified inference that the spin-orbit classification accounts for
   the observed magic numbers;
12. comparison with odd-mass spins and magnetic moments;
13. preference for the anharmonic oscillator over a potential well;
14. the deferred detailed account and absence of an exact many-body
   derivation.

## Shared-Layer Decision

Comparison with Mayer 1949 earns the common higher-closure route only.
The extra closure 14, oscillator-group classification, Yukawa interaction,
potential preference, and deferred detailed account remain paper-local.
The repeated doubled-`j` statement `j = l +/- 1/2` is shared separately as
`SpinHalfOrbitalPartnerRule`, because both primary-paper adapters use the same
two-branch natural-number proposition. The local
`JEqualsLPlusOrMinusHalf` name must delegate to that shared rule; the marked
HJS `d` through `i` values and table arithmetic remain paper-local.
Haxel-Jensen-Suess does not supply a second independent calculation of the
four-number shared pattern: the adapter must project it from the paper's
displayed `{14, 28, 50, 82, 126}` result by erasing `14`.
Its source-specific printed-coordinate convention,
`PhysicalCartesianOccupationSpectrumAt`, `physicalCartesianOccupationsOfState`,
`physicalCartesianOccupationStatesAt`, and `ReducedCartesianOccupationReadout`
also remain paper-local; the shared `SpinOrbitShellClosure` framework does not
import this source-specific oscillator bookkeeping.
The shared adapter uses the anharmonically split orbital scheme as the
pre-spin-orbit input; it does not identify that scheme with the isotropic
oscillator baseline.

The adapter context owns the selected nucleons, anharmonic orbital scheme,
spin-orbit scheme, common higher calculated and observed closure patterns,
and nuclear-shell regime, then constructs one named `selectedModel`. Its
retained central-field relation still requires both the isotropic baseline
and the paper's anharmonic splitting step. Thus the shared index is the post-
anharmonic pre-spin-orbit scheme without erasing the route that constructs
it.

The paper also directly exercises
`Paradigm.ExplanationModes.StructuralExplanationContext`. The satisfied
paper-local constraint retains the selected oscillator/anharmonic/spin-orbit
classification, the printed oscillator table, all five marked high-`j`
separations, the checked marked `j = l + 1/2` instances, all five
completed-group-plus-next-highest-`j` count rules, and the explicit
count-to-pattern assembly bridge.
Its explained phenomenon
is only the displayed calculated pattern `{14, 28, 50, 82, 126}`. The later
empirical agreement and the deferred detailed account are not part of that
structural conclusion. The source does not specifically promise an exact
many-body derivation, and the formal result does not add that assertion.

## Effective Spectrum And Actual Filling

Each parent orbital supplies one central energy E0 and effective coefficient c.
The reconstructed fixed-orbital interaction gives
`E_high=E0+c*l/2`, `E_low=E0-c*(l+1)/2` for l>0.
It implements the assumed spin-orbit splitting, not a microscopic Yukawa-force
or radial-matrix-element calculation performed in the letter. The selected
high-j terms carry their actual parent-orbital identity into these formulas.

The marked-placement predicate now requires
`E_completed < E_high < E_residual <= E_low`.
The completed edge bounds both physical branches of every occurring orbital
in the completed oscillator prefix. The residual edge bounds every remaining
parent-group branch, including other orbitals' s or higher-j levels; only the
marked higher-j branch is removed. These are quantified physical predicates,
not names attached to unconstrained real numbers.
Consequently it forces the nuclear coefficient sign c<0. An independently
assigned residual edge is not enough: a reversed d doublet with E0=4,c=1 has
E_high=5 and E_low=5/2, so 0<5<6 does not make 6 a valid lower bound.

A constructed eight-state core and d/s spectrum has an isolated d5/2 term
and occupation 14 at chemical potential 2. Another has negative coupling
and the same high-j capacity six, but its competing s level lies lower and
the occupation is 16. Both are finite effective controls, not empirical
nuclear fits. They retain the paper-local 14 count without exporting it to
Mayer's shared higher-closure sequence.

The shared higher-`j` relation is realized only by combining the marked
splitting with actual real energetic placement and the four source-local
higher-closure calculations. Partner splitting, source/destination group
labels, and shell-count arithmetic by themselves do not satisfy the adapter.
The paper-local route also retains the lower `d_5/2` count `8 + 6 = 14`, but
that extra closure is not promoted. In particular, the `i_13/2` term belongs
to the seventh printed group while its energy lies above the completed sixth
group and below the residual seventh-group levels, producing
`112 + 14 = 126`; those two group roles and all three energies remain
distinct.

The paper-local established level classification retains the five
orbital-to-`j` provenance facts as well as the multiplicities. It also keeps
the nonvacuous three-coordinate oscillator rule
`r = r1 + r2 + r3` for every occurring state before the anharmonic
classification, then keeps
the marked orbital values and doubled-`j` values, then proves that the five
selected terms satisfy the explicit doubled form of `j = l + 1/2`; the
broader `j = l +/- 1/2` disjunction remains visible instead of being hidden
inside the term names. The shared partner-splitting relation consumes that
checked rule together with the paper-local partner-splitting predicate. The closure route extracts that retained
classification from its checked step premise map before applying the
marked-filling calculation. The successor-group energy placement is derived
as an independently reviewed intermediate conclusion and then consumed by
the closure result; both the paper-local structural explanation and the
shared nuclear-shell reordering adapter preserve it. The qualified assessment
route recovers the established closure package from its own checked premise
map. Route
certificates establish only that those predecessor claims are available;
neither route may replay them as fresh hypotheses.
At the route boundary, each dependent theorem consumes the exact transitive
`routedArgument.routeDependencyIds` bundle computed from the source graph:
closure receives `[.levelClassification]`, while assessment receives
`[.magicClosures, .levelClassification]`. Only
`all_routes_are_semantically_realizable` assembles those bundles from raw
source inputs; `route_semantic_realization_is_exhaustive` remains an alias
rather than a second weaker entry point.

`established_magic_closures_exhibit_nonvacuous_shared_spin_orbit_shell_closure`
projects the completed shared route to the direct model-native proposition
containing the actual anharmonic shell setup, Yukawa splitting outputs,
marked-high-`j` filling calculation, empirical match, and qualified
explanatory conclusion.
That endpoint also realizes the shared mechanistic explanation of the
observed higher-closure pattern. This projection uses the calculated/observed
comparison as prediction and the qualified spin-orbit account as a separate
organized-production relation; it does not replace the paper's structural
explanation of the displayed calculated five-number pattern or assert a
historically novel forecast.
The shared established result itself retains these inhabited outputs rather
than the implication-valued calculation, comparison, and interpretation
functions; the complete route remains reconstructible by theorem.
`hjs_inputs_realize_selected_spin_orbit_shell_closure_setup` separately
combines exact model retention with the valid independent-particle anharmonic
central-field setup and supplies that exact pre-output boundary to both route
applicability and grounding.

## Acceptance Criteria

- Classification, closure counting, and qualified assessment are separate
  checked routes.
- Oscillator groups retain independent natural-valued spatial occupancy,
  nucleon spin multiplicity, complete group occupancy, predecessor-group
  identity, and cumulative occupancy. The `r = 1,...,6` spatial counts are
  exactly `1,3,6,10,15,21`, the spin multiplicity is exactly two, and their
  products reproduce the six printed complete-group capacities.
- Each cumulative column entry satisfies both the explicit closed counting
  equation and, after the initial group, addition of the actual new shell
  occupancy to the immediately preceding oscillator group's occupancy.
- Every marked `d5/2`, `f7/2`, `g9/2`, `h11/2`, and `i13/2` term has an
  independently retained capacity satisfying `capacity = 2j + 1`; the
  classification and established magic closures retain those actual five
  physical capacity equations.
- None of the three source counting relations is an opaque structure field:
  oscillator-group counting, cumulative shell filling, and marked `j`-term
  counting are derived propositions over the selected physical value fields.
- A concrete `r = 4`, `spatial = 10`, `spin = 2`, `group = 20`,
  `predecessor r = 3`, `predecessor cumulative = 20`, `cumulative = 40`,
  `2j = 7`, `capacity = 8`, `magic = 28` model realizes the full original
  counting and closure mechanism without empty carriers or label-only truth
  assignments.
- Additional value-backed countermodels distinguish printed group occupancy
  from two physical spin states and spin doubling, two spin states from the
  three-dimensional spatial degeneracy, group occupancy from cumulative
  filling, correct arithmetic from the immediately preceding physical group,
  an `f7/2` label from its eight-state capacity, and correct marked capacity
  from actually completing the twenty-eight-particle shell.
- The oscillator-table, classified-level, and displayed-magic-closure source
  atoms independently expose their respective counting, `2j + 1` capacity,
  and full counting-to-closure semantics.
- The paper's positive shell labels remain separate from modern zero-based
  excitation numbers: `N + 1 = r`, the seven labels give `N = 0,...,6`,
  and the source's opposite `r`/`l` parity becomes matching `N`/`l` parity.
  The source's explicit three-coordinate `r` equation is preserved separately;
  the zero-based conversion is identified as a reconstructed step, not a
  verbatim equation from the letter.
- The literal `r = r1 + r2 + r3` source equation and the actual physical
  equation `N = nx + ny + nz` are retained simultaneously over distinct
  coordinate triples, with `r = nx + ny + nz + 1` and a proof that no
  occurring oscillator state can identify its printed and physical triples.
- The `r = 1`, `l = 0` ground shell has exactly the actual `(0,0,0)`
  occupation; the three one-quantum triples belong to `r = 2`, and the
  `r = 4`, `N = 3` shell retains all ten actual Cartesian triples.
  Their finite occupation set is complete, every member has an occurring
  state, and its cardinal equals the physical spatial degeneracy.
- Five independently inhabited countermodels distinguish printed ground
  coordinates from physical ground occupations, physical ground occupations
  from printed coordinates, a selected correct occupation from complete
  enumeration, complete enumeration from a false spatial count, and the
  one-based ground label from three spurious ground states.
- The oscillator-table, classified-level, and displayed-magic-closure atoms
  retain the actual Cartesian occupation spectrum; the oscillator-table atom
  additionally exposes the unique zero-occupation ground state.
- Dependent closure and assessment routes recover their established
  predecessor results from `ClaimsHold` instead of mining route certificates
  or accepting independent copies of the classification or closure conclusion.
- The source map proves both the immediate predecessor graph and its exact
  transitive dependency closure. Dependent route theorems accept only their
  computed `routeDependencyIds` bundle, while the raw all-routes theorem
  assembles those bundles in dependency order.
- The printed-table, spin-orbit, marked-filling, and empirical-assessment
  contracts remain independent source hypotheses; only result steps apply
  them to the selected setup or certified predecessor result.
- Every source-map atom has proposition-valued paper semantics.
- The `displayedMagicClosures` source atom means both the established closure
  calculation and its structural-explanation realization, rather than a
  prose label attached to the closure data.
- The established level classification retains the printed opposite-parity
  `r`/`l` rule as the explicit relation `r % 2 != l % 2`, retains concrete
  occurrences for the five marked orbital terms, projects the resulting five
  parity facts, retains the five orbital-to-`j` provenance facts, and makes
  the structural explanation consume them rather than hiding the rule inside
  an anharmonicity label.
- The oscillator table retains the source equation `r = r1 + r2 + r3` as
  a nonvacuous relation over occurring states in every oscillator group; the
  classified result projects that relation, its witness theorem combines
  occurrence with the checked sum equation, and printed labels alone are
  refuted as sufficient.
- The printed oscillator-table route retains the seven `r` labels, six
  complete group multiplicities, and six cumulative totals as proposition-valued
  facts; the five closure counts consume the relevant cumulative total and
  high-`j` multiplicity together with the closed natural-number equality.
- The five closure counts do not themselves masquerade as a set-valued
  conclusion: an explicit assembly bridge is consumed to derive the displayed
  five-number pattern, and a checked erase-`14` projection supplies the
  common higher pattern used by the shared adapter.
- All five marked `d`, `f`, `g`, `h`, and `i` terms retain the real
  predecessor-edge, shifted-term, and residual-parent energies. Their
  strict `E_completed < E_high-j < E_residual-parent` inequalities and
  successor-group labels form a separately sourced conclusion that is
  consumed by shell filling, retained by the completed result, and required
  by both structural explanation and shared higher-closure reordering.
- An actual `r = 3` predecessor and `r = 4` parent with the shifted term
  incorrectly above the residual parent-group edge proves that correct
  oscillator-group labels do not supply the physical energy displacement.
- The selected `d`, `f`, `g`, `h`, and `i` terms retain their concrete
  orbital values and doubled total-angular-momentum values; a checked theorem
  derives the marked `j = l + 1/2` instances of the paper's
  `j = l +/- 1/2` rule.
- The paper-local `JEqualsLPlusOrMinusHalf` predicate delegates to shared
  `SpinHalfOrbitalPartnerRule`; it does not re-duplicate disconnected
  arithmetic. The shared rule retains both lower- and higher-`j` branches,
  while the concrete marked HJS values remain local.
- The context owns all six selected indices and all twelve relation families;
  changing any of them invalidates its exact semantics, and the route
  explicitly consumes its exact-semantics certificate.
- A nonvacuous finite framework witness realizes the complete route with
  distinct scheme and pattern roles, and direct activity theorems make every
  retained index and relation destroy the direct nonvacuous proposition.
- Implication-valued calculation, comparison, and interpretation contracts
  without the shell setup do not count as an inhabited closure route.
- The established shared result realizes all seventeen canonical shell-closure
  claims, including the exact selected setup and directional higher-`j`
  regrouping, without identifying
  the oscillator/Yukawa construction with Mayer's square-well ordering.
- The projected calculated and observed patterns, empirical match, explanatory bridge,
  and explanatory conclusion remain logically distinct.
- The completed Haxel-Jensen-Suess route realizes the shared mechanistic
  explanation of the observed pattern without identifying it with the
  structural explanation of the calculated pattern; empirical prediction
  alone is refuted as sufficient by a finite shared countermodel.
- `hjs_source_inputs_realize_structural_spin_orbit_closure_explanation`
  executes the shared route as an ordinary explanation without requiring
  provenance. The stronger
  `hjs_source_inputs_realize_source_structural_spin_orbit_closure_explanation`
  retains the typed oscillator-table, high-`j` splitting, filling, and
  assessment derivation, exposes it, and entails the ordinary explanation
  when provenance is forgotten.
- The classification, printed table, and marked-filling calculation realize a nonvacuous
  structural explanation of the displayed calculated pattern, while checked
  countermodels block promotion to empirical agreement or exact many-body
  establishment.
- All seven paper-local countermodels retain finite source-shaped values. The
  structural witness satisfies `8 + 6 = 14`, `20 + 8 = 28`,
  `40 + 10 = 50`, `70 + 12 = 82`, and `112 + 14 = 126`, assembles the
  calculated list, and still withholds both empirical agreement and exact
  many-body establishment. The remaining witnesses retain the printed
  oscillator total, high-`j` multiplicity, `2j + 1` count, three-coordinate
  `r` equation, displayed/observed lists, marked reordering, schematic
  potential preference, positive nuclear force-range and radius scales, and
  separate one-body, residual-interaction, and claimed exact many-body energies.
  No countermodel is a literal `True`/`False` witness.
- A checked composition route feeds the structurally derived displayed
  pattern into the separate empirical-and-scope assessment to recover the
  paper's qualified complete result.
- Theory/model/world grounding requires the exact selected Haxel-Jensen-Suess
  model and its valid independent-particle anharmonic central-field setup,
  exhibited by
  `hjs_inputs_realize_selected_spin_orbit_shell_closure_setup`, but is
  independent of the Yukawa spin-orbit calculation, filling result, empirical
  comparison, explanatory interpretation, and established closure.
- The selected setup can ground with no spin-orbit output, while downstream
  shell-closure output declarations without that exact setup cannot ground.
- The grounded Haxel-Jensen-Suess adapter transfers every canonical claim to
  the selected shell theory and represented odd-mass nuclear systems.
- Checked converse models separate grounding from technical route completion
  in both directions.
- The final result retains both controlled-model and deferred-detail status.
- Exhaustive coverage starts from five raw setup, table, classification,
  closure, and assessment inputs, constructs the exact dependency bundles,
  and then constructs all three route certificates in dependency order rather
  than assuming completed routes.
- Source, policy, build, formal-logic, and axiom audits pass.

## Original-Source Evidence And Countermodel Audit

The original table supplies the `r = 4` high-j source group, its completed
`r = 3` destination, the `f7/2` multiplicity `8`, and the `20 + 8 = 28`
closure. The displayed five-number pattern includes `14`; only
`28, 50, 82, 126` are independently shared with Mayer.

The paper says the nuclear-force range is not notably smaller than the
nuclear radius. Unit positive range and radius scales and unit one-body and
residual-interaction energies are logical countermodel witnesses, not
measured nuclear quantities or an exact many-body derivation.
`reported_f_shell_reordering_and_force_range_are_realized` checks the
source-valued oscillator regrouping together with this qualified scale witness.
