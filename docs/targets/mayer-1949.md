# Mayer 1949 Formalization Target

## Primary Source

Maria Goeppert Mayer, *On Closed Shells in Nuclei. II*, *Physical Review*
**75** (1949), 1969-1970. The original APS PDF is archived at
`references/paradigm/nuclear/mayer-1949/mayer-1949-original.pdf`.

The upper left column of p. 1969 belongs to Feenberg, Hammack, and Nordheim's
preceding *Note on Proposed Schemes for Nuclear Shell Models*, not Mayer.
Its original is archived alongside Mayer's solely to verify attribution.
Mayer's title, author block, own text and Tables I-II define the source scope;
the neighboring letter and the p. 1970 erratum are excluded. In particular,
the neighboring discussion of competing schemes, Coulomb corrections,
many-body improvements, and an unresolved spin-orbit mechanism is not an
input or conclusion of this formalization.

## Required Formal Content

The paper-local Lean semantics must distinguish:

1. odd-nucleus spin and magnetic-moment evidence from the shell calculation;
2. the selected one-nucleon square-well level scheme;
3. spin-orbit splitting into `j = l +/- 1/2` partners, with the selected
   `f`, `g`, `h`, and `i` pairs retaining common orbital values
   `l = 3,4,5,6` and doubled total-angular-momentum values
   `2j = 7/5, 9/7, 11/9, 13/11`, plus real binding-energy values and
   strict inequalities proving that each higher-`j` partner is more tightly
   bound than its lower-`j` partner; Mayer's distinct assumption that
   spin-orbit coupling increases with orbital angular momentum is retained as
   strictly increasing positive partner binding-energy gaps
   `Delta B_f < Delta B_g < Delta B_h < Delta B_i`, where
   `Delta B = B(j_high) - B(j_low)`;
4. separation of the selected high-`j` levels from their parent groups and
   the absence of unrelated major crossings, with that higher-`j` level-order
   output kept as a distinct proposition consumed by filling;
5. Mayer's qualification that levels within a shell are close and need not
   follow the exact order of Table I, while same-`l` spin-partner order is
   still maintained;
6. the capacities 8, 10, 12, and 14 of the selected high-`j` levels,
   retained as Table I instances of `number of states = 2j + 1`
   using the stored doubled-`j` values;
7. ordered filling, an explicit bridge to the full displayed shell sequence
   `{2, 8, 20, 28, 50, 82, 126}`, and a checked projection to the shared
   higher closures `{28, 50, 82, 126}`;
8. the projected calculated closure pattern, the observed enhanced-stability
   pattern, and their empirical agreement as distinct propositions, with the
   empirical-comparison setup assembled only from the calculated closure and
   independently supplied observed stability;
9. the qualified inference that the spin-orbit scheme accounts for the
   observed higher closures;
10. Table II's evidence scope: known and unambiguous assignments through 83,
    limited data beyond 83, and the qualified report that no later exceptions
    appear;
11. isotope assignments, explicit exceptions, the near-degenerate
    `h11/2`-`3s` thallium crossing, the pair-only `h11/2` caveat, isomerism,
    and parity checks;
12. the qualified closure and shell-end isomerism interpretations, retaining
    Mayer's own evidence, ordering, and expected-parity qualifications.

## Source-Valued Spectroscopy And Effective Spectrum

The selected source reports retain Z, A, doubled nuclear spin, an optional
moment-derived orbital l, and the source confidence qualifier. They are:
Na-23: spin 3/2, no supplied l; Mn-55: spin 5/2, no supplied l;
Co-59: spin 7/2 with l=4; Nb-93: spin 9/2 with l=4;
Eu-153: spin 5/2 with l=3; Mo-95: the doubtful reported spin 1/2.
No l is not l=0. The I=j single-particle identification is conditional.
Mn-55 does not determine an f5/2 assignment; its spin also permits d5/2
with opposite orbital parity. Co-59 and Eu-153 are orbital-assignment
exceptions despite agreeing with the expected spin. Mo-95 is a reported
discrepancy, not a confirmed exception. The six records are not substituted
for the source's global compiled-data interpretation.

For a fixed parent orbital, the reconstruction uses
`E(j)=E0+c[j(j+1)-l(l+1)-3/4]/2` and binding energy `B=-E`.
Both members share E0 and c; the lower partner exists only for l>0.
The resulting gap is `E_low-E_high=-c(2l+1)/2`. Nuclear ordering requires
c<0, but increasing f/g/h/i gaps do not require increasing |c|.
The angular model is an effective realization, not a microscopic force or
radial calculation performed in Mayer's letter.

Interaction-derived counterexamples replace the two independently assigned
energy-order witnesses in the fidelity matrix. A constructed 20-state core
plus f and p doublets fills 28 states at chemical potential 1 for f-coupling
-1, but 26 for +1, with the same angular labels and capacities. Those energies
are dimensionless logical controls, not measured nuclear levels. The matrix
also checks constant-coupling gap growth and all four evidence distinctions.

## Shared-Layer Decision

Comparison with Haxel-Jensen-Suess 1949 earns only the route from a selected
central-field shell description, through spin-orbit partner splitting,
higher-`j` lowering and reordering into the preceding shell, multiplicity and
filling calculations, to the common
higher closures, empirical comparison, and explicit explanatory bridge.
The repeated doubled-`j` statement `j = l +/- 1/2` is shared separately as
`SpinHalfOrbitalPartnerRule`, because both primary-paper adapters use that
same two-branch natural-number proposition. Mayer's local
`JEqualsLPlusOrMinusHalf` name delegates to it; her Table I capacities,
level order, isotope evidence, and qualifications remain paper-local.
Mayer's full displayed shell sequence is assembled first; the common
four-number Mayer/HJS pattern is a checked projection, not a second
independent filling premise.
Mayer's real-valued decreasing-binding-energy interpretation, qualified table
order, strictly increasing selected `f/g/h/i` binding-energy gaps, detailed
table, Table II evidence boundary, limited post-83 data,
near-degenerate crossing, pair-filling caveat, isotope assignments, exceptions,
isomerism, and expected parity remain local. Her adapter's shared
higher-`j` reordering relation nevertheless retains all four actual
binding-energy inequalities, so the technical framework cannot acquire a
Mayer realization from spectroscopic labels and opaque favored-partner
predicates alone.

The adapter context owns Mayer's nucleons, square-well scheme, strong
spin-orbit scheme, common higher calculated and observed closure patterns,
and nuclear-shell regime, then constructs one named `selectedModel`. The model
retains the twelve paper-local relation families supplying those indices'
physical meanings. `mayer_inputs_realize_selected_spin_orbit_shell_closure_setup`
combines its exact-semantics certificate with the valid independent-particle
square-well setup and supplies that exact boundary to both the shared route and
grounding.
`established_shell_closure_exhibits_nonvacuous_shared_spin_orbit_shell_closure`
projects the completed route to the direct model-native proposition containing
the actual shell setup, spin-orbit outputs, filling calculation, empirical
match, and qualified explanatory conclusion.
That endpoint also projects to a shared mechanistic-explanation context: the
nucleon species, spin-orbit reorganization, and reorganized shell scheme
realize the mechanism, while the calculated/observed match supplies prediction
and Mayer's qualified interpretive result separately supplies physical
production of the observed closure pattern. Prediction here is model-level
agreement, not a claim of prospective historical novelty.
The shared established result itself retains those inhabited outputs rather
than the implication-valued calculation, comparison, and interpretation
functions; the complete route remains reconstructible by theorem.

## Acceptance Criteria

- Every main route terminates in a checked Lean theorem.
- Every source-map route has an exhaustive semantic realization.
- The all-routes theorem reconstructs all four route certificates in source
  order from eleven raw spin-evidence, shell-filling, empirical-assessment,
  ordering-qualification, and interpretation inputs. Its exhaustive corollary
  accepts no completed route certificate.
- Exact calculations remain explicit theorem hypotheses.
- The selected partner names do not carry the physics by themselves: their
  common `l` values and doubled-`j` values are retained, and a checked
  theorem derives all eight selected instances of `j = l +/- 1/2`.
- The paper-local `JEqualsLPlusOrMinusHalf` predicate delegates to shared
  `SpinHalfOrbitalPartnerRule`; it does not re-duplicate disconnected
  arithmetic. The shared rule retains both lower- and higher-`j` branches,
  while Mayer's selected partner table remains local.
- The source's statement that higher-`j` partners are favored is a checked
  real-valued physical claim: the selected `f`, `g`, `h`, and `i` partners
  have greater doubled angular momentum and strictly greater binding energy
  than their respective lower-`j` partners. Shell filling consumes that
  separately sourced conclusion, the established closure retains it, and the
  shared Mayer reordering adapter cannot erase it.
- A correctly assigned `f7/2` versus `f5/2` pair with reversed binding
  energies proves that the angular-momentum labels alone do not determine the
  physical direction of spin-orbit reordering.
- Table I's four high-`j` state counts are retained as
  `twiceJ + 1 = capacity` formulae tied to the same selected orbitals and
  physical capacity predicates used by filling. The shell result retains
  these formulae through a source-map step. A reduced countermodel retains
  the correct `f7/2` assignment but an incorrect state count, while a second
  retains a correct `2j + 1` count with an incorrect orbital assignment;
  neither quantum-number nor capacity semantics may be supplied by a name.
- Ordered filling does not directly smuggle in the shared four-number
  pattern: an explicit assembly bridge yields the full displayed sequence,
  and a checked erase-`2`/erase-`8`/erase-`20` projection yields the
  Mayer/HJS common higher subset.
- The context owns all six selected indices and all twelve relation families;
  changing any of them invalidates its exact semantics, and the theory and
  world interpretations reject models that merely reuse the labels with
  altered semantics.
- A nonvacuous finite framework witness realizes the complete route with
  distinct scheme and pattern roles, and direct activity theorems make every
  retained index and relation destroy the direct nonvacuous proposition.
- Implication-valued calculation, comparison, and interpretation contracts
  without the shell setup do not count as an inhabited closure route.
- The source map supplies implication-valued calculation and interpretation
  contracts independently, then applies them only at result steps. In
  particular, shell filling consumes the established high-`j` level-order
  output rather than a bare partner-splitting label, and isotope assessment
  assembles its setup from the certified shell result plus independent
  observed stability.
- Semantic coverage reconstructs every nonempty result step from its exact
  `ClaimsHold` premise map. Route certificates establish availability only:
  isotope assessment does not accept a fresh shell-closure result, and the
  qualified conclusion does not accept fresh spin, shell, or empirical
  results.
- The empirical-result theorem consumes the retained crossing and pair-filling
  evidence named by the source rule, rather than replaying the raw ordering
  calculation after that evidence has already been established.
- The established shared result realizes all seventeen canonical shell-closure
  claims, including exact selected semantics, the exact selected setup,
  scheme-relative higher-`j`
  reordering, separate calculated and observed patterns, their comparison,
  the explanatory bridge, and its conclusion.
- Theory/model/world grounding requires the exact selected Mayer model and
  its valid independent-particle square-well setup, exhibited by
  `mayer_inputs_realize_selected_spin_orbit_shell_closure_setup`, but is
  independent of the spin-orbit calculation, filling result, empirical
  comparison, explanatory interpretation, and established closure.
- The grounded Mayer adapter transfers every canonical claim to the selected
  square-well shell theory and represented odd-mass nuclear systems.
- Checked converse models separate grounding from technical route completion
  in both directions: the selected setup can ground without any spin-orbit
  output, while downstream output declarations without the selected setup
  cannot ground.
- Empirical fit does not become an exact many-body derivation.
- The final conclusion retains only Mayer's closure and isomerism
  interpretations, not the neighboring letter's open theory discussion.
  `complete_result_retains_mayers_evidence_and_ordering_qualifications`
  checks that the correction preserves all the selected actual source
  qualifications. The source graph retains interpretive inference without
  importing an unsupported open-obligation status.
- Empirical agreement alone does not become the spin-orbit explanation.
- The completed Mayer route realizes the shared mechanistic explanation only
  after its qualified account bridge is supplied; a finite shared countermodel
  retains empirical prediction while denying that bridge and the explanation.
- `mayer_source_inputs_realize_structural_spin_orbit_closure_explanation`
  executes the shared route as an ordinary explanation without requiring
  provenance. The stronger
  `mayer_source_inputs_realize_source_structural_spin_orbit_closure_explanation`
  retains Mayer's typed square-well, strong-spin-orbit, filling, and
  qualified-data derivation, exposes it, and entails the ordinary explanation
  when provenance is forgotten.
- The report of no exceptions beyond 83 remains paired with limited data and
  does not become a claim of complete post-83 evidence.
- Calculated closures do not become an exact within-shell Table I ordering.
- Every paper-local non-implication uses a finite value-backed readout:
  ordered, displayed, and observed closure lists; within-shell order;
  supported and known assignments; sampled and available post-83 cases;
  reported exceptions; separate one-body, residual-interaction, and claimed
  exact many-body energies; and distinct spin, orbital parity, level-energy,
  and adjacency-gap data. No countermodel is a literal `True`/`False` witness.
- Source, policy, build, formal-logic, and axiom audits pass.

## Original-Source Evidence And Countermodel Audit

The boundary `83`, the `h11/2` and `3s1/2` spin and orbital assignments,
their opposite parities, and the thallium-203/thallium-205 crossing are
source evidence. The finite `20` versus `18` assignment counts, `12` versus
`3` tail counts, unit one-body and residual-interaction energies, and zero
adjacency-gap bound are logical countermodel witnesses, not historical
measurements. The two positive source-aware witnesses are
`reported_evidence_boundary_retains_nonzero_many_body_interaction` and
`source_h_and_s_levels_realize_isomerism_adjacency`.
The energy countermodel is only an independent diagnostic against inferring
exact many-body energies from a finite assignment fit. It is not an original
Mayer assertion of a residual interaction or an unresolved theory claim.
