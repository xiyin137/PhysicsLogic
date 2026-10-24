# Strominger-Vafa 1996

## Source

- Andrew Strominger and Cumrun Vafa, *Microscopic Origin of the
  Bekenstein-Hawking Entropy*.
- arXiv:hep-th/9601029v1, submitted January 5, 1996.
- Original author TeX: `https://arxiv.org/e-print/hep-th/9601029v1`.
- Stable v1 PDF: `https://arxiv.org/pdf/hep-th/9601029v1`.

## Local Archive

- `references/paradigm/string-theory/strominger-vafa-1996/strominger-vafa-1996-v1.pdf`:
  original 11-page v1 PDF, SHA-256
  `1450fbb73822dd39b8a3cb02424f43291d5dc2367a65cbf2ac8c82db5f593bc4`.
- `references/paradigm/string-theory/strominger-vafa-1996/strominger-vafa-1996-v1.tex.gz`:
  original v1 author source, SHA-256
  `c8f67a591b471f6ae04fdc1bfc805b11de9de6dfe5af24848be9a1a0a1ed84c0`.
- `references/paradigm/string-theory/strominger-vafa-1996/strominger-vafa-1996-v1.tex`:
  decompressed author TeX, SHA-256
  `dfa58c0f00b1cc088e4c5018484e8bb76f306d6fdde0df4bf8fbb33dee668448`.
- `references/paradigm/string-theory/strominger-vafa-1996/inspire-metadata.json`:
  INSPIRE record 415163, SHA-256
  `2da5706f08b600a3974e0a702d0a6589fe0652decbab8e011261a4e38b8331c0`.

## Why This Benchmark

This paper independently repeats Witten 1982's protected-value inference while
using different physics. It therefore earns a narrow shared technical
framework for transporting an indexed prediction across regimes. It also
tests whether the formalization can keep four claims separate:

1. the macroscopic black-hole area and entropy calculation;
2. the weak-coupling D-brane BPS counting calculation;
3. topological protection of elliptic-genus growth across coupling;
4. leading large-charge agreement rather than exact finite-charge equality.

## Scope

### Macroscopic Route

- select type II theory on `K3 x S1` with five noncompact dimensions;
- retain nonzero `Q_H` and `Q_F` and the quarter-BPS extremal sector;
- import the constant-dilaton near-horizon and extremal metric calculations;
- derive the horizon area and Bekenstein-Hawking entropy formulas;
- require both charges large for reliability against loop and sigma-model
  corrections.

### Microscopic Route

- represent wrapped D1/D3/D5 configurations and the worldvolume-spacetime BPS
  correspondence;
- use the selected verified symmetric-product cases and their sufficient
  dimension-growth input for the microscopic calculation, while retaining the
  general symmetric-product identification only as a conjectural scope claim;
- distinguish the actual BPS degeneracy from the moduli-independent weighted
  elliptic genus;
- retain the paper's statement that both have the same leading growth for its
  purpose;
- identify circle momentum with `Q_H`;
- import the central-charge and level calculations, while retaining the
  displayed Cardy logarithmic growth 2 pi sqrt(n c / 6) and the selected
  substitutions c = 6(Q_F^2/2+1) and n = Q_H;
- derive indexed weak-coupling growth
  `2 pi sqrt(Q_H (Q_F^2/2 + 1))`.

### Protected Transport

- keep the weak D-brane and strong black-hole descriptions distinct;
- require an actual weak-to-strong connection;
- require elliptic-genus protection and equality of the indexed value;
- use an explicit transfer calculation;
- consume the large-charge reliability of the strong black-hole description,
  not the separate Bekenstein-Hawking entropy calculation;
- derive the same indexed growth in the strong-coupling target regime;
- establish separate theory/model/world grounding for the shared route.

A setup-only adapter precedes the transport route. It retains the wrapped
D1/D3/D5 BPS source, weak-description reliability, and both the large-charge
condition and semiclassical reliability of the strong black-hole target. It
uses no indexed-growth calculation, connection, protection, transfer rule, or
established result. Grounding consumes this setup certificate rather than a
bare exact-model equality.

After the original v1 pp. 6-7 weak/strong route is consumed, the output-led
established result is exact model selection plus
`NonvacuousProtectedIndexTransportAt`. The direct proposition keeps the weak
and strong descriptions, source growth, coupling connection, topological
protection, and target growth together without identifying the elliptic genus
with black-hole entropy. It also preserves the paper's warning that the
actual BPS count may depend on moduli even though the weighted elliptic genus
is moduli independent; only their common leading growth is compared.

`paper_inputs_realize_structural_protected_index_explanation` uses the same
granular weak-D-brane calculation, reliable strong target, coupling
connection, elliptic-genus protection, and indexed-growth equality to explain
the situated strong-description indexed prediction. The explained phenomenon
is not an unweighted BPS degeneracy and not the Bekenstein-Hawking entropy;
those enter only through the paper's separate counting and controlled
large-charge comparison routes.

The source-sensitive projection retains the original derivation rather than
only this common endpoint. Its typed relation includes the selected
microscopic route, the possible moduli dependence of the actual BPS count,
weak/strong connection and protection, perturbative nonoverlap, large-charge
target reliability, and indexed-growth equality.
`strominger_vafa_source_derivation_exposes_weighted_moduli_independent_weak_growth`
directly applies the microscopic-data, Cardy-growth, and elliptic-genus
contracts to obtain the weak indexed growth while separately exposing the
weighted count, moduli independence, possible unweighted-count variation,
and common leading growth. The resulting shared route does not call
`EstablishedMicroscopicIndexGrowthAt`, the ordinary paper route wrapper, or
an established protected-index endpoint.

The paper's equality calculation directly realizes
`Paradigm/ProtectedPredictionTransfer` before the richer
`Framework/ProtectedIndexTransport` route adds selected descriptions,
systems, exact model retention, and theory/model/world grounding.

### Entropy Match and Scope

- combine the protected target growth with the macroscopic entropy only
  through a declared large-charge comparison calculation;
- conclude leading agreement at large `Q_F^2`, not exact equality at finite
  charge;
- retain the general symmetric-product identification as conjectural without
  making the selected-case microscopic result depend on it;
- retain nonoverlap of the two perturbative descriptions;
- retain the information-puzzle discussion as open;
- retain other compactification state counts as unresolved cohomology
  calculations.

## Non-Goals

- proving the D-brane sigma-model identification;
- calculating an elliptic genus or BPS cohomology in Lean;
- proving Cardy's theorem;
- solving the five-dimensional supergravity equations;
- identifying the elliptic genus with the unweighted degeneracy at all moduli;
- proving exact finite-charge equality with black-hole entropy;
- resolving black-hole information loss;
- extending the result to all extremal black holes.

## Acceptance Criteria

- every main route terminates in a substantive Lean theorem;
- every source-map route has a semantic realization certificate;
- `calculation_contract_steps_are_premise_free` keeps the near-horizon,
  area, entropy, microscopic-data, Cardy, elliptic-genus, transfer, and
  leading-comparison contracts as raw implication-valued paper inputs rather
  than pretending that their conclusions have already been applied;
- `result_steps_apply_exact_semantic_inputs` pins the five result-step premise
  lists, and each coverage proof recovers those selected meanings through
  `ClaimsHold` before applying the paper-local theorem;
- route certificates establish inherited availability only:
  `all_routes_are_semantically_realizable` reconstructs every route from the
  raw macroscopic, microscopic, transport, comparison, and scope inputs
  without mining physical atoms from predecessor certificates;
- the macroscopic, microscopic, protected-transport, and leading-match routes
  remain logically distinct;
- exact predecessor-graph, inherited-step, and transitive-consumption checks
  preserve that distinction: protected target growth consumes strong
  black-hole reliability and microscopic indexed growth, while macroscopic
  entropy first enters at the later leading-comparison route;
- `microscopic_growth_retains_selected_case_counting_input` exposes the
  selected verified/sufficient counting input from the established microscopic
  result, while the source graph proves that result independent of the
  general symmetric-product conjecture;
- `microscopic_growth_retains_cardy_asymptotic_formula` exposes the displayed
  Cardy logarithmic-degeneracy formula and selected central-charge/level
  substitution from the established microscopic route. A countermodel blocks
  a named Cardy-growth output from supplying that value formula by itself.
- `scoped_conclusion_retains_general_symmetric_product_conjecture` retains the
  general conjecture only in the final qualification route;
- conjecture, imported result, deformation, controlled approximation, and
  open obligation remain separately classified;
- the shared protected-index framework is realized independently by this
  paper and Witten 1982;
- both adapters retain the exact applicability route;
- the protected-index adapter constructs a named exact model retaining all
  seven selected objects and all nine route-used relation families, proves
  its semantic-retention and setup certificates, and consumes them before
  applicability;
- the Strominger-Vafa adapter establishes explicit theory/model/world
  grounding only from the wrapped-brane, weak-reliability, large-charge, and
  semiclassical-target setup;
- the output-led protected-index result contains direct nonvacuous transport,
  not its transfer calculation or applicability route; a false setup cannot
  fake it through a vacuous implication, and a target-only countermodel is
  also insufficient. Direct mutation theorems make every one of the seven
  selected objects and nine retained relation families destroy it;
- its grounded protected-index certificate transfers all nine shared
  setup, calculation, connection, protection, bridge, and target claims;
- the microstate-entropy adapter constructs a named exact model retaining all
  seven selected indices and nine route-used relation families, proves its
  semantic-retention certificate, and consumes it before applicability;
- `SelectedExtremalBlackHoleMicrostateEntropySetup` retains the actual
  macroscopic black-hole and D-brane BPS setups before either entropy or the
  protected comparison is calculated; the exact model's validity predicates
  contain those conjunctions rather than only description labels;
- a checked bridge maps that source setup to
  `SelectedEntropyComparisonSetupAt`, and shared grounding requires it while
  consuming no entropy, protection, comparison, or agreement output;
- the original v1 pp. 6-7 same-charge and leading-agreement passages anchor a
  named theorem projecting the established route to the direct nonvacuous
  entropy-match proposition;
- the same source-local inputs first expose
  `BlackHoleMicrostateEntropyRouteApplicableAt` and directly realize
  `DirectMicrostateEntropyDerivationalReductionAt`; this proof does not use
  the established or nonvacuous match as a premise;
- that raw route separately realizes
  `DirectStructuralBlackHoleMicrostateEntropyExplanationAt`, with the scoped
  agreement as phenomenon and no established match or reduction wrapper as a
  premise;
- a typed
  `bpsBoundStateIndexGrowthAndProtectedLargeChargeComparison` derivation
  retains the raw macroscopic area route, selected BPS counting route,
  protected weak/strong transport, indexed-growth equality, and leading
  agreement calculation, and directly realizes
  `DirectSourceMicrostateEntropyDerivationalReductionAt` without consuming
  either entropy-match endpoint or the ordinary reduction;
- the same typed raw derivation separately realizes
  `DirectSourceStructuralBlackHoleMicrostateEntropyExplanationAt` without
  consuming the ordinary explanation or either reduction projection;
- the reduction is limited to the selected large-charge entropy behavior and
  does not identify elliptic-genus growth with finite-charge degeneracy,
  recover a unique D-brane microdescription, or reduce black-hole dynamics;
- the entropy context itself owns the extremal black-hole description,
  D-brane description, charge sector, strong and weak regimes, and both
  calculated values; the adapter's named model is exactly that context's
  `selectedModel`, not a candidate that selects its own indices;
- independently of the technical outputs, model grounding uses exact model
  selection, the source-native setup, theory use, the represented charge sector, and conditional claim
  transfer; it does not assume the microscopic or macroscopic calculation,
  coupling connection, protection, indexed-value equality, established
  transport, entropy calculation, or protected match;
- the grounded microstate-entropy adapter transfers all twelve shared claims
  to the selected type-II theory and represented charge sector;
- countermodels block a general symmetric-product conjecture from supplying a
  selected-case counting input, transport without connection, protection
  without a transfer rule, protected index growth without entropy identification,
  strong-description reliability without a macroscopic entropy calculation,
  leading agreement without finite-charge equality, and one example without
  a universal black-hole account; the shared framework additionally rejects
  all sixteen independent model mutations and permits setup-complete grounding
  while every entropy-match output is false; an independent finite audit also
  realizes the direct match and proves that each of the seven selected values
  and nine relation families is required by that proposition;
- shared reduction countermodels reject matching outputs at invalid
  descriptions and a microscopic count without the macroscopic entropy
  calculation; a separate source countermodel has a completed match, complete
  route, and ordinary reduction but no source-sensitive reduction, while a
  parallel explanation countermodel has the completed match, route, and
  ordinary explanation but no source-sensitive explanation;
- the nine paper-local entropy countermodels retain the original-v1 Cardy and
  charge substitutions with `Q_H=1`, `Q_F^2/2=100`, copy number 101,
  `c=606`, `n=1`, and scaled statistical/black-hole squared entropies
  `101,100`; a fixed weighted index with actual degeneracies `2,3`, disjoint
  weak/strong bounds, a missing microscopic-count residual, and a distinct
  comparison sector preserve the moduli, regime, finite-correction, origin,
  and universality cautions. No proposition-pair or status-enum truth table
  replaces these Strominger-Vafa distinctions;
- no `sorry`, `admit`, custom `axiom`, or proof-carrying claim wrapper occurs.
