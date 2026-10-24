# Witten 1979: Baryons in the 1/N Expansion

## Primary Source

- Edward Witten, *Baryons in the 1/N Expansion*, Harvard preprint
  HUTP-79-A007, March 1979; *Nuclear Physics B* **160** (1979), 57-115.
- The complete original preprint scan is retained at
  `references/paradigm/qft/witten-baryons-1979/witten-baryons-1979.pdf`.
- DOI, KEK provenance, INSPIRE metadata, and checksums are recorded in the
  adjacent `SOURCE.md`.

## Target

Parse ten logical routes:

1. the reviewed fixed-rescaled-coupling double-line counting and its
   nonplanar and internal-quark-loop selection rules;
2. the reviewed meson and glue-state picture obtained by combining planar
   dominance with the explicit assumption that confinement persists;
3. the use of qualitative hadron phenomenology as diagnostic evidence for,
   but not quantitative control of, the finite-rank approximation;
4. the N-quark color-singlet combinatorics giving order-N baryon mass and
   order-one size and shape, while retaining equation (11)'s leading
   value-level balance
   `M_B = N M + N T + (N^2 / 2) (V / N)
        = N (M + T + V / 2)`
   separately from the exact finite unordered-pair count;
5. the heavy-quark product ansatz, variational Hartree equation, and
   systematic one-over-N corrections, with equations (14) and (17) retaining
   the N-fold product value, one-body normalization, and static Hartree
   Laplacian/potential-integral equality rather than only a named equation;
6. baryon-baryon, baryon-antibaryon, and meson-baryon scattering from the
   relative scaling of interaction and kinetic energies;
7. one-body and collective excitations, with periodic-orbit quantization and
   nuclear or baryonium conclusions kept conditional on bound solutions;
8. exponentially suppressed fixed-velocity baryon-pair production and form
   factors, while retaining the distinct unsuppressed threshold-annihilation
   regime;
9. the light-quark many-body-force argument and the two-dimensional bilocal
   stationary-phase derivation of relativistic Hartree behavior;
10. the final structural analogy between baryons and weak-coupling solitons
    or magnetic monopoles, without identifying those physical objects.

## Logical Cautions

- Sections II-IV are explicitly reviewed prior work. Their route
  justifications remain imported results even though the paper reconstructs
  the color counting in detail.
- Planarity alone is insufficient. The observable sector and minimum allowed
  number of quark boundaries are part of the leading-order statement. The
  selected nonplanar diagram, extra-quark-loop diagram, planar candidate, and
  minimum-boundary fact are explicit inputs to the source route.
- The meson conclusions require the separate physical assumption that
  confinement survives the large-rank limit.
- Order-`1/N` interaction between a fixed quark pair does not make the baryon
  interaction perturbatively small because the number of pairs grows as
  `N^2`.
- Equation (11)'s `N^2 / 2` pair multiplicity is the printed leading
  replacement. The formalization retains the exact finite
  `N (N - 1) / 2` count alongside it instead of silently identifying the
  two.
- The nonrelativistic Hartree equation is controlled for very heavy quarks.
  The four-dimensional light-quark equation is not explicitly known.
- The two-dimensional light-quark stationary-phase route has its own local
  setup and calculation contract. It is not made a consequence of baryon
  counting merely because the closing monopole analogy later consumes both
  the baryon mass scaling and the relativistic saddle.
- Fixed momentum transfer and fixed velocity transfer are inequivalent
  large-rank regimes.
- The monopole comparison is a structural weak-coupling analogy, not a
  duality or physical identity.

## Shared-Layer Decision

Witten 1979 independently realizes
`Paradigm.LargeRankLimit.LargeRankContext`. The paper's pp. 6-13 provide a
varying rank-indexed `SU(N)` family, fixed rescaled coupling, an available
observable sector, the planar/nonplanar classification, an actual contributing
nonplanar diagram, and the reviewed nonplanar-suppression calculation. The
checked theorem
`witten_review_realizes_shared_fixed_coupling_asymptotic_organization`
therefore reaches `FixedCouplingAsymptoticallyOrganizedAt` without asserting
convergence of the summed planar series or exactness at finite rank.

This is the second independent realization of the specialized large-rank
paradigm after 't Hooft 1974. Witten 1979 is also the second primary paper to
require the narrower diagram-level inference extracted as
`Framework/PlanarDiagramExpansion.lean`.

The shared route contains:

- fixed rescaled coupling;
- double-line representation and one rank factor per closed color loop;
- paper-local calculations yielding nonplanar and additional-quark-boundary
  suppression;
- the actual Fig. 9 nonplanar correction and Figs. 16-17 internal-quark-loop
  correction, kept separate from the selected leading diagram;
- leading planar diagrams with the minimum allowed quark boundaries;
- explicit theory/model/world grounding.

The selected proof-free model retains the paper's rank trajectory, meson
sector, selected leading diagram, and all route-used relation families. The
established route projects to a direct nonvacuous selection proposition
containing both witnessed suppression outputs. Handle counts, boundary
counts, and explicit exponents remain paper-local because this shared route
does not consume a repeated relation on them.
`witten_inputs_realize_selected_planar_diagram_setup` packages exact selected
semantics, the reviewed double-line inputs, both actual correction witnesses,
and the planar minimum-boundary candidate. That setup establishes the
theory/world bridges without presupposing suppression rules, witnessed
suppression outputs, or the leading-order conclusion. The output-led
established result reconstructs both calculations and the complete route by
checked shared theorems.

The source-facing adapter now keeps the reviewed provenance explicit.
`witten_source_inputs_make_shared_planar_route_applicable` builds the raw
shared route from the reviewed planar setup, reviewed counting calculation,
fixed trajectory, Fig. 9 nonplanar witness, Figs. 16-17 extra-loop witness,
and selected minimum-boundary planar candidate.
`witten_source_inputs_realize_structural_planar_selection_explanation`
explains only the scoped suppression-and-leading phenomenon, not confinement
or baryon dynamics. The typed
`WittenPlanarSelectionDerivation.reviewedLargeNCountingAndPlanarDominance`
token is checked by `wittenPlanarSelectionDerivationObtains`, and
`witten_source_inputs_realize_source_structural_planar_selection_explanation`
preserves that this is Witten's reviewed route rather than 't Hooft's
index-surface derivation. The separate
`witten_review_route_realizes_shared_large_rank_organization` theorem still
requires the varying rank family and explicit planarity classification before
projecting into the large-rank paradigm.

The framework deliberately excludes the universal Euler formula, meson pole
analysis, confinement, Hartree dynamics, baryon combinatorics, and string or
monopole interpretations. Those are not repeated in the same logical role by
both benchmark papers.

## Acceptance

- All physical vocabularies are typed paper-local data.
- Every imported result, approximation, calculation, and interpretive bridge
  is an explicit proposition or theorem parameter.
- The ten source routes terminate in substantive checked Lean theorems.
- `PrintedLeadingBaryonMassBalanceFormulaAt` retains the exact finite pair
  count, Witten's leading `N^2 / 2` replacement, pair energy `V / N`,
  total pair potential, and both sides of equation (11). The checked theorem
  `baryon_counting_calculation_retains_printed_leading_mass_balance`
  exposes it from the same selected setup and calculation contract as the
  order-rank result.
- `PrintedStaticHeavyQuarkHartreeFormulaAt` retains the N-fold product
  ansatz, one-body normalization, positive heavy-quark mass/coupling domain,
  and equation (17)'s static Laplacian/potential-integral balance. The
  checked theorem
  `heavy_quark_calculation_retains_printed_static_hartree_formula`
  exposes it without treating the variational derivation as proved
  mathematics.
- `SourceMap.lean` distinguishes reviewed material, physical assumptions,
  controlled approximations, paper derivations, evidence, and interpretation.
- `SourceMap.lean` keeps implication-shaped calculation contracts independent
  from the result steps that apply them, records the four selected planar
  witness premises, gives the light-quark saddle its actual independent
  source-map root, and audits exact dependency closure plus terminal-only
  route outputs.
- `Coverage.lean` gives every atom semantics, rebuilds each result from the
  exact checked premise map, and constructs the exhaustive route family from
  raw paper-local inputs rather than pre-supplied route certificates.
- The reviewed planar route has an exhaustive grounded certificate
  transferring all fourteen shared claims to large-`N` QCD and the selected meson
  sector.
- The reviewed route separately realizes nonvacuous fixed-coupling
  topological organization through the shared large-rank paradigm; the
  planarity classification and contributing nonplanar witness remain
  explicit theorem premises.
- The raw reviewed source inputs realize ordinary and source-sensitive
  structural explanations of the scoped planar suppression-and-leading
  phenomenon; the source-sensitive form preserves reviewed-counting
  provenance without importing confinement or later baryon arguments.
- Countermodels reject named nonplanar suppression without an explicit
  planarity classification, coupling-to-counting, planarity-without-
  confinement, weak-pair-to-weak-total-interaction, mass-scaling-to-Hartree,
  scattering-to-production, transfer-regime interchange,
  analogy-to-identity, and qualitative-to-quantitative inferences.
- Reduced value countermodels additionally reject a named baryon-counting
  calculation without equation (11), and a named Hartree calculation without
  the printed product/static-equation data.
- The eleven directional paper-local countermodels are value-bearing: the
  rank-four witness retains `g^2 N=1`, planar exponent one, relative
  corrections `(1/16,1/4)`, and an unsuppressed unclassified nonleading
  diagram. Six exact pairs with pair force `1/4` give total interaction
  `3/2`; order-rank mass eight and density four still withhold Hartree
  control. Smooth scattering coexists with pair-production weight
  `(1/2)^3=1/8`, fixed momentum gives velocity change `1/8`, and fixed
  velocity gives momentum transfer eight. Inverse-coupling baryon and
  monopole mass scalings do not imply identity, and qualitative success does
  not bound finite-rank error `1/3` by `1/10`. No proposition-pair or
  named-calculation truth table replaces these Witten baryon distinctions.
- The active formalization contains no `sorry`, `admit`, custom axiom, or
  proof-carrying assumption wrapper.
