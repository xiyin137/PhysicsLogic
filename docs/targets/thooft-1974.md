# 't Hooft 1974

## Primary Source

- G. 't Hooft, *A Planar Diagram Theory for Strong Interactions*,
  Nuclear Physics B 72 (1974), 461-473.
- The original thirteen-page journal scan from the author's Utrecht archive
  is retained at
  `references/paradigm/limits/thooft-1974/thooft-1974.pdf`.
- Provenance, DOI, download location, and checksum are recorded in the
  adjacent `SOURCE.md`.

## Target

Parse the paper's seven main logical routes:

1. color-blind observation through gauge-invariant sources, continuation of
   double index lines through those sources, and one factor of `N` per closed
   index loop;
2. construction of the index surface, Euler-characteristic counting, and the
   rank exponent `2 - 2H - L` for a connected diagram with `H` handles and
   `L` quark loops;
3. the trajectory `N -> infinity`, `g -> 0`, with `g^2 N` fixed, and the
   resulting dominance of planar diagrams with one quark boundary in the
   selected hadronic source sector;
4. the identification of `1/N` as the dual-model coupling while retaining the
   missing mesh-to-continuum calculation required to make a continuous string
   an approximation to the gauge model;
5. the light-cone representation in which propagators become blocks,
   diagram loops and vertices become orthogonal surface lines, and transverse
   integrations become Gaussian;
6. construction of free and interaction Hamiltonian pieces whose evolution
   reproduces the planar Feynman rules;
7. the conditional binding criterion: a discrete interacting
   quark-antiquark spectrum would make quarks inseparable and produce a
   string-like condensate, while the paper does not establish that
   discreteness and explicitly leaves a satisfactory bound-quark theory open.

## Logical Cautions

- Holding `g^2 N` fixed is part of the large-rank trajectory. It does not by
  itself establish topological dominance or convergence of the expansion.
- A planar label alone does not show that a diagram is leading. The
  quark-source sector and the number of quark boundaries also enter the rank
  exponent.
- The `1/N` expansion is a formal topological ordering. The paper says it may
  be useful for `N = 3`; it does not prove that the leading infinite-rank
  answer is exact at finite rank.
- The block surface retains a mesh determined by the original Feynman rules.
  Its similarity to a string worldsheet does not imply equality with the
  continuous string functional integral.
- Reconstructing all planar diagrams with a Hamiltonian does not prove that
  its spectrum is discrete. The latter is a separate physical and
  mathematical obligation.
- The paper's baryon discussion is explicitly delicate and is not promoted
  to a controlled extension.

## Shared-Layer Decision

The paper realizes the mature
`Paradigm.LargeRankLimit.LargeRankContext` through:

- a rank-indexed family of gauge theories;
- an explicitly fixed rescaled coupling;
- diagram contributions classified by leading topology and rank
  suppression;
- a selected hadronic observable sector.

The formalization proves the fixed-coupling and topological-dominance
adapters. Figure 4(b) provides the explicit nonplanar higher-order witness
used by the neutral nonvacuous asymptotic-organization contract: the theory
family varies, the hadronic sector is available, a genuine nonplanar
contribution exists, and all selected nonplanar contributions have the
declared inverse-rank suppression. Figure 4(a) separately supplies the
additional-fermion-boundary witness used by the narrower planar-diagram
framework. Its specialized shared conclusion is
`FixedCouplingAsymptoticallyOrganizedAt`, which additionally retains the
paper's fixed rescaled coupling instead of discarding it after route setup.
An unfixed-trajectory countermodel can satisfy the neutral contract but not
this large-rank result. Extra quark-boundary suppression stays in the stronger
paper-local result. The adapter deliberately supplies no
assembly-convergence bridge, because the paper gives a topological
perturbation ordering rather than a convergence theorem. Stanley's distinct
assembly bridge therefore remains paper-local.

Witten 1979 independently supplies the second primary-paper realization of
the fixed-coupling `LargeRankLimit` specialization, using its reviewed
rank-indexed family, planarity classification, and a contributing nonplanar
diagram. It also supplies the second use needed for the narrower
`Framework/PlanarDiagramExpansion.lean`. Both papers use fixed rescaled
coupling, double-line color counting, nonplanar suppression, internal-quark-
boundary suppression, and planar minimum-boundary leading order.

The adapter now constructs an exact proof-free selected model retaining the
rank trajectory, hadronic sector, selected leading diagram, and all relations
used by this route. It carries both actual Fig. 4 corrections into the shared
route and projects the established result to a direct nonvacuous selection
proposition. Handle counts, quark-loop counts, and rank exponents remain in
the paper-local topology route rather than becoming unused shared metadata.
`thooft_inputs_realize_selected_planar_diagram_setup` packages exact selected
semantics, the double-line inputs, both actual Fig. 4 correction witnesses,
and the planar minimum-boundary candidate. The setup establishes the
theory/model/world bridges separately from the suppression rules, witnessed
suppression outputs, and leading-order deduction. The established result is
output-led and reconstructs both calculations and the complete route by
checked shared theorems.

The source-facing adapter now starts one stage earlier.
`thooft_source_inputs_make_shared_planar_route_applicable` constructs the
shared route directly from the gauge-invariant source setup, index-surface
calculation, fixed trajectory, topological dominance calculation, two Fig. 4
correction witnesses, and selected planar one-boundary candidate.
`thooft_source_inputs_realize_structural_planar_selection_explanation`
therefore explains the scoped suppression-and-leading phenomenon without
consuming the output-led endpoint. The typed
`THooftPlanarSelectionDerivation.indexSurfaceCountingAndPlanarDominance`
token is accepted only through
`thooftPlanarSelectionDerivationObtains`; the resulting
`thooft_source_inputs_realize_source_structural_planar_selection_explanation`
keeps this provenance distinct from Witten's reviewed large-`N` counting
route. The separate
`thooft_planar_route_realizes_shared_large_rank_organization` theorem still
needs the varying-family and planarity-classification premises before it
projects to the large-rank paradigm.

The full Euler-characteristic formula, light-cone block surface, planar
Hamiltonian, and conditional binding argument remain paper-local to
't Hooft 1974. Witten reviews and uses the diagram-selection rules but does
not independently reproduce those later constructions.

## Acceptance

- The gauge theory, source, diagrams, rank trajectory, observables,
  Hamiltonians, and spectra are typed paper-local data.
- Gauge invariance, index counting, topological formulas, light-cone
  calculations, Hamiltonian reconstruction, and spectral interpretation are
  proposition-valued definitions or explicit theorem hypotheses.
- The rank exponent is an explicit integer equality involving handles and
  quark loops.
- The planar route consumes the globally classified topological expansion and
  derives shared nonvacuous asymptotic organization, shared large-rank
  dominance, and the paper-specific zero-handle, one-boundary conclusion.
- The asymptotic-organization result does not establish convergence of the
  summed `1/N` expansion; no such bridge is asserted for this paper.
- The light-cone route recovers the selected planar-leading result from its
  checked `ClaimsHold` map. Its setup and implication-valued block
  calculation are independent local inputs, while the result step applies
  them to the recovered planar proposition. The Hamiltonian and binding
  routes follow the same boundary for the block representation and established
  planar Hamiltonian.
- Every local setup, calculation, interpretation bridge, and scope assessment
  is premise-free in the source map. Only result steps consume inherited
  topology, planar, block-surface, or Hamiltonian outputs together with the
  exact local contracts they apply.
- Exhaustive semantic coverage starts from nineteen raw paper-local inputs,
  constructs all seven route certificates in source order, and accepts no
  completed route certificate as a hypothesis.
- The continuous-string conclusion remains conditional on a separately named
  mesh-to-continuum bridge.
- The final theorem states binding conditionally on spectral discreteness and
  retains the open bound-state and baryon obligations.
- Countermodels reject fixed-coupling-to-dominance, planar-to-leading,
  topology-to-continuum-string, Hamiltonian-to-discrete-spectrum, and
  infinite-rank-to-finite-rank-exactness inferences.
- The five directional paper-local countermodels are value-bearing: the
  rank-four witness retains `g^2 N=1`, Euler exponents `(1,0,-1)` for planar
  one-boundary, extra-boundary, and one-handle diagrams, and relative
  corrections `(1/4,1/16)`. A planar two-boundary candidate has exponent
  zero and is not leading; the string witness retains a mesh but no continuum
  bridge; the Hamiltonian witness retains continuous free spectrum but no
  established discrete interacting spectrum; and the finite-`N=3` witness
  retains `1+1/3+1/9=13/9`. No proposition-pair truth table replaces these
  planar-gauge distinctions.
- The grounded planar-selection adapter transfers all fourteen shared claims,
  including exact selected-model semantics, to the planar gauge expansion
  and selected hadronic sector.
- The raw planar source inputs realize ordinary and source-sensitive
  structural explanations of the scoped suppression-and-leading phenomenon;
  the source-sensitive form retains the index-surface-counting derivation
  rather than accepting a completed shared endpoint.
- `SourceMap.lean` anchors every claim and step in pages 461-473.
- `Coverage.lean` interprets every atom and proves a semantic certificate for
  all seven routes.
- The active formalization contains no `sorry`, `admit`, custom axiom, source
  atom, or proof-carrying assumption wrapper.
- All source, policy, package-build, formal-logic, and axiom audits pass.
