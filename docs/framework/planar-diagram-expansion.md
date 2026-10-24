# Planar Diagram Expansion

`PhysicsLogic/Framework/PlanarDiagramExpansion.lean` is shared by 't Hooft
1974 and Witten 1979.

The selected pre-output setup retains exact paper semantics, double-line
counting at fixed rescaled coupling, one actual contributing nonplanar
correction, one actual contributing additional-boundary correction, and a
planar minimum-boundary candidate. The diagram-wide suppression rules,
witnessed suppression facts, and selected leading-order conclusion remain
outputs rather than being smuggled into grounding.

The proof-free calculation model retains the selected diagram, rank-indexed
theory and fixed-coupling trajectory, regime and observable, every relation
used by the route, and no unused counting decorations. Handle counts,
quark-boundary counts, and explicit rank exponents remain paper-local until a
second paper requires the same relation connecting those values to the shared
conclusion. Exact selected semantics equates the whole model with the one
induced by the paper adapter.

The selection rules are diagram-wide rather than implications about the
already-selected planar diagram. 't Hooft supplies the two correction
witnesses from Fig. 4(b) and Fig. 4(a); Witten supplies them from Fig. 9 and
Figs. 16-17. `EstablishedPlanarLargeRankSelectionAt` is output-led: it stores
the exact inhabited setup, both selection rules, both witnessed suppression
outputs, and the selected leading diagram. Checked eliminators reconstruct
the selection calculation, leading calculation, and complete technical route.
The established result also projects to
`NonvacuousPlanarDiagramSelectionAt`, which drops exact context equality but
keeps the physical setup, both selection rules, and all three witnessed-
suppression/leading outputs.

The same raw route now has ordinary and source-sensitive structural
explanations. `ScopedPlanarSelectionPhenomenonAt` keeps the diagram-wide
selection rules, the two witnessed suppressions, and the selected leading
conclusion, but omits the double-line setup and implication-valued
calculations. `DirectStructuralPlanarSelectionExplanationAt` therefore
requires `PlanarSelectionRouteApplicableAt` rather than accepting the
output-led established result. Its source-sensitive refinement adds one typed
paper derivation: 't Hooft retains index-surface counting plus planar
dominance, while Witten retains the reviewed large-`N` counting route.
Forgetting provenance yields the ordinary explanation, but a false source
relation does not. A second countermodel keeps the suppression-and-leading
phenomenon while making the connected-diagram setup false, so outputs do not
explain themselves.

## Large-Rank Paradigm Composition

The framework now projects the nonplanar/genus part of an established
selection into `Paradigm/LargeRankLimit.lean`. The projection constructs a
`LargeRankContext` from the rank-indexed theory family, rescaled coupling,
observable sector, diagram contribution relation, planar topology, and
nonplanar suppression. It deliberately leaves the separately retained
additional-quark-boundary suppression outside the paradigm's
`leadingTopology` field.

The composition requires two explicit paper-local premises. The rank-indexed
theory family must genuinely vary, and `nonplanarDiagram` must be equivalent
to failure of `planarDiagram`. The complete technical result then supplies
fixed coupling, an available observable, an actual contributing nonplanar
witness, and topological suppression. 't Hooft and Witten both realize this
same framework theorem from their original routes.

Two finite countermodels make those premises active. A complete technical
selection with a constant rank family cannot realize nonvacuous large-rank
organization. A second complete selection has a varying family but lets its
planar and nonplanar predicates overlap; its named nonplanar correction is
therefore not a nonleading-topology witness, and asymptotic organization again
fails.

Both paper adapters expose exhaustive certificates transferring all fourteen
`PlanarDiagramClaim` cases to their selected large-rank theory and represented
observable sector. Each paper first proves a named
`SelectedPlanarDiagramSetupAt` adapter. Theory/model/world grounding consumes
that exact setup and the interpretation bridges, but no suppression rule,
witnessed suppression output, leading output, calculation, or route.
Directional countermodels show that a setup-complete model can be grounded
without the route, while even all selection outputs cannot ground a model
whose connected-diagram setup is false. A witness-free finite model can
satisfy the universal rules and leading output but not the direct proposition,
while direct mutation checks show that all six retained indices and thirteen
relation families affect the complete realized selection.

The framework does not assert convergence of the rank expansion,
confinement, a meson or baryon spectrum, Hartree dynamics, or a continuum
string interpretation. Planarity alone does not imply leading order, and a
large-rank leading term need not be exact at finite rank.
