# Gapped-Band Hall Quantization

`PhysicsLogic/Framework/GappedBandHallQuantization.lean` captures the narrow
route independently used by TKNN 1982 and Haldane 1988: a selected periodic
noninteracting two-dimensional band system has an occupied sector separated
by a Fermi-level gap in a declared linear-response regime; a paper-local
calculation assigns an integer Hall index; and a paper-local transport
calculation identifies the Hall conductance with that index times the
selected conductance quantum. The two calculations are sibling outputs from
the selected setup, not a shared ordering: TKNN locally proves integrality
before normalization, while Haldane's Streda route yields the signed index
and normalized response together.

`DifferentialHallResponse` additionally supplies actual response calculus.
Its `At` proposition is `HasDerivAt response coefficient 0`; integer
normalization retains a positive conductance quantum. TKNN uses an
electric-field current curve, whereas Haldane uses a magnetic-field charge
density curve at fixed chemical potential and temperature. Multiplication
by charge converts number-density slopes to charge-density slopes, and the
separate Streda identification determines the signed conductance. The
shared theorem does not assume a positive Hall index. A remainder with zero
value and derivative at the origin preserves the response coefficient
without fixing a finite-field quotient. Both source-certified paper routes
and the independent condensed-matter consumer use these actual operations.

The proof-free shared model retains seven physical indices and ten relation
families. Route applicability requires exact equality with the context-owned
model. The established result is output-led: exact selected semantics are
conjoined with the direct valid setup, integer index, Hall conductance, and
index-times-quantum relation. The two implication-valued calculations and the
complete route are reconstructed from those outputs.

Theory/model/world grounding requires the exact selected gapped-band setup:
validity, periodic two-dimensional noninteracting structure, occupied sector,
Fermi gap, linear-response scope, and the selected conductance quantum. It
does not assume either calculation, the integer index, Hall conductance,
normalization, route applicability, or the established result. Every shared
claim transfers only after grounding and the technical result are both
available.

The route now also exposes a direct
`NonvacuousGappedBandHallQuantizationAt` proposition. It records an actual
valid periodic two-dimensional band model, occupied sector, Fermi gap,
linear-response regime, conductance quantum, integer Hall index, Hall
conductance, and index-times-quantum relation at one selected model, instead
of leaving the setup buried in implication-valued calculation hypotheses. A
finite Boolean model realizes the direct proposition. A separate countermodel
shows that integer-index and transport implications can hold vacuously when
the setup is false; that false setup cannot be theory/model/world grounded.
A setup-complete model can nevertheless be grounded while the integer
calculation and complete route fail. Another countermodel shows that transport plus an
index-unit normalization relation does not establish the selected
integer-index predicate. Exhaustive direct mutation theorems show that all
seven indices and all ten relation families matter to the completed route.

The same route now projects to the structural-explanation vocabulary in
`Paradigm/ExplanationModes.lean`. The proof-free
`GappedBandHallQuantizationConstraint` and
`IntegerNormalizedHallResponsePhenomenon` retain the seven selected indices
as distinct typed data. Constraint satisfaction additionally requires exact
model selection, the inhabited periodic noninteracting gapped-band setup, and
both paper-local calculations. The generic theorem
`applicable_route_realizes_structural_gapped_band_hall_explanation` applies
those calculations to the setup and necessitates the direct selected integer
index, Hall response, and index-times-quantum relation. It does not consume
the established or nonvacuous endpoint.

The source-sensitive projection retains more than this shared physical route.
`GappedBandHallSourceConstraint` stores the exact shared model, one typed
paper-local derivation token, and the proposition interpreting that token. The
structure itself remains proof-free: source realization is required only by
`toSourceStructuralExplanationContext`. The generic theorem
`source_derivation_and_applicable_route_realize_structural_gapped_band_hall_explanation`
therefore needs both a proof that the selected source derivation obtains and
the independently constructed shared route. Its conclusion entails the same
integer-normalized response but records which derivation supplied it. The
accessor recovers that derivation, while
`source_structural_gapped_band_hall_explanation_entails_ordinary_explanation`
forgets only the provenance and retains the same gapped-band route and Hall
response phenomenon.

The two adapters instantiate genuinely different source types. TKNN uses
`magneticBlochKuboCurvaturePhaseWindingAndNormalization`, interpreted by the
magnetic-Bloch, Kubo-curvature, and boundary-phase calculations in their
paper-local order. Haldane uses
`oppositeMassWeakFieldSpectralFlowAndStreda`, interpreted by the opposite-mass
weak-field setup, Dirac Landau-level and zero-mode counting calculations, the
actual Streda relation, and the Streda Hall calculation. The common framework
does not equate these tokens or their interpretations.

Two countermodels close important converses. One declares the complete
integer-normalized response while validity and every physical band-setup
predicate are false; the phenomenon obtains, but the route and explanation
do not. Another has the gapped setup, Hall transport, and normalization but
no integer-index predicate; it has neither the complete phenomenon nor its
structural explanation. Thus neither a named output nor transport
normalization explains itself. A third model retains the completed
quantization, the full shared route, and the phenomenon while interpreting
its selected source token as false. It has no source-sensitive structural
explanation, so a shared result cannot manufacture paper provenance.

TKNN realizes the integer calculation by its magnetic Bloch, Kubo-curvature,
phase-patching, and Stokes route, then supplies its local conductance
normalization. Haldane's zero-net-flux honeycomb model, opposite-sign mass
spectral flow, and Streda relation jointly supply its index and transport
outputs. Their complete paper-local derivations remain separate, but the
framework also exposes a value-bearing `PhysicalSourceGappedHallReadout` that
keeps their source-specific physics distinct and independently testable.

`PhysicalTKNNMagneticBlochBoundaryWindingAt` requires a nonzero uniform
background field, rational magnetic flux, magnetic Bloch boundary conditions,
the velocity-as-Hamiltonian-derivative identity, and a patched boundary-phase
winding. `PhysicalTKNNDiophantineSubbandFormulaAt` additionally retains the
original `r = s*q + t*p`, `2*|s| < p`, and
`sigma_xy = (e^2/h)*(t + N - 1)` formulas; individual magnetic subbands need
not carry equal fractional response. The separate conditional-scope predicate
records author belief without a proof of interpolation-gap nonclosure,
possible strong-field tunneling, and the clean noninteracting regime.

`PhysicalHaldaneZeroFluxHoneycombMassFormulaAt` instead requires canceling
local flux with zero uniform background field, complex second-neighbor
hopping, `|t2/t1| < 1/3`, and the printed corner masses
`M - 3*sqrt(3)*t2*sin(phi)` and `M + 3*sqrt(3)*t2*sin(phi)`.
`PhysicalHaldaneWeakProbeStredaTransportAt` retains the auxiliary weak uniform
probe and, in this explicitly positive-chirality control, the distinct
number-density shift `Delta n = e*B0/h`, charge-density shift
`Delta rho = e^2*B0/h`, and the direct
charge-density relation `sigma_xy = d rho/dB0`; it rejects a substituted
Berry-curvature derivation. Its source witness uses `e = 2`, so confusing the
two density normalizations or inserting an extra charge into Streda's
charge-density formula produces an actual contradiction. The dimensionless
continuum half-integer ambiguity is completed by an independent high-energy
lattice half, and their sum is multiplied by `e^2/h` before being compared
with the physical Hall conductance. Separate inhabited
models distinguish the same-sign trivial insulator, opposite-sign anomalous
insulator, gapless undoubled critical cone, protected spin-doubled response,
and Zeeman-overlap metal. Source-specific deformation calculations still
remain paper-local.

The direct TKNN explanation theorem starts from magnetic-Bloch setup and
calculation, Kubo-curvature setup and calculation, and boundary-phase
quantization setup and calculation. The direct Haldane theorem starts from
the opposite-mass weak-field setup, Dirac-Landau-level calculation,
spectral-flow counting, the actual Streda relation, and the Streda Hall
calculation. Neither theorem uses a shared established-result shortcut.

The exact equation-(1) honeycomb Bloch coefficients and equations-(2)-(4)
valley Dirac/Landau ladder remain paper-local: TKNN does not independently
contain that microscopic mechanism, so it is not promoted into the shared
Hall abstraction.

Both adapters expose checked equalities for description, system, occupied
sector, integer index, conductance, conductance quantum, and regime. Haldane's
occupied-sector relation is restricted to its anomalous description, and its
gap relation is restricted to both that description and the honeycomb system.
The shared route therefore cannot silently transplant those predicates to a
foreign model.

The primary anchors for the direct route are TKNN p. 406, Eqs. (4)-(5) and
the following phase-winding argument, and Haldane pp. 2015-2017, where the
periodic zero-net-flux honeycomb model, gapped Fermi level, anomalous phase,
and integer Hall conductance are connected. The adapter theorems project the
direct proposition from each paper's already-established local route; they do
not replace either calculation by the shared vocabulary.

The structural projection is restricted to the declared noninteracting,
periodic, gapped, linear-response regime. It asserts no disorder plateau,
interacting quantization, arbitrary deformation stability, bulk-boundary
correspondence, universal topological classification, or common microscopic
mechanism.
