# Spin-Orbit Shell Closure

`PhysicsLogic/Framework/SpinOrbitShellClosure.lean` is earned independently
by Mayer 1949 and Haxel-Jensen-Suess 1949.

## Effective Partner Spectrum

`SpinHalfCentralField.Doublet` contains only l, a central energy E0, and a
coefficient c. Both energy values are computed from the same fixed-orbital
interaction `E(j)=E0+c[j(j+1)-l(l+1)-3/4]/2`. This is an explicit effective
realization of the assumed splitting, not a microscopic force or radial
calculation attributed to either original paper.

For l>0 the two physical branches have energies `E0+c*l/2` and
`E0-c*(l+1)/2`, with capacities `2l+2` and `2l`. Nonzero c yields a
nonvacuous spectrum. Higher j is lower in energy exactly when c<0; its
gap is `-c(2l+1)/2`. The degeneracy-weighted centroid is E0, not the
unweighted midpoint. At l=0 there is only an unshifted two-state s level;
the unavailable lower branch has zero capacity.

Occupation counts are computed from these energies and a chemical potential,
not stored as independent answers. A common shift of levels and chemical
potential preserves occupation; moving only the levels need not. This is
zero-temperature filling of the represented finite set, not a many-body
ground-state theorem.

Both original-paper clients exhibit this component's nonvacuous result from
their shell routes. Mayer uses B=-E and common parent-level identity for
each pair. Haxel-Jensen-Suess use the actual lower partner to constrain the
residual-group edge. The HJS group bounds quantify over both physical
branches of every occurring completed-prefix orbital and every residual
parent-group orbital; only the marked higher-j branch is excluded.
An independently constructed spectroscopy client imports
only the public framework, tests both signs of c, and derives occupancies
2 versus 4, the weighted centroid, and the unpaired s count.

## Shared Route

A selected nucleon species is described by an independent-particle shell
model in a declared regime. A pre-spin-orbit central-field level scheme and
an observed enhanced-stability pattern are specified.

A paper-local spin-orbit calculation must establish partner splitting and the
scheme-relative reordering of the higher-`j` partners into the preceding
shell. Mere nonzero splitting is insufficient: the sign and resulting shell
membership matter. A separate multiplicity and filling calculation must
identify a calculated closure pattern. The
calculated and observed patterns remain separate model data. A paper-local
comparison must relate them, and a further interpretive bridge must establish
that the spin-orbit mechanism accounts for the observed closures.

Only the complete setup, both calculations, empirical comparison, and
interpretive bridge make the route applicable. The established result does
not retain those implication-valued calculation functions. It retains exact
selected semantics and the twelve inhabited physical outputs; a checked
theorem reconstructs the route functions from those outputs when a downstream
claim explicitly asks for them.

## Retained Model Semantics

The proof-free `SpinOrbitShellClosureModel` retains six selected physical
indices: nucleon species, central scheme, spin-orbit scheme, calculated
closure pattern, observed closure pattern, and regime. It also retains all
twelve proposition-valued relation families used by the route: validity,
independent-particle description, central-field meaning, observed stability,
spin-orbit inclusion, partner splitting, scheme-relative higher-`j` reordering
into the preceding shell, multiplicity
calculation, shell filling, calculated closure identification,
empirical comparison, and the explanatory interpretation.

The paper-local context owns all six selected values and constructs one
`selectedModel` from them and the twelve relation families.
`SelectedSpinOrbitShellClosureSemanticsAt` is equality with that unique model;
it cannot be satisfied by rebuilding a new model from a candidate's own
indices. `SelectedSpinOrbitShellClosureSetupAt` conjoins that exact certificate
with the valid independent-particle central-field setup. Exact semantics, this
selected setup, and the raw shell setup are distinct members of the seventeen
canonical shared claims. Each paper uses its context-owned model and proves a
named selected-setup adapter before route applicability or grounding.

Theory/model/world grounding independently requires the exact selected model,
its validity, its independent-particle description, and its central-field
level scheme. It does not require an observed pattern, spin-orbit or filling
calculation, empirical match, explanatory bridge, route applicability, or an
established closure result. The theory and world interpretations additionally
require equality with each paper's named model, so a relation-mutated model
with the same six labels is not silently accepted. The technical result and
the grounding certificate are combined only after each has been established
separately. Mayer's
`mayer_inputs_realize_selected_spin_orbit_shell_closure_setup` and
Haxel-Jensen-Suess's
`hjs_inputs_realize_selected_spin_orbit_shell_closure_setup` provide the two
independent paper-local realizations of this exact boundary.

`EstablishedSpinOrbitShellClosureAt` and its model-native projection
`NonvacuousSpinOrbitShellClosureAt` contain all twelve route-used relations as
direct facts at one model: shell setup, observed pattern, spin-orbit inclusion,
partner splitting, directional higher-j reordering, multiplicity and filling
outputs, calculated closure, empirical match, and the qualified explanatory
conclusion. A missing setup cannot make either result true merely by vacuously
satisfying the implication-valued calculations. A checked equivalence states
that the established result is exactly selected semantics together with this
nonvacuous proposition.

## Mechanistic-Explanation Projection

The direct endpoint projects to
`Paradigm.ExplanationModes.MechanisticExplanationContext`. The selected
nucleon species supplies the component, a typed `SpinOrbitReorganization`
retains the central and spin-orbit schemes as the activity, and the reorganized
scheme supplies the organization. `MechanismRealizedFor` consumes the valid
independent-particle setup, spin-orbit inclusion, partner splitting,
directional higher-j reordering, multiplicity and filling calculations, and
the separate physical-account relation. `predictsPhenomenon` instead consumes
the calculated pattern, observed enhanced-stability pattern, and their
empirical match. This is model-level predictive success, not a claim that the
1949 papers prospectively forecast an unknown closure pattern.

Consequently, an established shell closure realizes
`DirectMechanisticSpinOrbitExplanationAt`, and Mayer and
Haxel-Jensen-Suess independently invoke the same projection. A finite
countermodel retains the complete shell calculation and successful empirical
prediction while making the physical-account relation false; it therefore
does not realize the mechanistic explanation. Haxel-Jensen-Suess's separate
structural explanation still concerns its displayed calculated pattern, not
this empirical mechanistic account of the observed pattern.

## Ordinary And Source-Sensitive Structural Explanation

The shared framework separates an ordinary route constraint, a source-sensitive
refinement, and the observed closure phenomenon.
`SpinOrbitShellClosureConstraint` retains the selected central and spin-orbit
schemes and the relation families used by the reorganization, multiplicity,
and filling calculation. It deliberately omits paper provenance, observed
stability, empirical matching, and the physical-account output.
`SpinOrbitShellClosureSourceConstraint` wraps that ordinary constraint and
adds a typed paper-local derivation token plus its proposition-valued
realization relation.
`ObservedSpinOrbitShellClosurePhenomenon` instead retains the calculated and
observed patterns and the relations expressing observed stability, agreement,
and the qualified spin-orbit account.

A paper adapter supplies a typed derivation token and a proposition-valued
relation saying whether that derivation obtains. Haxel-Jensen-Suess use the
oscillator table, anharmonic orbital classification, marked high-`j`
separation, closure arithmetic, and empirical assessment. Mayer uses the
square-well shell setup, strong spin-orbit partner ordering, ordered filling,
the explicitly bounded isotope-data assessment, and the qualified
interpretation. Their source routes therefore remain different even though
they realize the same shared dependency.

`applicable_route_realizes_structural_spin_orbit_shell_closure_explanation`
requires only the complete applicable shared route and gives the ordinary
`DirectStructuralSpinOrbitShellClosureExplanationAt`.
`source_derivation_and_applicable_route_realize_source_structural_spin_orbit_shell_closure_explanation`
additionally requires the realized paper-local derivation and gives the
stricter `DirectSourceStructuralSpinOrbitShellClosureExplanationAt`. The
source-sensitive explanation exposes its derivation and entails the ordinary
one when provenance is forgotten. Neither theorem consumes
`EstablishedSpinOrbitShellClosureAt` or
`NonvacuousSpinOrbitShellClosureAt`. A finite converse model has the complete
shared result and ordinary explanation while the selected source-derivation
relation is false; no source-sensitive explanation follows. Thus neither
agreement nor reusable route logic supplies its own source provenance.

## Paper Realizations

Mayer uses a square-well ordering, favored `f_7/2`, `g_9/2`, `h_11/2`, and
`i_13/2` partners relative to their lower-`j` partners, the absence of
unrelated major crossings, separation from the parent groups, selected
high-`j` capacities, ordered filling, and isotope-level checks. Her
decreasing-binding-energy convention is retained as actual real-valued
binding energies: each selected higher-`j` partner has both greater total
angular momentum and strictly greater binding energy than its same-orbital-
`l` lower-`j` partner. Mayer's further source-local assumption that coupling
increases with orbital angular momentum means the four actual partner
binding-energy gaps are strictly positive and increase from `f` through `i`.
Actual f/g doublets with c=-4 and c=-1 have gaps 14 and 9/2, showing that
higher-j preference alone does not supply increasing gaps. Conversely, c=-1
for all four orbitals yields strictly growing gaps without growing |c|.
The source route derives and
consumes the physical orderings, and Mayer's shared reordering adapter
retains them; a correctly assigned `f7/2`-`f5/2` pair with reversed binding
energies cannot satisfy the result. The shared framework does not impose
Mayer's model-specific increasing-gap assumption on Haxel-Jensen-Suess.
Haxel-Jensen-Suess use an isotropic oscillator as a baseline, construct an
anharmonically split orbital scheme, and only then apply the Yukawa
spin-orbit interaction. Their letter prints `r = r1 + r2 + r3`, but its
Table I starts the `l = 0` ground shell at `r = 1`; actual zero-based
Cartesian occupations instead satisfy `N = nx + ny + nz` and
`r = nx + ny + nz + 1`. The paper-local realization therefore keeps printed
source coordinates separate from physical occupations, proves the unique
`(0,0,0)` ground state, assigns `(1,0,0)`, `(0,1,0)`, and `(0,0,1)` to
`r = 2`, and completely enumerates the ten `N = 3` states at `r = 4`.
`PhysicalCartesianOccupationSpectrumAt`,
`physicalCartesianOccupationsOfState`, `physicalCartesianOccupationStatesAt`,
and `ReducedCartesianOccupationReadout` stay outside the generic shared
framework. Their realization also requires actual real energies for
each completed-group edge, the marked next-group high-`j` term, and the
remaining parent-group levels. The checked placement
`E_completed < E_high-j < E_residual-parent <= E_low-j` and the explicit successor-group
relation are needed before each completed group together with the next
group's highest-`j` term closes the preceding shell. Their `i_13/2` term is
therefore selected from the seventh group while completing the sixth-group
shell at 126. A correctly labeled `r = 3`/`r = 4` pair with the high-`j`
energy above the residual parent levels cannot realize the shared reordering.

The framework preserves their common closures `{28, 50, 82, 126}` but does
not identify their central schemes or calculations. In particular, the
Haxel-Jensen-Suess adapter exposes the anharmonic scheme, not the isotropic
baseline, as the scheme whose orbital terms are split into spin-orbit
partners.

## Exclusions

The component contains no detailed nuclear potential, radial wavefunction,
many-body derivation, residual interaction, isotope table, parity or
isomerism analysis, oscillator-group formula, or claim that empirical
agreement uniquely determines the nuclear interaction.

Countermodels separate central-field setup from spin-orbit splitting, ordinary
partner splitting from the correct higher-`j` reordering, splitting from shell
filling, calculated closures from empirical agreement,
empirical agreement from the explanatory interpretation, empirical agreement
from interaction determination, empirical prediction from mechanistic
explanation, and technical completion from
theory/model/world grounding. A converse model has an exactly selected,
grounded independent-particle central-field setup but no spin-orbit output,
proving that grounding does not reconstruct the technical route. In the other
direction, all downstream closure outputs may be declared while the
independent-particle setup is false; the grounding projection rejects that
model because it cannot exhibit `SelectedSpinOrbitShellClosureSetupAt`.
A further sensitivity theorem proves that changing any selected index or any
one of the twelve retained relation families violates the original context's
exact selected semantics. A separate finite witness realizes the complete
route with distinct pre-spin-orbit and spin-orbit schemes and distinct
calculated and observed pattern values. Direct activity theorems additionally
show that changing each of the six indices and each of the twelve relation
families destroys `NonvacuousSpinOrbitShellClosureAt` itself, rather than
merely changing the model record. A separate vacuity countermodel has the
implication-valued calculation, comparison, and interpretation contracts
without a shell setup, but not the direct proposition. The source-sensitive
countermodel separately retains the complete shared result and ordinary
explanation while denying the paper-local derivation relation, so reusable
route logic cannot manufacture provenance.

The two elementary nuclear countermodels are also value-backed. A listed
`2j + 1` state count may be arithmetically correct while its listed orbital
and total-angular-momentum values violate the spin-one-half partner rule.
Separately, two distinct schematic interactions can each calculate the common
closure list `[28, 50, 82, 126]` and match the observed list, so that match
does not uniquely determine the detailed interaction. Neither result relies
on a proposition merely declared `True` or `False`.
