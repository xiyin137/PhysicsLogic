# Cosmological Perturbation Collapse

`PhysicsLogic/Framework/CosmologicalPerturbationCollapse.lean` is the narrow
collapse-criterion component independently earned by Weinberg 1987 and
Press-Schechter 1974.

Its proof-free model retains exactly eight components: the selected
cosmological background, perturbation, and regime, plus the relation families
for background validity, perturbation representation, expansion-and-gravity
applicability, the collapse criterion, and gravitational collapse. Exact
selected semantics means equality with the context-derived model, not merely
agreement on the final collapse proposition.
`SelectedCosmologicalPerturbationCollapseSetupAt` combines that exact model
selection with the three physical setup facts.

The route requires that exact selection certificate, the three setup
premises, and a paper-local calculation identifying gravitational collapse
exactly with the paper-local criterion. Its ten claims separately expose the
selection certificate, each setup premise, the combined setup, the
calculation, route applicability, exact equivalence, the direct nonvacuous
model-native criterion, and the established criterion. The established result
is output-led: it stores the selected setup and exact collapse/criterion
equivalence. A checked reconstruction theorem recovers the implication-valued
calculation and complete applicability route from those direct outputs.

`NonvacuousExactCollapseCriterionAt` is the direct shared stopping point. It
requires the selected background validity, perturbation representation, and
expansion-and-gravity applicability facts themselves, together with the exact
collapse/criterion equivalence at that model. It deliberately does not assert
criterion satisfaction, actual collapse, or any perturbation distribution.

The framework now imports the mature structural-explanation contract through
typed `CosmologicalCollapseConstraint` and
`GravitationalCollapsePhenomenon` roles. A selected criterion structurally
explains the selected collapse only when the nonvacuous exact criterion and a
separate witness that the criterion is satisfied are both available. The
necessitation proof uses the exact criterion to derive actual collapse. It
does not infer mechanism, causal production, probability, abundance, or
observer selection.

Source-sensitive provenance is stricter. The proof-free
`CosmologicalPerturbationCollapseSourceConstraint` retains the exact selected
collapse model, one typed paper-local derivation token, and a
proposition-valued relation saying that derivation obtains. Its structural
context additionally requires the same satisfied ordinary collapse
constraint.
`source_derivation_applicable_route_and_satisfaction_realize_source_structural_collapse_explanation`
consumes the raw source relation, raw applicable route, and criterion
satisfaction; it does not consume an established criterion, a nonvacuity
projection, or the ordinary explanation. The source explanation now exposes
its derivation relation directly; forgetting the token and relation recovers
the ordinary structural explanation.

Weinberg realizes the criterion through his nonlinear spherical-collapse
bound in a positive-vacuum-energy cosmology. Press-Schechter realizes it
through positive-overdensity recollapse in its cold point-mass model. Vacuum
energy, anthropic selection, Gaussian counting, missing-mass correction,
mass spectra, and numerical experiments remain paper-local.

The two structural-explanation adapters are intentionally asymmetric.
Press-Schechter's established spherical condensation already contains the
positive-overdensity fact required by its criterion, so it directly realizes
the explanation. Weinberg's established nonlinear result contains the setup
and exact equivalence but not satisfaction of its vacuum-energy bound; its
adapter therefore requires `NonlinearCondensationBound` explicitly.

Their source-sensitive adapters are independently stronger about provenance.
Press-Schechter's `positiveOverdensitySphericalRecollapse` token requires only
the p. 429 spherical setup and the Appendix recollapse calculation; it excludes
virialization, missing-mass accounting, the mass spectrum, simulations, and
observational comparison. Weinberg's
`nonlinearSphericalVacuumEnergyCriterion` token requires only the p. 2608
spherical setup and nonlinear calculation yielding Eq. (7); its source theorem
keeps satisfaction of that bound separate and excludes maximum-perturbation
selection, observer conditioning, redshift conversion, and the intrinsic
vacuum distribution.

Both adapters construct named exact models and prove their paper-local
semantics are retained, then combine that certificate with their spherical
setup in a named selected-setup theorem before invoking the shared route. They
also define concrete paper interpretations and establish grounding from that
selected setup, theory use, world representation, and
conditional claim transfer. These grounding proofs do not assume the
paper-local collapse calculation, route applicability, exact criterion, or
established result. The final theorem combines that independent grounding
with the separately completed route and transfers all ten claims to the
selected theory and represented world. A collapse criterion still does not
supply a perturbation distribution or abundance calculation.

Countermodels separate an exact criterion from actual satisfaction of that
criterion and from structural explanation, an implication-valued calculation
from an applicable route and
from the direct nonvacuous proposition,
collapse from a perturbation distribution, technical completion from
theory/model/world grounding, complete setup-grounding from the missing
collapse calculation, and declared theory/world claims from reconstruction of
the calculation. A further countermodel has an exact collapse equivalence but
no selected setup and therefore cannot be grounded. An eight-way mutation
theorem independently changes every
selected index and retained relation family and rejects each changed model.
A provenance countermodel realizes the complete selected route, criterion
satisfaction, actual collapse, and ordinary structural explanation while
making the chosen source relation false; source-sensitive explanation still
does not follow.
A separate finite witness realizes a satisfied criterion and actual collapse
inside the selected spherical model. A second direct witness realizes the
nonvacuous model-native criterion, and direct activity theorems show that
each of its three index mutations and five relation mutations breaks that
proposition itself. Exactness is therefore model-scoped, as in both primary
papers, rather than a claim about arbitrary cosmological perturbations.

The two paper-local vacuity witnesses now retain that boundary as values.
Press-Schechter carries background density, positive-overdensity selection,
and a collapse residual; Weinberg uses the physical domain of its selected
equations-(1)-(7) readout and the equation-(7) condensation bound. In each
case the implication-valued calculation holds only because setup is absent,
while the direct established result fails. Weinberg's other finite witnesses
also separate an allowed vacuum-energy value from the one-to-two-order near-
bound expectation and separate a calculated cap plus Planck scale from
featurelessness of the intrinsic distribution.

The remaining paper-local formula and selection witnesses are value-backed.
Press-Schechter's Gaussian-tail witness retains positive volume, width,
expansion scales, density, sigma, a nonnegative variance, and an admissible
raw fraction while falsifying the variance/Gaussian/tail equalities. Its
accretion witness retains two strictly interior mass fractions while
falsifying the factor-two relation; the spectrum and moment witnesses retain
their positive physical domains while falsifying equations (12)-(14b).
Weinberg's sound-conditioning witness contains two distinct positive vacuum
energies, `100` and `200`, beneath the nonlinear cap `500` generated by
perturbation strength `729`, so correct observer conditioning and a sound
bound do not identify one parameter. The empty witness instead has zero
maximum perturbation strength and hence no compatible world, so vacuous
parameter agreement is not identification. A separate positive-domain
spherical readout retains positive gravity, vacuum energy, perturbation
strength, time, scale factor, and matter density while violating the
`500/729` condensation inequality. These cautions do not alter the shared
criterion route or promote abundance/selection into it.
