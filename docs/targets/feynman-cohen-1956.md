# Feynman-Cohen 1956 Formalization Target

## Primary Source

R. P. Feynman and M. Cohen, *Energy Spectrum of the Excitations in Liquid
Helium*, Physical Review **102** (1956), 1189-1204.

The original APS article and searchable extracted text are archived under
`references/paradigm/condensed-matter/feynman-cohen-spectrum-1956/`. The
formalization follows the complete sixteen-page article, including the data
and identity appendices.

## Parsed Logical Routes

The Lean formalization distinguishes eighteen source-mapped routes:

1. Landau's phonon-maximum-roton-rise spectrum and thermodynamic gap;
2. the simple density-mode trial, momentum orthogonality, variational ordering,
   center-of-mass exclusion, exact phonon limit, and roton discrepancy;
3. localized-packet scale, group motion, directed current, and stationary
   continuity failure;
4. the varied return-flow phase, boundary condition, energy lowering, and
   foreign-atom calculation;
5. the exact symmetrized identical-particle return-flow state and its
   explicitly linearized tractable replacement;
6. the qualified atom-sized vortex-ring interpretation;
7. diffraction data normalization, zero-temperature extrapolation, and
   large-momentum uncertainty;
8. the zero-temperature pair and three-body identities, including the stated
   absence of a rigorous proof for the latter identity;
9. Kirkwood superposition, exact error expression, correction, and residual
   three-body uncertainty;
10. the remaining integral comparisons, estimates, omissions, and numerical
    quadratures;
11. the improved-state norm and nonzero denominator;
12. the independent correlation-corrected energy numerator;
13. quotient identification and the fixed-momentum variational upper bound;
14. return-flow-strength optimization, roton momentum, and 11.5 K minimum;
15. separate small-, intermediate-, and high-momentum conclusions;
16. the three-source numerical error budget and 10.9-12.1 K interval;
17. the qualified curvature, hump, and thermodynamic consequences;
18. assembly of the complete scoped result.

Every implication-valued calculation or assessment is an independent theorem
premise. No `Established...` or `Complete...` proposition stores one of those
contracts. The source map independently checks this distinction and checks the
exact predecessor graph.

Coverage is premise-aware at the semantic boundary. Each dependent result
step receives the exact `ClaimsHold` map declared by its source-map rule,
recovers every selected inherited and local proposition from that map, and
only then applies the paper-local theorem. Route certificates establish
transitive predecessor availability; they are not used to replay an inherited
conclusion as an unexamined witness. The complete route performs the same
reconstruction for all thirteen substantive outputs, whose exact source-map
premise list is pinned by
`complete_result_applies_all_selected_outputs`. A single dependency-aware
route helper covers both root and downstream routes. The raw
`all_routes_are_semantically_realizable` theorem then builds the entire
backflow branch, correlation-correction branch, and their variational merge
from the paper-local benchmark, calculations, data scopes, and assessments;
the exhaustive theorem accepts no completed route certificate.

## Value-Level Formula Spine

The paper-local `VariationalEnergyFormulaReadout` now retains the central
scalar formulas rather than only naming their calculation stages:

- equation (9), `E_1(k) = hbar^2 k^2 / (2 m S(k))`, with positive selected
  wave number, helium mass, reduced Planck constant, and structure factor;
- equation (61), the printed correlation-corrected backflow quotient with
  coefficients `0.186`, `1.117`, `0.0246`, `0.0049`, and `0.108`, its nonzero
  denominator, and the strict selected-sector variational comparison;
- equation (63), the optimized `p_0 / hbar = 1.85 inverse Angstrom` and
  `Delta / k = 11.5 K` values, while the earlier simple and thermodynamic
  `19.1 K` and `9.6 K` values stay attached to the simple benchmark.

The readout is not free-floating arithmetic. Its selected and optimized
momenta, structure factor, three-body data, return-flow strength, simple and
improved energies, and reported gaps are tied back to the same paper-local
objects through proposition-valued representation predicates.
`EquationNineFormulaPackageAt`, `EquationSixtyOneFormulaPackageAt`, and
`EquationSixtyThreeFormulaPackageAt` are deliberately staged in the simple
benchmark, improved spectrum, and optimized-gap outputs respectively. The
source map and coverage theorems check that each route exposes and retains the
appropriate package. A concrete countermodel proves that a merely named
variational output does not supply the printed formulas.

## Logical Cautions

- The simple and improved spectra are variational upper bounds, not exact
  eigenvalues.
- Exact small-momentum phonon behavior does not establish exactness at the
  roton minimum.
- Pair data come from diffraction; exact three- and four-body correlations are
  not thereby supplied.
- Correct short- and long-distance limits do not constitute a rigorous proof
  of the three-body identity used in Appendix B.
- The exact symmetrized return-flow state and the linearized state used for the
  numerical calculation are distinct.
- The computed high-momentum single-mode branch is rejected as the lowest
  spectrum when a lower two-excitation state exists.
- The nonlinear high-momentum reduction is conjectured, not calculated.
- Agreement of the gap energy does not guarantee accuracy of other
  observables or exactness of the trial state.
- The vortex-ring picture is a qualified physical interpretation, not a
  derived microscopic ontology.

Twelve checked nonimplication theorems protect these distinctions directly in
the primary Lean module, including the new name-only formula countermodel.

## Shared Extraction

The paper uses `Framework/MomentumResolvedVariationalBound.lean` as a dependent
refinement of Feynman 1954. It is not counted as independent extraction
evidence because the construction explicitly starts from and corrects the
earlier Feynman state.

Only the neutral selected-state, norm, numerator, quotient, sector-minimum,
and upper-bound route is shared. Return flow, symmetrization, diffraction
processing, correlation identities, Kirkwood correction, numerical gap,
error budget, momentum qualifications, thermodynamics, and vortex
interpretation remain paper-local.

The adapter assigns all eleven shared selected values and all seventeen shared
relation families to the context-owned `selectedModel`. It builds the shared
route from direct paper-local outputs. It does not retrieve or replay a
calculation contract from an established paper result. Exact energy equality
and single-mode saturation remain stronger local predicates and are not part
of the selected shared model.

The typed dependent derivation
`symmetrizedLinearizedBackflowWithControlledCorrelationQuotient` requires the
established symmetrized/linearized backflow trial, controlled correlation
inputs, and separate norm, numerator, and variational calculations. The
source adapter executes those calculations to construct the shared route and
then realizes the source-sensitive structural explanation. This records the
paper's physical provenance without counting it as independent evidence for
extracting the framework.

Grounding is constructed separately from exact selected semantics, the
inhabited description/ground-state/nonzero-momentum/density-mode setup,
explicit theory use, world representation, and conditional claim transfer. It
consumes none of the backflow construction, correlation, norm, numerator,
quotient, optimization, or assessment calculations.

## Printed-Formula Domain Audit

The variational countermodel retains positive wave numbers, helium and Planck
scales, structure factors, and a nonzero backflow denominator while
withholding the printed energy formulas. No constant named-output predicate
replaces this distinction.

## Acceptance

- Every substantive route ends in a checked Lean theorem.
- All 33 source atoms and all 18 routes have semantic coverage.
- Route exhaustiveness is constructed from raw paper-local inputs, not assumed
  route certificates.
- Calculation and assessment atoms are independent source-map hypotheses.
- Dependent result steps recover typed inputs from their checked `ClaimsHold`
  maps; certificates only establish predecessor availability.
- Established results contain direct physical propositions and no stored
  calculation contracts.
- Variational, numerical, regime, empirical, and interpretive qualifications
  remain distinct.
- Twelve formal nonimplications protect the paper's major logical boundaries.
- Equations (9), (61), and (63) are staged value-level packages tied to their
  selected physical objects, not prose labels.
- The dependent shared adapter consumes direct outputs and preserves exact
  paper-local semantics.
- The source-sensitive adapter preserves the dependent backflow/correlation
  derivation and cannot be obtained from the common upper-bound endpoint
  alone.
- Source, policy, build, formal-logic, HTML, and axiom audits pass.
