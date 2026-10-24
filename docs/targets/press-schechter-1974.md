# Press and Schechter 1974 Target

## Primary Source

William H. Press and Paul Schechter, *Formation of Galaxies and Clusters of
Galaxies by Self-Similar Gravitational Condensation*, Astrophysical Journal
187 (1974), 425-438.

The archived original journal scan is:

- `references/paradigm/cosmology/press-schechter-1974/press-schechter-1974.pdf`

No author TeX source is known. The NASA ADS scan preserves the original
journal pagination.

## Formal Scope

`PhysicsLogic/Papers/PressSchechter1974.lean` must capture:

1. the idealized cold, pressureless, self-gravitating point-mass gas in an
   expanding post-recombination Friedmann cosmology;
2. the hierarchy between interparticle, homogeneity, and horizon scales and
   the corresponding Newtonian regime;
3. the rejection of an imposed long-wavelength perturbation spectrum in
   favor of discreteness-generated fluctuations;
4. the identification of a sufficiently bound aggregate as one effective
   larger particle;
5. the spherical positive-overdensity calculation leading to finite maximum
   expansion, recollapse, violent relaxation, virialization, and a self-bound
   condensation, followed by the separately supplied effective-particle rule
   that represents the sufficiently bound aggregate as one larger particle;
6. the maximum-variance assumption, equations (7)-(10) for variance per
   volume, the initial spectrum's second mass moment, the Gaussian
   large-volume density, and the density-contrast width, followed by equation
   (11) for the Gaussian-tail collapsed fraction;
7. the logically separate correction for initially underdense material,
   including an explicit factor-of-two equality between raw and completed
   collapsed-mass values, shape preservation, and order-unity boundary
   uncertainty;
8. equation (12) for the differentiated collapse tail and equation (13) for
   the number-density spectrum, including its factor-two conversion,
   `M^(-3/2)` prefactor, low-mass power law, and exponential high-mass cutoff;
9. equations (14a)-(14b) for the later density and variance moments, their
   checked equal-scale reproduction consequence, and the
   initial-scale-independence calculation used to infer self-similarity;
10. cutoff-mass growth, synchronic and diachronic mass-radius relations, and
    preservation of the Newtonian hierarchy;
11. the two 1000-body experiments, their condensation finder, Experiment A's
    agreement with the maximum-variance linear scaling, and Experiment B's
    tentative nonlinear bootstrap;
12. the finder's asphericity limitation, possible numerical systematics, and
    the explicit need for further investigation;
13. the note-added-in-proof retraction of equations (23)-(27) for the ordered
    `alpha = 1/3` case, the correction of its linear growth exponent from
    `3/2` to `6/7`, the unchanged maximum-variance `alpha = 1/2` exponent `2`,
    and the analytic independence of the numerical bootstrap evidence;
14. the dangerous synchronic/diachronic object-class assumptions used for
    comparison with galaxies, globular clusters, clusters, and the Coma
    luminosity function;
15. the reported galaxy and cluster agreements, globular-cluster failure,
    and luminosity cutoff comparison;
16. the limited post-recombination growth, uncomfortably large isothermal
    seed requirement, and unexplained seed origin;
17. the alternative in which independently formed galaxies seed only the
    cluster hierarchy;
18. the broad and definition-sensitive deceleration estimate from cluster
    size and spacing;
19. the unexplained distinct object scales, omitted gas physics, incomplete
    control of correlations, semiquantitative analytic treatment,
    nondefinitive simulation, and prospectus status.

The source-map coverage layer must recover every nontrivial result from the
checked `ClaimsHold` premise map before applying its paper-local theorem.
Dependent collapse, self-similarity, proof-correction, observational, and
qualified-conclusion routes receive the exact transitive `routeDependencyIds`
bundle declared by the source graph; certificates establish predecessor
availability but are never mined for atoms. The raw
`all_routes_are_semantically_realizable` theorem assembles all eight routes
from the twenty-five source-facing setup, calculation, interpretation,
evidential, and scope inputs and certifies `routedArgument.routeIds`; the old
exhaustive name is a checked alias of that stronger construction.
The analytic route additionally projects
`AnalyticMassSpectrumSourceFormulaPackageAt` as the
`analyticFormula` output only after
`EstablishedAnalyticMassSpectrum` has been checked. The shared
thresholded-abundance output keeps its original raw-input route and does not
consume this paper-local formula package.

## Shared Framework

The spherical-collapse route and Weinberg 1987 independently realize
`Framework/CosmologicalPerturbationCollapse`.

The shared abstraction contains only:

- a selected cosmological background, perturbation, and regime;
- explicit background, perturbation, and dynamical applicability premises;
- a paper-local collapse criterion;
- a paper-local calculation identifying gravitational collapse with that
  criterion;
- an exact eight-component selected model and named retention certificate;
- a direct nonvacuous proposition requiring the selected setup and exact
  criterion itself, without asserting collapse or an abundance distribution;
- a named `press_schechter_inputs_realize_selected_collapse_setup` theorem
  combining exact model retention with the spherical setup;
- an output-led established exact criterion that stores that setup and direct
  equivalence while reconstructing the implication-valued calculation;
- concrete theory/world grounding that consumes the setup but does not assume
  the spherical-collapse calculation or result.

Gaussianity, smoothing or volume statistics, the factor-of-two correction,
mass spectra, self-similarity, virial identification, simulations,
observational abundance, vacuum energy, and anthropic selection are not
shared by this extraction.

The compatibility shared-collapse adapter consumes only
`EstablishedSphericalBoundCondensation`. It extracts the scoped setup and
exact positive-overdensity equivalence already established there rather than
replaying `SphericalCollapseCalculation` or its virialization bridge.

The distinct source-sensitive lane starts earlier.
`PressSchechterCollapseDerivationObtains` associates the
`positiveOverdensitySphericalRecollapse` token only with the p. 429 spherical
setup and Appendix calculation. The reverse adapter
`shared_collapse_setup_recovers_spherical_setup` ensures that the shared setup
is consumed rather than ignored, and
`spherical_collapse_calculation_realizes_shared_collapse_calculation` applies
the raw paper calculation to it.
`press_schechter_source_inputs_realize_source_structural_collapse_explanation`
therefore assumes neither the bound-condensation endpoint nor virialization,
abundance, spectrum, simulation, or observational results. Directional
countermodels separately permit setup grounding without the collapse output,
reject grounding of an exact equivalence when the selected setup is absent,
and reject source provenance even when the ordinary explanation is complete.

Together with Bond et al. 1991, the paper independently realizes the separate
`Framework/ThresholdedCollapseAbundance` component. Press-Schechter maps its
maximum-variance Gaussian-tail count to the raw fraction, its initially
underdense accretion estimate to missing-mass accounting, and its analytic
formula to the normalized differential spectrum. Bond et al. use prior
absorbing-barrier crossings instead, so neither mechanism is imposed on the
generic shared vocabulary. A separate source-valued abundance readout keeps
the original maximum-variance equation, expansion-ratio threshold, half-erfc
tail, assumed underdense-accretion factor of two, equation-(13) density,
uncontrolled boundary overlap, and the two finite 1000-body experiments.
It explicitly rejects retrofitting the 1991 first-crossing argument into the
1974 source, treating the boundary estimate as rigorously proved, upgrading
finite numerical evidence to a nonlinear bootstrap theorem, or claiming a
modern universal halo mass function. The selected setup still licenses the
raw count and missing-mass accounting as separate calculations; only the
normalized-spectrum calculation consumes both outputs.

The same source-ordered route directly realizes a scoped
`ReductionAndEmergence.RealizationContext`. The proof-free source description
contains the selected Gaussian threshold count and accretion-completed mass
accounting; the distinct target description exhibits the equation-(13)
normalized differential spectrum. This is not a reduction of the nonlinear
cosmological dynamics, a halo-identification theorem, or a galaxy-formation
result.

The shared abundance result is the exact selected semantics plus the direct
setup and all three outputs; the framework reconstructs all three calculation
contracts and route applicability from those facts. Typed countermodels
distinguish raw counting from mass accounting in both directions, accounting
from spectrum conversion, and
outputs from the setup that justifies them. Technical completion and
theory/model/world grounding remain independent in both directions: grounding
requires `MaximumVarianceCountingSetup` but no abundance output. Exact
model retention observes the context-owned selected perturbation,
cosmological model, spectrum, and all four relation families through its
unique `selectedModel`. The established result is the direct nonvacuous
proposition in which setup, raw tail, underdense-accretion
accounting, and normalized spectrum all hold at that same model;
implication-valued calculations without setup do not.

The output-led Press-Schechter abundance adapters consume only
`EstablishedAnalyticMassSpectrum` and reconstruct the shared calculation
contracts from its direct Gaussian-tail, missing-mass, and normalized-spectrum
outputs. The paper-local calculation contracts are not passed into those
compatibility adapters a second time. A separate source-input theorem applies
`GaussianTailCalculation` and `UnderdenseAccretionCorrection` independently
to `MaximumVarianceCountingSetup`, then applies
`AnalyticMassSpectrumCalculation` to their outputs. It constructs the shared
applicable route and scoped derivational reduction without assuming the
terminal paper result or either shared endpoint. The independent grounding
adapter consumes only the maximum-variance setup and world representation.

The paper-local terminal result now retains the value-level displayed chain,
not only its qualitative predicate names. `GaussianTailFormulaBundle` stores
equations (7)-(11): the variance-per-volume relation, initial-spectrum
second-moment integral, Gaussian density, density-contrast width, and erfc
tail. The accretion stage
retains `FactorTwoCollapsedMassFormulaAt` separately. The spectrum stage
retains equation (12) for the differentiated tail and equation (13) for both
the factor-two number-density conversion and closed-form
`M^(-3/2)` exponential spectrum. These equalities are explicit imported
calculus hypotheses: the module does not pretend to prove the Gaussian
integral or derivative.

The downstream self-similar result now also retains equations (14a)-(14b).
They distinguish the initial density and sigma from the later density and
sigma, identify the latter as first and second moments of the derived
spectrum, and retain their expansion-scale laws. A checked theorem proves the
paper's equal-scale observation: when `R1 = R2`, those formulas reproduce the
initial density and sigma-squared parameters. The integral equalities remain
imported mathematics, while the equal-scale consequence is proved in Lean and
is consumed by the self-similarity bridge.

The typed source relation
`pressSchechterAbundanceDerivationObtains` retains those four raw contracts
under `maximumVarianceGaussianTailAccretionAndSpectrum`. The theorem
`press_schechter_source_inputs_realize_source_abundance_derivational_reduction`
uses that relation and the independently constructed route; the normalized
spectrum alone cannot assign Press-Schechter provenance to Bond et al.'s
first-crossing calculation.

Those same raw inputs now also realize
`DirectStructuralThresholdedCollapseAbundanceExplanationAt` without an
established endpoint or derivational-reduction shortcut. The typed source
relation first reconstructs the raw shared route and then realizes
`DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt`, retaining
the maximum-variance Gaussian-tail, underdense-accretion, and equation-(13)
order. Thus the shared normalized spectrum is explained by the selected
Press-Schechter route without being promoted to a general halo-formation
explanation.

## Logical Cautions

- a positive-overdensity collapse criterion is not a perturbation abundance;
- the checked shared distribution-boundary witness retains strength one above
  threshold zero, zero distribution support, zero normalization, maximum
  strength one, zero raw tail, and nonzero distribution/abundance residuals.
  It makes the pp. 428-429 ordering explicit: positive spherical overdensity
  does not supply the separately assumed large-volume Gaussian distribution,
  its width and tail, or factor-of-two mass accounting;
- virialization and sufficient binding do not by themselves produce an
  effective-particle representation; the separate bound-aggregate rule must
  be applied;
- Gaussian tail counting does not by itself account for all mass;
- the factor-of-two correction is a separate spherical estimate, not a
  consequence of Gaussianity;
- analytic self-similarity does not establish nonlinear bootstrap behavior;
- numerical similarity is evidence under the simulation protocol, not a
  proof of the analytic exponent or the real-universe model;
- equations (23)-(27) are not retained for the ordered `alpha = 1/3` case;
  the published note added in proof explicitly retracts them and corrects the
  early linear exponent while leaving the `alpha = 1/2` case unchanged;
- an observational fit under the class-identification assumptions does not
  identify a unique formation mechanism;
- the cluster-only alternative deliberately weakens the claim about galaxy
  formation;
- the deceleration estimate is broad and sensitive to object definitions;
- the paper explicitly presents the work as preliminary and improvable.

## Acceptance Criteria

- every route ends in a substantive Lean theorem;
- every source-map route has an exhaustive semantic realization theorem;
- calculations and approximations occur as explicit theorem hypotheses;
- implication-shaped calculations and bridges are source-supplied
  independently; result steps are the first points that apply them to their
  selected inputs or certified predecessor outputs;
- every nontrivial route step recovers its exact selected atoms from a checked
  premise map before invoking the corresponding Press-Schechter theorem;
  dependent route theorems consume computed transitive dependency bundles,
  and only the raw all-routes theorem assembles those bundles;
- the analytic abundance route and numerical experiment route are independent
  source-map roots rather than descendants of the collapse or self-similarity
  endpoints; the proof-correction route is the first route that consumes both
  self-similarity and numerical evidence;
- the note-added-in-proof correction is a distinct terminal route consumed by
  the observational assessment and complete paper conclusion;
- the factor-of-two normalization is not hidden inside Gaussian counting;
- equations (7)-(11), the factor-two value equality, and equations (12)-(13)
  are retained by `EstablishedAnalyticMassSpectrum` and individually
  projected by checked theorems; their conjunction is
  `AnalyticMassSpectrumSourceFormulaPackageAt`, exposed by the
  checked source-map step `retainAnalyticSpectrumFormulaPackage`;
- equations (14a)-(14b) are retained by `EstablishedSelfSimilarSpectrum`,
  and their equal-scale parameter-reproduction consequence is checked rather
  than merely named;
- the underdense-accretion calculation does not consume the Gaussian-tail
  result; the final spectrum calculation is the first route step requiring
  both;
- analytic and numerical routes remain separate;
- observational assumptions and failures remain visible;
- the shared collapse framework is realized by both Press-Schechter 1974 and
  Weinberg 1987 and includes explicit theory-model grounding;
- the named selected-collapse-setup certificate is consumed before shared
  route applicability and grounding;
- a finite framework witness realizes a satisfied scoped criterion and
  collapse; the established route also projects to the direct nonvacuous
  criterion proposition, while direct activity theorems make all three indices
  and five relations affect that proposition itself;
- the concrete collapse-grounding theorem uses setup but no collapse
  calculation, route, exact criterion, or established result;
- the established shared collapse result stores setup and exact equivalence
  directly and reconstructs its implication-valued calculation and route;
- the Press-Schechter collapse adapter exhibits the direct nonvacuous shared
  criterion from `EstablishedSphericalBoundCondensation` alone, without
  importing abundance logic or replaying collapse calculations;
- that terminal result also realizes structural explanation because its
  selected spherical setup already contains the positive-overdensity witness;
  this conclusion adds neither abundance nor mechanistic-production logic;
- the grounded collapse adapter transfers all ten retained claims to the
  selected theory and represented world;
- the shared abundance adapter transfers every retained setup, calculation,
  output, applicability, and established-result claim to the selected theory
  and represented world;
- the Press-Schechter abundance route exhibits the direct nonvacuous shared
  proposition from `EstablishedAnalyticMassSpectrum` alone, and finite
  framework mutations make all three selected values and four relation
  families affect that proposition;
- the Gaussian-tail, underdense-accretion, and equation-(13) route directly
  realizes the shared scoped derivational reduction, without promoting it to
  halo identity, galaxy formation, nonlinear dynamics, or full-theory
  reduction;
- that source-input reduction applies all three paper-local calculations in
  dependency order and consumes neither `EstablishedAnalyticMassSpectrum` nor
  a shared established endpoint;
- the source-sensitive reduction additionally retains the typed
  maximum-variance Gaussian-tail/accretion derivation and cannot recover it
  from a shared endpoint or ordinary reduction;
- the same raw source route realizes ordinary structural explanation, while
  the typed maximum-variance Gaussian-tail/accretion relation realizes the
  stronger source-sensitive explanation; neither theorem consumes an
  established abundance or ordinary derivational reduction;
- vacuity countermodels distinguish each implication-valued collapse,
  abundance, and proof-correction contract from its direct established result;
- typed shared countermodels preserve the logical separation between the raw
  Gaussian tail, independently licensed underdense-accretion correction,
  normalized spectrum, and theory/model/world grounding;
- countermodels separate collapse from abundance, Gaussian counting from
  normalization, positive-domain Gaussian/accretion/spectrum predicates from
  the displayed value-level equations, positive-domain moment reproduction
  from equations (14a)-(14b), analytic similarity from bootstrap, and fit
  from uniqueness;
- the finite countermodels retain spherical density/overdensity and collapse
  residual, abundance volume/width and three calculation residuals, numerical
  experiment count and correction residual, distinct raw/completed fractions,
  selected forms of equations (7)-(14b), predicted/measured growth exponents,
  two observational fit errors with nonzero mechanism separation, and an
  absent perturbation-distribution sample. None may regress to a bare
  proposition or Bool-labeled truth table;
- the Gaussian witness retains positive volume, width, expansion scales,
  density, sigma, nonnegative variance, and an admissible raw fraction; the
  accretion witness retains strictly interior raw/completed fractions; and the
  analytic-spectrum/moment witnesses retain their complete positive domains.
  Their failed equalities, not a name-only premise, establish each
  non-implication;
- all source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the Friedmann, spherical-collapse, Gaussian, or moment integrals;
- proving correctness of the 1000-body integration or finder;
- replacing the paper's model by modern cold-dark-matter halo theory;
- endorsing the seed scenario or reported observational agreement;
- deriving a universal halo mass-function library from one historical paper.
