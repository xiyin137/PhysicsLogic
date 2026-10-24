# Weinberg 1987 Anthropic Bound Target

## Primary Source

Steven Weinberg, *Anthropic Bound on the Cosmological Constant*, Physical
Review Letters 59 (1987), 2607-2610.

The archived original journal article is:

- `references/paradigm/cosmology/weinberg-1987/weinberg-1987.pdf`

No author TeX source is known for this pre-arXiv article. The stable APS
journal PDF supplies the source pagination.

## Formal Scope

`PhysicsLogic/Papers/Weinberg1987.lean` must capture:

1. the positive-cosmological-constant, spatially flat, continually expanding,
   matter-dominated model scope;
2. observer conditioning through prior formation of a sufficiently large
   gravitationally bound system;
3. the paper's claim that positive vacuum energy is irrelevant to subsequent
   life once such a system has formed;
4. the uniform spherical-overdensity model, positively curved interior,
   smooth early-time branch, Friedmann equation, and mass conservation;
5. the nonlinear condensation threshold
   `rho_V < (500 / 729) * rho_tilde`;
6. the distinct linear estimate with coefficient `2.97` and the checked
   conclusion that it does not reproduce the nonlinear threshold;
7. the maximum-perturbation conversion from the nonlinear collapse threshold
   to an anthropic upper bound, with the threshold retained as an explicit
   prerequisite rather than silently rebuilt inside the quasar route;
8. the collapse-time and redshift-time calculation yielding equation (10);
9. the `z_c = 4.5` quasar evaluation and lower bound of `550 * rho_0` on the
   anthropic cap;
10. a distinct intrinsic vacuum-energy distribution, not the actual
    perturbation-strength distribution, together with the additional smooth,
    featureless-below-the-computed-cap and Planck-scale assumptions needed for
    the expectation that the observed value lies within one or two orders of
    that same cap;
11. the separate missing-mass and cosmic-age assessments;
12. the conditional inference that a value at least three orders below the
    cap would defeat the proposed anthropic explanation;
13. the unsettled status of the 1987 galaxy-count interpretation and the
    conditional role of possible higher-redshift condensations;
14. the deferred negative-vacuum-energy and recollapsing-cosmology cases.

## Shared Foundation

Observer conditioning remains paper-local. `CorrectConditioning` states the
selected biconditional between conditioned admissibility and prior
admissibility plus observer compatibility, while `SelectionBoundSound` states
the selected upper-bound implication. The checked paper theorem consumes both
only after the selected conditioned-world witness and paper-local bound-system
criterion are supplied. `selected_world_makes_conditioning_nonvacuous`
separately witnesses that the conditioned class contains the selected world;
this does not identify a unique vacuum-energy value across all compatible
worlds. The former generic `SelectionConditioningContext` had no independent
second paper client and is archived rather than counted as mature shared
logic.

The nonlinear spherical-collapse route and Press-Schechter 1974 also
independently realize
`Framework/CosmologicalPerturbationCollapse`. The shared abstraction records
only the selected background, perturbation, and regime, all five relation
families used by the collapse route, and a paper-local calculation identifying
collapse with the paper-local criterion. Weinberg constructs the exact shared
model and proves a named retention certificate before route applicability. A
direct nonvacuous shared proposition requires the selected setup and exact
collapse/criterion equivalence themselves, without asserting criterion
satisfaction, collapse, a perturbation distribution, or observer selection. A
named `weinberg_inputs_realize_selected_collapse_setup` theorem combines exact
model retention with the paper's spherical setup. The output-led established
criterion retains that setup and direct equivalence; a checked theorem
reconstructs the implication-valued calculation and complete route. A concrete
interpretation then grounds that model from the selected physical setup,
theory use, represented world, and claim-transfer bridges without assuming
the nonlinear collapse calculation or result. Weinberg's vacuum-energy
inequality remains paper-local, as do the redshift conversion, perturbation
distribution, observer selection, and explanatory assessment.

The compatibility adapter consumes only
`EstablishedNonlinearSphericalCollapse`, which retains the complete spherical
setup and direct nonlinear equivalence but not the implication-valued
`NonlinearCollapseCalculation`. Its shared projections recover their inputs
from that terminal result.

The source-sensitive lane instead starts from the raw p. 2608 premises.
`WeinbergCollapseDerivationObtains` associates the
`nonlinearSphericalVacuumEnergyCriterion` token only with the spherical setup
and nonlinear calculation yielding Eq. (7).
`shared_collapse_setup_recovers_spherical_setup` reconstructs the paper-local
setup from the shared one before
`nonlinear_collapse_calculation_realizes_shared_collapse_calculation` applies
the calculation.
`weinberg_source_inputs_realize_source_structural_collapse_explanation` then
separately requires the selected `NonlinearCondensationBound`; it assumes
neither the terminal nonlinear result nor maximum-strength conversion,
observer conditioning, redshift evidence, or the intrinsic vacuum
distribution. The linear-comparison result remains a separate route retaining
the applied `2.97` estimate and its mismatch with the nonlinear coefficient.

Directional countermodels show that the selected setup can be grounded while
the collapse calculation fails, and that an exact collapse equivalence without
the selected setup cannot be grounded.

## Logical Cautions

- observer compatibility is not a probability distribution over vacuum
  energies;
- an allowed interval is not a unique prediction;
- a large anthropic upper bound does not by itself explain a much smaller
  observed value;
- the near-bound expectation depends on the intrinsic-distribution
  assumption;
- the perturbation-strength distribution used to calculate the cap is not the
  intrinsic vacuum-energy distribution used to support a near-cap
  expectation;
- the linear growth estimate is not substituted for nonlinear collapse;
- an actual perturbation distribution and its maximum do not by themselves
  define the anthropic cap without the nonlinear collapse threshold;
- the checked shared distribution-boundary witness retains strength one,
  threshold one, one support witness, unit selected density and normalization,
  positive maximum strength one, zero distribution residual, and nonzero
  abundance residual. It therefore realizes the PRL pp. 2607-2609
  perturbation-distribution premise while withholding nonlinear condensation
  and thresholded abundance;
- the quasar result is a lower bound on the upper bound, not a measurement of
  the vacuum energy;
- possible phenomenological benefits are not evidence that the selection
  explanation is correct;
- the paper's final negative verdict is conditional, not an unconditional
  theorem from the 1987 observations.

## Acceptance Criteria

- every route ends in a substantive Lean theorem;
- every source-map route has an exhaustive semantic realization theorem;
- equation-level calculations appear as explicit hypotheses with their exact
  logical outputs;
- the maximum-strength cap route consumes the nonlinear collapse route, and
  the quasar route consumes that cap route rather than appearing as an
  independent empirical root;
- the intrinsic-distribution route consumes the computed cap route, keeps its
  vacuum-energy distribution typed separately from the perturbation
  distribution, and indexes both featurelessness and the near-bound
  expectation by that cap;
- observer conditioning is a substantive paper-local deduction from the
  selected conditioning law, bound law, and bound-system criterion;
- the selected world directly realizes nonvacuous conditioning without being
  upgraded to parameter identification;
- source claims distinguish calculations, physical assumptions, author
  expectations, interpretive bridges, and open scope;
- the exact eight-component collapse model has a named selected-setup
  certificate consumed by applicability and grounding;
- a finite framework witness realizes a satisfied scoped criterion and
  collapse; the established route also projects to the direct nonvacuous
  criterion proposition, while direct activity theorems make all three indices
  and five relations affect that proposition itself;
- the concrete grounding theorem consumes no nonlinear-collapse calculation,
  route-applicability proposition, exact criterion, or established result;
- the established shared criterion stores the selected setup and direct exact
  equivalence and reconstructs the implication-valued calculation and route;
- the Weinberg collapse adapter exhibits the direct nonvacuous shared
  criterion from `EstablishedNonlinearSphericalCollapse` alone, without
  importing observer selection or the anthropic bound;
- structural explanation requires the separate paper-local
  `NonlinearCondensationBound` witness, because the established exact
  collapse/bound equivalence does not itself assert satisfaction or collapse;
- the implication-valued nonlinear calculation is consumed only by the
  source-facing constructor and cannot be replayed by a shared consumer;
- calculation and interpretation contracts are introduced independently in
  the source map, and result steps apply them only to the exact checked
  premise lists declared by their source-map rules;
- the intrinsic vacuum-distribution assumption is a source claim of its own;
  `SmoothDistributionSetup` is derived from that assumption together with the
  exported perturbation distribution and computed cap, rather than introduced
  with an off-graph theorem input;
- the conditional explanatory-failure step consumes
  `DistributionAndBenefitConclusion` and recovers its near-cap expectation
  there, rather than using an unstated expectation;
- route certificates certify dependency closure and derivability only;
  coverage extracts physics propositions from `ClaimsHold`, never from
  certificate-declared outputs;
- all seven routes are constructed exhaustively from raw paper-local inputs
  without assuming route certificates;
- the complete paper conclusion retains
  `DistributionAndBenefitConclusion`, including both the missing-mass and
  cosmic-age assessments;
- the grounded collapse adapter transfers all ten retained shared claims to
  the selected theory and represented world;
- countermodels show that empty conditioning agreement does not identify a
  parameter, a sound bound need not identify a parameter, an allowed value
  need not be explained, and a positive cap does not determine an intrinsic
  distribution; a calculated positive cap plus a Planck-scale premise also
  does not supply featurelessness; a further countermodel shows that a
  vacuous nonlinear-calculation implication does not establish the spherical
  setup and calculated collapse result;
- the sound-selection witness retains two distinct positive vacuum energies
  (`100`, `200`) and positive maximum perturbation strength `729`, both below
  the nonlinear anthropic cap `500`; the empty-selection witness retains a
  positive vacuum energy but zero maximum perturbation strength, so no
  compatible world exists and agreement remains vacuous;
- the finite witnesses retain the selected vacuum-energy value, anthropic
  cap, two-order near-bound factor, calculated cap and Planck vacuum scale,
  intrinsic-density values at zero and at the cap with allowed variation,
  and the physical-domain/equation-(7) predicates of both a positive-domain
  failed spherical readout and the separate zero-domain vacuity readout.
  None may regress to a bare proposition or a structured/
  featureless constructor truth table;
- all source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the Friedmann or spherical-collapse equations;
- deriving the primordial perturbation distribution;
- endorsing anthropic selection as a complete explanation;
- updating the paper with modern cosmological measurements;
- treating negative vacuum energy or recollapsing universes;
- extracting a generic anthropic-prediction framework from one paper.
