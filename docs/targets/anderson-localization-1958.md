# Anderson Localization 1958 Formalization Target

## Primary Source

P. W. Anderson, *Absence of Diffusion in Certain Random Lattices*,
Physical Review **109** (1958), 1492-1505.

The original APS article and searchable extracted text are archived under:

`references/paradigm/condensed-matter/anderson-localization-1958/`

## Formal Scope

`PhysicsLogic/Papers/AndersonLocalization1958.lean` must distinguish:

1. the isolated three-dimensional lattice model from the experimental
   spin-diffusion and impurity-band systems it is intended to approximate;
2. site positions that may be regular or random from the essential
   independent randomness of the site energies;
3. a specified low density, the single-excitation sector, short-range hopping,
   a localized initial excitation, and the absence of an external thermal
   reservoir;
4. the Laplace-transformed evolution, self-energy expansion, locator control,
   and locator-distribution calculation from the first-order sum, retained in
   the established first-order result, including the fixed
   `Gamma(1/2) = sqrt(pi)` coefficient in equations (32)-(33);
5. a finite typical locator from its divergent mean, with rare resonances
   identified as the reason an averaged transition rate is misleading;
6. a neutral power-law range-test setup and retained random-distance
   calculation from the derived inverse-cube interaction boundary, so the
   route does not assume its conclusion;
7. coherent virtual returns to the initial state from real transitions,
   including their separation into a diagonal wave matrix and a remaining
   model operator before the high-order path estimate;
8. repeated-index resummation from the remaining nonrepeating-path series;
9. the retained finite-connectivity, flat-energy-distribution,
   path-term-distribution, selected-criterion, and convergence-bridge logic
   from the less quantitative random-distance range test; the high-order
   approximation must retain equation (19)'s full value-level box law
   `P(E) = 1/W` for `|E| < W/2` and `P(E) = 0` outside, rather than an
   uninterpreted flat-distribution label;
10. fixed-energy probability statements from the later finite-lattice
   Green-function pole interpretation and its infinite-system limit;
11. the actual diagonal resolvent, energy-resolved pole extraction, and
   imaginary-part asymptotic reduction from a mere localization label;
   `Im Sigma(sigma) = -sigma X(sigma)` and a finite nonnegative limit `X0`
   derive the pole weight `p = 1/(1+X0)`, not a persistent instantaneous
   return amplitude;
12. probabilistic localization of a typical state from a global one-to-one
   labeling of every perturbed eigenstate by an unperturbed site;
13. a positive infinite-volume spectral weight from positive weights at each
    finite cutoff: an eventual uniform bound on the normalized locator and
    convergence of the tracked weight are explicit inputs. The uniform
    late-time spatial-tail reading of the Introduction remains a separate
    dynamical interpretation on genuinely unbounded sites. The selected
    isolated transport-rate value follows only by applying its conditional
    confinement-to-transport bridge to these results; distinguish that result from
    transport in the presence of a bath,
    high density, strong coupling, or the inverse-cube tail; the separate
    inverse-cube result must retain its logarithmic locator divergence and
    finite self-energy boundary.

## Logical Cautions

- Equation (1), printed on p. 1493, must differentiate the actual site
  amplitude after preparation, not an independent derivative readout.
  Its off-diagonal hopping action must be mathematically defined; a default
  value for a nonsummable `tsum` is not a Hamiltonian action.
- Real site energies and Hermitian off-diagonal transfer entries are explicit
  closed-Hamiltonian compatibility. Finite-site probability conservation is
  derived from those entries and the actual evolution. Infinite-site domains
  and sum/derivative interchange remain separate mathematical obligations.
- The initial unit excitation and global normalization do not imply the
  amplitude equation. A non-Hermitian one-way hopping solution has the actual
  initial datum and Schrodinger derivatives but probability `1+t^2`.
- Raw diagonal hopping is excluded from the sum. It must not be added a
  second time alongside the separately selected site energy.
- A divergent mean locator does not imply typical transport.
- A positive parameter called `Gamma(1/2)` does not imply the exact source
  value `sqrt(pi)`; changing it alters the exponential rare-resonance
  suppression in equation (33).
- Positive disorder width alone does not determine the height, nonzero
  density, or finite support of the equation-(19) box. Its width times its
  central density must equal one.
- The normalized box approximation belongs to the high-order path route;
  it must not be imposed silently on the more general first-order locator
  distribution.
- First-order nondecay does not establish all-order localization.
- A coherent virtual return to the initial state does not count as a real
  transition or transport event merely because it is resummed.
- The critical ratio is an estimate and depends on the path model.
- The random-distance calculation tests the interaction-range threshold but
  does not supply the quantitative lattice threshold.
- The interaction-range route must not assume faster-than-inverse-cube decay
  before deriving the inverse-cube boundary.
- Localization is stated probabilistically for typical states; the paper
  explicitly retains difficulty with a global site-to-eigenstate
  correspondence.
- Fixed independently chosen energy estimates do not automatically apply at
  a disorder-dependent pole. That probabilistic-to-spectral interpretation
  remains an explicit source calculation, not a proved quantifier exchange.
- Equations (87) and (92) describe spectral pole weights. Interference between
  energy components can make instantaneous return vanish arbitrarily late.
  The imaginary-part reduction is a limit statement, not an exact identity
  for the full Green function at every positive broadening.
- Positive finite-cutoff weights can tend to zero. A uniform locator bound
  cannot be replaced by a separate finite bound for each cutoff.
- Degenerate modes must be grouped by energy before their spectral weights
  are squared. A generic spectral-to-time-average theorem is not silently
  assumed; the coherent control computes its actual Cesaro mean directly.
- The printed `s = sigma + i E` in equation (86) gives
  `i s = i sigma - E`, whereas the right-hand denominator of (88) uses
  `i sigma + E`. The formalization records this mismatch, uses the latter
  energy convention for its resolvent, and does not silently identify the
  two expressions or declare a preferred correction to the source.
- The unbounded coherent two-site block is a constructed control, not
  Anderson's full random lattice. It satisfies actual Schrodinger evolution
  and normalization, is confined to two sites, has two half-weight poles,
  and has mean return probability `1/2` despite arbitrarily late zeros.
- A spectral atom or a pointwise spatial amplitude tail alone is not a
  general theorem about probability moments or diffusion coefficients.
- The inverse-cube transport time and exponentially small rate are rough
  estimates, not exact transport coefficients.
- The inverse-cube case has slower-than-exponential transport and is outside
  the short-range no-diffusion theorem.
- The isolated model does not determine bath-assisted experimental transport.

## Shared Extraction

Together with MacKinnon-Kramer 1981, this paper earns:

- `PhysicsLogic/Framework/ResolventDecayLocalization.lean`

The shared applicability route retains the selected disordered model, Green
function, localized-state descriptor, kernel-decay calculation, localization
interpretation, and explicit rejection of an unqualified all-state conclusion.
The established endpoint does not store those implication contracts: it keeps
exact selected semantics and the direct setup, descriptor, decay,
typical-state localization, qualified scope, and denied all-state conclusion.
Analytic-probabilistic status remains in the paper-local calculation rather
than a duplicate shared route tag.

The shared context owns the description, random-lattice system, Green
function, typical-state descriptor, and finite-lattice regime. The adapter uses
exactly that `selectedModel`; a candidate cannot replace the kernel or typical-
state claim, promote it to an all-state claim, or silently change the regime.
Its established probabilistic route realizes the output-led shared
`NonvacuousResolventDecayLocalizationAt` proposition, so the actual
random-lattice setup, calculated descriptor and Green-function decay,
typical-state localization, qualified scope, and denied all-state overclaim
are jointly present rather than hidden behind implications. The shared theorem
reconstructs the paper-local calculation and interpretation from those direct
outputs.

`SharedResolventDecayLocalizationGroundingSetup` separately retains only the
random-lattice setup and finite-lattice spectral interpretation. Together with
the theory-use, world-representation, and claim-transfer bridges it grounds
the exact model without consuming Green-function convergence, decay,
localization, scope, or the established result.
Framework countermodels additionally show that exact setup is necessary even
when every direct localization output happens to hold at another model, and
that setup-complete grounding does not supply decay or localization.

The locator distribution, repeated-index resummation, nonrepeating-path
statistics, critical-ratio estimate, isolated-system no-diffusion conclusion,
inverse-cube transport, and bath-assisted experimental scope remain
paper-local. Anderson does not realize the later one-parameter localization-
scaling framework.

`AndersonResolventDecayDerivation` names the paper-local locator-convergence
and Green-function route. Its realization relation is built only from the raw
high-order setup and calculations, fixed-energy condition, finite-lattice
interpretation, and localization calculation. Checked theorems first derive
the paper's probabilistic-localization result and only then enter the shared
route. The resulting source-sensitive structural explanation retains this
derivation witness rather than recovering it circularly from localization.

## Acceptance Criteria

- Every main route terminates in a substantive Lean theorem.
- Every source-map atom and route has exhaustive semantic coverage.
- The localization route consumes the explicit pole calculation inputs and
  derives each finite weight. The no-diffusion route derives a positive
  limiting weight under uniform control and applies an actual conditional
  transport bridge; neither value is supplied as its calculation output.
- The independent three-mode client constructs its own overlaps and energy
  levels, tests normalization and grouped-pole extraction, and uses a
  separate isolated level to realize the pole and volume-limit APIs.
- The first-order, high-order, interpretation, dipolar-boundary, and scope
  routes remain distinct.
- `first_order_nontransport_retains_laplace_locator_and_nondecay_bridge`
  keeps the Laplace transform, self-energy expansion, locator control,
  distribution calculation, and finite-typical-locator nondecay bridge inside
  the established first-order result.
- `range_boundary_retains_random_distance_calculation` keeps the
  random-distance power-law calculation inside the established range
  boundary.
- `high_order_convergence_retains_path_statistics_and_convergence_bridge`
  keeps finite connectivity, flat-energy approximation, path statistics,
  selected criterion, and suppression-to-convergence bridge inside the
  established high-order result.
- `first_order_probability_source_formula_retains_exact_gamma_half` fixes
  the equation-(32)/(33) Gamma coefficient, while
  `high_order_convergence_retains_equation_nineteen_flat_disorder` and
  `high_order_convergence_retains_normalized_disorder_width_and_height`
  recover the actual finite-support box and its normalization from the
  established high-order path route.
- Independent paper-local and shared-framework mutations reject an arbitrary
  positive Gamma coefficient, wrong box height, missing finite support, zero
  density, and incorrect heavy-tail suppression without making these
  Anderson-specific requirements part of MacKinnon-Kramer's neutral shared
  localization route.
- `high_order_convergence_retains_coherent_return_separation` keeps the
  p. 1499 distinction between coherent virtual return paths and real
  transitions inside the established high-order result, including the
  diagonal wave matrix and remaining model operator.
- `inverse_cube_transport_retains_locator_and_self_energy_boundary` keeps
  the logarithmic locator divergence and finite self-energy boundary inside
  the established inverse-cube result.
- Countermodels are stated over the paper-local physical predicates and
  enforce every logical caution above.
- The named locator and heavy-tail countermodels retain nonnegative squared
  couplings/locator, positive site density, disorder width, coupling scale,
  cutoffs, and nonnegative probability density while falsifying the printed
  imaginary-self-energy or large-`X` relation. No constant proposition
  substitutes for either domain.
- The shared adapter preserves analytic probabilistic status in its concrete
  calculation and transfers every retained claim through explicit
  theory/model/world bridges.
- The source-sensitive shared explanation is derived from the raw
  locator/Green-function route and cannot consume either an established
  probabilistic-localization endpoint or an ordinary shared explanation.
- Mutating any of the five selected indices or eight retained predicate
  families destroys the direct nonvacuous localization endpoint as well as
  invalidating the exact selected-semantics certificate.
- Source, policy, build, formal-logic, and axiom audits pass.
