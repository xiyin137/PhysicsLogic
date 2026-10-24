# Maldacena 1997

## Source

- Juan M. Maldacena, *The Large N Limit of Superconformal Field Theories and
  Supergravity*, arXiv:hep-th/9711200v1, submitted November 27, 1997.
- Original TeX source:
  `https://arxiv.org/e-print/hep-th/9711200v1`.
- Original v1 PDF:
  `https://arxiv.org/pdf/hep-th/9711200v1`.

## Local Archive

- `references/maldacena-1997/maldacena-1997-v1.tex.gz`: original v1 TeX
  submission, SHA-256
  `e9f4798332d3767083d6bb4d61c71682d11c83fbb579a5241ef02fc428e7366d`.
- `references/maldacena-1997/maldacena-1997-v1.pdf`: 20-page v1 PDF,
  SHA-256
  `a8e40f9a46a684739e24a423282d7c686c14a05e87fd9c81a9bae9b340efe33c`.
- `references/maldacena-1997/arxiv-v1.html`: arXiv version metadata.

## Why This Benchmark

This paper tests a logical form not represented by the Witten-index and Bell
benchmarks. It introduces a physical duality by combining:

- two descriptions obtained from the same brane decoupling limit;
- a controlled large-`N`, strong-'t Hooft-coupling approximation;
- an inclusion claim about a supergravity sector in a field-theory Hilbert
  space;
- a stronger full-quantum duality stated explicitly as a conjecture;
- symmetry and parameter matches that support, but do not prove, the
  conjecture;
- a strong/weak calculational dictionary conditional on the conjecture;
- open boundary-condition data and later interpretive proposals.

This is therefore a benchmark for paradigms, effective descriptions, regimes
of validity, evidence, conjectures, and conditional calculational transfer.

## Scope

The active target parses the D3-brane route in sections 1 and 2:

1. start with type-IIB string theory containing `N` parallel D3 branes;
2. represent the stack by spatial worldvolume dimension `3`, brane count `N`,
   and `N` units of self-dual five-form flux; separately retain the charged D3
   supergravity solution, nonzero self-dual five-form, flux through the
   linking five-sphere, and flux quantization as the source calculation that
   identifies this integer sector;
3. take the limit `alpha' -> 0` with the bulk radial energy coordinate
   `U = r_bulk / alpha'` fixed, represented by an explicit scaling sequence
   satisfying `r_bulk = alpha' U`; separately keep the inter-brane
   separation divided by `alpha'` fixed, preserving the stretched-string
   mass and the corresponding Coulomb-branch Higgs expectation scale;
4. retain the full extremal D3 equation-(2.2) metric as a proposition-valued
   positive-radial formula: the physical harmonic readout equals
   `H(r) = 1 + 4 pi g N alpha'^2/r^4`, while the coefficients of
   `dx_parallel^2`, `dr^2`, and `dOmega_5^2` are respectively
   `H(r)^(-1/2)`, `H(r)^(1/2)`, and `H(r)^(1/2) r^2`;
5. check after consuming that explicit equation-(2.2) formula and
   substituting `r = alpha' U` that the rescaled physical harmonic function
   is `alpha'^2 + 4 pi g N/U^4` and tends to `4 pi g N/U^4`, making precise
   the paper's instruction to neglect the constant term;
6. identify the decoupled worldvolume description as four-dimensional
   `N = 4` `U(N)` super-Yang-Mills, with explicit dimension,
   supersymmetry order, unitary gauge-group rank, six real adjoint scalar
   fields, and an independently selected superconformal-point regime where
   the Higgs scale vanishes and the D3 branes coincide;
7. represent the open-string low-energy decomposition of the parent D3
   system into mutually decoupled worldvolume and asymptotic closed-string
   sectors;
8. take the same limit in the D3-brane supergravity solution and obtain
   `AdS_5 x S^5`;
9. represent the closed-string low-energy decomposition of that same parent
   system into mutually decoupled near-horizon and asymptotic closed-string
   sectors;
10. represent the near-horizon metric coefficients
   `U^2/L^2`, `L^2/U^2`, and `L^2` with
   `L^2 = sqrt(4 pi g N)`, together with five AdS and five sphere
   dimensions;
11. derive the radius output `R^4 / alpha'^2 = 4 pi g N` from those metric
   coefficients;
12. state the complete reliability condition from equation (2.4) and its
    footnote: `g N >> 1` in the direct frame when `g <= 1`, and the S-dual
    condition `N/g >> 1` when `g > 1`; keep the two imported curvature
    calculations separate before deriving the common reliable-supergravity
    conclusion;
13. retain the redshift relation
   `sqrt(alpha') E_proper = omega (4 pi g N)^(1/4) / U`;
14. derive that proper excitation energy is fixed in string units and use the
   explicit retention principle to keep nonzero throat excitations;
15. keep the positive near-extremal worldvolume energy density `mu` fixed
    through the same limiting sequence;
16. retain the near-extremal metric relation
    `U_0^4 = (2^7/3) pi^4 g^2 mu`;
17. retain the paper's separate fixed-`U_0` limit statement and combine it
    with the nonnegative horizon branch and positive relation to derive a
    positive fixed near-extremal horizon scale;
18. use the explicit finite-horizon-to-finite-temperature principle before
    retaining the finite-temperature Hawking flux into the AdS region;
19. identify the worldvolume and near-horizon descriptions only through their
   parallel decompositions of the same parent system with the same
   asymptotic spectator sector;
20. conclude, at large `N`, that the SYM Hilbert space contains the
   type-IIB-supergravity sector on `AdS_5 x S^5`;
21. distinguish that sector-inclusion conclusion from the stronger conjecture
   that full type-IIB string theory with suitable boundary conditions is dual
   to the SYM theory;
22. record the symmetry match with explicit `SO(2,4)` conformal symmetry,
   `SO(6)` R-symmetry, `N=4` Poincare supersymmetry, and the factor-of-two
   superconformal enhancement, together with the original v1 complex-coupling equation
   `1/gYM^2 + i theta/(8 pi^2) =
   (1/(2 pi))(1/g + i chi/(2 pi))` as evidence and dictionary data, not as a
   proof of duality;
23. retain the section-1 local-process scope as a separate proper-energy
    hierarchy: the selected process has explicit proper energy, AdS curvature
    energy scale, and Planck energy scale; its dimensionless energy ratio is
    parametrically large, its proper energy is above the AdS scale, and it
    remains below the Planck scale; local supergravity calculations are
    represented independently of the unresolved boundary choice;
24. derive the conditional strong/weak calculational transfer: when gauge
    perturbation theory is unreliable but supergravity is reliable, a
    local-window bulk calculation determines the corresponding gauge-theory
    observable only after the duality and observable dictionaries are
    supplied;
25. keep the interpretation of bulk quantum effects as `1/N` corrections and
    the proposed nonperturbative definition of string theory visibly
    conditional on the conjecture;
26. preserve the unspecified boundary condition as a required admissible
    existential object together with an explicit unresolved specification,
    rather than silently choosing one.

The M2, M5, D1-D5, lower-supersymmetry, and flat-space proposals remain outside
this first target. They are later candidates for testing whether the D3-local
vocabulary should be generalized.

## Logical Cautions

- The paper says the supergravity sector is included in the field-theory
  Hilbert space, then says full quantum duality is a conjecture. These are
  different logical strengths and must remain different Lean propositions.
- The symbol `r` plays two physical roles in the section: separation among
  D3 branes controls stretched-string masses and Higgs expectation values,
  while the radial coordinate in the supergravity solution controls the
  near-horizon energy coordinate `U`. The formalization keeps these data
  distinct. Holding a possibly nonzero Higgs scale fixed does not imply the
  later specialization to the superconformal point `r = 0`.
- Merely surviving the same limit is not enough to identify two descriptions.
  The controlled route requires two explicit low-energy decompositions of the
  same D3 parent system, sharing the asymptotic closed-string spectator sector.
- The paper's `g N >> 1` criterion assumes `g <= 1`. For `g > 1`, its
  equation-(2.4) footnote requires the S-dual `N/g >> 1` criterion. The
  formalization computes both parameters from the same numerical string
  coupling and stack rank, and represents their reliability calculations as
  distinct explicit hypotheses. Neither criterion establishes exact
  string-theory duality.
- Symmetry agreement, coupling matching, absorption calculations, and entropy
  comparisons are evidence. None is encoded as an implication whose conclusion
  is the duality conjecture.
- The boundary conditions at AdS infinity are left open in v1. The duality
  proposition must quantify over a suitable boundary condition, and the
  open-obligation proposition must retain both that an admissible condition
  is required and that the paper does not select its specification.
- Large-`N` curvature control does not authorize an arbitrary supergravity
  computation. Section 1 restricts local calculations to proper energies
  parametrically above the AdS curvature scale and below the Planck scale;
  the formalization keeps that observable-specific window separate from
  curvature reliability and keeps the local calculation predicate independent
  of the unresolved boundary choice.
- The weakly curved bulk and perturbative gauge descriptions apply in
  complementary regimes. A calculation may be transported only through an
  explicit dictionary.
- A conditional claim with full duality as its antecedent does not itself
  establish or consume the conjecture. The strong/weak route inherits the
  certified D3 regime facts it actually uses; the later interpretive route
  keeps duality only inside its explicit conditional formulas.
- Statements about defining string or M-theory are interpretive consequences
  of accepting the full duality, not outputs of the decoupling argument alone.

## Non-Goals

- deriving the full D3-brane supergravity solution from the type-IIB field
  equations;
- proving the decoupling theorem;
- proving unitarity, Hawking radiation, or the Hilbert-space inclusion bridge;
- evaluating the Born-Infeld action or absorption cross sections;
- constructing type-IIB string theory on `AdS_5 x S^5`;
- specifying the missing AdS boundary conditions;
- proving the AdS/CFT conjecture.

These technical and physical inputs occur as explicit proposition-valued
definitions and theorem hypotheses.

## Acceptance

- `d3_stack_realizes_structural_functional_charge_assignment_explanation`
  explains the generic selected five-form assignment from the raw positive-D3
  route, and
  `charged_d3_solution_and_quantized_five_form_flux_realize_source_structural_functional_charge_assignment_explanation`
  retains the typed charged-solution/quantized-flux provenance without using
  an established assignment.
- `d3_stack_exhibits_nonvacuous_shared_charge_assignment` exposes an
  inhabited five-form charge route from the positive D3 setup without
  importing the later decoupling or duality conclusion.
- `maldacena_inputs_realize_source_structural_quantized_d3_rr_flux_charge_explanation`
  derives the shared quantized brane RR-flux phenomenon specifically from the
  charged-supergravity/five-form source relation, not from an unexplained
  stored charge map.
- `grounded_maldacena_quantized_d3_rr_flux_charge_transfers_every_claim`
  transfers all shared flux-charge claims to the D3 framework and represented
  stack while leaving decoupling and AdS/CFT outside this route.

- The primary Lean module contains semantic types for descriptions, limits,
  regimes, boundaries, observables, and values.
- A D3 stack is not an enum-only atom: its spatial worldvolume dimension,
  brane count, and five-form flux are explicit data tied to `N`.
- The positive three-dimensional stack realizes the shared charge framework:
  its exact flux-unit map and stack admissibility establish applicability of
  the exact-map charge route. The output-led established assignment directly
  retains functional realization, well-definedness, and occupancy of the selected integer self-dual five-form
  sector. `fiveFormChargeContext framework.stack` owns that particular D3
  stack, the full flux-unit map, and the unit regime, and
  `fiveFormChargeModel` is its unique `selectedModel`. A separate D3
  `ChargeInterpretation` and
  `d3_charge_model_inputs_establish_theory_model_grounding` establish
  conditional theory/model/world bridges from the positive three-dimensional
  D3 setup, without charge-route applicability, functional realization, or an
  established assignment. The flux-unit calculation then
  transfers to the represented physical stack after combination with the
  technical route. The adapter also proves and
  transfers every shared technical assignment claim, including the exact
  route and established result; the D3 setup then identifies this sector with
  `N`. The separate `QuantizedBraneRRFluxCharge` adapter requires the charged
  D3 solution, nonzero self-dual five-form, linking `S^5` flux, and
  quantization calculation before giving that sector a source-sensitive
  structural explanation. This does not generalize the paper-local geometry
  or holographic dictionary.
  Before that narrower flux-charge projection, the generic `Charge` adapter
  now separately explains the selected functional assignment from the raw
  positive-D3 route and retains
  `MaldacenaD3RRFluxDerivation.chargedSupergravitySolutionAndQuantizedFiveFormFlux`
  as typed source provenance. The common assignment endpoint does not imply
  that charged-solution calculation.
- The worldvolume theory is not an enum-only description: the formalization
  records four spacetime dimensions, `N = 4` supersymmetry, gauge group
  `U(N)`, six real adjoint scalar fields, and the superconformal point.
  `WorldvolumeLimitIsSYM` requires both those defining properties and survival
  through the D3 decoupling limit.
- The decoupling limit contains an actual sequence `alpha' -> 0` and the
  checked fixed-scale equations for both the bulk radial coordinate and the
  distinct inter-brane separation. A checked theorem extracts fixed
  stretched-string and Higgs scales, while another theorem derives
  coincident branes only after the independent superconformal-point premise.
- The imported worldvolume calculation keeps two outputs at their proper
  logical strengths: the open-string low-energy decomposition follows from
  the D3 setup and decoupling limit, while identification with conformal
  four-dimensional `N = 4` `U(N)` SYM additionally consumes the fixed-Higgs,
  vanishing-Higgs, and coincident-brane facts.
- The full D3 harmonic function is represented, and checked Lean theorems
  first require the proposition-valued equation-(2.2) metric bundle, then
  perform the fixed-`U` substitution and prove that its constant term
  disappears in the rescaled near-horizon limit. The bundle retains the
  positive-radial domain, physical harmonic readout, and the separate
  worldvolume, radial, and sphere warp coefficients rather than defining the
  D3 solution by a label.
- `named_d3_metric_calculation_does_not_supply_equation_two_two_formula`
  gives a finite countermodel in which a named D3-metric calculation holds
  while the displayed harmonic and warp-coefficient formula fails.
- The imported near-horizon calculation supplies explicit metric data:
  dimensions `5+5`, common radius, and the worldvolume, radial, and sphere
  warp coefficients of equation (2.3).
- `R^4/alpha'^2 = 4 pi g N` is derived in Lean from the represented metric
  radius and positive D3 setup data rather than imported as a second opaque
  output.
- The proper-energy formula is represented explicitly and a checked theorem
  shows that `sqrt(alpha') E_proper` is independent of the limiting step.
- The near-extremal branch no longer jumps directly from finite throat
  excitations to Hawking flux. It records positive fixed worldvolume energy
  density, the displayed equation
  `U_0^4 = (2^7/3) pi^4 g^2 mu`, the paper's separate fixed-`U_0` limit
  statement, the positive fixed horizon scale, and finite Hawking temperature
  as separate propositions. Lean checks the nonnegative fourth-root step from
  the positive `mu` and positive string coupling before the physical
  temperature and flux principles are used.
- The supergravity-sector result is a checked theorem from the decoupling,
  near-horizon, reliability, and Hilbert-space bridge hypotheses.
- Low-energy decomposition is semantic structure: both retained and spectator
  descriptions are sectors of the same parent and decouple in both
  directions. The worldvolume and near-horizon descriptions are identified
  only after their two decompositions share the parent, limit, and spectator.
- The old inference from bare survival plus one-way decoupling is forbidden.
- The section 2 route is also checked with the direct/S-dual curvature-control
  disjunction, separate reliability calculations, radius relation,
  proper-energy scaling, finite-excitation, fixed-`mu` near-extremal horizon
  relation, fixed-`U_0` limit input, finite-temperature, unitarity, and
  Hawking-flux bridge exposed in
  `large_n_supergravity_sector_from_hawking_argument`.
- A checked countermodel shows that unconditional `gN >> 1` can hold at
  `g > 1` while the required S-dual `N/g >> 1` condition fails.
- Checked countermodels show both that fixed nonzero Higgs data do not select
  the superconformal point and that the bulk radial coordinate cannot be
  identified with inter-brane separation by type or notation alone.
- The Hawking bridge is a description- and regime-generic physical inference
  rule, then instantiated for the D3 worldvolume, near-horizon theory,
  near-extremal black hole, and supergravity approximation.
- Full quantum duality is a separate existential proposition over admissible
  boundary conditions and is never derived from evidence alone.
- The complex coupling match is not an opaque relation: the string coupling,
  RR scalar, inverse Yang-Mills coupling squared, and Yang-Mills theta angle
  are explicit real data, and Lean checks that the v1 equation implies
  `1/gYM^2 = 1/(2 pi g)` and `theta = 2 chi`.
- The symmetry match is not equality between arbitrary labels: both
  descriptions are required to realize the same explicit D3
  superconformal-symmetry data, and Lean derives equality of those data.
- Strong/weak calculational transfer is a checked theorem conditional on exact
  duality, an observable dictionary, regime validity, the section-1 local
  proper-energy window, and a boundary-independent local bulk calculation.
- The generic exact-dictionary equivalence theorem also takes a selected
  observable and exhibits its shared field-theory/bulk value. A dictionary
  quantified over an empty observable type is not treated as empirical
  equivalence.
- The section-1 local-process qualification is numerical rather than a label:
  `LocalSupergravityEnergyWindow` requires a positive AdS curvature energy
  scale, a proper energy above that scale with a parametrically large
  dimensionless ratio, and a proper energy below the Planck scale.
  `local_supergravity_energy_window_retains_scale_hierarchy` checks the
  resulting three-scale ordering. A checked countermodel shows that large-`N`
  reliability, admissible boundary data, and a declared local calculation do
  not supply this window.
- The exact near-horizon and supergravity descriptions realize the shared
  `ApproximationContext`: validity is indexed by the curvature-controlled
  large-`N` regime, agreement is equality of observable values, and controlled
  approximation requires a selected observable with its exact target value,
  the local proper-energy window, admissible boundary data, declared local
  calculations, and the paper-local correctness bridge. Reliability or an
  empty observable sector by itself is not treated as predictive agreement.
- The same exact descriptions also realize the shared prediction-grounded
  classical-recovery route: the singleton selected observable and controlled
  value agreement remain distinct from the separate local-window, declared-
  calculation, and correctness interpretation that licenses calling the
  supergravity description classical. This does not assert global classicality
  or promote the paper's full-duality conjecture into a theorem.
- The source map classifies derivation, controlled approximation, conjecture,
  evidence, open obligation, and interpretation separately.
- The primary formalization contains no source-map atoms or claim identifiers.
- `PhysicsLogic/Papers/Maldacena1997/Coverage.lean` gives every source-map atom
  a compile-checked proposition in the primary semantics or an explicit
  paper-local context. Every controlled, conjectural, calculational, and
  interpretive route proves `RouteSemanticallyCertified`, checking each
  declared inference step and every route output.
- Full route certification makes the admissible-boundary requirement and
  unresolved boundary-condition status explicit outputs of the conjectural
  route. The open-obligation step consumes the required admissible-boundary
  claim before recording that its specification is unresolved; strong/weak
  complementarity is derived from certified regime outputs, while the exact
  observable dictionary remains an explicit antecedent of the conditional
  calculational transfer rather than a separately established paper result.
- The exact-duality route consumes the certified D3 route for its boundary and
  evidence steps. The strong/weak route consumes the certified D3
  worldvolume, strong-coupling, and supergravity-validity outputs, while
  retaining full duality only as an antecedent of its conditional transfer.
  The interpretation route is independent because both of its outputs are
  explicit implications from full duality; it does not pretend that a
  conjecture certificate was used. No route restates the worldvolume,
  near-horizon, strong-coupling, or supergravity-validity outputs as unrelated
  theorem assumptions.
- Coverage does not extract those inherited D3 propositions from a completed
  route certificate and replay them as witnesses. Each dependent boundary,
  evidence, gauge-failure, and bulk-reliability step reconstructs exactly the
  proposition named by its checked premise map. The named all-routes theorem
  starts from the thirty-one raw D3, boundary, conjectural, calculational, and
  interpretive inputs and builds all four route certificates in dependency
  order; its exhaustive corollary does not accept already-certified routes as
  assumptions.
- The root D3-decoupling route derives its outputs compositionally from its
  ordered sound steps rather than supplying a separate output proof.
- The named D3 certificate transfers every retained worldvolume-decoupling
  claim through full theory entailment and represented-world truth without
  asserting the later duality conjecture. Its grounding independently consumes
  the exact five-index/eight-relation model certificate and source-local D3
  limit setup, but no worldvolume-survival or mutual-decoupling conclusion.
  The shared context owns all five D3 selections, and changing any selected
  value or relation fails that certificate. The D3 open-string route separately
  derives the output-led `NonvacuousBraneWorldvolumeDecouplingAt`, retaining
  pairwise-distinct parent, worldvolume, and asymptotic-bulk roles, survival,
  both sector assignments, and both decoupling directions at one model. It
  stores no calculation contract; that contract is reconstructed from the
  direct outputs. The same raw D3 setup, fixed-`U` limit, conformal
  specialization, and worldvolume calculation now realize the ordinary
  structural explanation of the surviving mutually-decoupled worldvolume
  phenomenon without consuming that endpoint. The typed D3 source separately
  reconstructs the route and realizes the stronger source-sensitive
  explanation; common decoupling output does not identify it with the D2
  scaling route or the later duality conjecture.
- Major theorems have no custom axioms.
- The independent `Maldacena1997/Fidelity.lean` certificate separately checks
  the D3-sector result, the conjectural full duality, the unresolved AdS
  boundary specification, conditional observable transfer, and the
  nonperturbative-definition interpretation. Its six physical countermodels
  include a positive-coupling model with matched symmetry and coupling
  evidence but no full quantum duality.
