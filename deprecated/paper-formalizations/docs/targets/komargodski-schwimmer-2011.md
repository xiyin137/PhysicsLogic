# Komargodski-Schwimmer 2011

## Source

- Zohar Komargodski and Adam Schwimmer,
  *On Renormalization Group Flows in Four Dimensions*.
- arXiv:1107.3987v1, submitted July 20, 2011.
- Original TeX: `https://arxiv.org/e-print/1107.3987v1`.
- Stable v1 PDF: `https://arxiv.org/pdf/1107.3987v1`.

## Local Archive

- `references/komargodski-schwimmer-2011/komargodski-schwimmer-2011-v1.tar.gz`:
  original v1 source bundle, SHA-256
  `bfa6f6dfee47a160d6fc274fcc73ee06cc54322bb608d64101734a76f2c485c8`.
- `references/komargodski-schwimmer-2011/source-v1/ver6.tex`: unpacked
  author TeX.
- `references/komargodski-schwimmer-2011/komargodski-schwimmer-2011-v1.pdf`:
  24-page v1 PDF, SHA-256
  `15fbeb14e80204b8992af2e5616a03bb4852ced3d9284cb3daa4a5b97cbdc08b`.

## Why This Benchmark

This paper tests logical infrastructure not exercised by the first four
benchmarks:

- a universal low-energy theorem extracted from an effective action;
- anomaly matching where the UV and IR matter anomalies do not themselves
  match, but their difference is carried by a spectator field;
- on-shell elimination of invariant terms and scheme-dependent contact terms;
- a controlled weak-spectator limit that preserves the original flow;
- analyticity, crossing, convergence, and optical-theorem positivity as
  separate inputs;
- a strict RG inequality and a monotone interpolating function;
- a special-case proof, a general extension, and an independent explicit
  calculation;
- clearly enumerated open questions.

## Scope

The active target parses these routes from the original v1 paper.

### Dilaton Low-Energy Theorem

1. introduce the dilaton for spontaneously broken conformal symmetry;
   represent spontaneous breaking and the statement that the dilaton is its
   massless Nambu-Goldstone boson as separate physical propositions;
2. classify the four-derivative contributions to the flat-space
   four-dilaton amplitude;
3. record that diff x Weyl invariant terms vanish on shell at order `s^2`;
4. record that the Euler-anomaly functional contributes the anomaly
   difference;
5. record that the Weyl anomaly and the removable `b'` contact term do not
   contribute;
6. check algebraically that the normalized forward coefficient equals
   `a_UV - a_IR`;
7. represent the actual complex forward amplitude as
   `A(s)=A_2 s^2+R(s)`, with an explicit imported proposition that `R` is
   order `s^4` at the origin;
8. retain the physical normalization
   `f^4 A_2 = 2(a_UV-a_IR)`.

### Moduli-Space Route

1. take a conformal-symmetry-breaking vacuum on a moduli space;
2. match the total UV and IR anomalies, including the dilaton;
3. use the forward low-energy amplitude;
4. represent the imaginary forward amplitude and total dilaton cross section
   as functions of positive scattering energy;
5. import the optical-theorem relation `Im A(s)=s sigma(s)` from unitarity;
6. retain pointwise nonnegativity of `sigma` and positivity on a nonempty
   positive-energy interval as separate consequences of a nontrivial unitary
   flow;
7. import the contour evaluation and its conversion to the exact sum rule
   `a_UV-a_IR=(f^4/pi) integral sigma(s)/s^2`;
8. import only the integration step taking a nonnegative, nonzero cross
   section to a strictly positive weighted integral;
9. derive `a_IR < a_UV`;
10. represent `a(mu)` by the cross-section tail above `mu` and derive its
    endpoints and monotonicity from explicit tail endpoint and nesting data.

### General Relevant-Flow Route

1. begin with a UV CFT deformed by relevant or marginally relevant mass
   parameters;
2. represent each compensated mass as an explicit function and require
   `M_i^(comp)(Omega) = M_i Omega`;
3. add the dilaton kinetic term and remove the operatorial Weyl anomaly;
4. take `M_i << f`, making the spectator arbitrarily weakly coupled;
5. represent `<Omega> = 1` and check in Lean that every compensated mass
   recovers its original value there;
6. retain recovery of the full matter dynamics as a separate controlled
   weak-spectator principle rather than deriving it from mass equality alone;
7. identify the UV and IR descriptions as the corresponding CFT plus the
   decoupled dilaton;
8. tune the physical cosmological constant away as stated in the paper;
9. match the total anomaly and recover the same low-energy theorem;
10. restate analyticity, crossing, convergence, positive decay constant,
    unitarity, and nontriviality for the compensated general flow rather than
    borrowing those propositions from the distinct moduli-space flow;
11. derive the general-flow optical theorem and nonnegative nontrivial cross
    section from unitarity and nontriviality;
12. combine the low-energy theorem, dispersive assumptions, and optical
    theorem into the general-flow sum rule;
13. derive the positive weighted integral and then the strict inequality
    `a_IR < a_UV`;
14. derive the endpoint and nesting properties of the general-flow
    cross-section tail and then the monotone interpolation;
15. assemble the final general-flow conclusion only from the separately
    derived strict inequality and monotone-function claims.

### Independent Check and Open Questions

- represent the free scalar mass term and its compensated replacement
  `M^2 Phi^2 -> M^2 Omega^2 Phi^2`;
- represent `Omega=1-phi` and the interaction source
  `J=phi^2/2-phi`;
- retain the displayed `p^4` two-source integral coefficient, the
  `J box^2 J` coefficient, and the full four-derivative coefficient
  `1/(2880 pi^2)` as exact outputs of the deferred one-loop calculation;
- represent the endpoints as one free massless UV scalar and the empty IR
  theory, with `a_UV-a_IR=1/(5760 pi^2)`;
- check arithmetically that the displayed four-derivative coefficient is
  twice this anomaly value;
- derive, rather than assume, that the one-loop coefficient equals twice the
  represented endpoint anomaly difference, and use its positivity in the
  free-scalar `a`-theorem check;
- record the scalar-pair branch-cut threshold `4 M^2`;
- preserve this calculation as an independent check rather than an input to
  the general proof;
- retain as open the gradient-flow question, the relation to Cardy's
  intermediate-scale sphere quantity, a proof using correlators without the
  spectator dilaton, and the odd-dimensional analogue.

## Logical Cautions

- The effective-action classification does not by itself prove positivity.
  The dispersion relation and optical theorem are separate inputs.
- Strict positivity is not a free-standing proposition: unitarity supplies
  the optical theorem and nonnegative cross section, while nontriviality
  supplies a nonempty energy interval with nonzero scattering. Positivity at
  a single isolated point is deliberately not treated as enough to make an
  integral strictly positive.
- Analyticity, crossing symmetry, and convergence of the dispersion relation
  are explicit hypotheses. The paper itself notes that its convergence
  discussion is somewhat cavalier.
- Strict inequality requires a nontrivial flow or nonzero total cross section.
  A trivial flow would give equality.
- The weak-spectator limit is a controlled approximation. It is not an exact
  statement at finite `f`.
- The compensator construction preserves the matter dynamics only to the
  leading order in `M_i / f` used by the paper.
- Substituting `<Omega>=1` exactly recovers the represented mass parameters,
  but does not by itself prove recovery of all interacting dynamics. Those
  two statements remain separate.
- The cosmological constant is tuned to zero in the general-flow route; it is
  not derived to vanish.
- The `c` anomaly and `b'` contact term are absent from the selected flat-space
  `s^2` coefficient, not absent from the theory.
- The free scalar calculation checks the framework but is not used to prove
  the general theorem.
- The moduli-space flow, the explicitly deformed general flow, and the free
  massive scalar check are represented by three distinct paper-local flow
  values. Their required origins are respectively `moduliSpace`,
  `relevantDeformation`, and `freeMassiveScalar`.
- Section 4 reuses the dispersive argument on the compensated general flow; it
  does not inherit instance-specific facts about the section 3 moduli-space
  flow.
- Appendix B is performed only to leading order in `M/f`; this controlled
  weak-spectator approximation is represented explicitly.
- The monotone dispersive function is not claimed to establish a gradient
  flow or to coincide with Cardy's sphere proposal at intermediate scales.

## Non-Goals

- deriving the Wess-Zumino anomaly functional;
- proving the on-shell effective-action calculation;
- proving analyticity or crossing of the dilaton S-matrix;
- proving dispersion convergence;
- proving the optical theorem or cross-section positivity;
- evaluating the spectral integral;
- proving weak spectator decoupling from an underlying QFT construction;
- reproducing the appendix one-loop integrals;
- answering the paper's open questions.

Each technical output used downstream appears as an explicit proposition or
theorem hypothesis.

## Lean Semantics

`PhysicsLogic/Papers/KomargodskiSchwimmer2011.lean` defines:

- UV and IR fixed points, anomaly kinds, flow origins, physical
  descriptions, and effective-action contribution sources;
- explicit spontaneous conformal-symmetry breaking and massless
  Nambu-Goldstone-dilaton propositions in the moduli-space setup;
- explicit uncompensated and compensated mass values, the formula
  `M_i^(comp)(Omega)=M_i Omega`, and the unit compensator VEV;
- numerical anomaly values and source contributions; a genuinely
  complex-indexed forward amplitude, its physical `s^2` coefficient,
  order-`s^4` remainder, and physical-axis imaginary part; total cross
  section, positive-energy integral evaluators, and running `a`;
- proposition-valued analyticity of the actual forward amplitude, the
  crossing equation `A(-s)=A(s)`, equality of its complex imaginary part with
  the spectral function, and convergence of that spectral function's
  dispersion integral;
- object-indexed UV-to-IR unitarity and nontriviality relations rather than a
  generic condition registry;
- the low-energy coefficient decomposition and a checked theorem reducing it
  to the Euler-anomaly difference and physical forward-amplitude formula;
- explicit optical-theorem, cross-section, contour, integral-conversion, and
  weighted-integral positivity propositions;
- explicit integrands `Im A(s)/s^3` and `sigma(s)/s^2`, with a checked
  pointwise derivation of their equality from the optical theorem for
  positive `s`;
- a checked derivation of the cross-section sum rule from the contour and
  optical-theorem outputs;
- checked special-case and general a-theorem deductions;
- a compositionally certified moduli-space route that imports the checked
  low-energy theorem from its predecessor route, while the independent general
  route re-establishes the required low-energy and dispersive data for its own
  explicitly deformed flow;
- a source-mapped general-flow chain in which the compensator construction,
  vacuum-energy tuning, low-energy theorem, dispersive assumptions, optical
  theorem, nontrivial cross section, sum rule, positive integral, strict
  inequality, and monotone interpolation are separate propositions and
  checked inference steps;
- an explicit cross-section-tail formula and checked derivation of its
  endpoint interpolation and monotonicity;
- a checked construction of the general conclusion containing both strict
  anomaly decrease and that monotone interpolation;
- an explicit recovery relation from the compensated matter description to
  the original matter flow, weak coupling of the dilaton spectator to that
  flow, and the literal tuning equation for the physical cosmological
  constant;
- explicit free-scalar mass, compensator, fluctuation-source, one-loop
  coefficient, anomaly, and threshold data;
- checked arithmetic relating `1/(2880 pi^2)` to twice
  `1/(5760 pi^2)`, and a checked deduction of the scalar a-theorem from the
  actual loop coefficient and its derived equality to the exact UV/IR
  anomaly difference;
- paper-local open obligations.
  These are named predicates indexed by the relevant flow origin or spacetime
  dimension, not entries in an enum-to-proposition registry.

The source map and coverage modules record original-paper order and certify
every route without making source labels into proofs. All five routes prove
`RouteSemanticallyCertified`, so every declared inference step and route
output is checked under the same explicit hypotheses.

## Acceptance

- The low-energy theorem terminates in a substantive Lean equality.
- The physical forward amplitude coefficient satisfies
  `f^4 A_2 = 2(a_UV-a_IR)`.
- `A_2` is tied to the actual complex amplitude by an explicit
  `A(s)=A_2 s^2+O(s^4)` proposition; it is not a detached scalar label.
- `Im A(s)`, `sigma(s)`, and their weighted integrals are represented as
  paper-local data rather than collapsed into one opaque positive number.
- The weighted full and tail integrals are evaluations on the represented
  `Im A(s)/s^3` and `sigma(s)/s^2` functions, rather than free scalar fields.
- The optical theorem and existence of nonzero scattering are separately
  connected to unitarity and nontriviality.
- The exact factor `f^4/pi` occurs in the represented sum rule.
- The strict a-theorem terminates in a substantive Lean inequality.
- The monotone interpolation is derived from an explicit tail-integral
  formula, endpoint values, and nesting relation.
- Effective-action, dispersion, positivity, and weak-decoupling inputs are
  distinct theorem hypotheses.
- The dispersive premise exposes analyticity of the represented complex
  amplitude, its crossing equation, its imaginary-part relation, and
  convergence for the represented spectral function.
- The moduli-space and general-flow routes have different setup assumptions.
- Their setup propositions force distinct physical origins, and the coverage
  semantics do not interpret them using the same flow value.
- The general route exposes compensator replacement, removal of the
  operatorial anomaly, weak spectator coupling, endpoint descriptions,
  anomaly matching, recovery of the original matter dynamics, and the literal
  vacuum-energy tuning equation.
- Every source-mapped step in the effective-action, moduli-space,
  compensator, free-scalar, and open-question routes has a compile-checked
  semantic certificate.
- `relevantMassesArePromotedByCompensator` is interpreted by the exact
  replacement formula, not by a bare per-mass predicate; a checked theorem
  recovers all original mass values at `<Omega>=1`.
- Recovery of the original matter flow remains an additional controlled
  physical input, so equality of mass parameters is not silently promoted to
  equality of full dynamics.
- The free scalar calculation is an independent route with separate
  compensated-setup, loop-coefficient, endpoint-anomaly, derived
  anomaly-read-off, and threshold claims; it is not an opaque positive-number
  check, and the desired read-off is not included among its assumptions.
- Open questions cannot feed back into the proof routes.
- No generic flow-condition, flow-recovery, or open-question registry can
  substitute for these object-level propositions.
- Every source-map atom and route output has compile-checked semantics.
- The primary formalization contains no source-map identifiers, proof fields,
  custom axioms, `sorry`, or `admit`.
