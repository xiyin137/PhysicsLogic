# Wegner-Houghton 1973 Formalization Target

## Primary Source

Franz J. Wegner and Anthony Houghton,
*Renormalization Group Equation for Critical Phenomena*,
Physical Review A **8** (1973), 401-412.

The original APS article and provenance record are archived under:

`references/paradigm/qft/wegner-houghton-1973/`

## Required Formal Content

`PhysicsLogic/Papers/WegnerHoughton1973.lean` must distinguish:

1. shell elimination from momentum, volume, and field rescaling;
2. the cumulant expansion from Appendix A's infinitesimal-order
   justification;
3. the shell contribution from the combined exact RG generator;
4. partition-function invariance from the claim that the equation generates
   the renormalization group;
5. stationary fixed-point status from the nonlinear fixed-point equation;
6. magnetic-field scaling from identification of the rescaling coefficient
   with the anomalous exponent;
7. the exact `n`-vector invariant reduction from its perturbative
   `4 - epsilon` solution;
8. the Gaussian and interacting perturbative fixed points, eta calculation,
   thermal eigenvalue, and comparison with Wilson-Fisher, retaining the
   printed truncations
   `v4 = epsilon / (2 (1 + 8/n))`,
   `v2(k) = k^2 - ((n + 2)/(2 (n + 8))) epsilon`,
   `eta = (1/2) epsilon^2 (n + 2)/(n + 8)^2`, and
   `y_1s = 2 - ((n + 2)/(n + 8)) epsilon`;
9. the independent large-`n` closure, rejection of nonsingle-valued cusp
   solutions, analytic-solution qualifications, and spherical-model
   comparison, retaining original pp. 408-409 equations (4.35)-(4.39)
   `y_m = d - 2m`, `nu = 1/(d-2)`, `alpha = (d-4)/(d-2)`,
   `gamma = 2/(d-2)`, and `beta = 1/2` on `2 < d < 4`;
10. the exact infinitesimal generator from the merely expected finite-step
    recursion formulas.

## Shared-Framework Test

Wegner-Houghton 1973 and Wetterich 1993 independently realize
`Framework/ExactRegulatedScaleFlow.lean`.

Wegner-Houghton 1973 and Stanley 1968 also independently realize the narrower
`Framework/LargeComponentSphericalCorrespondence.lean` component through
different source-qualified branches. Wegner and Houghton derive the exact
infinite-component interacting-fixed-point critical exponents on
`2 < d < 4`; at `d = 3`, Lean obtains
`nu = 1`, `alpha = -1`, `gamma = 2`, and `beta = 1/2`.
Stanley instead establishes an off-critical normalized free-energy limit,
with separate global/local spin constraints and the equation-(24) remainder.
Neither paper proves convergence of finite-component critical exponents,
interchange of the component and critical-temperature limits, or exactness
of finite-component epsilon-expansion truncations. A value-bearing
countermodel preserves the exact domain and other spherical indices while
falsifying the printed susceptibility exponent.

They also independently exercise the neutral generator/integration distinction
in `Paradigm/RenormalizationGroup.lean`. Wegner-Houghton realizes the exact
infinitesimal-generator predicate, but its source-qualified finite-step route
proves that the shared integrated-flow predicate is not established in the
paper. The expectation that integration should yield recursion formulas is
retained separately and cannot serve as an integration bridge.

The shared component contains only:

- a regulated scale-dependent family at an actual selected cutoff scale;
- a paper-local exact flow calculation;
- a selected sector;
- a paper-local exact projection calculation;
- an exact context-derived shared model retaining the two scale-dependent
  families, selected scale, both equations, the selected sector, and all four
  scale-indexed route relations;
- explicit theory/model/world grounding;
- checked transfer of every shared claim through paper-local theory and
  physical interpretation relations.

Sharp shell elimination, modified Legendre transformation, fixed points,
endpoint interpolation, derivative expansions, epsilon expansions, large
component limits, and approximation control remain paper-local.

The pp. 405-406 epsilon coefficients are now a paper-local typed readout.
They are selected truncated values, not exact finite-epsilon observables:
the positive component count, `epsilon = 4 - d > 0`, selected momentum
square, first-order quartic and quadratic values, second-order eta value, and
first-order thermal eigenvalue are tied to the selected invariant sector,
expansion, dimension, fixed points, exponents, and regime. They do not widen
the shared exact-flow component.

## Acceptance Criteria

- The original paper is archived and checksum-audited.
- Exact-flow, fixed-point, exact-projection, epsilon-expansion, large-`n`, and
  finite-step-scope routes terminate in substantive Lean theorems.
- The word "presumably" is preserved as author expectation, and finite-step
  recursions are not represented as derived.
- The source-certified finite-step route reaches the shared exact-generator
  predicate while refuting the paper-scoped integrated-flow predicate; it
  cannot manufacture the missing bridge from the expectation.
- The epsilon expansion is classified as controlled approximation rather than
  exact full-theory output.
- The epsilon calculation retains equations (3.20), (3.21), (3.30), and
  (3.32) as selected truncated real-value propositions tied to the paper's
  selected `n`-vector expansion.
- A name-only epsilon-expansion output has a finite countermodel that fails
  the printed coefficient package. That witness retains the positive
  `epsilon = 4 - d` domain, the quadratic coefficient, the second-order
  anomalous exponent, and the thermal eigenvalue while falsifying only the
  independent first-order quartic coefficient.
- Setting the retained truncation parameter to zero recovers the Gaussian
  quartic, quadratic, anomalous-exponent, and thermal-eigenvalue values
  without claiming convergence at finite epsilon.
- The `n = infinity` calculation is represented as exact in its explicitly
  selected limiting regime, not as an approximation claim about finite `n`.
- Every source-map atom and route has exhaustive semantic coverage.
- Implication-valued shell, fixed-point, projection, epsilon, and large-`n`
  calculations are premise-free source contracts; only result steps apply
  them to the exact checked premise lists declared by their source-map rules.
- The fixed-point, projected-flow, epsilon, and large-`n` results consume the
  exact-generator or projected-flow conclusions explicitly rather than
  receiving completed route-applicability bundles off-graph.
- The finite-step expectation and nonderivation claims are independent source
  premises; their route remains downstream of the exact generator without
  pretending that the expected finite recursion was calculated.
- Route certificates certify dependency closure and derivability only;
  coverage extracts physics propositions from `ClaimsHold`, never from
  certificate-declared outputs.
- All seven routes are constructed exhaustively from raw paper-local inputs
  without assuming route certificates.
- A named retention theorem is consumed before shared full-flow
  applicability. Grounding uses the exact selected model, actual
  infinitesimal shell setup, paper-local theory-use and represented-system
  facts, and claim-by-claim transfer; it requires no exact generator output,
  shell calculation, projection setup, or retained projection route.
- The shared context owns the effective-Hamiltonian family, sharp-cutoff
  regulator family, selected scale, exact generator equation, invariant
  `n`-vector sector, and exact projected equation; the named shared model is
  exactly its unique `selectedModel`.
- The established shared projection exposes a named
  `NonvacuousExactProjectedScaleFlowAt` theorem, so shell setup, exact
  generator, invariant projection setup, and exact projected equation hold
  together rather than only behind implication-valued calculations.
- The raw sharp-shell route realizes
  `DirectStructuralExactRegulatedFlowExplanationAt` before the established
  full-flow endpoint is packaged. A typed
  `WegnerHoughtonExactFlowDerivation` source relation retains the
  infinitesimal shell setup and shell calculation and yields
  `DirectSourceStructuralExactRegulatedFlowExplanationAt` without using the
  established endpoint or ordinary explanation.
- The invariant `n`-vector route separately realizes
  `DirectStructuralExactProjectedScaleFlowExplanationAt`. Its
  source-sensitive token retains the raw full-flow premises plus the
  invariant-sector setup and projection calculation, then yields
  `DirectSourceStructuralExactProjectedScaleFlowExplanationAt` without
  collapsing the projection into the full-flow source.
- The shared projection adapter must consume the established shared full-flow
  output and the shared invariant-sector setup. It may replay the retained
  paper-local partition-function and RG-generator facts, but it may not ignore
  shared inputs and recompute the projection from cached local endpoints.
- The shared grounding judgment enforces exact model selection and realized
  scale-dependent setup; an interpretation cannot ground a bare or
  relation-mutated record under the same six selected values.
- Exact-selection and direct-endpoint mutation countermodels cover every one
  of the six selected indices and four retained relation families.
- Countermodels separate exact flow from fixed points, perturbative from
  large-`n` results, infinitesimal from finite-step flow, and technical results
  from physical grounding, and complete grounding from a technical route.
- The paper-local route countermodels are value-backed rather than feature
  truth tables: generator equality is distinct from stationarity; the
  perturbative witness retains all four printed `n = 1`, `epsilon = 1`
  coefficients while inverse-component and off-diagonal/large-`n` closure
  residuals stay nonzero; finite-step integration retains its own positive
  step, nontrivial scale ratio, and recursion-residual requirements; and
  physical grounding is an indexed critical-system representation relation.
  Shared theory/world claims also do not reconstruct a missing
  shell-elimination or projection route.
- Source, policy, build, formal-logic, and axiom audits pass.
