# Eardley 1975 Formalization Target

## Primary Source

Douglas M. Eardley, *Observable Effects of a Scalar Gravitational Field in a
Binary Pulsar*, *The Astrophysical Journal* **196** (1975), L59-L62.

The original journal scan is archived as:

- `references/paradigm/spacetime/eardley-1975/eardley-1975-original.pdf`
- DOI `10.1086/181744`
- SHA-256
  `40047381637d433bd89e4f70693ce6c3013e16ba28098b1428a17324468b8758`

No author TeX exists. Source anchors use the original journal pagination.

## Required Formal Content

`PhysicsLogic/Papers/Eardley1975.lean` must distinguish and connect:

1. the generalized EIH scale separation between fully relativistic compact
   bodies and a weak-field, slow-motion orbit;
2. local scalar-field dependence of the measured gravitational constant;
3. binding-energy dependence of inertial mass and the representation
   `M(phi)`;
4. the modified field equations, mass-derivative scalar source, and
   nongeodetic equation of motion;
5. the weak-orbit pair force and logarithmic sensitivity definition;
6. the binding-energy estimate and small sensitivities of ordinary stars and
   white dwarfs;
7. the cold nonrotating neutron-star sequence, fixed-baryon-number
   derivative, and the value-level equations (8)-(9) chain
   `s_A = 2 d ln M_A / d ln phi = -2 d ln M_A / d ln G` and
   `s = 3 [1 - (N / M) (dM / dN)_G]`, on a positive scalar-field,
   gravitational-constant, baryon-number, and mass domain;
8. the explicitly qualified adoption of general-relativistic neutron-star
   sensitivities at finite omega;
9. the reversible black-hole argument giving unit sensitivity for every
   scalar-tensor coupling parameter;
10. universal ordinary-matter scalar charge and center-of-mass dipole
    cancellation;
11. the anomalous time-dependent dipole from unequal compact-object
    sensitivities;
12. lower velocity order of scalar dipole radiation than tensor quadrupole
    radiation;
13. the dipole luminosity and orbital-period-decay calculations;
14. the PSR 1913+16 estimate, identical-component exception, black-hole
    guarantee, and need for additional mass information;
15. the orbital change in local `G` and its disappearance for a black-hole
    companion;
16. quasi-static pulsar response, angular-momentum conservation, and true
    pulse-period variation;
17. direct degeneracy with transverse-Doppler and gravitational-redshift
    timing;
18. the conditional indirect signature through orbital-phase-correlated
    irregular timing;
19. the complementary black-hole versus non-black-hole observational
    assessment;
20. the nongravitational-masking qualification and neutron-star-structure
    interpretation.
21. the true pulse-period change between periastron and apastron as a
    witnessed local gravitational-clock variation, while preserving its
    direct observational degeneracy;
22. the checked consequence that this variation refutes the local
    gravitational-experiment clause of strong equivalence without being
    reclassified as a test-body free-fall result.
23. the witness's own distinct-place comparison scope and its checked
    exclusion of both universal and nonvacuous local gravitational
    invariance, with a separate generic theorem excluding any supplied
    strong-equivalence completion.

## Original Value-Level Relations

The original seven-row neutron-star Table 1 is retained as actual Lean mass
and sensitivity values:

| `M/M_sun` | `s` |
| --- | --- |
| `0.132` | `0.01` |
| `0.167` | `0.02` |
| `0.244` | `0.05` |
| `0.424` | `0.10` |
| `0.516` | `0.13` |
| `1.25` | `0.49` |
| `1.41` | `0.78`, maximum mass |

Equation (7) retains the force factor
`1 - (s_A + s_B - s_A*s_B)/(2*omega + 4)`, including its indispensable
sensitivity cross term. The corresponding scalar mass
`M_s = (1-s)*M/(2*omega + 4)` vanishes at unit black-hole sensitivity.
Universal ordinary-matter scalar-to-inertial ratios cancel the scalar dipole
in the inertial center-of-mass frame.

The exact eccentric-orbit equation (10) is represented as

```text
(1/P) dP/dt = -(s_1-s_2)^2/(34000 yr)
  * 16/(2*omega+4) * (mu/M_sun) * (P/1h)^(-2)
  * (1+e^2/2)/(1-e^2)^(5/2),

mu = M_1*M_2/(M_1+M_2),
0 <= e < 1.
```

PSR 1913+16 supplies `P = 7.75 h`, `f_M = 0.13 M_sun`, and `e = 0.615`.
The separately rounded `520000`-year PSR coefficient is retained as equation
(11), not identified with the exact equation-(10) coefficient; the observed
mass function is not the reduced mass, which remains a distinct two-body
quantity.

The companion-dependent clock relations are

```text
Delta G/G = 1.3e-7 * 16/(2*omega+4)
  * (1-s_2)/sin(i) * ((M_1+M_2)/M_sun)^(1/3),

-Delta p/p = -(Delta G/G) * dlnI/dlnG
  = (Delta G/G) * (5/2 - (3/2)*(dlnI/dlnN)_G),

(dlnI/dlnN)_G <= 1.3
  -> -Delta p/p >= (Delta G/G)/2.
```

Lean derives the final inequality from the printed stellar-inertia bound.
Actual physical models establish that a black-hole companion removes the
clock effect while preserving dipole decay, whereas identical compact
sensitivities eliminate both the scalar dipole and its orbital decay.
The selected binary additionally contains genuinely distinct center-of-mass
positions and unequal sensitivity values, so its nonzero scalar dipole and
strictly negative orbital decay are derived theorems of the original value
relations, not named output predicates. The identical-PSR cancellation and
black-hole clock/dipole complementarity are separately derived from the
actual selected paper conclusions.
The clock effect remains directly timing-degenerate rather than being
promoted to an unconditional observation.

## Shared-Layer Decision

Nordtvedt 1968 and Eardley 1975 independently require a narrow shared
technical route:

- a self-gravitating body and a comparison body occupy a common external
  gravitational setting;
- internal self-gravity affects inertial mass;
- a paper-local calculation assigns distinguishable gravitational responses;
- a second paper-local calculation obtains a body-dependent motion or
  radiation effect;
- a separate interpretation attributes the effect to the response
  difference.

This earns
`PhysicsLogic/Framework/BodyDependentSelfGravityResponse.lean`.

The shared adapter binds ordinary matter, the neutron star, local scalar
field, the two sensitivities, dipole orbital decay, and the weak-orbit regime
in the context and uses its unique exact `selectedModel`. The framework's
independent finite audit model realizes the complete route with distinct
bodies and sensitivities, while direct activity theorems require each selected
object and relation family to change a route-used proposition.

The original pp. L59-L61 adapter makes the established endpoint itself
output-led. It proves `NonvacuousBodyDependentSelfGravityResponseAt` as part of
that endpoint using explicit witnesses that ordinary matter differs from the
neutron star and that the ordinary sensitivity differs from the neutron-star
sensitivity. These obligations are not inferred from the labels or from the
paper-local `sensitivitiesDistinguishedAt` relation. The separate grounding
constructor consumes only pre-response generalized-EIH, mass-response,
compact-sensitivity, and dipole setup inputs plus body noncollapse; it consumes
no neutron-star sensitivity, response distinction, dipole-decay output, or
attribution result.

The source-sensitive mechanistic theorem additionally retains Eardley's own
derivation token. It is realized directly from the generalized EIH setup,
field-dependent mass calculation, compact-object sensitivity setup and
calculations, and scalar-dipole calculation. It does not infer provenance from
the established shared endpoint or ordinary mechanism. The framework converse
model proves that those common outputs alone cannot reconstruct this source
route or identify it with Nordtvedt's metric-expansion derivation.

Eardley's scalar field, mass function, sensitivity derivative, stellar
structure calculation, black-hole scaling, dipole formula, pulsar-clock
formula, and observational estimates remain paper-local.

The selected `SensitivityFormulaReadout` keeps equations (8)-(9) literal
inside that paper-local layer. `EquationsEightAndNineSensitivityFormulaAt`
binds the readout to the neutron star, selected sensitivity, compact mass
function, background scalar field, local gravitational constant,
equation-of-state input, and weak-orbit regime. The shared
body-response route still exports only the independently earned response
distinction and dipole-effect pattern; it does not inherit Eardley's
logarithmic-derivative or TOV formula.

The pulsar-clock route also realizes the narrower shared paradigm proposition
`LocalGravitationalExperimentVariation`.  The adapter uses the same clock at
the paper's periastron and apastron positions, local pulsar frames, and unequal
true period results.  This refutes the local gravitational-experiment clause;
a generic composition theorem refutes any explicitly supplied strong
equivalence package containing that clause.  The adapter does not manufacture
a test body, a free-fall comparison, or a complete Einstein-equivalence
assessment.

## Acceptance Criteria

- Every substantive claim and inference has an original-paper anchor.
- All five routes terminate in checked Lean theorems and have exhaustive
  semantic realization.
- A scalar-field-dependent mass function is not replaced by a generic
  equivalence-principle label.
- The neutron-star sensitivity is explicitly qualified as an adopted
  finite-omega approximation.
- The neutron-star calculation retains
  `EquationsEightAndNineSensitivityFormulaAt`, and the source-map
  `DistinctCompactSensitivitiesResult` retains that formula beside the
  qualitative ordinary/neutron-star/black-hole response distinctions.
- The equations-(8)-(9) readout retains a positive physical domain, both
  logarithmic mass-response equalities, and the fixed-baryon-number
  `3 [1 - (N / M) (dM / dN)_G]` expression.
- A finite countermodel retains positive scalar field, gravitational
  constant, baryon number, and mass, a positive subunit neutron-star
  sensitivity, and both logarithmic mass-response equalities in equation
  (8), while the fixed-baryon-number expression in equation (9) is wrong.
  Coverage proves that the compact-sensitivity semantic atom retains the
  formula. No constant proposition, truth table, or assumed countermodel
  conclusion replaces the sensitivity and stellar-structure distinctions.
- The original seven-row neutron-star Table 1, pair-force cross term, scalar
  charge, reduced mass, complete eccentricity enhancement, separately rounded
  PSR coefficient, companion-sensitive local-gravity variation, both inertia
  response equalities, and derived one-half clock bound are preserved as Lean
  value relations rather than named calculation predicates.
- The observed mass function is not the reduced mass in the PSR formula.
- Distinct selected orbital positions and unequal selected sensitivities
  force a nonzero scalar dipole and strictly negative orbital decay; the
  independently selected PSR's identical-body cancellation and black-hole
  clock/dipole complementarity are actual consequences of its source results.
- A black-hole companion removes the clock effect while preserving dipole
  decay; identical compact sensitivities cancel the dipole and its decay.
- The fidelity certificate realizes eleven independently inhabited fidelity
  boundaries, rejecting wrong scalar charge, an omitted force cross term,
  invented identical-body radiation, omitted eccentricity enhancement,
  observed/reduced mass confusion, an invented black-hole clock effect, and a
  wrong-signed pulse response in addition to the four earlier distinctions.
- The black-hole sensitivity argument remains distinct from the neutron-star
  structure calculation.
- Dipole radiation depends on distinguishable sensitivities and retains the
  identical-component exception.
- The dipole source contract consumes the scalar mass-derivative source,
  mass-derivative sensitivity definition, and checked ordinary-matter versus
  neutron-star sensitivity distinction before it may yield anomalous dipole
  decay.
- The observed PSR 1913+16 parameter insertion is a separate source claim
  from the conditional PSR assessment; the assessment cannot supply its own
  observational antecedent.
- The varying-clock effect is represented as physically true but directly
  timing-degenerate.
- The varying-clock calculation consumes the checked scalar-field
  determination of local `G` and generalized field equations, while the
  ordinary spin-down-timescale condition remains its own open source premise.
- The periastron/apastron interpretation requires an explicit bridge from the
  calculated true period variation to two local gravitational-clock results.
- The resulting clause failure uses the shared witnessed-variation theorems,
  includes the witness's nonempty comparison scope and universal/nonvacuous
  consequences, and does not identify clock variation with a free-fall
  anomaly; strong-equivalence exclusion remains generic over an explicitly
  supplied free-fall context.
- The orbital-phase-correlated residual retains its spin-down-timescale
  condition.
- The final test retains the nongravitational-masking qualification.
- Implication-valued source contracts are premise-free in the source map;
  every nontrivial result is reconstructed from the exact checked predecessor
  map rather than extracted from a route certificate.
- A named grounded certificate transfers every retained sensitivity-response
  claim to the compact-binary scalar theory and represented pulsar system.
- The named shared model retains all seven selected objects and all nine
  route-used relation families exactly.
- Exact model grounding does not depend on the generalized-EIH setup,
  sensitivity or dipole calculations, interpretation bridge, route
  applicability, or established response.
- The combined grounded result transfers all twelve shared claims, while
  converse and mutation countermodels cover the missing-route direction and
  every retained model field.
- The shared response route has a direct nonvacuity certificate anchored to
  pp. L59-L61; body and response noncollapse are explicit parameters, and the
  generic direct witness fails under all seven selected-object and all nine
  relation-family mutations.
- Source, policy, build, formal-logic, and axiom audits pass.
