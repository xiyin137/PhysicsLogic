# Nordtvedt 1968 Formalization Target

## Primary Source

Kenneth Nordtvedt, Jr., *Equivalence Principle for Massive Bodies. II.
Theory*, *Physical Review* **169** (1968), 1017-1025.

The original APS article is archived as:

- `references/paradigm/spacetime/nordtvedt-1968/nordtvedt-1968.pdf`
- DOI `10.1103/PhysRev.169.1017`
- SHA-256
  `87f2cfac69a65ad0f39a712aacb975ed1929bb5d6929c147a6b28682ee654fd7`

No author TeX exists. Source anchors use the original journal pagination.

## Required Formal Content

`PhysicsLogic/Papers/Nordtvedt1968.lean` must distinguish and connect:

1. the weak-field, slow-motion scope and restriction to geometrical metric
   theories;
2. geodesic motion of sufficiently small mass elements;
3. the separate, unassumed question of self-gravitating massive-body motion;
4. operational calibration of coordinate time, orbital radius, and external
   source mass;
5. the general one- and many-source metric expansion;
6. the claim that the astronomical mass-ratio experiment probes metric
   combinations not fixed by earlier tests;
7. the appendix calculation of the Brans-Dicke metric coefficients, together
   with the p. 1022 equations-(39a)/(40) value-level coefficient package
   `8 delta - 4 beta - 3 gamma - lambda = -1/(2+omega)`;
8. the first and second stationary cancellation conditions;
9. the circular two-body calculation and orbital average;
10. cancellation to unit gravitational-to-inertial ratio in Einstein theory;
11. failure of the first cancellation and anomalous inverse-square
    acceleration in Brans-Dicke theory;
12. the equation-(3) bridge from distinct calculated response ratios to
    distinct external free-fall results for an actual test-body/massive-body
    trial, retaining the printed componentwise relation
    `d^2 x / dt^2 = (m_g / m_i) g` as a real-valued package for
    the unit test response and nonunit Brans-Dicke massive-body response;
13. a witnessed Brans-Dicke failure of combined test-body and
    self-gravitating-body free-fall universality;
14. the witness's own cross-class comparison scope and its checked exclusion
    of both universal and nonvacuous extended free-fall, with a separate
    generic theorem excluding any supplied strong-equivalence completion;
15. the equilibrium gaseous-sphere directional and virial reduction;
16. the corresponding stationary sphere theory comparison;
17. the unaveraged oscillatory terms of the inclined circular orbit;
18. elliptical-orbit and pulsating-sphere nonstationary calculations;
19. instantaneous oscillatory anomalous terms with vanishing period average
    in all three systems;
20. the explicitly deferred question whether those oscillatory terms are
    measurable or coordinate dependent.

The source map keeps the massive-body-open assessment, actual comparison
trial, value-level equation-(39a)/(40) coefficient package, its separate
cancellation-failure bridge, value-level equation-(3)/(40) response package,
equation-(3) response bridge, test-geodesic-to-unit-ratio bridge, both
unit-ratio-to-free-fall bridges, their selected assembly bridge, and the
coordinate/measurability assessment as separate proposition-valued inputs.
They are not hidden inside calculation atoms.

## Shared-Layer Decision

This paper realizes the existing paradigm distinction between test-body,
Einstein, and strong equivalence. Its stationary Einstein route now retains
the source's operational comparison: geodesic motion gives the selected small
test body the unit reference ratio, and the calculated unit ratios for the
two-body system and gaseous sphere are each compared with that same test-body
free-fall result. Together with Eardley 1975, it also
independently earns the narrower
`Framework/BodyDependentSelfGravityResponse.lean` route:

- a comparison body and a self-gravitating body occupy a common external
  gravitational setting;
- internal self-gravity affects the selected body's inertial mass;
- a paper-local calculation distinguishes their gravitational responses;
- a second calculation obtains a body-dependent motion or radiation effect;
- a separate interpretation attributes the effect to the response
  difference.

Nordtvedt's metric coefficients, stationary cancellation combinations,
mass-ratio calibration, virial reduction, scalar-tensor specialization, and
nonstationary anomalies remain paper-local. Eardley's independent realization
uses compact-body sensitivities and scalar dipole radiation rather than those
calculations.

The shared adapter binds the test body, two-body system, external field,
unit-ratio comparison, Brans-Dicke response, mass-ratio observable, and
weak-slow regime in the context and uses its unique `selectedModel`. The
framework's independent finite audit model realizes the complete common-field
route with distinct bodies and responses; direct mutation theorems make every
selected object and relation family affect a route-used proposition rather
than relying only on exact record inequality.

The original pp. 1017 and 1022 adapter makes the established endpoint itself
output-led. It proves `NonvacuousBodyDependentSelfGravityResponseAt` as part of
that endpoint using explicit witnesses that the test body differs from the
stationary massive body and that the unit response differs from the selected
Brans-Dicke response. These obligations are not inferred from the names of the
bodies or from the paper-local response-distinction relation. The separate
grounding constructor consumes the inhabited common-field setup and body
noncollapse but no response or anomalous-acceleration output.

The source-sensitive mechanistic theorem additionally retains Nordtvedt's own
derivation token. It is realized directly from `PaperScope`, operational
calibration, the general metric and Brans-Dicke coefficient calculations, the
stationary two-body calculation, the response calculation, and the anomaly
interpretation. It does not derive provenance from the shared endpoint or the
ordinary mechanism. The framework converse model proves that those common
outputs alone cannot reconstruct this source route.

The shared equivalence layer additionally retains a clause-exact
`ExtendedFreeFallViolation`: one distinct test body and self-gravitating body
occupy a common actual trial and have unequal fall results. Nordtvedt's
equation-(3) response bridge realizes this proposition for the selected
Brans-Dicke comparison. This refutes both forms of the combined free-fall
component. A generic composition theorem then refutes any explicitly supplied
strong-equivalence package containing that component, without making the
paper invent or assess local Lorentz, local position, or local gravitational
experiment semantics.

## Acceptance Criteria

- Every substantive claim and inference has an original-paper anchor.
- All seven routes terminate in checked Lean theorems and have exhaustive
  semantic realization.
- Test-element geodesic motion is not identified with massive-body
  universality.
- The Einstein stationary result is derived from two explicit cancellation
  conditions, not stored as a premise field.
- The Brans-Dicke conclusion depends on the separately certified appendix
  coefficient calculation.
- The p. 1022 equations-(39a)/(40) package retains the selected
  `beta`, `gamma`, `delta`,
  `lambda`, and Brans-Dicke `omega` values, the
  literal first-cancellation combination, its nonzero-denominator domain,
  and the exact reciprocal relation. A checked theorem derives that the
  combination is nonzero, while a separate bridge maps that numerical fact
  to failure of the abstract cancellation predicate.
- A finite countermodel keeps a defined, nonzero first cancellation
  combination and its literal `8 delta - 4 beta - 3 gamma - lambda`
  coefficient evaluation while falsifying the Brans-Dicke reciprocal in
  equation (40), so a genuine cancellation failure cannot replace that
  theory-specific formula.
- The source-map main conclusion is the witnessed Brans-Dicke extended
  free-fall violation together with its nonempty comparison scope and checked
  universal/nonvacuous free-fall consequences, rather than the weaker
  intermediate anomaly alone; strong-equivalence exclusion remains a generic
  theorem over an explicitly supplied local-experiment context.
- Distinct response values imply distinct fall results only through the
  explicit equation-(3) bridge; response inequality is not definitionally
  identified with acceleration inequality.
- The selected equation-(3)/(40) package retains all three real spatial
  components of the test-body and massive-body acceleration equations, a
  nonzero selected external-field component, the unit test ratio, and the
  nonunit Brans-Dicke massive-body ratio. It is tied to the selected bodies,
  field, and response descriptors before the free-fall bridge can use it.
- A checked theorem derives unequal selected acceleration components from
  the package. Its countermodel retains a nonzero field component, the unit
  test ratio, a nonunit massive-body ratio, and the massive-body component
  equation while falsifying the printed test-body equation.
- A separate real-valued countermodel has distinct response ratios in a
  nonzero field but equal free-fall results, blocking the shortcut from a
  calculated response difference directly to a fall difference without the
  equation-(3) bridge. No constant proposition, truth table, or assumed
  countermodel conclusion replaces these coefficient, acceleration, and
  free-fall distinctions.
- The independent paper-fidelity matrix additionally consumes an inhabited
  source-valued witness with `omega = 6`, first metric combination `-1/8`,
  binding fraction `1/10`, unit test ratio, massive-body ratio `79/80`,
  external field `2`, and accelerations `2` and `79/40`.
- Separate fidelity boundaries prove that test-body equivalence implies
  neither massive-body equivalence nor equal selected acceleration, and that
  Einstein cancellation, zero external field, and zero binding energy each
  fail to supply the Brans-Dicke massive-body effect.
- These gravitational controls remain specific to Nordtvedt's stationary
  weak-field metric argument; no later compact-object sensitivity or scalar
  dipole-radiation premise is imported.
- The two-body and gaseous-sphere calculations remain distinct routes.
- Their stationary Einstein unit-ratio conclusions feed a source-mapped
  interpretation step into the existing equivalence-principle semantics.
- The interpretation concludes test-body/two-body and test-body/sphere
  agreement, rather than merely comparing the two self-gravitating systems
  with each other.
- The test-particle geodesic-to-unit-ratio bridge and both unit-ratio-to-free-
  fall bridges remain explicit theorem parameters used by the checked route.
- Every setup, calculation, bridge, and open-assessment contract enters the
  source graph premise-free. Every non-root result step reconstructs its
  exact source atoms from checked ClaimsHold data before applying the
  paper-local theorem; route certificates supply only predecessor
  availability.
- Stationary results are not extended to nonstationary systems.
- The nonstationary route consumes the weak-field paper scope directly; it
  does not treat the stationary comparison as a premise for the oscillatory
  calculation.
- Vanishing period average does not erase instantaneous oscillatory terms.
- The coordinate-independence and measurability question remains open.
- A named grounded certificate transfers every retained body-response claim
  to the Brans-Dicke massive-body theory and represented external-field
  system.
- The named shared model retains all seven selected objects and all nine
  route-used relation families exactly.
- Exact model grounding does not depend on the stationary setup, metric or
  response calculations, interpretation bridge, route applicability, or
  established response.
- The combined grounded result transfers all twelve shared claims, while
  converse and mutation countermodels cover the missing-route direction and
  every retained model field.
- The shared response route has a direct nonvacuity certificate anchored to
  pp. 1017 and 1022; body and response noncollapse are explicit parameters,
  and the generic direct witness fails under all seven selected-object and
  all nine relation-family mutations.
- Source, policy, build, formal-logic, and axiom audits pass.
