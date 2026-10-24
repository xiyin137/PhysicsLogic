# Schwarzschild 1916

## Primary Source

- Karl Schwarzschild, *Über das Gravitationsfeld eines Massenpunktes nach der
  Einsteinschen Theorie*, Sitzungsberichte der Königlich Preussischen
  Akademie der Wissenschaften zu Berlin (1916), 189-196.
- `references/paradigm/spacetime/schwarzschild-1916/` contains the original
  German academy scan, provenance, stable ADS location, and checksum.

No author TeX exists. The twice-proofread Wikisource transcription is a
reading aid only; source anchors use the archived original pagination.

## Target

Parse the paper's seven logical routes:

1. state the static spherically symmetric exterior point-mass problem,
   asymptotic condition, determinant condition, and absence of mixed
   time-space terms;
2. introduce Schwarzschild's unit-Jacobian polar variables, calculate the
   connection, and reduce the vacuum field equations;
3. integrate the reduced equations exactly, impose the boundary and
   continuity conditions, link the two apparent constants, and obtain the
   unique exact line element;
4. distinguish exact uniqueness from finite-order approximation, where the
   constants appear independently arbitrary;
5. retain equations (15)-(18) as value-level equatorial-orbit formulas from
   the exact metric, then derive the named free-particle orbit equation,
   identify Einstein's orbital equation, and recover the Mercury perihelion
   result;
6. derive the exact radial replacement from the exact orbit equation and its
   agreement with Einstein's equation, then retain the order-twelve numerical
   correction and practical-adequacy judgment;
7. specialize the exact orbit equation to circular motion, derive the exact
   frequency law and its finite limiting frequency, and preserve the
   molecular-force analogy as a conditional author expectation.

## Logical Cautions

- The determinant-one polar substitution is part of the paper's exact
  calculation, not a modern coordinate convention silently substituted for
  Schwarzschild's argument.
- The exact relation between integration constants is a genuine output of the
  exact integration and continuity condition. It must feed the later claim
  that finite-order approximation does not establish uniqueness.
- Agreement with Einstein's orbital equation does not make the exact metric
  identical to Einstein's first-order approximation.
- The numerical adequacy claim is a controlled practical comparison for
  Mercury, not a proof that finite approximation contains the exact solution.
- The limiting circular frequency is an exact paper-local consequence. Its
  possible molecular relevance remains conditional on an analogous force law.
- The paper does not formulate an event horizon, black-hole region, or modern
  global causal interpretation. Those concepts are outside this target.

## Lean Semantics

`PhysicsLogic/Papers/Schwarzschild1916.lean` defines paper-local coordinate
systems, maps, metrics, situations, point sources, worldlines, motion
equations, connections, reduced equation systems, coefficient families,
integration constants, orbit equations, approximations, circular orbits,
frequency laws, and force laws.

The main calculation propositions expose the exact outputs of:

- the determinant-preserving polar construction and vacuum reduction;
- exact integration, boundary selection, continuity, and uniqueness;
- finite-order comparison;
- orbital geodesic calculation;
- exact-orbit-to-radial replacement, radial comparison, and practical
  adequacy assessment;
- orbit-to-circular-law calculation, solar-surface estimate, finite-limit
  calculation, and solar-mass scale estimate;
- the conditional molecular analogy.

Mathematical integrations, tensor calculations, and numerical estimates remain
explicit theorem hypotheses. Checked theorems connect their declared outputs.
No desired conclusion is stored as a proof field.

The p. 195 orbit route additionally owns
`EquatorialOrbitFormulaReadout`. It keeps the selected metric, worldline,
orbit equation, situation, positive areal radius, nonzero angular-momentum
constant, regular `1 - alpha / R` denominator, the three first integrals
(15)-(17), and the exact reciprocal-radius equation (18) with its
`alpha x^3` correction. The selected readout is bound through
`SelectedEquatorialOrbitFormulaAt` only after the exact point-mass solution
and free worldline are supplied. A finite countermodel retains a named exact
orbit equation while falsifying equation (18), so the named output cannot
replace the printed source package.

The source ledger distinguishes implication-shaped calculations from their
outputs. Exact integration is applied to the problem conditions, polar
construction, and reduced equations before coefficient, continuity, exact
metric, or uniqueness outputs are available. Uniqueness is then projected
from `ExactPointMassSolutionAt`, which already retains it, rather than
redundantly pretending that the continuity atom supplies a second proof.
The paper-local `ExactOrbitalGeodesicCalculation` explicitly consumes the
exact point-mass solution and free worldline before producing motion, orbit,
Einstein-agreement, or Mercury outputs.

The paper independently realizes the narrow
`Framework.VacuumMetricDynamicsContext` already used by Einstein 1916. Its
exact point-mass solution supplies the vacuum-equation bridge, while the
orbital calculation supplies the metric-selected free-motion bridge. The
adapter first constructs a named exact model retaining the metric, situation,
worldline, and all nine route-used relation families. The context selects
those three objects, so mutating any one fails exact semantics. The adapter
proves a checked paper-semantics certificate and then checks the bridges'
joint route applicability before deriving the combined shared result. The
output-led shared result retains exact semantics together with its direct
setup and realized equations; both paper-local bridges and the route are
reconstructed rather than stored. The paper adapter additionally
exhibits the model-native `NonvacuousVacuumMetricDynamicsAt`, so the exact
solution and orbital route realize actual setup, governance, vacuum equation,
and metric-selected free motion rather than only conditional bridges.

The source-sensitive theorem retains the distinct typed
`SchwarzschildVacuumMetricDynamicsDerivation.volumePreservingSphericalIntegrationAndMetricSelectedOrbit`.
Its proposition-valued relation begins from the original exterior point-mass
conditions, determinant-preserving polar construction, reduced vacuum
equations, and exact integration with continuity, then adds the free orbit
calculated from the resulting line element on original pp. 189-195. It
reconstructs raw shared applicability before realizing
`DirectSourceStructuralVacuumMetricDynamicsExplanationAt`, without consuming
the established shared endpoint or ordinary explanation.

The shared
theory/model/world result grounds the calculation in the exterior point-mass
theory and represented situation through the point source, exterior domain,
exact line element, and selected free worldline. It transfers the ten claims
generated by the exact shared route and consumes a named source-local
`SelectedVacuumMetricSetupAt` certificate inside grounding. That certificate
uses the exact solution's setup facts but neither vacuum-equation output nor
orbital calculation. Uniqueness, symmetry, coordinate construction, orbit
formula, and Mercury result remain local.
The framework's separate finite logical witness realizes the complete route
and directly exercises all three selected objects and all nine relation
families against the direct nonvacuous result; a grounded model with vacuously
true bridges but absent governance is rejected. It is not identified with
Schwarzschild's exact line element.
The established route must realize the exhaustive shared claim family, and a
named grounded Schwarzschild theorem must transfer that complete family
through both the exterior-point-mass theory and represented situation.
The shared component does not define curvature, Einstein equations, spherical
symmetry, point masses, connections, or geodesics; all of those meanings
remain paper-local.

Schwarzschild also independently realizes
`Framework.ExactExteriorVacuumMetricSolution` together with Kerr 1963. This
second, narrower adapter records selection of an exterior vacuum problem and
paper-local construction. It realizes separate calculation propositions for
vacuum-equation verification, exact line-element construction, asymptotic
Minkowski matching, and retention of the point-source exceptional scope. The
shared contract treats them as sibling certificates because Schwarzschild
states asymptotic behavior in the original problem conditions and obtains
continuity with the exact integration. Its countermodels prevent any one
output from being inferred from another and prevent completed outputs from
reconstructing an omitted physical setup. The paper-local
`SharedExteriorVacuumGroundingSetup` retains the physical metric, field
equation, point-source exterior with absent matter, and volume-preserving
polar construction. It excludes the reduced-equation calculation, vacuum
verification, exact line element, asymptotic match, and continuity output.
This maps to the generic `SelectedExteriorVacuumSetupAt`; therefore false
setup cannot ground, while grounding alone does not establish any output. The
established integration result is definitionally selected semantics plus the
direct nonvacuous shared solution, which keeps the
physical setup together with the vacuum equation, exact line element,
asymptotic match, and point-source exterior scope. The calculation contracts
and complete route are reconstructed from these direct outputs. The theorem
`exact_integration_realizes_structural_exact_exterior_vacuum_metric_explanation`
projects that complete route to a typed structural explanation. Its constraint
retains the selected metric, point-mass exterior, point-source boundary, and
volume-preserving construction; its phenomenon is the direct exact vacuum
solution in that point-source-delimited exterior scope. Completed outputs
without the physical setup cannot realize the explanation. It does not absorb
Schwarzschild's uniqueness result, geodesic route, Mercury calculation,
circular-orbit law, or molecular analogy.

The stronger
`volume_preserving_spherical_integration_realizes_source_structural_exact_exterior_vacuum_metric_explanation`
uses the same four raw source contracts to realize
`schwarzschildExteriorMetricDerivationObtains` for the typed determinant-
preserving spherical integration, continuity, and point-source derivation. It
consumes neither the established shared solution nor the ordinary structural
explanation.

For each metric, point source, exterior situation, and construction in the
paper route, the adapter creates a context that owns those four values. The
shared model is exactly that context's `selectedModel`; the theorem's universal
quantification is preserved without letting a candidate model select itself.
The volume-preserving coordinate and coefficient-family construction carries
the distinction from Kerr's null-tetrad route directly. The reduced field
equations remain paper-local technical evidence rather than being smuggled
into the meaning of selecting that construction.

`SourceMap.lean` records seven source-ordered routes. Exact-solution outputs
are inherited by the approximation and orbital routes. The practical route
uses the exact solution, derived orbit equation, and Einstein agreement to
derive the radial replacement before calculating its correction; the circular
route uses the derived orbit equation to obtain the frequency law; the
molecular route consumes the finite-frequency result only when deriving
conditional relevance. The orbital route now exports the equations-(15)-(18)
source package before its named motion, orbit, agreement, and Mercury
outputs. Local setups, calculations, assessments, and author expectations are
introduced as independent proposition-valued hypotheses.

`Coverage.lean` interprets every source atom and proves
`RouteSemanticallyCertified` for every route. No dependent route receives an
inherited paper conclusion as a fresh theorem hypothesis: each nonempty step
recovers its declared atoms from `ClaimsHold` and applies the paper-local
theorem that consumes them. Route certificates establish predecessor
availability only; they are never replayed into semantic atoms.

## Non-Goals

- proving the differential geometry, integrations, or numerical estimates;
- replacing Schwarzschild's coordinates with a modern textbook derivation;
- importing post-1916 black-hole terminology or causal structure;
- formalizing the interior of an extended material body;
- claiming that the molecular-force analogy is established physics.

## Acceptance

- The original academy scan is archived and checksum-audited.
- Every claim and substantive step has an original-page source anchor.
- All seven routes terminate in checked semantic certificates.
- Exact integration, finite-approximation, orbital, radial, circular, and
  molecular result steps recover their exact declared `ClaimsHold` premises;
  route certificates provide predecessor availability only.
- The source-sensitive orbital contract consumes the exact point-mass
  solution and free worldline before any motion, orbit, agreement, or Mercury
  output is obtained.
- Equations (15)-(18) are retained as a selected value-level source package
  with explicit regular exterior-domain divisions and reciprocal radius.
- A named exact-orbit output cannot supply equations (15)-(18) without that
  package.
- The three paper-local converse witnesses are value-level: the named orbit
  retains the regular exterior domain while falsifying equation (18); the
  line-element witness retains four selected coefficients and positive
  radius while falsifying equation (14); and two candidate metrics share the
  finite-order coefficient but have distinct continuity constants.
- The exact continuity relation is inherited by the finite-approximation
  critique.
- Mercury and circular-orbit conclusions depend on the exact-solution route.
- The exact radial replacement consumes the exact solution, derived orbit
  equation, and Einstein agreement; it does not inherit the Mercury result as
  a substitute premise.
- The circular frequency law consumes the derived orbit equation, while its
  deviation, finite-limit, and solar-mass estimates use separate independent
  calculation contracts.
- Practical adequacy remains approximation-qualified.
- Molecular relevance remains an author expectation and consumes the
  certified finite-frequency limit only at its final inference.
- The Einstein and Schwarzschild adapters jointly justify only the narrow
  shared vacuum-metric-dynamics inference.
- The grounded exact-metric adapter transfers all three shared metric claims
  to the selected relativistic theory and represented point-mass situation.
- Mutating any of the four exterior-solution selections or eight retained
  relation families directly invalidates both exact selected semantics and the
  model-native nonvacuous exterior-solution proposition.
- The exact integration realizes only the typed structural explanation of the
  selected point-source-scoped exterior solution; it does not add uniqueness,
  orbital dynamics, a horizon, or global causal structure.
- The source-sensitive theorem independently realizes the typed volume-
  preserving integration and continuity derivation from the four raw source
  contracts.
