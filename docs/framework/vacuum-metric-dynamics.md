# Vacuum Metric Dynamics

`PhysicsLogic/Framework/VacuumMetricDynamics.lean` is extracted from Einstein
1916 and Schwarzschild 1916.

The shared semantics retain only three physical claims:

1. the selected metric is dynamically governed rather than fixed
   independently of the source model;
2. it solves the selected vacuum equation;
3. it selects the motion equation obeyed by the chosen free test worldline.

Vacuum selection, the vacuum-equation calculation, and the free-motion
calculation remain separate propositions. The Einstein and Schwarzschild
adapters preserve their different metrics and derivations while transferring
all three claims through explicit theory-use and world-representation
bridges. Policy now checks the resulting `theoryEntails` conclusions.

The dynamical-metric projection now uses the exact
`BackgroundStructureContext`, containing only physical status, dynamical
relevance, fixed-background status, and field-equation governance. It carries
no dummy coordinate redescription, law, source, or source-response data.
Einstein's separate source-response result uses the larger exact
`SourceResponseContext`; Schwarzschild and the shared vacuum framework do not
inherit that commitment.

The paper-local context owns the selected metric, situation, and worldline as
well as all nine relation families. `modelAt` therefore constructs one unique
context-selected model, and `SelectedVacuumMetricSemanticsAt` is equality with
that model. Theory membership and world representation require
`SelectedVacuumMetricSetupAt`: exact selection plus the actual physical,
dynamically relevant, non-fixed metric, matter-free situation, and free
worldline. Route applicability and model entailment retain exact selection.
Mutation countermodels show that changing any of the three selected objects or
any relation family invalidates the certificate, and a false setup cannot be
grounded even when an interpretation declares every claim true.
A separate finite logical witness realizes the complete technical route with
a physical dynamical metric, absent matter, a satisfied vacuum equation, and
a free worldline satisfying the metric-selected motion equation. Direct
activity theorems show that changing any selected object or relation family
breaks setup, the vacuum bridge, or the motion bridge. The model-native
`NonvacuousVacuumMetricDynamicsAt` proposition now packages the realized
setup, governance, vacuum equation, free-motion equation, and all three shared
outputs without relying on implication-valued bridges. The output-led
`EstablishedVacuumMetricDynamicsAt` is exact selection plus precisely that
direct proposition. It stores neither bridge nor route; checked reconstruction
theorems recover both conditional bridges and complete applicability from the
realized equations. A stronger
countermodel gives theory/model/world grounding and both vacuously true
bridges while governance is false, and therefore cannot exhibit this direct
result. The witness is not a differential-geometric solution of either
primary paper.

The route now also has ordinary and source-sensitive structural-explanation
levels. `VacuumMetricDynamicsConstraint` selects the proof-free calculation,
and `VacuumMetricDynamicsPhenomenon` retains only its selected metric,
situation, and worldline. The raw applicable route directly realizes
`DirectStructuralVacuumMetricDynamicsExplanationAt` and the model-native
nonvacuous phenomenon without passing through the established wrapper.
`VacuumMetricDynamicsDerivationConstraint` additionally pairs that same
calculation with one typed paper-local derivation and a proposition-valued
realization relation. A realized derivation plus the raw route yields
`DirectSourceStructuralVacuumMetricDynamicsExplanationAt`; forgetting
provenance recovers the ordinary explanation, but the converse is blocked by
a completed-route countermodel with an always-false derivation relation.

Einstein's typed source route retains the metric-as-gravitational-field and
spacetime-geometry interpretation, covariance, curvature and contraction
inputs, matter-free equation selection, and the qualified extension from
local straight motion to general geodesic motion, anchored to journal
pp. 778-779 and 802-804. Schwarzschild's different typed route retains the
exterior point-mass conditions, determinant-preserving polar variables,
reduced vacuum equations, exact integration with continuity, and the orbit
calculated from the resulting line element, anchored to original academy
pp. 189-195. The shared framework therefore preserves provenance without
identifying the two papers' calculations.

Einstein and Schwarzschild instantiate the context with the metric, situation,
and worldline quantified by each theorem. Each adapter now proves a named
source-local selected-setup theorem and uses it in grounding independently of
the vacuum-equation and free-motion calculations. Their paper-local adapters
separately prove that the combined historical routes establish the output-led
endpoint and exhibit its model-native nonvacuous result.

The paper-local converse boundaries are now value-level as well. Einstein's
finite witnesses retain a nondegenerate metric and a nonzero worldline tangent
while the reported motion component differs from the metric connection,
retain a physical metric while the calculated curvature differs, and retain
constructed curvature while its reported contraction differs. Separate
equation-(44), equation-(45)-(46), and equation-(47) witnesses keep nonzero
selected component data while falsifying the printed identities or the
unimodular coordinate condition. Schwarzschild's orbit witness retains the
regular exterior domain but violates its printed equation (18); its two
finite-order metric candidates share the same approximation coefficient but
have distinct continuity constants. Thus neither a physical metric, a named
motion/vacuum relation, nor finite-order agreement supplies the historical
calculation required by either paper.

The framework does not define curvature, Einstein's equation, a connection,
spherical symmetry, point masses, horizons, or orbital phenomenology.
