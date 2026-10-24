# Gravitational Ray Deflection

`PhysicsLogic/Framework/GravitationalRayDeflection.lean` is the narrow shared
technical component earned independently by Einstein 1911 and Einstein 1916.

Its model contains only a description, regime, selected propagation setup,
and deflection value. The route requires:

1. validity of the selected description in the declared regime;
2. a paper-local gravitational light-propagation setup;
3. an explicit bridge from that setup to the calculated deflection;
4. an explicit assessment that the selected magnitude is nonzero.

The established proposition is output-led: it stores exact selected semantics
together with validity, gravitational propagation, the calculated deflection,
and its nonzero magnitude. It does not store the implication-valued
calculation or assessment bridges; checked projections reconstruct them from
the realized outputs. A separate interpretation identifies the theory using
the selected model, the physical world it represents, and the transfer of each
shared claim.

Structural explanation is a separate proposition. Its ordinary constraint
retains the selected description, regime, and propagation setup, but no
paper-local derivation or calculated/nonzero output. The applicable route
applies the calculation and nonzero-assessment relations in order and realizes
`DirectStructuralGravitationalRayDeflectionExplanationAt`. A
source-sensitive refinement pairs that exact ordinary constraint with an
independently realized typed paper derivation and realizes
`DirectSourceStructuralGravitationalRayDeflectionExplanationAt`. The source
explanation exposes its derivation and entails the ordinary explanation, not
conversely.

Every established result also projects to the direct
`NonvacuousGravitationalRayDeflectionAt` proposition. It requires validity,
gravitational propagation, the calculated deflection, and its nonzero
magnitude to hold together at one model rather than remaining inside
implication-valued bridges. A finite Boolean model realizes that proposition;
a separate countermodel keeps both bridges true while the setup is false.
Direct mutations show that all four selected indices and all four relation
families affect the completed deflection itself.

A stronger countermodel starts from a fully established finite deflection,
reconstructs the complete implication-valued route from its outputs, and
realizes the ordinary structural explanation. It then sets the paper-local
derivation relation to false. No source-sensitive explanation exists. This
prevents the observed or calculated bending, or its ordinary explanation, from
serving as its own source derivation.

Einstein 1911 realizes the setup with a position-dependent coordinate light
speed and a transverse ray. Its raw inputs realize the ordinary explanation;
its typed source relation retains the valid first-order scope, variable speed,
transverse ray, Huygens construction, and calculation, reconstructs the shared
route, and realizes the stronger source-sensitive explanation. Einstein 1916
realizes the setup with a selected ray passing a point-mass source in a valid
static first-order metric description. Its distinct typed source relation
retains the point-mass and ray-passage facts, static metric solution, null
condition, and the source's explicit Huygens step, then separately
reconstructs the route and realizes the source-sensitive explanation.
Both adapters now expose named exhaustive certificates transferring every
retained setup, calculation, nonzero-assessment, and established-result claim
to the selected theory and represented world.

The composed `GravitationalFrequencyRayHandoff` additionally joins the actual
stationary-clock frequency shift to the actual nonzero solar-ray deflection.
`SourceSensitiveGravitationalFrequencyRayHandoffAt` exactly selects both child
contexts, retains the independently sourced frequency and ray explanations,
and requires a third realized typed derivation for their optical comparison.
`SourceSensitiveGravitationalFrequencyAndRayDeflectionAt` conservatively
strengthens the ordinary physical composition and preserves the exact
positive calibrated source angle.

Einstein 1911's handoff token retains the accelerated-frame comparison,
printed frequency and coordinate-speed formulas, transverse Huygens
calculation, and `0.83` arcseconds. Einstein 1916's distinct token retains
the static point-mass metric, passing null ray, local-clock calculation,
independent radial and tangential rod effects, and `1.7` arcseconds. An
inhabited finite `0.83`-arcsecond model has the ordinary composed result and
both sourced child explanations while withholding only the optical handoff
derivation. Therefore neither actual outcomes nor separately valid child
provenance manufacture the paper-local optical comparison.

Grounding is bounded by the inhabited pre-calculation propagation setup. The
1911 adapter requires first-order validity, position-dependent coordinate
light speed, and the transverse ray. The 1916 adapter requires the static
first-order metric solution, point-mass source, and selected ray passing that
source. Neither grounding theorem consumes the Huygens or static deflection
calculation, the nonzero assessment, route applicability, or the established
result. A false setup cannot be grounded, while an inhabited setup can be
grounded with the deflection calculation and direct endpoint still false.

Each adapter also exposes checked equalities for its description, regime,
propagation setup, and deflection value. Its lifted deflection calculation
requires the supplied description to equal the paper's selected description;
the 1911 first-order calculation and the 1916 static-metric calculation cannot
therefore be reused under a foreign approximation.

The direct-source anchors are Einstein 1911 journal pp. 906-908, where
equation (3), the Huygens construction in equations (4)-(5), and the
0.83-arcsecond solar result are separated; and Einstein 1916 journal
pp. 819-822, where the static solution, light-ray equation (73), deflection
calculation (74), and 1.7-arcsecond solar result are separated. The shared
projection does not identify those two calculations.

The separate `PhysicalSourceGravitationalRayReadout` formalizes these
distinctions at value level. Its 1911 predicate requires the wavefront
increment, both potential/speed curvature expressions, the path-integral
formula, point-mass reduction `2*G*M/(c^2*b)`, the printed `4/10^6` radian
prediction, and `0.83` arcseconds. Its 1916 predicate requires the
equation-(70) temporal and spatial metric components, equation-(73) null
condition, Huygens propagation, the equation-(74) relation
`B = 2*alpha/b = kappa*M/(4*pi*b)`, two separate equal positive temporal and
spatial contributions, `1.7` arcseconds for the Sun, and `0.02` arcseconds
for Jupiter. The unrounded physical angles obey an exact factor of two;
the rounded source reports `170 != 2*83` hundredths. Inhabited controls reject
removing Huygens from either paper, deleting the 1916 spatial contribution,
replacing the null condition, changing the coefficient or reported angle,
retrofitting spatial bending into 1911, and falsely claiming eclipse
confirmation or exact strong-field validity.

Einstein's p. 822 also prints a first-order coordinate-speed expansion with a
plus sign, whereas the first-order expansion implied by the displayed
equation-(70) metric and equation-(73) null condition has the opposite sign.
The readout retains both expressions as distinct source-level values and
proves they differ for a positive point-mass parameter. It neither silently
changes the historical sign nor asserts algebraic agreement that the original
displayed formulas do not support.

Einstein 1911's paper-local Huygens converse is also value-bearing. It has
positive reference speed one, potential difference `-2 / 10^6`, distinct
lower and upper coordinate speeds `1 - 2 / 10^6` and one, nonzero phase-point
separation one, and positive time increment one. The normal coordinate-speed
and potential derivatives, curvature, path integral, and angle are zero, so
the wavefront increment is nonzero while its Huygens right-hand side is zero.
Position-dependent coordinate speed therefore does not perform the missing
wavefront/curvature calculation. No proposition pair or `Unit`-carrier truth
table replaces that distinction.

The ordinary output-led route remains deliberately independent of a specific
potential, metric, geodesic, Huygens construction, solar source, eclipse test,
or angular unit. The separate source readout retains those original values
without supplying analytic calculus or retrospective empirical confirmation.
