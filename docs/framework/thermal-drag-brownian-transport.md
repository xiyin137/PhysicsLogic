# Thermal-Drag Brownian Transport

`PhysicsLogic/Framework/ThermalDragBrownianTransport.lean` formalizes one
narrow inference independently realized by Einstein 1905 and Smoluchowski
1906.

The shared route requires:

1. an exact selected-semantics certificate for the proof-free transport model;
2. an established `RandomDisplacementDiffusion` result for the selected
   stochastic model;
3. a valid thermal-drive setup in the paper's hydrodynamic regime;
4. a paper-local calculation of the selected hydrodynamic drag and its
   relation to a transport coefficient;
5. a separate setup-dependent paper-local calculation relating the selected
   coefficient to the rms spread.

The last two calculations are siblings. Einstein derives the thermal
coefficient on pp. 554-555 and the point-source rms law on pp. 558-559;
Smoluchowski derives the relaxation/Stokes spread on pp. 770-772 and only
later gives the gas-kinetic diffusion coefficient on p. 778. The shared
framework retains their common outputs without forcing either paper into the
other paper's order.

The nested diffusion context owns five stochastic selections and the parent
context owns six transport selections: carrier, medium, drag, coefficient,
spread, and drag regime. Their unique composed `selectedModel` retains those
values and the four thermal-drive, hydrodynamic-drag, coefficient-relation,
and spreading-relation families. It stores no proofs. Every established result
realizes all nine shared claims, including exact selected semantics.

The checked conclusion is output-led: it retains exact selected semantics and
the six direct inhabited facts in
`NonvacuousThermalDragBrownianTransportAt`, not the paper-local calculation
functions. Checked elimination theorems reconstruct the nested established
diffusion, both sibling calculations, and the complete applicability route.
Separate theory/model/world grounding is required before any shared claim
transfers to the containing theory or represented suspension process.

Grounding is bounded by `SelectedThermalDragSetupAt`: exact child selection,
the established nested stochastic-diffusion input, drag-regime validity, and
the paper-local thermal drive. It assumes neither child drag/coefficient
calculation, child spread calculation, route applicability, direct child
output, nor established child transport. This permits a real composed model
to be grounded before its child calculation succeeds without permitting a
merely selected but physically uninstantiated model to ground itself.

The established result additionally yields the direct
`NonvacuousThermalDragBrownianTransportAt` proposition. It says, at one
selected model rather than behind implication-valued calculation contracts,
that the nested stochastic-diffusion controls hold, the description is valid
in the drag regime, and the thermal drive, drag law, coefficient relation,
and rms spread relation all hold. This is deliberately narrower than a
microscopic derivation: it records the jointly inhabited logical output
shared by the two papers without identifying their routes.

## Mechanistic-Explanation Projection

The direct endpoint projects to
`Paradigm.ExplanationModes.MechanisticExplanationContext`. The selected
Brownian carrier is the component, a typed `ThermalDragMechanismActivity`
retains the description, system, medium, drag datum, coefficient, and both
regimes, the suspension system is the organization, and the selected rms
spread is the phenomenon. Component and activity realization consume
drag-regime validity, the thermal drive, and the hydrodynamic-drag result;
organization consumes the coefficient relation, and production consumes the
selected rms-spread relation.

The prediction side separately retains square-root stochastic spreading and
its connection to the selected rms spread. Thus the complete route realizes
`DirectMechanisticThermalDragExplanationAt`, while a finite countermodel has
the stochastic spread prediction and rms relation but no thermal drive and no
mechanistic explanation. This projection does not infer ontic randomness or
identify Einstein's osmotic/Stokes construction with Smoluchowski's
relaxation/random-flight construction.

The stronger source-sensitive projection makes that final non-identification
part of the formal semantics rather than leaving it to prose. A
`ThermalDragMechanismDerivationSourceActivity` pairs the same selected
physical activity with a typed paper-local derivation and an independent
proposition-valued realization relation. The generic theorem
`source_derivation_and_applicable_route_realize_source_mechanistic_thermal_drag_explanation`
requires both that source realization and the complete shared route; it
accepts neither an established transport result nor the ordinary mechanistic
explanation. Its conclusion,
`DirectSourceMechanisticThermalDragExplanationAt`, exposes the selected
derivation through a checked eliminator. The separate theorem
`source_mechanistic_thermal_drag_explanation_entails_ordinary_explanation`
forgets only that derivation witness and reconstructs
`DirectMechanisticThermalDragExplanationAt` from the same carrier, activity,
organization, production, and prediction witnesses. Thus source sensitivity
strictly strengthens the ordinary mechanism; it does not replace it or make
the shared physical explanation source-dependent.

Einstein realizes that conclusion with
`osmoticPressureStokesFluxBalanceAndGaussianSpread`. The raw constructor
`einstein_source_inputs_make_shared_thermal_drag_route_applicable` first
derives osmotic pressure, then constructs dynamic equilibrium, and separately
constructs stochastic diffusion from the transition-law and point-source
calculations. Smoluchowski instead realizes
`collisionEquipartitionPersistentFlightRelaxationStokesAndGasDiffusion`.
His raw constructor obtains equipartition from collision imbalance before
building the small-particle persistent-flight/diffusion branch and the
large-particle relaxation/Stokes branch. Neither constructor accepts a shared
established endpoint as an input.

The finite theorem
`completed_thermal_drag_route_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation`
completes the selected route, established transport, and ordinary mechanism
while making the independent source relation false. Therefore common output
and ordinary mechanistic organization do not determine the paper-local
derivation.

The stronger composed endpoint
`SourceSensitiveDiffusionGroundedThermalDragBrownianTransportAt` requires
three independently realized source obligations: the nested stochastic
diffusion explanation, the thermal-drag mechanism, and a paper-local
calculation joining them. Its selected calculation handoff retains the
stochastic mean-square and root-time laws, the hydrodynamic thermal drive and
drag law, and both regime slots in the coefficient and spreading relations.
Checked projections recover each of the three derivations without identifying
their source types.

Einstein's joining source preserves the original transition and Gaussian
formula packages together with his thermodynamic force balance,
drift-diffusion flux cancellation, and exact inverse-Stokes coefficient.
His p. 559 section-5 displacement and molecular-count formulas are then
proved from that coefficient and the Gaussian spread, with a strictly
positive observation duration; they are not imported thermal-transport
predicates. A zero-duration physical readout retains both coefficient and
displacement equations while failing molecular-count recovery.
Smoluchowski's joining source instead preserves both collision-derived
particle-size setups, the original persistent-flight and relaxation/Stokes
formulas, near agreement, a different numerical prefactor, and explicit
failure of exact agreement with Einstein. The exact deflection cosine loss
is bounded against, but never identified with, its quadratic approximation.
The selected collision observable, valid small-particle regime, witnessed
exact target prediction, and numerical error bound also instantiate the
independent foundational controlled-approximation paradigm; the same source
values refute exact zero-tolerance agreement.
The preliminary equation-(18) and corrected equation-(23) displacements are
separate physical values, and Lean proves that the corrected prediction is
larger by `8 / (3 sqrt 3)`. Both distinctions have independently inhabited
physical witnesses. An inhabited finite model retains
genuinely different stochastic and hydrodynamic regimes, completed transport,
and both child derivations while falsifying the independent joining
derivation; consequently none of those completed child facts can fabricate
the source-sensitive composition.

Einstein realizes the route through osmotic equilibrium, Stokes mobility, and
drift-diffusion flux cancellation. Smoluchowski realizes it through
equipartition, velocity relaxation, a random-flight replacement, Stokes
resistance, and a later diffusion calculation. Each paper constructs a named
model, proves exact semantic retention, and uses that same model in setup,
calculation, establishment, grounding, and transfer theorems.
The adapters unpack the shared thermal setup before running their local
calculations: Einstein recovers dynamic equilibrium and nested diffusion,
while Smoluchowski recovers the large-particle setup and nested diffusion.
Neither adapter satisfies a dependency by ignoring a predecessor proof.

The selected drag datum keeps each paper's convention. Einstein's adapter
uses mobility, whereas Smoluchowski's uses resistance; the framework relates
each selected datum to its paper-local coefficient without identifying the
two conventions. Both adapters now require their relation arguments to equal
the paper-selected description, system, particle, medium, drag datum,
coefficient, spread, time, and regimes before using the physical calculation.

The neutral shared inference does not require osmotic pressure,
equipartition, mobility, resistance, a diffusion coefficient formula, a
Gaussian law, or a numerical prefactor. Separate source-valued countermodels
retain those values and their historical differences without turning them
into universal route assumptions.

## Source-Valued Brownian Boundaries

`PhysicalBrownianSourceReadout` separates Einstein's osmotic/stochastic
derivation from Smoluchowski's collision/persistent-flight/relaxation
derivation. Every pressure, force, density gradient, drag, mobility,
diffusion coefficient, probability, variance, Gaussian density, collision
count, deflection, relaxation time, and coefficient-comparison tolerance is
represented as typed data rather than as an uninterpreted truth flag.

The Einstein branch retains `R = N k_B`, the osmotic pressure and
force-gradient balance, `zeta = 6 pi eta a`, reciprocal mobility, actual
drift/diffusive flux cancellation, and the exact scoped relation
`D zeta = k_B T`. In Einstein's own source route this coefficient is derived
from the original numbered equations (1) and (2) by cancelling an explicitly
nonzero concentration gradient; the coefficient display itself is unnumbered
in the original p. 555 journal scan. A positive-density uniform, force-free
equilibrium satisfies both balance equations with an arbitrary wrong
coefficient, so the nondegeneracy premise is physically indispensable.
Smoluchowski's collision-and-relaxation route does not use this cancellation,
and it is not imposed on the shared framework. Symmetric normalized steps satisfy
`variance = 2 D tau`; the point-source witness retains the Gaussian
normalization and exponential, `meanSquare = 2 D t`, and the positive
root-mean-square readout. Molecular-count extraction remains conditional and
does not prove a unique microscopic ontology.

The Smoluchowski branch gives equal positive/negative collision
probabilities but unequal actual finite counts. Its small-particle witness
retains `delta = (9/32)(m/M)`, `n delta > 1`, and the original
`(8/3) u / sqrt(n)` persistent-flight coefficient. Its separate
large-particle witness retains exponential velocity decay,
`tau zeta = M`, the Stokes resistance, and the effective random-flight
spread. The two historical coefficients may agree within a specified
tolerance while remaining unequal. Slow settling does not resolve
aggregation, and the original paper does not claim completed direct
experimental verification.

Independent mutations falsify erased osmotic pressure, reversed force,
missing `6 pi`, altered flux or diffusion coefficient, biased steps,
incorrect variance, a missing diffusion-equation bridge, erased Gaussian
normalization, changed molecular count, exact collision cancellation, wrong
persistent-flight coefficient, altered relaxation, erased exponential decay,
forced historical coefficient equality, claimed exact liquid approximation,
resolved aggregation, or invented completed verification. Scope overclaims
are independently rejected through `Philosophy/EpistemicStatus`.

Countermodels show that:

- stochastic diffusion does not supply a thermal-drive setup;
- stochastic square-root spreading and its rms relation do not supply a
  thermal-drag mechanistic explanation without the thermal drive;
- a completed thermal-drag route, established output, and ordinary mechanism
  do not supply a source-sensitive mechanism when the paper-local derivation
  relation is false;
- completed stochastic diffusion, thermal transport, and both child source
  explanations in genuinely different stochastic and hydrodynamic regimes do
  not supply their independently realized source-specific joining derivation;
- a thermal setup does not calculate hydrodynamic drag;
- calculated drag does not supply the coefficient relation;
- a drag-controlled coefficient does not supply the spreading relation;
- a spreading relation does not supply the drag/transport calculation;
- implication-valued calculations are vacuous without the established
  diffusion setup;
- those vacuous implication-valued calculations do not exhibit the direct
  nonvacuous thermal-drag proposition;
- technical completion does not supply theory/model/world grounding;
- exact selection without an inhabited thermal-drag setup cannot ground a
  model;
- an inhabited thermal-drag setup can be grounded while child outputs and the
  technical route remain absent;
- theory/model/world grounding does not supply the technical route;
- declared theory/world claims do not reconstruct the missing calculation.

A finite Bool model realizes the direct nonvacuous proposition. Exhaustive
index and relation enums then show that changing any of the eleven selected
physical values or any of the eleven route-used relation families destroys
that direct proposition. The older component audit remains separate: it
changes all seven top-level data components and all four parent relation
families and makes every mutation fail the original context's exact
selected-semantics certificate. The nested framework separately audits each
of its five selected values and seven relations.

The paper-local formula boundaries are also explicit. Einstein's coefficient
witness retains positive `R`, `T`, molecular count, friction, and radius but
sets a diffusion coefficient inconsistent with `RT/N` times the inverse
Stokes factor; his Gaussian witness retains positive spread and the exact
mean-square/rms relation while its density and normalized frequency law fail.
Smoluchowski's persistent-flight witness retains the one-second,
many-collision domain but fails the `8/3` spread prefactor. His large-particle
witness retains positive relaxation, resistance, viscosity, and radius while
failing `6 pi eta a` Stokes resistance. Numerical near agreement is encoded
as an explicit tolerance and remains distinct from equality, and
sub-resolution settling remains distinct from resolving aggregation. These
are source-shaped countermodels, not additional shared assumptions.
