# Einstein 1905 Brownian-Motion Formalization Target

## Primary Source

Albert Einstein, "Über die von der molekularkinetischen Theorie der Wärme
geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen,"
*Annalen der Physik* **322** (1905), 549-560.

The original journal scan is archived at
`references/paradigm/statistical-mechanics/einstein-brownian-1905/`.

## Required Formal Content

The Lean formalization must distinguish:

1. the dilute suspension and semipermeable-wall setup from the
   molecular-statistical calculation assigning suspended particles an osmotic
   pressure;
2. the thermodynamic force-balance equation from the Stokes mobility and
   diffusive-flux calculations, including a nonzero selected concentration
   gradient needed to cancel the common stationary profile;
3. the resulting paper-specific relation between temperature, mobility,
   particle size, viscosity, molecular count, and diffusion coefficient;
   this coefficient is the unnumbered p. 555 display following equations (1)
   and (2), and must be derived from those equations rather than assumed;
4. a mesoscopic time interval that is short observationally but long enough
   for successive displacements to be independent; actual clock readings,
   a selected mesh observation, and normalized history laws must bind those
   claims, and clock ordering alone must not imply independence;
5. nonnegative normalized symmetric step kernels, actual derivatives,
   finite-step convolution, and its exact spatial/temporal residual identity,
   separately from the reduced density satisfying the retained Taylor balance
   and resulting continuum diffusion equation;
6. the p. 558 individual-origin change, actual relative-coordinate laws,
   explicit homogeneous independent-particle transfer, point-source solution,
   and Gaussian displacement distribution; zero initial displacement must not
   mean physical co-location;
7. the Gaussian probabilities of two selected disjoint nonempty displacement
   intervals at positive time, bound to actual relative-coordinate events;
   predictive use remains explicit, and no completeness or ontic-indeterminism
   conclusion is inferred;
8. one-dimensional mean-square displacement linear in time and root-mean-
   square displacement proportional to the square root of time, with the
   actual two-time scaling derived from the printed Gaussian formulas rather
   than imported as a named predicate;
9. algebraic elimination of the diffusion coefficient to derive both the
   section-5 displacement formula and the molecular count in terms of a
   strictly positive-duration ensemble RMS, separately from finite measured
   arithmetic means and their statistical errors;
10. the numerical displacement estimate and proposed microscopic test;
11. the paper's qualified scope: Einstein does not claim that the predicted
    motion has already been identified with Brownian motion, and empirical
    confirmation or failure has conditional consequences rather than being a
    deductive proof of a unique molecular ontology.
12. the selected finite particle count, expected bin counts as integrals of
    actual random counts, and their Gaussian count-density representation,
    without identifying a finite realized histogram with a continuous law.
13. the prospective p. 560 inverse-moment inference method, with distinct
    measured, realized-sample, and ensemble moments; calibration and sampling
    accuracy are explicit conditions for a derived molecular-count interval,
    not consequences of the first-moment identity or an already performed
    experiment.
14. actual stationary increments of those same histories, their joint temporal
    independence, and the derived convolution of displacement laws; matching
    Gaussian one-time laws must not replace a joint process law.
15. finite-step and retained continuum models of the same selected population
    with aligned initial positions, actual density-to-population-measure
    identifications, and conditional observation-error transfer; no numerical
    approximation estimate or equality of later laws is supplied by the paper.
16. an exact finite-step second-moment corollary at the observation mesh, and
    the resulting prospective count inference for finite-step readouts,
    without adding an exact Gaussian finite-step law as an assumption.

## Shared-Framework Test

Smoluchowski 1906 uses a different collision and directional-persistence
calculation. Shared extraction is permitted only for the narrow repeated
structure of a controlled stochastic-step description with paper-local
directional-bias and inter-step-dependence controls, together with logically
separate paper-local calculations establishing spread and diffusive transport.
The shared interface imposes no common order on those calculations.
Einstein's adapter must first prove
`RandomDisplacementDiffusionRouteApplicableAt` from the mesoscopic setup,
transition-law calculation, and point-source calculation. Only the shared
checked theorem may then produce
`EstablishedRandomDisplacementDiffusionAt`, which must retain Einstein's
exact shared setup, point-source spread calculation, and transition-law
diffusive-transport calculation.
The same source-ordered route must directly produce
`RouteStructuralRandomDisplacementExplanationAt`: the controlled mesoscopic
step structure, transition-law calculation, and point-source calculation
necessitate the selected spread and transport phenomenon. This theorem must
delegate from route applicability rather than from the established or
nonvacuous endpoint. It does not promote the Gaussian solution to objective
chance and does not identify Einstein's molecular argument with a universal
microscopic mechanism.
The stronger source-sensitive theorem must use the typed derivation
`symmetricTransitionExpansionAndPointSourceSolution`. Its proposition-valued
realization relation must retain the mesoscopic setup, transition-law
expansion, point-source initial condition, and point-source solution. The
theorem must construct `RouteSourceStructuralRandomDisplacementExplanationAt`
from those inputs and raw applicability, without consuming the established
endpoint or `RouteStructuralRandomDisplacementExplanationAt`.
That established result must additionally yield
`NonvacuousRandomDisplacementDiffusionAt`, with all seven retained relations
holding at Einstein's same selected description, system, displacement law,
observation time, and mesoscopic regime. The adapter theorem must be anchored
to pp. 556-559 and delegate to the generic direct-route theorem.
The proof-free shared model must also retain the exact paper-selected
validity, mesoscopic-step, symmetry, independence, coefficient-dependent
moment, and diffusion-equation predicates. The adapter must prove
`random_displacement_model_retains_paper_selected_data`; these relations may
not remain hidden in an external context around a parameter-only model.
The completed applicable route does not itself derive theory/world grounding.
Einstein's adapter must separately interpret the selected displacement model
as used by molecular-kinetic theory and as representing the selected
suspended-particle process, with explicit claim-transfer and world-soundness
bridges. It must prove `TheoryModelGroundingAt` for those roles. Only that
grounding together with `EstablishedRandomDisplacementDiffusionAt` may derive
`TheoryModelGroundedRandomDisplacementDiffusionAt`. At model level,
`diffusiveTransport` is the transition-law transport conclusion itself, not
the stochastic setup or square-root spreading alone.

That grounding uses exact selected-model semantics through the inhabited
mesoscopic symmetric-independent-step setup on pp. 556-557, plus theory use,
world representation, and conditional claim transfers. It must not consume
the transition-law expansion, point-source solution, spread result, transport
result, or completed diffusion route.

Comparison with Smoluchowski additionally earns the narrower
`ThermalDragBrownianTransport` route. Einstein's shared adapter takes the
established stochastic-diffusion result as an assembly input, retains the
dilute thermal-equilibrium setup, uses the drift-diffusion calculation to
supply Stokes mobility and the thermal-drag coefficient relation, and uses
the point-source result to supply the rms spreading relation. The two shared
calculations are siblings after
setup: Einstein's coefficient-first order must not be imposed on
Smoluchowski, and the adapter must recover dynamic equilibrium and nested
diffusion from the shared setup proof rather than ignore it. The shared
theorem must not identify Einstein's coefficient normalization with
Smoluchowski's. Taking established diffusion at this interface is not a
claim that Einstein derived it before the coefficient route.

The adapter must construct one named thermal-drag model containing the nested
stochastic model, all selected transport data, and all four shared relation
families. It must prove exact semantic retention and use that same model in
applicability, establishment, grounding, exhaustive claim realization, and
transfer. The stochastic context owns Einstein's selected description,
system, displacement law, observation time, and mesoscopic regime. The parent
context owns the selected particle, fluid, mobility, coefficient, spread, and
dilute regime; neither exact model may be reconstructed from candidate data.

The thermal-drag grounding theorem must use exact model selection together
with the inhabited pre-output setup: established nested diffusion,
dilute-regime validity, and dynamic equilibrium. It must not consume the
drift-diffusion or point-source calculation, any child output, route
applicability, or established child transport.

The established Einstein route must also expose
`einstein_routes_exhibit_nonvacuous_shared_thermal_drag_transport`, anchored
to pp. 553-555 and 558-559. It must delegate to the generic shared projection
and certify that the nested stochastic controls, dilute-regime validity,
thermal setup, mobility result, coefficient relation, and rms spread hold
directly at Einstein's selected model, not merely as vacuous implications.
The same completed route must realize
`DirectMechanisticThermalDragExplanationAt`: the suspended particle, thermal
drive, Stokes mobility, coefficient relation, and rms-spread relation realize
the shared component/activity/organization/production semantics. A generic
finite countermodel must still allow stochastic square-root spreading while
denying the thermal drive and hence the mechanistic explanation.

The stronger source-sensitive theorem must start from Einstein's raw paper
inputs rather than from `EstablishedRandomDisplacementDiffusionAt` or
`EstablishedThermalDragBrownianTransportAt`.
`einstein_source_inputs_make_shared_thermal_drag_route_applicable` must use
the dilute setup and osmotic calculation to construct the pressure premise of
`DynamicEquilibriumSetup`, then independently construct nested diffusion from
the mesoscopic setup, transition-law expansion, point-source condition, and
point-source solution. The proposition-valued relation
`einsteinThermalDragDerivationObtains` must retain exactly those inputs under
the typed source
`osmoticPressureStokesFluxBalanceAndGaussianSpread`. Only then may
`osmotic_stokes_balance_realizes_source_mechanistic_thermal_drag_explanation`
derive `DirectSourceMechanisticThermalDragExplanationAt`. This source theorem
must not delegate through the ordinary mechanistic explanation or through an
established transport theorem.

`einstein_source_inputs_realize_source_diffusion_and_thermal_drag_explanations`
retains both source-sensitive stages from the same raw route: the
transition-law/point-source diffusion explanation and the osmotic/Stokes
thermal-drag explanation. The conjunction records that the latter consumes
the former's stochastic provenance without making diffusion alone a drag
mechanism.

The osmotic-pressure derivation, exact coefficient, transition-law Taylor
expansion, Gaussian solution, molecular-count elimination, and numerical
estimate remain paper-local.

The Gaussian frequency law also directly exercises
`Philosophy/Probability.lean`. Einstein's paper-local adapter must represent
the selected system, observation time, and mesoscopic regime as the state of
the prediction; expose the interpretation of the frequency law as a prediction
through a separate bridge; derive positive probabilities for selected
nonempty intervals from the solved Gaussian law; require actual interval
disjointness; and derive `PredictivelyBranchesAt` with measurable history
events and distinct relative-coordinate realizations. Positive density at a
point must not become positive singleton probability. The adapter must not construct a
paper-owned `PossibilityContext` or infer `OnticallyBranchesAt`. A separate
conditional theorem may accept an external possibility context only with both
an explicit complete-state premise and a `SoundFor` bridge from positive
support to physical possibility. A finite countermodel must
show that a Gaussian label and positive density on a singleton outcome type do
not themselves establish branching, while the foundational countermodel must
remain visible as the reason predictive branching alone does not establish
ontic branching.

## Acceptance

- Every route terminates in a substantive Lean theorem.
- Every external thermodynamic, hydrodynamic, probabilistic, differential-
  equation, and numerical calculation is an explicit proposition-valued
  theorem hypothesis.
- Function-shaped osmotic, drift-diffusion, transition-law, point-source,
  and numerical experimental calculations remain independent
  source-map hypotheses; physical outputs consume the selected setup and
  supplied calculation only where Einstein applies them.
- The positive-interval calculation consumes the Gaussian spread and the
  positive-time interval selection. Neither raw route constructor accepts
  that derived result as an additional independent hypothesis.
- The frequency-law-to-prediction interpretation remains a separate
  independent bridge, and predictive branching consumes the Gaussian result,
  disjoint-interval selection, interpretation bridge, and derived interval
  probabilities together.
- The source map anchors claims and inference steps to the original pages.
- The p. 555 coefficient is never misidentified as an original equation (8):
  its checked source step consumes exactly the numbered equations (1) and
  (2) plus a nonzero concentration-gradient premise, while a uniform
  force-free suspension refutes coefficient determination without that
  premise.
- The p. 559 square-root claim is a checked two-time identity: quadrupling a
  positive observation time doubles, rather than quadruples, the rms
  displacement. A physically positive ballistic readout can agree with the
  diffusion formula at one observation time while failing that identity.
- The pp. 559-560 section-5 displacement and molecular-count formulas are proved
  from the unnumbered diffusion coefficient and the original Gaussian
  formulas. The experimental calculation assumes neither formula; it
  retains only the separate numerical-estimate and observation obligations.
  A zero-duration readout satisfies the coefficient and displacement
  equations but does not determine the molecular count.
- Coverage interprets every atom and semantically certifies every route.
- Route certificates establish predecessor availability only; every
  premise-bearing result is reconstructed from its checked source-map premise
  list before the paper-local theorem is applied.
- All routes use one dependency-aware certification boundary; the osmotic and
  transition-law roots explicitly certify empty dependency lists rather than
  taking a separate legacy shortcut.
- The named all-routes theorem starts from thirteen raw setup, calculation,
  interpretation, and scope inputs and constructs all seven route
  certificates in source order. Its exhaustive corollary accepts no completed
  route certificate.
- The p. 558 Gaussian-frequency route terminates in a checked
  `PredictivelyBranchesAt` theorem and actual measurable-event probabilities.
  It derives positive interval probabilities from the Gaussian law, actual
  relative-coordinate realization, positive observation duration, and selected
  disjoint nonempty bins. Frequency-to-prediction interpretation remains a
  separate premise.
- The predictive route records interval positivity as an imported mathematical
  consequence of the Gaussian law and interval selection, not an independent
  deferred calculation. The frequency-to-prediction step remains interpretive.
- The final qualified route depends on the p. 558 predictive route.
- Predictive branching does not establish probability-support soundness,
  coverage of physical possibilities, exactness, or ontic branching.
- No Einstein theorem promotes the frequency law to ontic branching without
  explicit complete-state and `SoundFor` premises.
- Countermodels block predictive weight without the frequency-interpretation
  bridge, branching from a singleton displacement type, ontic branching from
  an unsound predictive description, and ontic classification relative to an
  incomplete state.
- The shared adapter exposes route applicability separately from the
  established diffusion result.
- The source-ordered route directly realizes the shared structural
  explanation without using the established or nonvacuous endpoint, and no
  Gaussianity or ontic-randomness conclusion enters that projection.
- The established shared result is output-led: it retains exact selected
  semantics and all inhabited setup/output relations, while checked theorems
  reconstruct both paper-local calculation implications and the complete
  Einstein route.
- The shared stochastic model has a checked selected-data certificate for all
  five context-owned selections and all retained validity, control, spread,
  and transport relations.
- The paper proves a separate molecular-kinetic-theory/selected-process
  grounding theorem before constructing the grounded result.
- `einstein_diffusion_model_inputs_establish_theory_model_grounding` delegates
  to the route-independent shared constructor using Einstein's inhabited
  mesoscopic symmetric-step setup and interpretation bridges, without
  assuming either shared calculation.
- A completed diffusion route without that interpretation is not grounded,
  and declared theory/world claims do not reconstruct the route.
- The grounded result retains the complete route and does not identify
  square-root spreading alone with Brownian motion.
- The grounded diffusion adapter transfers exact selected-model data, linear
  mean-square growth, root-time rms spread, and diffusive transport to
  molecular kinetic theory and the selected suspended-particle process.
- The thermal-drag adapter retains the established stochastic-diffusion
  premise and separately exposes the drag/transport and spread calculations.
- Its named thermal-drag model composes the child and parent context-owned
  selections and has a checked exact-semantics certificate for all eleven
  top-level components.
- Its four parent relation families consume the exact paper-selected
  description, system, particle, fluid, mobility, coefficient, spread, time,
  and stochastic and dilute regimes rather than ignoring their arguments.
- The output-led established thermal-drag result is exact selected semantics
  together with `NonvacuousThermalDragBrownianTransportAt`; checked
  eliminators reconstruct Einstein's complete route.
- `einstein_thermal_drag_model_inputs_establish_grounding` delegates to the
  shared setup-bounded grounding constructor and consumes the established
  nested diffusion, dilute validity, and dynamic equilibrium but no child
  calculation or output.
- Its grounded thermal-drag result exposes a named theory/world transfer
  certificate for all nine retained claims.
- Einstein's completed thermal-drag route realizes the shared mechanistic
  explanation without turning stochastic spreading alone into a thermal
  mechanism or an ontic-randomness conclusion.
- Einstein's raw osmotic, equilibrium, drift, transition-law, and point-source
  premises realize the typed source-sensitive mechanism without accepting an
  established diffusion or thermal-drag endpoint as an input.
- The independent composed joining source additionally retains the displayed
  transition-law and Gaussian formulas, thermodynamic force balance,
  drift-diffusion flux balance, and exact molecular-count-dependent
  inverse-Stokes coefficient. The source-sensitive composed endpoint exposes
  the diffusion derivation, thermal mechanism derivation, and joining
  derivation separately while retaining the mesoscopic and dilute regimes.
- A completed common route and ordinary mechanism do not reconstruct
  Einstein's source derivation when its independent realization relation is
  false.
- The thermal-drag result does not assert a universal numerical coefficient.
- No theorem identifies square-root spreading alone with Brownian motion.
- No theorem treats agreement with the prediction as proof of a unique
  microscopic mechanism.
- Countermodels retain positive `R`, `T`, molecular count, friction, and
  radius while falsifying the inverse-Stokes coefficient; normalized and
  independent but biased two-step probabilities; the transition convolution,
  second moment, and positive coefficient while falsifying the diffusion PDE;
  positive rms spread while falsifying the Gaussian density/frequency law;
  positive density without predictive use; and a resolvable displacement with
  multiple compatible mechanisms. No enum or `Unit` truth table replaces
  these value-level non-implications.
- The certified Gaussian route must retain actual probability normalization,
  square integrability, positive dispersion, and computed second moment and
  RMS. The assigned scalar readouts must equal those integrated observables,
  and particle density must equal particle count times normalized frequency.
- Positive Gaussian density at a coordinate does not imply positive
  probability of that singleton. The zero-time point source is a Dirac
  measure, not the positive-time density formula evaluated at zero.
- A single observation law does not determine the joint increment law or
  later spreading. The independent consumer tests this with actual Gaussian
  measures, without promoting the test to a heat-equation derivation.
- The actual finite-step density is distinct from the retained continuum
  density and from the relative-displacement count density. Positive-time
  differentiability binds every retained PDE derivative to the actual
  function. The transition input supplies the reduced Taylor balance, not
  the final PDE package, which is derived by symmetry and integration.
- The exact finite-step defect is the difference of the integrated spatial
  remainder and temporal remainder divided by the positive step duration.
  Extra bounds give a nonempty controlled comparison of instantaneous rates
  through the shared approximation paradigm. They are not source-asserted
  numerical bounds or bounds on entire density evolutions.
- A smooth positive local density with periodic within-step interpolation
  and a normalized Gaussian step kernel obeys exact finite-step balance but
  not the exact diffusion PDE. An arbitrarily small positive rate error is
  still not exact equality. This is an inference countermodel, not a finite
  population point-source solution.
- Every particle's initial relative law is Dirac at zero, invariant under
  independent constant shifts of its laboratory origin. Its positive-time
  displacement law is bound to the solved Gaussian law through an explicit
  law-density identification, not an assertion about an empirical histogram.
- The particle count equals the cardinality of the selected nonempty finite
  population. The relative count-density measure gives actual expected bin
  counts, and expectation is the integral of the realized random count. A
  normalized independent two-particle probe has expected count one but an
  empty bin in a history of probability one quarter.
- The PDE solution, homogeneous particle-level transfer, and statistical
  density identification remain explicit inputs. No rigorous diffusion limit
  for arbitrary finite-step kernels is claimed.
- Finite sample means are actual sums of relative-coordinate squares divided
  by the nonempty selected population. Equal one-particle Gaussian laws give
  the ensemble expectation; independence is not needed for this linearity
  result, and no finite sample is identified with that expectation.
- A readout contains measured displacements and a history. Instrument error
  compares the measured mean square with that history's sample mean; sampling
  error compares the sample mean with the ensemble mean. Both tolerances are
  nonnegative and their sum must be smaller than the measured mean before
  reciprocal bounds are inferred.
- The source's proposed recovery is a derived conditional method, not a free
  framework predicate or a calculation output. Its exactness requires the
  measured mean square to equal the ensemble value. The paper supplies no
  finite-sample confidence level, numerical sampling-error bound, or completed
  experimental record; the formalization must not invent one.
- Normalized Gaussian countermodels retain positive-probability families of
  noiseless inaccurate records and of valid but nonexact inference intervals.
  They are fixed-time sampling probes, not continuous Brownian constructions.
- No `sorry`, `admit`, or custom axiom occurs.
- Selected mesoscopic and observation time roles are evaluated by the same
  clock map. A positive decorrelation floor, separation ratio below one, and
  observation step count constrain the chosen mesh. Their numerical values
  are formal parameters, not values attributed to the source; independence
  of actual increments remains a separate hypothesis.
- Temporal joint independence and the stationary step kernel derive actual
  displacement-law convolution. Each increment must be computed from the
  same trajectory and history measure used by the displacement observation.
- The finite and retained models use the same nonempty selected particle set
  and fixed initial positions. Their initial population measures agree and
  their total population mass is conserved, without identifying later laws.
  Finite density identifications apply on the positive observation mesh;
  retained continuum identifications apply at positive times.
- Integrability of both densities and an explicit L1 error bound imply an
  interval for their actual expected bin counts at the selected observation.
  A positive retained Gaussian bin gives a positive finite-model event only
  under a smaller actual law-bin error. Existence of such a tolerance does not
  establish that the models satisfy it.
- Lean's totalized integral of a nonintegrable constant difference may return
  zero while local bin counts differ; this must not count as an L1 estimate.
  This infinite homogeneous-density probe is not a finite-population model.
- Independent centered stationary increments give the exact source-defined
  diffusive second moment at mesh times. The certified transition route
  derives the selected finite-sample ensemble moment, and the molecular-count
  route retains actual finite-step readout inference from that predecessor.
  This corollary does not assert an exact Gaussian finite-step law, prove a
  continuum limit, or supply instrument or sampling accuracy.
