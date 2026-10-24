# Hawking Black-Hole Particle-Creation Target

## Primary Source

S. W. Hawking, *Particle Creation by Black Holes*, *Communications in
Mathematical Physics* **43** (1975), 199-220.

The original journal article is archived in:

- `references/paradigm/qft-curved-spacetime/hawking-1975/`

## Formal Scope

`PhysicsLogic/Papers/Hawking1975.lean` must capture:

1. the semiclassical approximation: a classical metric coupled to quantum
   matter, with its curvature-scale validity condition;
2. asymptotic in/out mode definitions for collapse and the Bogoliubov
   particle-number conclusion, including the selected beta row, equation
   (2.10)'s summed squared-norm occupation, positivity, and the future-null-
   infinity particle interpretation; this route must also retain the same
   field state as incoming vacuum but positively occupied and nonvacuum under
   the asymptotic outgoing particle description;
3. a selected backward ray trace with last escaping advanced time, the
   value-level exponential horizon affine-parameter/retarded-time relation
   `lambda = -C exp(-kappa u)`, the value-level logarithmic phase
   `-(omega/kappa)(log(v0-v) - log D - log C)` before the last escape, and
   the traced-mode support cutoff after `v0`; geometric-optics propagation,
   the full complex pre-escape amplitude, Fourier continuation of that same
   trace, and a selected late-time wave packet dominated by high incoming
   frequencies remain explicit paper-local calculation inputs;
4. equation (2.28)'s selected late-packet, high-incoming-frequency
   coefficient ratio
   `|alpha| = exp(pi omega / kappa) |beta|`, equation (2.29)'s
   greybody-weighted Bose occupation
   `F / (exp(2 pi omega / kappa) - 1)`, and thermal temperature
   `surface gravity / (2 pi)`;
5. independence of late-time emission from collapse details;
6. Bose-Einstein, Fermi-Dirac, photon, graviton, neutrino, and massive-field
   extensions at the strength stated in the paper;
7. Kerr-Newman frequency shifts, bosonic superradiance, absence of fermion
   superradiance, and angular-momentum or charge loss;
8. the global rather than locally explosive character of particle creation;
9. the renormalized integrated-flux argument for positive outward energy,
   negative inward horizon energy, and area decrease;
10. the quasi-stationary evaporation route and its breakdown at Planck mass;
11. the thermodynamic interpretation of temperature, area entropy, and the
    generalized second law;
12. the separately qualified disappearance and baryon-to-photon
    speculations.

## Shared Framework Boundary

Hawking's asymptotic collapse calculation is not Parker's time-local particle
definition. Their comparison extracts only the narrow common inference in
`PhysicsLogic/Framework/BogoliubovParticleProduction.lean`: an incoming
vacuum, an in/out mode transformation, a nonzero negative-frequency
mixing datum, representation of a selected number expectation by a selected
occupation, a paper-local occupation-norm calculation, a separate positivity
calculation, a paper-local particle interpretation, and explicit
theory/model/world grounding. Parker's mixing datum is one selected creation
coefficient; Hawking's is the beta row whose squared coefficients are summed
in equation (2.10).

Hawking also directly realizes `Paradigm/ParticleContent.lean`. The adapter
holds the quantum field and incoming vacuum fixed, compares the asymptotic
incoming and outgoing descriptions, and consumes a separate paper-local
emission-to-nonvacuum interpretation bridge. It does not identify the future
observer with consciousness or make the positive-frequency split arbitrary.

The Hawking adapter context owns the six selected indices and all seven
route-used relation families and constructs one named shared model. A checked
`bogoliubov_particle_production_model_retains_paper_semantics` theorem proves
exact equality with that context-owned model. Route
applicability consumes that certified model. Theory/model/world grounding
uses the same exact named model, Hawking's actual equation (2.9) incoming-
vacuum setup, and his explicit grounding bridge; it does not assume the
beta-row calculation, occupation output, established production, or route
applicability. The paper theorem delegates to the generic setup-bounded
grounding constructor rather than rebuilding the transfer proof locally.

The source-anchored
`hawking_collapse_route_exhibits_nonvacuous_shared_particle_production`
adapter projects Hawking's pp. 206-207 route to the shared direct proposition:
equations (2.5)-(2.8) supply the selected in/out expansion, (2.9) supplies the
actual incoming vacuum, and (2.10) supplies the beta-row occupation sum.
Collapse and future-null-infinity particle interpretation remain Hawking-local
premises.

The stronger source-sensitive adapter uses the typed token
`asymptoticModeExpansionVacuumAndBetaRowOccupation`. Its realization relation
requires Hawking's semiclassical result, `CollapseSetup`,
`BogoliubovCalculation`, and `ParticleInterpretation`, and the paper theorem
constructs the complete shared route from those inputs before invoking the
generic source theorem. It consumes no established shared production and no
ordinary explanation. The later `HorizonRayTracingSetup`, late-time wave
packet, thermal, greybody, and evaporation calculations are deliberately
absent; Parker's canonical creation-coefficient token is a different type.

The same equations (2.5)-(2.10) and source-local interpretation now realize
the typed structural explanation of the selected vacuum-to-outgoing-particle
phenomenon. The shared constraint retains Hawking's beta row and occupation-
norm calculation; the distinct phenomenon retains the incoming vacuum,
represented positive outgoing occupation, and emitted-particle conclusion.
Ray tracing, horizon geometry, thermality, greybody factors, and collapse-
detail independence remain outside this explanation.

Hawking 1975 and Bekenstein 1973 independently also realize
`PhysicsLogic/Framework/GeneralizedEntropyBalance.lean`. The shared route
selects a black-hole process with defined exterior and black-hole entropy
changes, requires physical and statistical applicability, imports a
paper-local compensation calculation, and checks generalized entropy
nondecrease. Hawking supplies the compensation through steady thermal
emission and the quarter-area entropy interpretation; Bekenstein instead uses
inaccessible information carried by captured matter. Both adapters retain
the complete route and transfer every shared claim through explicit
theory/world interpretations. Each adapter constructs a named proof-free
model retaining the selected process, both full entropy-change functions, and
all five route-used predicates. Hawking's paper-local context fixes
`generalizedEntropyProcess` and exposes one `selectedModel`; Bekenstein
independently fixes his body-capture process. Each adapter proves exact
equality with its context-owned model before route applicability. Model
membership and world representation additionally require the inhabited
selected process setup. Hawking's grounding theorem delegates to the generic
constructor using that exact pre-output setup, explicit theory/world bridges,
and conditional claim transfers. It assumes no compensation calculation or
inequality, nondecrease, route applicability, or established balance.

The stronger entropy adapter uses the typed source token
`steadyThermalEmissionTemperatureAreaEntropyCompensation`. Its realization
relation begins with raw semiclassical setup and calculation, continues through
collapse setup, Bogoliubov calculation and particle interpretation, then uses
the selected horizon ray trace, late packet, thermal calculation,
thermodynamic setup and interpretation, compensation bridge, and paper-local
conclusion bridge. Checked theorems reconstruct `ThermalResult` and
`ThermodynamicResult`, build the shared route, and realize the source-sensitive
structural explanation. The heuristic pair picture is deliberately absent;
Hawking calls it a picture rather than the mathematical justification.

Horizon ray tracing, wave packets, greybody factors, detailed thermality,
superradiance, renormalized horizon flux, evaporation, and all mechanism-
specific black-hole thermodynamics remain Hawking-local.

Within Hawking's paper-local route graph, the p. 203 thermodynamic
identification branches from `ThermalResult` plus explicit mechanical and
entropy-account premises. It does not consume the later p. 219
`BackreactionResult`; that renormalized-flux result remains the independent
input to quasi-stationary evaporation.

Every dependent route now consumes its upstream result explicitly from a
certified predecessor route. Local setups contain only local physical
premises: collapse data do not carry semiclassical validity, ray-tracing data
do not carry particle creation, thermodynamic premises do not carry thermal
emission, and endpoint premises do not carry evaporation.

The paper-local calculation and interpretation contracts are independent
hypotheses rather than conclusions manufactured by chronology. In particular,
the future-null-infinity particle interpretation, the qualification that the
pair picture is not the mathematical derivation, the thermal-entropy
compensation bridge, and the generalized-entropy conclusion bridge are
explicit source-map atoms. The particle-content interpretation bridge is local
as well: it is an explicit implication from emitted outgoing particles to
outgoing nonvacuum status, not a fact manufactured by the creation route. The
description-relative conclusion still consumes the certified creation result
when that bridge is applied.

Checked source-map guards pin the exact route graph, require every local setup
and source contract to stay free of unearned predecessor claims, require
dependent result steps to name inherited outputs, and require their conclusions
to apply the exact `ClaimsHold` premise map. Coverage reconstructs every
physical result from those selected claims; route certificates establish
dependency availability but are never replayed as hidden output witnesses.

## Logical Cautions

- A stationary final black-hole metric alone gives no particle production;
  the time-dependent collapse route is essential.
- A Bogoliubov expansion alone is insufficient without a nonzero
  beta row, representation of the outgoing number expectation, the
  occupation-norm sum, positivity, and particle interpretation.
- Positive outgoing occupation does not itself establish outgoing nonvacuum
  status; the paper-local interpretation bridge remains an explicit premise.
- The virtual-pair tunnelling picture is explicitly heuristic and is not the
  derivation of the thermal spectrum.
- Late-time universality does not say the finite transient production is
  independent of collapse details.
- An exponential horizon relation alone does not construct the selected
  late-time wave packet or its high-incoming-frequency dominance.
- Thermal occupation includes an absorption or greybody factor.
- The local freely falling observer does not encounter an infinite
  high-frequency particle population.
- Integrated renormalized flux agreement does not uniquely define a local
  stress tensor.
- The quasi-stationary approximation ends near Planck mass; disappearance
  and the cosmological baryon-to-photon account remain qualified.
- The generalized second law requires additional thermodynamic
  interpretation, not thermal emission alone.
- The p. 203 thermodynamic interpretation does not absorb the later
  renormalized-backreaction calculation; backreaction remains explicit where
  evaporation actually uses it.

## Acceptance Criteria

- Every main deductive route terminates in a substantive Lean theorem.
- Every source-map atom has a proposition-valued paper-local interpretation.
- Every route has an exhaustive semantic realization theorem.
- Every result step reconstructs its conclusion from the exact checked
  `ClaimsHold` premise map; predecessor certificates establish availability
  rather than serving as output-witness factories.
- Calculation, interpretation, heuristic-qualification, entropy-compensation,
  and generalized-entropy-conclusion contracts remain premise-free source
  hypotheses instead of being staged as consequences of earlier results.
- Exact route-graph, local-setup, inherited-step, and certified-consumption
  guards fail if a later edit turns a real dependency into chronology or makes
  a local bridge look predecessor-derived.
- Mathematical calculations and imported physical results occur as explicit
  theorem hypotheses.
- The thermal setup retains one selected ray trace, its last escaping
  advanced time, the value-level equations (2.16)-(2.18) formula package, and
  one selected late-time packet before Fourier continuation is used.
- The ray-trace readout is tied to the framework's selected trace, outgoing
  mode, late packet, final black hole, event horizon, frequency, and surface
  gravity. Checked consequences establish positivity of the selected
  logarithm argument, negativity of the affine parameter, and vanishing
  traced support after the last escape; a reduced countermodel retains the
  positive ray domain and post-escape support while falsifying the affine
  relation, so those premises cannot replace the printed formulas.
- The thermal calculation separately retains equations (2.28)-(2.29) as
  value-level high-incoming-frequency coefficient-ratio and
  greybody-weighted Bose occupation formulas, together with the selected
  positive temperature
  `T_H = kappa/(2 pi)`; a reduced thermal witness retains nonnegative
  coefficient norms, physical greybody fraction, and nonnegative occupation
  while falsifying the coefficient ratio and Bose value.
- The remaining local countermodels retain substantive premises: an exact
  exponential trace without a positive-width high-frequency packet; an
  incoming-vacuum zero-beta expansion and stationary metric without collapse
  mixing; a balanced positive/negative-energy pair picture without thermal
  occupation; distinct local stress distributions with the same integrated
  outgoing flux; a large-mass, slow-evolution regime against Planckian
  endpoint curvature; and positive thermal emission against negative
  generalized-entropy change.
- The thermal calculation also exposes one complete selected
  equations-(2.16)-(2.29) bundle, so the downstream thermal result cannot
  discard the ray-trace formulas while retaining only the final Bose factor.
- The grounded Bogoliubov certificate transfers every retained production
  claim while preserving the beta-row data, equation (2.10) occupation, and
  collapse and ray-tracing mechanism. The shared thirteen-component mutation
  audit proves that every changed index or relation family fails the original
  context's exact semantics. A separate finite witness realizes the complete
  route with nonzero mixing and positive occupation, realizes its direct
  nonvacuous result, and direct activity theorems make every retained component
  destroy that completed result when changed.
- The Hawking adapter exposes direct shared particle production only after the
  actual incoming vacuum, beta-row calculation, positive occupation, and
  future-null-infinity interpretation are supplied.
- The same inputs expose the structural Bogoliubov explanation without
  promoting the later collapse mechanism or thermal spectrum into the shared
  component.
- The same raw inputs expose Hawking's source-sensitive asymptotic beta-row
  explanation. A complete common route and ordinary structural explanation
  with a false derivation relation do not recover that provenance, and the
  source theorem cannot depend on ray tracing, thermality, greybody factors,
  or evaporation.
- The collapse route semantically realizes description-relative particle
  content for the same state and checkedly refutes vacuum-status invariance
  across its applicable incoming and outgoing descriptions.
- Bogoliubov grounding requires the actual incoming vacuum but remains
  independent of the completed technical route. Countermodels show that exact
  selection without that vacuum cannot ground, while an inhabited vacuum setup
  can ground with mode mixing and production still false.
- Heuristic, interpretive, approximate, expected, and open claims retain
  their source-level epistemic status.
- The grounded generalized-entropy result transfers every shared balance
  claim, while declared theory/world claims alone do not reconstruct the
  thermal compensation route.
- Hawking's raw semiclassical, mode-mixing, ray-tracing, thermal, and
  thermodynamic premises realize a typed source-sensitive explanation of the
  selected generalized-entropy nondecrease. It cannot be replaced by the
  heuristic pair picture or reconstructed from a completed common endpoint.
- The compensation adapter rebuilds Hawking's local thermodynamic setup from
  shared process, entropy-account, horizon-exchange, and fluctuation facts
  plus the paper-local mechanical-first-law and area-second-law analogies
  before invoking the thermal interpretation; it does not accept and ignore
  the shared setup.
- Hawking's complete thermodynamic route derives
  `NonvacuousGeneralizedEntropyBalanceAt` at the named selected model, so
  process setup, entropy accounts, horizon exchange, fluctuation scope,
  thermal compensation, and nondecrease hold directly rather than only through
  an implication-valued calculation.
- Hawking's named entropy-balance model has a checked exact-semantics
  certificate, its selected process is fixed by the context rather than read
  from a candidate model, and exact selection is consumed by route
  applicability while exact selection plus the inhabited thermodynamic setup
  is consumed by grounding; the latter
  delegates to the generic constructor and remains independent of the
  completed compensation route.
- Countermodels show that exact selection without process setup cannot ground,
  while a complete selected process setup can be grounded with compensation,
  nondecrease, and the technical route still false.
- The shared mutation audit proves that changing the selected process, either
  entropy-change function, or any of the five applicability predicates fails
  the original context's exact semantics.
- The shared component also contains a finite direct witness whose three index
  mutations and five setup-relation mutations each break the realized
  nonvacuous balance itself.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving quantum field theory on curved spacetime;
- constructing null infinity, Fock space, or operator algebras;
- proving geometric optics, Fourier transforms, or greybody coefficients;
- constructing the full complex pre-escape mode amplitude from scalar
  ray-trace arithmetic;
- choosing a unique local renormalized stress tensor;
- proving black-hole evaporation beyond the semiclassical regime;
- endorsing the heuristic pair picture as the Hawking derivation;
- resolving the information problem or Planck-scale endpoint.
