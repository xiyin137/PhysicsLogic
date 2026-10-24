# Lorenz 1963 Formalization Target

## Primary Source

Edward N. Lorenz, *Deterministic Nonperiodic Flow*, Journal of the Atmospheric
Sciences **20** (1963), 130-141.

The archived original journal scan and provenance record are in:

`references/paradigm/classical-mechanics/lorenz-1963/`

## Required Formal Content

`PhysicsLogic/Papers/Lorenz1963.lean` must distinguish:

1. deterministic finite evolution from practical point predictability;
2. central nonperiodic instability from the weaker noncentral conclusion of
   failure of uniform stability;
3. the stable-limiting-trajectory calculation from the logical exclusion of
   quasi-periodicity by nonperiodicity;
4. finite-state-memory eventual periodicity of a bounded digital run from
   nonperiodicity of the represented continuous flow;
5. the forward bounded numerical scheme from the centered-difference
   uniqueness objection;
6. Saltzman's dimensional stream-function/temperature equations (17)-(18),
   Rayleigh's control parameter and critical value (21)-(22), the distinct
   stream-function and temperature Fourier modes (23)-(24), and the selected
   dimensionless parameter and time definitions;
7. the value-level three-mode equations (25)-(27), including
   `b = 4 / (1 + a^2)`, from the near-onset interpretation and unestablished
   strong-convection fidelity;
8. the full Jacobian (29), exact divergence and phase-volume laws (30)-(31)
   and (37), both characteristic polynomials (32)-(33), the conduction onset
   `r = 1`, both nonzero equilibria, and the separate convective instability
   threshold (34);
9. phase-volume contraction from convergence of individual trajectories;
10. the computed irregular transitions and empirical maxima from the
    deliberately idealized partial equation-(35) map and its exact periodic
    cycles;
11. exact analysis of that surrogate map from a mathematical proof that the
    numerically computed physical flow is nonperiodic;
12. conditional atmospheric application from established facts about the
   finite model;
13. the existence of a forecast limitation from identification of its exact
   time horizon.

The source-map coverage layer treats the implication-shaped calculation,
determinism, reliability, qualification, and scope atoms as independent
source-facing contracts. Only the seven substantive result steps apply those
contracts to the exact setup atoms recovered from the checked `ClaimsHold`
premise map. All seven routes have empty computed dependency closures, so
their certificates establish route availability but never provide atoms to
the step proofs. The raw `all_routes_are_semantically_realizable` theorem
constructs every route from the twenty-four setup, calculation, bridge,
qualification, and scope inputs and certifies `routedArgument.routeIds`; the
old exhaustive name is a checked alias of that construction.

## Shared-Framework Test

Lorenz 1963 is the third independent client of
`Framework/FinitePrecisionTrajectoryPredictability.lean`, following Miller
1964 and Portegies Zwart-Boekholt 2014.  It demonstrates that the abstraction
is about deterministic finite-resolution trajectory prediction rather than a
paper-local feature of gravitational many-body systems.

The shared route contains only the finite model, compatible initial states,
the explicit trajectory-determinism realization, selected-time divergence
calculation, and reliability-exclusion bridge. Stability topology, numerical
recurrence, convection truncation, return-map evidence, and atmospheric
extrapolation remain paper-local.

Because Lorenz's `FinitePrecisionTrajectorySetup` is definitionally the same
as the shared nearby-state setup, the divergence calculation and reliability
bridge now consume the supplied shared setup directly rather than a cached
local proof.

The paper also directly exercises `Paradigm/Dynamics.lean`. A named semantic
bridge maps Lorenz's deterministic-equation assertion to uniqueness of the
paper-local trajectory relation. The calculated reference trajectory supplies
existence, so the resulting evolution is nonvacuously unique at the selected
state and time even though finite-resolution point prediction fails.

`lorenz_finite_model_realizes_structural_prediction_failure_explanation`
uses Lorenz's journal p. 133 setup, deterministic-flow realization, separated
trajectories, and reliability criterion to realize the shared typed structural
explanation directly. It does not infer the explanation from the already
packaged predictability-limit endpoint.

`lorenz_central_instability_realizes_source_structural_prediction_failure`
starts earlier in the paper's logic. It derives instability from the central
nonperiodic setup, own-limit bridge, stable-limit calculation, and
nonperiodicity exclusion. The explicit
`CentralInstabilityFiniteResolutionWitnessBridge` then selects a finite-time,
finite-resolution trajectory witness without claiming an exact atmospheric
forecast horizon. The resulting source token is
`centralNonperiodicInstabilityAndFiniteResolutionDivergence`.

The established shared endpoint is exact selected semantics conjoined with
`NonvacuousFinitePrecisionPredictabilityAt`. This direct proposition uses the selected finite
system, both initial states, time, both resolutions, regime, and all eight
relation families. Lorenz's journal p. 133 supplies the physical pattern:
states differing by observationally imperceptible amounts can evolve into
considerably different states, making an acceptable distant instantaneous
prediction impossible despite deterministic flow.

`finite_model_setup_and_determinism_realize_shared_selected_setup` maps
Lorenz's finite hydrodynamic model, observationally indistinguishable states,
and explicit deterministic-flow realization to the complete shared pre-output
boundary. The adapter constructs the output-led endpoint directly from that
setup and the later separated trajectories and prediction-failure output.

The return-map route directly exercises
`Paradigm/ComputationalEvidence.lean`. The finite selected run represents and
executes the reduced convection model, produces the return-map result, passes
the selected finite-segment check, and supports nonperiodic flow in the
numerical regime. The same theorem retains Lorenz's journal p. 140 statement
that this support is not mathematical proof.

The reduction route now stores the physical content that had previously been
hidden behind `threeModeSystemAt`. `ThreeModeEquationsAt` is the journal
p. 135 system
`X' = -σX + σY`, `Y' = -XZ + rX - Y`, and `Z' = XY - bZ`, with
`lorenzBValue = 4 / (1 + a^2)`. The global `threeModeSystemAt` proposition
requires a selected reduced-state witness and those equations at every state
belonging to the selected reduced model in the near-onset regime. The projection theorem
`three_mode_reduction_retains_equations_twenty_five_to_twenty_seven` exposes
the parameter domain and all three equations without importing an ODE
existence theorem.

`LorenzConvectionSourceReadout.EquationsAndFourierTruncationAt` retains the
actual dimensional source equations: vorticity advection, viscous
biharmonic response, and `g alpha d_x theta` buoyancy in equation (17),
together with temperature advection, `(Delta T/H) d_x psi` driving, and
thermal diffusion in equation (18). The same proposition fixes
`Ra = g alpha H^3 Delta T / (nu kappa)`,
`Rc = pi^4 (1+a^2)^3/a^2`, `sigma = nu/kappa`, `r = Ra/Rc`,
`b = 4/(1+a^2)`, and Lorenz's dimensionless time. Equations (23)-(24) retain
the stream-function mode and both temperature modes, including the essential
`-Z sin(2 pi z/H)` vertical-profile distortion. Their three amplitudes are
identified with the selected reduced state. The selected geometry gives
`Rc = 27 pi^4/4`; the code does not silently replace the original Fourier
reduction with names for three unspecified modes.

`LorenzLinearizationSourceReadout.LinearizedSteadyDynamicsAt` contains all
nine Jacobian entries, exact divergence `-(sigma+b+1)`, both characteristic
polynomials, the conduction onset `r = 1`, both convective equilibria, and
`r_instability = sigma(sigma+b+3)/(sigma-b-1)` with its necessary
`sigma > b+1` domain. The selected values derive `r_instability = 470/19`,
which is below `r = 28`, and retain equilibria
`(+/- 6 sqrt 2, +/- 6 sqrt 2, 27)`. The source's exact volume law gives
`V(t+7/10) = exp(-287/30) V(t)`. Its rounded printed decimal is deliberately
not asserted as an exact equality. A checked theorem derives genuine volume
loss from the negative divergence, while a concrete witness simultaneously
has larger final trajectory separation.

The numerical-evidence route separately retains Lorenz's journal p. 136
choices as values: `σ = 10`, `r = 28`, `a^2 = 1/2`, `b = 8/3`,
`Δτ = 0.01`, and a model-member initial point `(X₀,Y₀,Z₀) = (0,1,0)`. They are setup data, not
consequences of the truncation theorem. A concrete value report satisfies
equations (25)-(27) at that initial state while still lacking
strong-convection fidelity.

The evidence adapter is proof-free. The source-specific proposition denying
proof appears only in `toMathematicalCertificationContext`, whose nested
evidence field is exactly `toComputationalEvidenceContext`; no physical-
establishment or atmospheric-transfer relation is added to either context.

The source-facing evidence atom also retains the idealization boundary on
journal pp. 138-140. `printedTentMap` has `F(M)=2M` for `M<1/2`,
`F(M)=2-2M` for `M>1/2`, and no value at `M=1/2` or outside the unit
interval. Lean checks the original fixed point `2/3`, the `2/5,4/5` cycle,
both printed length-three cycles `2/7,4/7,6/7` and `2/9,4/9,8/9`, the
terminating `1/4 -> 1/2 -> undefined` orbit, and the distinct `1/3` and
`2/3` preimages of `2/3`. The two branch slopes are `+2` and `-2`; the
surrogate is not identified with the empirical flow, and its exact periodic
calculations never establish physical nonperiodicity.

The reduced countermodels retain the source's quantitative scope. Finite
irregular evidence has `6000` integration steps, multiple return maxima, and
return-slope magnitude greater than one while a periodic continuum
continuation remains possible. The selected three-mode report satisfies
equations (25)-(27) and keeps three retained modes, a required fourth mode,
and nonzero omitted amplitude, so neither truncation nor equation
satisfaction establishes strong-convection fidelity. Positive initial
observation resolution and larger final separation coexist with zero
atmospheric validation, nonzero transfer residual, and a nondegenerate
forecast-horizon interval. No enum or `Unit` truth table replaces these
value-level non-implications.

Additional independent physical witnesses distinguish an omitted vertical
temperature mode, incorrect buoyancy balance, incorrect critical Rayleigh
value, and omission of the temperature-decay contribution to the Jacobian
trace. They separate phase-volume loss from individual-trajectory
convergence, conduction onset at `r=1` from the convective instability at
`470/19`, a source-correct partial return map from an invented midpoint
continuation or injectivity claim, its correct left branch from an incorrect
reflected branch, and exact surrogate dynamics plus `6000` numerical steps
from a proof of continuum nonperiodicity.

## Acceptance Criteria

- The original paper is archived and checksum-audited.
- Equations (17)-(18), (21)-(35), and (37), the actual Fourier modes,
  `b = 4 / (1 + a^2)`, and the p. 136 selected numerical values are
  inspectable real-valued Lean relations rather than opaque source labels.
- The selected Rayleigh threshold is exactly `27 pi^4/4`; the distinct
  steady-convection threshold is derived as `470/19`, and the selected run
  lies above it.
- All nine Jacobian entries and both characteristic polynomials are retained;
  exact phase-volume contraction does not imply trajectory convergence.
- Equation (35) is partial at its midpoint, has the correct two branches and
  original periodic cycles, and is never equated with the empirical flow.
- Every main route terminates in a substantive Lean theorem.
- Numerical evidence retains Lorenz's explicit "not mathematically proven"
  qualification.
- `finite_return_map_realizes_scoped_computational_evidence_without_proof`
  combines scoped support from the proof-free evidence adapter with absence
  of mathematical certification from the separate certification adapter in
  one checked result.
- Atmospheric finiteness, determinism, nonperiodicity, analogue recurrence,
  and exact forecast horizon remain unestablished.
- The finite model, unlike the atmosphere, realizes a checked
  `UniqueButUnpredictableAt` proposition through an explicit determinism
  bridge and a calculated trajectory witness.
- The checked shared scope-boundary witness retains distinct inputs with
  initial distance `1/10000` within resolution `1/1000`, separated outputs
  at distance `1/5` beyond prediction resolution `1/10`, two identical
  candidate successors and exactly one physical successor, and zero tested
  ensemble realizations. It makes Lorenz's pp. 133 and 140-141 distinction
  explicit: imperceptibly different inputs can defeat detailed forecasts
  despite deterministic flow, while the paper does not establish reliability
  of a selected ensemble statistic.
- The paper-local established route realizes the direct nonvacuous shared
  finite-precision predictability proposition.
- Countermodels separate finite numerical evidence, equation satisfaction from
  strong-convection fidelity, atmospheric applicability, and forecast-horizon
  identification.
- The shared adapter constructs an exact fifteen-component proof-free model,
  proves paper-local semantic retention, and uses that certificate in route
  applicability.
- The shared route consumes `FiniteModelDeterminismRealization`; the
  deterministic classification alone is insufficient, and the established
  shared result exposes nonvacuous `UniqueForwardEvolutionAt` for the selected
  reference state and time.
- The shared divergence and reliability stages apply their paper-local
  calculations to the supplied shared nearby-state setup directly.
- The source-sensitive theorem derives its divergence calculation from the
  checked central-instability theorem and explicit finite-witness bridge; it
  does not accept that calculation, an ordinary explanation, or an established
  shared limit as a premise.
- Its context owns the selected finite hydrodynamic system, the two nearby
  states, time, both resolutions, and finite-model regime; the named model is
  the resulting `selectedModel`.
- Theory/model/world grounding requires the exact selected finite model,
  complete finite-precision nearby-state setup, and explicit trajectory-
  determinism realization. It does not consume the selected-time divergence
  calculation, reliability bridge, separated final states, or established
  prediction limit.
- The paper grounding theorem supplies the selected pre-output setup
  certificate to the generic constructor and does not reconstruct its transfer
  proof locally.
- A checked countermodel has a complete selected finite-resolution setup and
  grounding while state separation, the direct endpoint, and the established
  result are false.
- A named grounded certificate transfers every retained finite-model
  predictability claim to deterministic hydrodynamics and its represented
  flow model.
- Every source-map atom and route has exhaustive semantic coverage.
- Every nontrivial coverage step reconstructs its result from the exact
  checked premise map; source contracts are introduced independently rather
  than pretending to be conclusions of a selected setup.
- The raw all-routes coverage theorem constructs each certificate from
  source-facing inputs and does not assume completed route certificates.
- Source, policy, build, formal-logic, and axiom audits pass.
