# Regge-Wheeler 1957

## Primary Source

- Tullio Regge and John A. Wheeler, *Stability of a Schwarzschild
  Singularity*, Physical Review **108** (1957), 1063-1069,
  DOI `10.1103/PhysRev.108.1063`.
- `references/paradigm/general-relativity/regge-wheeler-1957/` contains the
  original APS paper, extracted reading text, provenance, and checksums.
- PDF SHA-256:
  `ebb1642df454537e985051d9df0ea3ebd9260b9d5ab1c47b661b303273d78bc4`.

No author TeX is available. Source anchors use the original journal pages.

## Target

Parse eight source-ordered routes:

1. select the Schwarzschild vacuum and first-order perturbation problem;
2. decompose tensor harmonics into odd and even parity in canonical gauge;
3. reduce the odd radial equations to the Regge-Wheeler master equation;
4. exclude growing odd modes through the paper's inner/outer boundary test;
5. extend the constrained boundary argument to the even sector;
6. separate static externally sourced deformations;
7. retain the asserted mode completeness and first-order stability scope;
8. combine the routes without promoting linear mode stability to nonlinear
   stability.

## Logical Cautions

- The paper uses a first-order perturbative problem and a JWKB argument.
- Its inner boundary treatment predates Kruskal coordinates and is retained as
  the paper's own wormhole-matching route.
- The even-sector argument is not an effective-potential reduction.
- Static deformations are interpretations of external sources, not growing
  dynamical modes.
- The conclusion is historical linear mode stability, not a modern nonlinear
  stability theorem.

## Lean Semantics

`PhysicsLogic/Papers/ReggeWheeler1957.lean` defines seven substantive routes
and their synthesis. It independently realizes the odd route of
`Framework/SchwarzschildMasterEquationReduction.lean` and the
wormhole-boundary route of
`Framework/SchwarzschildLinearModeStability.lean`.

The paper-local route interfaces now expose the actual dependency graph.
Parity decomposition consumes the certified linear problem; the odd master
equation consumes certified parity decomposition; odd stability consumes the
certified master reduction; even stability consumes both parity and odd
stability; and the static sector consumes parity independently of the
dynamical stability branch. The scoped conclusion is the explicit rejoining
point for odd stability, even stability, and the static interpretation.
`Coverage.lean` recovers each inherited proposition from its route
certificate instead of accepting a duplicate established result as a free
theorem parameter.

All seven established-stage families are now output-led. Each calculation
contract remains an independent theorem premise and source-map claim, but the
established proposition stores only its selected predecessor/setup data and a
named direct physical result. The master-equation adapter consumes only
`EstablishedOddMasterReduction` and recovers the linear and parity stages from
it. The stability adapter consumes only
`EstablishedScopedStabilityConclusion` and recovers every earlier branch from
that terminal certificate.

The master-equation adapter retains odd parity, the odd radial system, master
variable, effective potential, equation, and reduction regime directly. It
does not add an `oddReggeWheeler` label duplicating those physical data. The
separate stability adapter selects the wormhole-throat boundary object itself;
the setup criterion and growing-mode boundary calculation both consume it, so
no duplicate route label is needed.

The paper-local odd route now also retains the printed value-level content of
journal p. 1066, equations (23)-(25) and (26b). The framework carries the
selected Schwarzschild mass, angular momentum number, frequency, `h_1(r)`,
`Q(r)`, second tortoise derivative, tortoise radial derivative, metric
functions, and effective wave number. The proposition
`PrintedOddMasterEquationsTwentyThreeThroughTwentySixB` states the
`Q = (1 - 2m*/r) h_1/r` transformation, the second-order tortoise-coordinate
equation, the tortoise differential factor, the `k_eff^2` formula, and
`exp(nu) = exp(-lambda) = 1 - 2m*/r` throughout the selected exterior
domain. These are imported physical/mathematical values, not a claim that
Lean differentiates or solves the radial ODE. A separate source-map step
extracts this formula from the exact parity/setup/calculation inputs, and the
established odd reduction must consume that checked formula claim.

The odd reduction also derives
`NonvacuousSchwarzschildMasterEquationReductionAt`: the selected linear
setup, coupled radial equations, master-variable transformation, tortoise
coordinate, effective potential, homogeneous equation, and explicit
no-stability scope all hold together at one model. This blocks vacuous
calculation contracts without importing the later boundary argument.
The shared established result is now definitionally output-led: exact selected
semantics is paired with this direct nonvacuous reduction, and route
applicability is recovered afterward. Theory/world grounding is independently
limited to the certified parity decomposition and valid odd-master setup; it
does not assume the radial system, master variable, potential, or equation.

The same established odd reduction now realizes the typed derivational-
reduction interface in `Paradigm/ReductionAndEmergence`. The selected
Schwarzschild perturbation, odd sector, gauge, and coupled radial equations
form the microdescription; the master variable and tortoise coordinate form
the macrodescription; the Regge-Wheeler potential and homogeneous equation
form the reduced behavior. The theorem explicitly retains that the reduction
does not itself supply stability, and it consumes none of the later boundary
mode-exclusion route.

The independent source-input route is stronger about derivational order.
`regge_wheeler_source_inputs_make_shared_master_equation_route_applicable`
applies `OddMasterCalculation` to the established parity decomposition and
valid odd-master setup, then projects the radial system, master variable,
tortoise coordinate, potential, and equation. Its boundary-behavior output
remains paper-local. The corresponding direct theorem realizes derivational
reduction without assuming `EstablishedOddMasterReduction` or either shared
endpoint.

The raw odd route now also realizes the framework's structural-explanation
interface. `regge_wheeler_source_inputs_realize_structural_master_equation_explanation`
uses the same pre-output inputs to show that the selected coupled radial
system, master transformation, potential calculation, and homogeneous scope
necessitate the selected scoped master-equation phenomenon. The stronger
`regge_wheeler_source_derivation_makes_shared_master_equation_route_applicable`
reconstructs that route from the typed
`tensorHarmonicCanonicalGaugeOddRadialMasterPotential` source rather than from
a completed reduction. Hence
`regge_wheeler_source_inputs_realize_source_structural_master_equation_explanation`
retains the paper-local odd derivation while still explaining only the
homogeneous equation with its explicit no-stability scope.

`original_master_and_wormhole_boundary_realize_source_sensitive_scoped_stability`
then joins this independently derived odd master equation to the separate
wormhole boundary argument without reclassifying it as an adopted prior
result. Its independent master source remains an explicit theorem premise;
the joining derivation separately retains printed equations (23)-(26b), the
real master frequency, imaginary growing-mode test, outer regularity,
wormhole-throat matching, actual boundary incompatibility, oscillatory real
modes, and the explicit absence of a nonlinear stability claim.

The stability adapter additionally derives
`NonvacuousScopedSchwarzschildLinearModeStabilityAt`: journal pp. 1063-1069
jointly supply one inhabited first-order route containing the selected
Schwarzschild perturbation, parity decomposition, wormhole and outer boundary
conditions, growing-mode exclusions, real-frequency behavior, and historical
linear-scope conclusion. The direct conjunction blocks vacuous calculation
contracts without promoting the paper to nonlinear or modern global
stability.
`EstablishedScopedSchwarzschildLinearModeStabilityAt` is now definitionally
output-led: it stores exact selected semantics and this direct scoped result,
while a named theorem reconstructs the complete implication-valued route.
`regge_wheeler_inputs_realize_selected_linear_mode_stability_setup` separately
builds the exact pre-output setup from the established linear problem, parity
result, wormhole boundary setup, and conclusion-scope setup. The grounding
theorem consumes these inputs and no odd/even exclusion, completeness result,
or stability conclusion.

The earlier boundary calculation also realizes a narrower philosophical
projection. `regge_wheeler_mode_exclusion_inputs_make_shared_route_applicable`
uses the established odd and even calculations plus the pre-output setup to
construct `GrowingModeExclusionRouteApplicableAt`; it does not consume the
paper's scoped stability conclusion or completeness assertion.
`regge_wheeler_boundary_route_realizes_structural_growing_mode_exclusion`
therefore formalizes the claim that the selected wormhole and outer-boundary
incompatibility structurally explains the selected odd/even growing-mode
exclusions. Journal pp. 1068-1069 support this result. Arbitrary-data
completeness, decay, nonlinear stability, and modern global stability remain
outside it.

The stronger source-sensitive projection records why that exclusion obtains.
`ReggeWheelerGrowingModeExclusionDerivation.wormholeMismatchAndEvenBoundaryExtension`
is realized only from `EstablishedOddModeStability`,
`EstablishedEvenModeStability`, and the selected conclusion-scope setup. The
theorem
`wormhole_boundary_inputs_realize_source_structural_growing_mode_exclusion`
constructs the complete narrow route from those inputs before invoking the
generic source theorem. It therefore retains the journal pp. 1068-1069
outer-decay/wormhole mismatch and the paper's explicit extension to the even
sector without consuming the established shared stability endpoint, the
ordinary explanation, completeness, decay, or nonlinear stability.

`SourceMap.lean` records twenty-three atoms in eight routes. `Coverage.lean`
interprets every atom and certifies every route.

Eight checked countermodels include a source-shaped false-setup chain in which
all seven implication-valued calculations hold vacuously while neither the
odd master reduction nor the scoped linear-stability result is established,
and a reduced named-master-equation model that fails the printed radial
relations despite retaining a positive exterior, both Schwarzschild lapse
factors, the tortoise derivative, and the nonzero `Q` reconstruction. The
chain now carries the Schwarzschild mass and exterior radius,
perturbation and equation residuals, harmonic and growing-mode counts,
boundary weights, static interpretation, and conclusion residual explicitly.
Separate finite witnesses keep a selected small perturbation while its
linearized residual is nonzero, keep the odd growing-mode count zero while the
even count is nonzero, and keep all linear growing modes absent while a
nonlinear deviation exceeds its bound. The two grounding non-implications
reuse the shared linear-mode-stability countermodels rather than paper-local
truth tokens.

## Acceptance

- Original APS paper and extracted text are checksum-audited.
- Every claim and substantive inference has a journal-page anchor.
- Every route terminates in a checked semantic certificate.
- Downstream setup steps are local; predecessor physics enters through
  calculation and result steps instead of being hidden in setup aliases.
- The source map checks the linear-to-parity-to-master-to-odd chain, the even
  and static forks, the scoped rejoining point, and complete synthesis through
  certified predecessor outputs.
- Approximation, interpretation, and linear-scope qualifiers are retained.
- No established stage stores a calculation contract as proof payload, and
  both shared adapters accept only their terminal paper result.
- Both shared adapters assign every context-owned selected value, prove exact
  equality with the resulting unique shared model, and establish independent
  grounding.
- The master-equation adapter derives the direct nonvacuous reduction endpoint,
  and changing any of its thirteen selected indices or thirteen relation
  families falsifies that endpoint.
- The odd master reduction independently realizes direct derivational
  reduction without importing the paper's stability conclusion.
- The source-sensitive adapter separately requires the typed harmonic,
  canonical-gauge, odd-radial, master-variable, and potential derivation; a
  common master-equation endpoint cannot reconstruct that provenance.
- The odd route retains equations (23)-(25) and (26b) as a quantified
  value-level proposition over exterior radii; a named master equation cannot
  supply the `Q` transformation, tortoise equation, effective wave number, or
  Schwarzschild metric-factor equalities.
- The raw odd source route separately earns ordinary and source-sensitive
  structural explanations of the scoped homogeneous master equation; neither
  theorem consumes the completed odd result, the shared endpoint, or the
  later boundary-stability argument.
- A setup-positive countermodel admits theory/world grounding while refuting
  both the master-equation route and the direct established reduction.
- In the stability adapter, changing any one of eleven selected values or
  fifteen retained relation families fails the original Regge-Wheeler
  context's exact semantics; changing only the inner boundary also directly
  breaks the selected setup and boundary calculation.
- The stability adapter derives the direct nonvacuous scoped route from the
  source-local established theorem while retaining the first-order,
  wormhole-boundary, and nonlinear-exclusion qualifiers.
- The stability grounding theorem consumes the named paper-local selected
  setup rather than the scoped stability result; setup-only grounding and
  output-without-setup countermodels enforce both directions.
- The source-local boundary calculation independently realizes the typed
  structural explanation of odd/even growing-mode exclusion without consuming
  completeness or the paper's terminal stability conclusion.
- The source-sensitive boundary theorem additionally exposes the typed
  wormhole-mismatch/even-extension derivation and cannot be reconstructed from
  the common growing-mode exclusions or ordinary explanation alone.
- The twenty-six inhabited Regge-Wheeler boundaries retain value-bearing
  equation, coordinate, wormhole-boundary, parity, constraint, static-source,
  and first-order scope data; no source distinction may regress to a
  truth-value placeholder.
- The shared master/stability-boundary witness retains the printed positive
  odd exterior potential `4 / 27`, nonzero `Q`, and homogeneous residual zero,
  but zero boundary calculations, unresolved outer decay, and one admissible
  growing mode; the pp. 1068-1069 wormhole mismatch is genuinely separate.
- The shared linear-stability-scope witness retains complete non-growing
  odd/even counts and a regular packet while nonlinear deviation one exceeds
  its zero bound, preserving the paper's strictly first-order conclusion.
- The original exterior witness has `M=1`, `r=3`, `l=2`, lapse `1/3`,
  `dr*/dr=3`, potential `V=4/27`, and effective wave number squared `23/27`.
  The reduced printed-equation model explicitly rejects an incorrect tortoise
  derivative even when both lapse factors are correct.
- The original imaginary-frequency solution decays both at infinity and at
  the Schwarzschild radius; its instability exclusion requires failed smooth
  continuation into the other wormhole region. Inner divergence must not be
  substituted for the actual source argument. Ingoing/outgoing amplitudes
  are not forced to agree, but equality remains allowed.
- The even analysis retains three first-order equations plus independent
  algebraic constraint (28), removes spurious solutions, and does not import
  the later Zerilli potential. Equation (29) transports the constraint but
  does not impose its vanishing boundary value. Static odd and even
  solutions use sources from both asymptotic regions, while nonzero nonlinear
  residual prevents a nonlinear-stability claim.
- Source, policy, build, formal-logic, and axiom audits pass.
