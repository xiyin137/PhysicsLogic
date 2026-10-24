# Vishveshwara 1970

## Primary Source

- C. V. Vishveshwara, *Stability of the Schwarzschild Metric*, Physical Review
  D **1** (1970), 2870-2879, DOI `10.1103/PhysRevD.1.2870`.
- `references/paradigm/general-relativity/vishveshwara-1970/` contains the
  original APS paper, extracted reading text, provenance, and checksums.

No author TeX is available. Source anchors use the original journal pages.

## Target

Parse nine source-ordered routes:

1. formulate the first-order problem with Kruskal horizon regularity;
2. exclude growing odd higher modes;
3. remove the nonstationary odd dipole as gauge;
4. exclude growing even modes;
5. construct regular real-frequency wave packets;
6. classify stationary modes, retaining source rotation;
7. interpret complex frequencies as damping and resonances;
8. distinguish mode exclusion from arbitrary-perturbation completeness;
9. combine the routes while retaining the missing even-completeness theorem.

## Logical Cautions

- Corrected radial equations and the odd completeness result are imported.
- Equations (4.6a), (4.7a-c), and (4.8a-b) explicitly give the tortoise
  coordinate, variable `Q`, effective potential, odd wave equation, `h_0`
  reconstruction, and positive-imaginary-frequency specialization on
  pp. 2874-2875. Their derivative values and the derivation from the coupled
  field equations remain imported rather than reconstructed in Lean.
- The even coefficient-positivity proof is deferred to an unpublished thesis.
- Damping, resonance, and causal-scattering claims are interpretations.
- Odd completeness follows a Sturm-Liouville route; no parallel even theorem
  is supplied.
- The author calls the conclusion formal and explicitly withholds a fully
  rigorous arbitrary-perturbation theorem.
- No nonlinear stability claim is made.

## Lean Semantics

`PhysicsLogic/Papers/Vishveshwara1970.lean` keeps Kruskal setup, odd and even
mode calculations, real packets, stationary and complex sectors, and the
completeness audit separate. It independently realizes the Kruskal route of
`Framework/SchwarzschildLinearModeStability.lean`. Its explicit odd variable,
potential, coordinate, and wave equation also provide a third downstream
consumer of `Framework/SchwarzschildMasterEquationReduction.lean`. This does
not count as a third independent derivation: the paper adopts the
Regge-Wheeler machinery and extends it with a new Kruskal boundary analysis.
The cited even radial equation is not forced into the shared Schrodinger-form
adapter.

The pre-boundary odd adapter also derives the direct
NonvacuousSchwarzschildMasterEquationReductionAt endpoint from the explicit
odd variable, tortoise coordinate, potential, equation, and retained
separate-boundary scope. The endpoint deliberately stops before the Kruskal
growing-mode calculation.
The paper-local setup now retains these source equations as
`PrintedOddMasterEquationsFourSixAThroughFourEightBAt`: positive
Schwarzschild mass, `l > 1`, the printed tortoise logarithm, the selected
`Q = (h_1/r)(1-2m/r)` and `V_eff` formulas, the second-order wave
equation, the `h_0` derivative reconstruction, and the `k = i alpha`
specialization with positive `alpha`. The derivative readouts are explicit
imported mathematics, so the proposition does not pretend to solve the
radial ODE.
Unlike the Regge-Wheeler and Zerilli adapters, this master-equation bridge is
currently output-led: it starts from the completed pre-boundary odd output
rather than reconstructing the coupled-equation-to-master-equation route from
raw source inputs. It therefore remains a downstream reuse test and does not
claim the framework's raw-route structural explanation of the master equation.
The shared established result is assembled directly from this endpoint and
exact selected semantics. Its grounding theorem uses only the Kruskal
linear-problem setup and validity of the odd higher-mode regime; the imported
corrected radial equations, master variable, tortoise coordinate, potential,
and wave equation enter only the technical result.

The stronger source-sensitive stability composition now makes this historical
distinction explicit. `vishveshwaraAdoptedOddMasterSourceObtains` retains the
adopted Regge-Wheeler tensor modes, corrected radial equations, printed odd
equations (4.6a)-(4.8b), and the separate-boundary requirement, while
`vishveshwaraIndependentOddMasterDerivationObtains` is false. Thus
`adopted_master_and_kruskal_boundary_realize_source_sensitive_scoped_stability`
cannot reclassify the borrowed master equation as an independent derivation.
Its third joining source retains Kruskal horizon regularity, the outer-decay
and divergent-horizon calculation, odd-dipole gauge removal, even boundary
divergence, the absent even-completeness theorem, the missing rigorous
arbitrary-perturbation proof, and the explicit nonlinear-stability disclaimer.

## Original Master Mode, Horizon Branch, Dipole, And Resonance

An inhabited nonzero odd master mode satisfies every printed equation
simultaneously: `m=1`, `r=3`, `l=2`, `alpha=1`, `k=i`, `Q=1`,
`h_1=9`, `h_0=1`, `V_eff=4/27`, and `Q''=31/27`. Its tortoise value is
`r*=3+2 log(1/2)`. The certified odd-higher route supplies the same entire
selected equation package at every exterior radius through
`odd_higher_stability_retains_complete_selected_printed_master_equations`.

The independently inhabited horizon branch has outer amplitude
`Q_outer=exp(-2)<1` and inner amplitude `Q_horizon=exp(2)>1`; its regular
background has magnitude `1`, while the transformed perturbation exceeds its
unit regularity bound. The nonstationary `l=1` dipole has a nonzero removable
gauge amplitude and zero physical mode, while the separate zero-frequency
rotational dipole has physical amplitude `1`.

The damped resonance has `k=2-i`, initial amplitude `1`, later amplitude
`exp(-1)`, nonzero outgoing-infinity and ingoing-horizon amplitudes, one
lower-half-plane pole, and no upper-half-plane pole. One analyzed odd mode
exhausts the one-mode odd family, but one analyzed even mode does not exhaust
the two-mode even family; nonlinear deviation `2` exceeds its allowed bound
`1`. **Twenty-five inhabited Vishveshwara Schwarzschild-stability
boundaries** independently separate these equations, physical branch choices,
gauge/rotation distinction, radiation boundary conditions, incomplete even
expansion, and explicit absence of nonlinear control.

The Kruskal stability adapter also derives
`NonvacuousScopedSchwarzschildLinearModeStabilityAt`: journal pp. 2870-2879
jointly supply one inhabited route containing the selected first-order
perturbation, Kruskal horizon criterion, odd/even exclusions, real-frequency
packets, recorded completeness limits, formal linear conclusion, and explicit
nonlinear exclusion. The direct conjunction preserves the missing even
completeness theorem rather than upgrading it to arbitrary-data stability.
The shared established result is exact selected semantics plus this direct
output, and its complete implication-valued route is reconstructed afterward.
`vishveshwara_inputs_realize_selected_linear_mode_stability_setup` builds the
pre-output grounding boundary from the Kruskal problem, odd/even growth setups,
and local completeness-scope setup. It does not consume either parity
exclusion, real-frequency packets, the completeness assessment, or the formal
stability conclusion.

The imaginary-frequency branch now also realizes the narrower shared
structural-explanation route.
`vishveshwara_mode_exclusion_inputs_make_shared_route_applicable` combines the
Kruskal-selected setup, odd higher-mode exclusion, odd dipole gauge removal,
and even-mode exclusion. It does not consume real-frequency packets or the
later completeness assessment.
`vishveshwara_boundary_route_realizes_structural_growing_mode_exclusion`
formalizes only the claim that Kruskal regularity plus the calculated
asymptotic mismatch explains the selected odd/even growing-mode exclusions.
Journal pp. 2874-2879 support this result. The missing even completeness
theorem, fully rigorous arbitrary-data stability, decay, and nonlinear
stability remain outside it.

The stronger source-sensitive projection records the distinct Kruskal route.
`VishveshwaraGrowingModeExclusionDerivation.kruskalRegularityOddDipoleGaugeAndEvenBoundaryDivergence`
is realized only from the established odd-higher calculation, separate odd-
dipole gauge removal, established even calculation, and local completeness-
scope setup. The theorem
`kruskal_boundary_inputs_realize_source_structural_growing_mode_exclusion`
constructs the complete narrow route from those inputs before invoking the
generic source theorem. It retains the pp. 2874-2878 Kruskal divergences and
gauge distinction without consuming real-frequency packets, the p. 2879
completeness assessment, the established shared stability endpoint, or the
ordinary explanation.

`SourceMap.lean` records twenty-six atoms in nine routes. `Coverage.lean`
interprets every atom and certifies every route.
The dependent routes now make the branched argument operational. Odd-higher,
odd-dipole, even, and stationary routes reconstruct the Kruskal problem from
checked premise maps; real-frequency packets reconstruct the odd-higher and
even results; complex frequencies reconstruct the packet result; and the
completeness route reconstructs all six relevant sector results before
retaining the missing even-completeness theorem. The odd Sturm-Liouville
input and the absent-even-theorem gap are separate propositions, so neither
can smuggle in the other. The complete synthesis reconstructs all eight
established outputs rather than accepting fresh copies as hypotheses. Each
setup proposition supplied by a route contains only assumptions local to that
stage.

## Acceptance

- Original APS paper and extracted text are checksum-audited.
- Every claim and substantive inference has a journal-page anchor.
- Dependent routes reconstruct Kruskal, parity-sector, packet, stationary,
  complex-frequency, and completeness results from exact checked `ClaimsHold`
  maps instead of replaying them as setup or synthesis hypotheses.
- Every implication-valued calculation is a premise-free source contract,
  while dependent local setups and established results consume their exact
  checked predecessors.
- `all_routes_are_semantically_realizable` constructs all nine routes from
  seventeen raw paper-local setup, calculation, and completeness inputs.
- Imported, deferred, interpretive, and open statuses remain transitive.
- The shared adapter retains the missing even-completeness theorem exactly.
- The odd master-equation adapter is established from the pre-boundary setup,
  while the growing-mode exclusion still requires the separate Kruskal
  calculation.
- The odd setup and established odd result retain equations (4.6a),
  (4.7a-c), and (4.8a-b) as selected value-level propositions rather than
  relying on a named master-equation predicate.
- A finite countermodel keeps a named odd master-equation route while
  refuting the printed formula bundle: it retains positive mass, exterior
  radius, higher angular mode, and growth rate, the imaginary frequency and
  tortoise coordinate, the odd potential, and both metric-amplitude
  reconstructions, while the growing-mode radial equation fails. A partial
  formula package therefore cannot satisfy the complete source parse.
- The remaining finite countermodels separately retain a bounded Kruskal
  background with an unbounded transformed perturbation, positive odd
  potential with an even growing mode, non-growing analyzed modes with an
  incomplete even expansion, and regular linear packets with a nonlinear
  deviation beyond its bound. Both grounding directions reuse the shared
  linear-mode-stability countermodels rather than paper-local truth tokens.
- The shared master/stability-boundary witness retains a positive odd
  potential and homogeneous master mode but one admissible even growing mode;
  the separate pp. 2875-2878 even-boundary calculation is not inferred from
  odd positivity.
- The shared linear-stability-scope witness retains a complete odd family,
  one non-growing analyzed even mode out of two, and a regular packet with
  amplitude one inside its unit bound, while nonlinear deviation two exceeds
  that bound. This directly preserves the p. 2879 even-completeness gap and
  the distinction between mode exclusion and rigorous arbitrary-data or
  nonlinear stability.
- The odd master-equation adapter derives the direct nonvacuous reduction
  endpoint without importing the later stability route.
- The output-led master-equation bridge is not promoted to the raw-route
  structural-explanation interface; only the separate Kruskal boundary route
  earns structural explanation in this paper.
- The master-equation grounding bridge assumes no imported radial equation or
  master-equation output, and a countermodel separates such grounding from the
  direct reduction.
- The adapter context owns all eleven selected values and constructs one
  `selectedModel`; the horizon boundary itself indexes both the regularity
  criterion and boundary calculation, without a duplicate route label.
  Changing any selected value or any of the fifteen retained relation families
  fails the original context's exact semantics.
- The shared stability adapter derives the direct nonvacuous scoped route
  while retaining the formal, incomplete-completeness, and nonlinear-exclusion
  qualifications.
- The stability grounding bridge requires the named Kruskal-selected setup
  but no mode-exclusion or stability output; directional countermodels separate
  grounded setup from technical completion.
- The Kruskal boundary route independently realizes the typed structural
  explanation of odd/even growing-mode exclusion while preserving the missing
  even-completeness theorem and the paper's explicitly formal scope.
- The source-sensitive boundary theorem additionally exposes the typed
  Kruskal-divergence/odd-dipole-gauge derivation; the common exclusion
  phenomenon cannot reconstruct that provenance.
- Source, policy, build, formal-logic, and axiom audits pass.
