# Friedmann 1922 Target

## Primary Source

A. Friedmann, *Uber die Krummung des Raumes*, Zeitschrift fur Physik 10
(1922), 377-386, DOI `10.1007/BF01332580`.

The exact original article and searchable text are stored in:

- `references/paradigm/cosmology/friedmann-1922/`

## Actual-History Refinement

Equations (4)-(6) now hold for one actual radius and density history on an
open positive-radius time domain. The original proper-time convention keeps
`c` and `kappa c^2 rho`; the selected real readouts are calibrated to that
history. Nonstationarity requires a nonzero actual derivative somewhere,
while allowing turning points. Selected growth also orders the numerical
time and radius values.

The shared compatibility deduction gives the dust continuity equation.
A constant positive-mass candidate obeying (6), the constraint, and mass
conservation but violating (4) tests the illegitimate turning-point converse.
A genuine static Einstein dust solution tests that field equations do not
force expansion. These are logical controls, not claims that the stalled
candidate is a source solution. Metric reduction, integration, root analysis,
and the selected branch interpretation remain explicit inputs.

## Formal Scope

`PhysicsLogic/Papers/Friedmann1922.lean` must capture:

1. the Einstein field equations with cosmological term;
2. incoherent matter at relative rest;
3. homogeneous spatial curvature with a radius allowed to depend on time;
4. orthogonal time as a calculation simplification without claimed physical
   or philosophical justification;
5. the mixed-equation split between stationary and nonstationary branches;
6. recovery of the Einstein and de Sitter stationary worlds;
7. normalization of the nonstationary time factor;
8. reduction to radius-density equations, the density law, the total-mass
   relation, and a radius-evolution integral, with equations (4)-(6) retained
   as the two derivative equations and
   `(1/c^2)(dR/dt)^2 = (A - R + lambda R^3/(3c^2))/R`, and
   equations (8)-(9) retained as `rho = 3A/(kappa R^3)` and
   `A = kappa M/(6 pi^2)`;
9. positivity of the mass integration parameter derived from positive total
   mass together with equation (9), rather than stored as an independent
   calculation output;
10. the negative, subcritical-positive, and supercritical cosmological-
    parameter root regimes, their root trends, the forbidden radius intervals,
    and the selected increasing time orientation;
11. separate monotone-world and periodic-world assessments: zero-radius and
    upper-turning-radius creation origins, their distinct duration integrals,
    the periodic amplitude, period growth, critical divergence, and
    small-parameter approximation;
12. the two distinct temporal readings of the periodic world: identifying
    same-space events separated by an integer multiple of the world period
    gives finite world-existence time, while unbounded time with coincidence
    only at equal world coordinates gives genuine recurring spatial curvature;
13. placement of the selected radius-time points on one increasing monotone
    solution and its interpretation as homogeneous cosmic expansion;
14. underdetermination of the actual world type and cosmological constant;
15. causal, centrifugal, and electrodynamic considerations as possible future
    guidance rather than established selections;
16. the ten-billion-year period as the qualified output of an explicit
    illustrative parameter choice and period calculation, together with the
    separate author qualification that it is not an empirical determination.

## Shared Framework Boundary

Lemaitre 1927 supplies the independent second realization needed to extract
`Framework/HomogeneousCosmicExpansion.lean`.

The Friedmann adapter maps only:

- homogeneous spatial geometry and uniform matter;
- applicability of the relativistic field equations;
- two ordered radius values representing spatial scale;
- the paper-local radius-evolution reduction;
- one selected nonstationary solution containing both radius-time points and
  increasing between them;
- a source-anchored reconstructed interpretation of increasing homogeneous
  curvature radius as homogeneous cosmic expansion, without attributing later
  expansion-of-space wording to Friedmann. The reconstruction is a callable
  bridge from the selected history and increase, not a free-standing bundled
  expansion conclusion.

The source-facing adapter consumes the original setup, branch-split,
nonstationary-reduction, root-classification, monotone-world, and reconstructed-
interpretation contracts. It executes them in paper order before any terminal
monotone-world or shared expansion result exists. The older compatibility
adapter consumes the established monotone-world assessment. The stationary
matter contrast, density and mass formulas, parameter-conditioned root
regimes, forbidden radii, creation durations, periodic amplitude and critical
behavior, the two temporal readings, the cosmological constant, tentative
physical guidance, and the illustrative period remain paper-local.

The adapter first constructs
`HomogeneousCosmicExpansionRouteApplicableAt` from those source-local
ingredients. It then derives both the output-led established result and
`RouteStructuralHomogeneousExpansionExplanationAt` from that route. The
structural theorem consumes neither the established nor nonvacuous shared
endpoint and does not turn Friedmann's calculation into a causal or unique-
evolution claim.

## Acceptance Criteria

- Every source-map atom has proposition-valued semantics.
- Every named route has a checked semantic realization.
- The source map fixes the exact ten-route predecessor graph: branch splitting
  consumes the variable-radius setup; stationary and nonstationary reductions
  are siblings after that split; root classification consumes the
  nonstationary reduction; monotone and periodic assessments are siblings
  after root classification; the periodic-temporal route consumes the
  periodic assessment; epistemic scope remains independent; and the complete
  result consumes all nine substantive predecessor results.
- The source map also checks the transitive dependency closure and exposes
  only terminal route outputs, except that the nonstationary route also
  exports the checked equations-(4)-(6) formula claim alongside its result:
  setup exports curvature setup, scope exports qualified scope, and every
  other route exports its own result.
- Implication-valued calculation and interpretation contracts are independent
  theorem inputs. No predecessor output is misrepresented as deriving one of
  those contracts; result steps explicitly apply the selected certified inputs
  to the corresponding contract.
- The period illustration is not a premise-free scope fact: the selected
  zero-cosmological-parameter and mass choice is applied to an explicit
  illustrative-period calculation, and the author's independent
  non-measurement qualification is then combined with that estimate before the
  qualified result enters the epistemic scope.
- Coverage is premise-aware: every setup, branch, assessment, scope, and
  complete-synthesis deduction recovers its selected propositions from the
  exact checked `ClaimsHold` map before invoking the paper-local theorem.
  Route certificates establish transitive predecessor availability only.
- The named all-routes theorem starts from the nineteen paper-local physical,
  calculational, interpretive, and epistemic inputs, including the raw
  illustrative-period calculation and independent author qualification, and
  constructs all ten route certificates in source order. Its exhaustive
  compatibility alias accepts no completed route certificate as a hypothesis.
- `assembly_steps_apply_selected_inputs` pins the curvature-setup,
  epistemic-scope, and nine-output complete assembly premise lists.
- Every dependent deduction names the inherited output it actually uses; the
  route graph cannot be satisfied merely by attaching a predecessor to a
  local setup label.
- Field-equation reduction, root analysis, monotone-world calculation,
  periodic-world calculation, and temporal interpretation remain explicit
  theorem inputs.
- The stationary result retains the Einstein/de Sitter matter contrast, and the
  nonstationary result retains equations (4)-(6) as real derivative, density,
  and first-integral equalities on represented curvature-radius points,
  equation (8) as a real density equality, and equation (9) as a real
  mass-parameter equality.
- The equations-(4)-(6) formula is projected only after the checked branch
  split, positive-mass setup, and independent nonstationary calculation are
  recovered; the established reduction consumes that formula claim rather
  than treating a named reduction as sufficient.
- A finite countermodel keeps a named nonstationary reduction true while
  falsifying equation (6)'s displayed first-integral value.
- Positive total mass does not by itself supply positive integration
  parameter: a checked theorem uses equation (9), positive gravitational
  coupling, and `M > 0`, while a finite countermodel blocks the shortcut.
- Root classification retains all three parameter regimes, the root trends,
  both forbidden-radius statements, and the chosen time orientation.
- Monotone and periodic alternatives remain distinct sibling results. The two
  monotone kinds retain distinct creation origins and durations; the periodic
  kind retains its amplitude, period growth, critical divergence, and
  small-parameter approximation.
- Period identification with finite world-existence time and unbounded-time
  genuine curvature periodicity remain conditional sibling readings, not
  interchangeable conclusions or a selected actual temporal topology.
- The ten directional paper-local countermodels are value-bearing. The
  equations-(4)-(5) witness uses `R=1`, `c=kappa=1`, `lambda=0`, `R'=0`,
  `R''=-1/2`, and `rho=3`, while equation (6) fails for `A=2`; positive
  total mass can separately fail `A=kappa M/(6 pi^2)`. The subcritical
  turning-root witness retains `A_root=6/7`, `lambda_root=3/7`, critical
  value `49/81`, roots one and two, and the negative radicand at `R=3/2`.
  Monotone creation radii are zero and two. The finite-existence reading
  identifies same-space events separated by an integer multiple of the
  period; the unbounded-time reading retains exact recurrence. A calculated
  `pi A/c` period selects neither reading, and the original
  `5*10^21`-solar-mass, `10^10`-year illustration does not determine the
  actual world. No proposition-pair or temporal-status truth table replaces
  these Friedmann distinctions.
- Actual-world status is represented by `actualWorldKindAt`; determination is
  defined as existence plus uniqueness rather than stored as an opaque claim.
- The established monotone and periodic assessments realize the neutral
  open-alternatives interface only together with the paper's explicit failure
  of actual-world determination.
- Orthogonality, actual-world, parameter, tentative-guidance, and illustrative-
  period qualifications remain visible in the final result.
- The complete result retains the periodic-temporal interpretation without
  feeding it into the shared homogeneous-expansion adapter.
- The shared expansion model retains all eight selected indices and all nine
  paper-local relation families. The context owns those eight selections;
  changing any index or relation fails its exact-semantics certificate, which
  the route and the selected shared setup consume.
- Its retained finite audit model has distinct ordered times and radii,
  realizes the complete route, and directly proves activity for every selected
  index and relation family independently of whole-model equality. The
  output-led established result and the Friedmann adapter expose
  `NonvacuousHomogeneousCosmicExpansionAt`; the paper adapter constructs the
  complete route directly, and every one-field mutation falsifies the direct
  proposition itself.
- A radius-evolution relation and an increasing radius pair cannot satisfy the
  route unless the paper-local calculation places both points on one
  nonstationary solution.
- The shared adapter must apply the explicit reconstructed interpretation
  bridge to that selected history and increase; it may not satisfy the
  interpretation contract by weakening a prepackaged expansion conclusion.
- The shared grounding theorem consumes exact model retention, the selected
  homogeneous relativistic setup, explicit theory use, world representation,
  and conditional claim transfers without accepting radius evolution, an
  established expansion result, or any route calculation.
- A checked converse model has setup-complete grounding while radius evolution
  and the expansion route are false; a false setup cannot be grounded.
- The shared adapter proves the established result and exhaustive claim
  transfer separately from grounding, and it separately exposes the direct
  nonvacuous shared expansion result.
- The shared adapter exposes a direct applicable-route theorem and derives a
  typed structural explanation without consuming the established or
  nonvacuous shared endpoint. Output occurrence alone is rejected by a
  false-setup countermodel, and the explanation does not imply deterministic
  uniqueness.
- The source-facing explanation theorem executes the split, nonstationary
  reduction, root, and monotone calculations before applying the reconstructed
  interpretation; it consumes neither `EstablishedMonotoneWorldAssessment`
  nor any shared terminal endpoint.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the Einstein equations, integrations, or root classification;
- rewriting the paper in modern FLRW notation;
- asserting that Friedmann selected the real universe;
- treating the period illustration as observation.
