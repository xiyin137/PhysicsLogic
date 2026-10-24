# Evans-Cohen-Morriss 1993

## Primary Source

- D. J. Evans, E. G. D. Cohen, and G. P. Morriss, *Probability of Second
  Law Violations in Shearing Steady States*, Physical Review Letters **71**
  (1993), 2401-2404, DOI `10.1103/PhysRevLett.71.2401`.
- `references/paradigm/statistical-mechanics/evans-cohen-morriss-1993/`
  contains the APS version of record, extracted reading text, provenance,
  and checksums.

The local primary source is the journal PDF; this archive contains no author
TeX. Source anchors use the original journal pagination.

## Target

Parse seven source-ordered routes:

1. select finite trajectory segments and propose a stability-weighted
   natural measure, retaining equation (1)'s normalized inverse-stability
   and exponential positive-Lyapunov-sum formulas while preserving the
   authors' warning that it is not yet well founded;
2. specialize to a thermostatted SLLOD shearing steady state and calculate
   the fixed-shear combined reversal with opposite stress and phase
   contraction, while retaining that the ordinary time reverse keeps the
   stress and reverses the imposed shear;
3. collect segments into opposite-stress windows, derive their probability
   ratio from the actual proposed weights and paired contraction, and retain
   equation (8)'s exponential of the unweighted starred mean of
   `N d <alpha_i>_tau tau` as an additional aggregation claim;
4. sample the WCA fluid, fit the logarithmic ratio, and distinguish indirect
   numerical support for the ratio from proof of the proposed measure;
5. interpret finite negative entropy production as a temporary second-law
   violation, derive its long-time suppression, and formally separate the
   asymptotically recovered ensemble law from a pathwise prohibition on every
   sampled finite segment;
6. retain direct-test difficulty, finite-segment sampling compromise, and
   the expected extension to other statistical systems;
7. combine the routes without promoting a proposal, numerical comparison,
   long-time interpretation, or expectation to an exact theorem of nature.

## Logical Cautions

- The finite-segment natural measure is proposed and explicitly described as
  not well founded, not mathematically established.
- The sampled opposite-stress partner is not the ordinary time reverse:
  ordinary reversal keeps the stress and changes the imposed shear, while
  the paper uses a combined transformation at fixed shear.
- Fixed-shear segment pairing does not by itself assign event
  probabilities.
- Equation (8) depends on the proposed measure, aggregation over
  opposite-stress segment classes, the conditional contraction, and the
  selected thermostatted dynamics.
- Paired weights give a reverse-weighted average of exponentials. This is
  not generally the exponential of the unweighted starred mean printed in
  equation (8). The extra equality is explicit, not silently supplied by
  positive weights or fixed stress. The isoenergetic thermostat fixes
  internal total energy, not the kinetic denominator in equation (7).
- The starred sum in equation (8) is over the selected finite stress class;
  it is not a ratio for one representative segment, and its `N d` coefficient
  and segment duration are not optional decorations.
- The simulation tests the probability-ratio consequence indirectly; it does
  not prove the measure.
- A finite negative-production interval does not refute the asymptotic second
  law.
- Conversely, asymptotic recovery does not license a pathwise law forbidding
  every finite violation; the observed negative-production window is an
  explicit counterexample to that stronger claim.
- Generalization beyond the selected shearing system remains an expectation.

## Lean Semantics

`PhysicsLogic/Papers/EvansCohenMorriss1993.lean` defines paper-local systems,
dynamics, segments, stability data, measures, stresses, production values,
stress windows, probabilities, times, slopes, and simulations. The proposed
measure, ordinary-versus-combined reversal assessment, aggregated
stress-window ratio, numerical fit, entropy interpretation, and scope
assessment are separate proposition-valued routes terminating in checked
theorems.

The value-level layer now keeps two printed formulas local to the paper.
`FiniteSegmentMeasureFormulaReadout` stores a finite segment family,
expanding stability products, positive local Lyapunov sums, duration, and
selected normalized weight. `SourceFormulaAt` retains both sides of equation
(1) and the pointwise inverse-stability/exponential identity, while
`equation_one_denominators_agree` checks that the two finite normalizers agree.
`StressWindowRatioFormulaReadout` stores the nonempty starred stress-selected
class, `N`, `d`, duration, opposite stress values, segment-wise
`<alpha_i>_tau`, and both window probabilities. Its `EquationEightAt` is the
literal starred-average exponential ratio. Representation predicates bind
these readouts to the selected abstract segment, measure, stability data,
windows, stress values, probabilities, production, and time, so renaming a
relation does not manufacture either formula.

`StressWindowWeights` now binds the starred class and fixed-shear reversal
to the same actual segment indices as equation (1). Its physical inputs
retain positive stability products, the inverse-product/exponential identity,
an injective nonempty selected class, odd stress, equal durations, the
Lyapunov contraction identity, and actual event-probability readouts.
The main route derives `NonvacuousStressWindowAggregationAt` from these
inputs. Only the subsequent literal equation-(8) step uses
`PrintedStarredAggregationClaimAt`; the shared aggregation witness does not.

A four-segment weight diagnostic uses `(1/4,1,1/8,1/8)` with paired ratios
2 and 8. Its aggregate ratio is 5, while the printed mean-exponential is 4.
Both selected contractions are positive. A separate constant-contraction
control has pair and aggregate ratio 2 and satisfies the extra claim.
These are finite-weight controls, not SLLOD solutions or complete local
Lyapunov-spectrum realizations. One fidelity boundary preserves all
the weight-level inputs while rejecting the extra aggregation claim.

The actual probabilities realize the pure-Lean weighted-reversal paradigm.
A positive printed exponent alone requires the extra aggregation claim to
give statistical preference. The exact-family logarithmic limit likewise requires that
claim at every positive duration; it is not inferred from one selected
window. Reverse events remain possible, and no microscopic irreversibility
or pathwise entropy law follows.

The refined route also derives a controlled log-ratio estimate directly
from physical weights: `|log(R)-E_bar| <= S`, with `S` the maximum actual
contraction-exponent deviation from the unweighted mean. No extra printed
claim is needed. The diagnostic has `E_bar=log(4)`, `S=log(2)`, and `R=5`;
`S<E_bar` already gives statistical preference. Zero spread gives exact
aggregation, realized by the constant-contraction control. The tenth
fidelity boundary retains the controlled approximation but rejects an exact
central exponential. Both the established result and its coverage atom keep
the error bound.

The approximate-family theorem requires actual durations tending to
infinity, sublinear computed spread, and convergence of the mean exponent
per duration. It retains the growing-duration condition in its result.
These are whole-family inputs, not consequences of fixed total energy or of
one finite selected class. The approximation paradigm predicts the actual
log ratio, not merely a copy of the central estimate.

`EstablishedSegmentMeasureProposal` and `EstablishedProbabilityRatio` retain
the corresponding formula packages. Coverage projects them through
`measure_result_atom_retains_equation_one_formula` and
`ratio_result_atom_retains_equation_eight_formula`; finite countermodels show
that a named natural measure or named finite-time ratio can fail the printed
equations.

The ordinary-versus-combined reversal boundary is also value-level rather
than a pair of truth-value labels. `ReducedFixedShearReversalModel` retains a
nonzero imposed shear and nonzero forward stress together with both partner
values. The finite witness has `(gamma, Pxy) = (1, 1)`: ordinary reversal
gives `(-1, 1)`, preserving stress while reversing the shear, whereas the
combined partner is `(1, -1)`. Lean checks that only the latter realizes the
fixed-shear opposite-stress relation.

Three further non-implications now retain their physical content. A valid
one-segment equation-(1) measure has unit normalized weight while every
candidate has the same nonzero stress, so no fixed-shear opposite-stress
partner exists. A typed two-trajectory production model realizes the
forward/reverse pair, an actual negative-production member, and a
nonnegative ensemble law while refuting the stronger pathwise law. Finally,
`normalizedTwoSegmentMeasure` satisfies both actual equation-(1)
normalizations and assigns the selected segment weight `1 / 2`.
`ReducedSlopeEvidenceModel` retains a separately observed admissible weight
`1 / 3`, zero direct-measure tolerance, and exactly matching predicted and
fitted slopes. Lean proves that agreement with the ratio consequence does
not establish agreement with the individual proposed trajectory weight.
These values are countermodel data, not measurements attributed to the
original paper.

The entropy-interpretation boundary now retains the source's equation (7)
content. `ReducedStressEntropyModel` stores nonzero shear, positive volume
and kinetic denominator, opposite nonzero stresses, and both thermostat
multipliers. The finite witness keeps the stress pair but sets both
multipliers to zero, falsifying `alpha = -Pxy V gamma / sum(p^2/m)` and
therefore the production interpretation. The two grounding non-implications
reuse the substantive shared fluctuation countermodels: a complete route can
lack theory/world representation, while a grounded setup can lack every
downstream fluctuation output.

The source-map coverage layer separates local setup tails from inherited
route outputs. A fixed-shear local setup does not itself assume an established
segment measure; ratio, simulation, and second-law local setups likewise do
not carry their predecessor results. Full setups are reconstructed only inside
checked premise-aware result steps. The indirect numerical-support bridge and
the finite-violation/asymptotic-second-law bridge are explicit source atoms,
not untracked theorem parameters. Every nontrivial result recovers its exact
`ClaimsHold` atoms before applying the paper-local theorem, while dependent
routes consume exact transitive `routeDependencyIds` bundles. The raw
`all_routes_are_semantically_realizable` theorem builds all seven routes
from thirteen source-facing inputs and certifies `routedArgument.routeIds`;
the old exhaustive name is its checked alias.

Together with Gallavotti-Cohen 1995, the paper realizes
`Framework/EntropyProductionFluctuationSymmetry.lean`. The shared model now
retains the paper's proposed natural measure as selected construction data,
and its qualification predicate is exactly the paper's conjectured
applicability claim. Its reversal slot is supplied by the paper-local
fixed-shear combined symmetry, not by the rejected ordinary time reverse.
Only the selected steady dissipative system, paired finite stress windows,
represented event probabilities, qualified leading ratio, finite negative
production, and long-time suppression are shared. The ordinary-versus-
combined reversal distinction, SLLOD equations, local Lyapunov data, WCA
simulation, fitted slopes, and proposed-measure formula and local-stability
construction remain paper-local. In particular, the authors' explicit
classification of a finite negative-production interval as a temporary
second-law violation remains a paper-local interpretation. The shared route
retains only the neutral negative entropy-production window; it does not
export that classification to Gallavotti-Cohen 1995.

The checked `ecm_routes_establish_selected_reversible_temporal_asymmetry`
projection reaches the narrower shared temporal-direction paradigm. Its
preparation is the paper's qualified finite-segment measure and dissipative
steady shear; its reversal is the fixed-shear combined partner, not the
rejected ordinary time reverse. Directional preference remains the separately
qualified long-time suppression and positive-production dominance. No exact
finite-time identity or universal entropy law is added.

The source-anchored adapter also derives
`NonvacuousEntropyProductionFluctuationSymmetryAt`: journal pp. 2401-2403
jointly supply one inhabited selected endpoint containing the proposed
construction, fixed-shear paired stress windows, equation (8) ratio, observed finite
negative-production tail, and asymptotic suppression. This is a direct
model-level conjunction, not a vacuous implication and not an exact
finite-time upgrade of the proposed measure or indirect numerical test.

The adapter separately extracts `SelectedFiniteSegmentFluctuationSetup` from
the established measure, fixed-shear-pair, ratio, and second-law routes. Its
bridge to `SelectedFluctuationSetupAt` retains the conjectural measure
qualification, thermostatted stationary state, fixed-shear combined reversal,
selected opposite-stress windows, conditional production assignments, and
positive mean production. Grounding consumes this complete setup and exact
model retention, but no represented-probability, ratio, negative-production,
or asymptotic output. The shared established result is conversely output-led;
its calculation contracts and applicability route can be reconstructed from
the direct endpoint.

The paper additionally realizes
`Paradigm/FluctuationsAndArrow.lean` through a paper-local two-window
production context. The probability-ratio setup supplies the directed
fixed-shear pairing, while the second-law assessment supplies both the
sampled finite violation and asymptotic ensemble recovery. The generic
paradigm theorem then checks that the pathwise no-violation law fails without
weakening the long-time statement.

The paper's source-shaped weight calculation also realizes a typed structural
explanation of equation (8). The constraint consumes the conjecturally
qualified segment measure, fixed-shear combined reversal, aggregated
represented window probabilities, implication-valued probability-ratio
calculation, and direct scope qualifications, but no ratio output. The
adapter signature contains neither `EstablishedProbabilityRatio` nor
`EstablishedSecondLawAssessment`; the temporary-second-law-violation
interpretation remains local.

The stronger source-sensitive adapter first uses
`probability_ratio_inputs_realize_finite_segment_weight_ratio_source` to
extract a direct `FiniteSegmentWeightRatioSourceSetup` and calculation from
the conjectural probability representation and equation-(8) aggregation. The
typed derivation token is
`finiteSegmentNaturalWeightFixedShearAggregation`. The separate
`ecm_source_inputs_make_shared_qualified_ratio_route_applicable` theorem
constructs the raw shared qualified route, and
`ecm_probability_weight_calculation_realizes_source_structural_ratio_explanation`
combines only those two inputs. It does not consume the numerical comparison,
second-law interpretation, established shared endpoint, or ordinary
explanation.

`SourceMap.lean` records twenty-one atoms in seven routes. `Coverage.lean`
interprets every atom and certifies every route.

## Acceptance

- The original APS paper and extracted text are checksum-audited.
- Actual normalized aggregation, the separate printed claim, the unequal-
  contraction diagnostic, and the constant-contraction control are checked.
- The source atom retains the nonvacuous weighted-event result; the shared
  raw-input witness does not require the extra printed aggregation claim.
- Every claim and substantive inference has a journal-page anchor.
- All seven routes terminate in checked semantic certificates.
- Local setup tails are independent hypotheses; predecessor results enter only
  through checked premise maps and computed dependency bundles.
- The indirect-support and second-law bridges are explicit proposition-valued
  source atoms, and no result step may apply them outside its checked premise
  map.
- The raw all-routes coverage theorem constructs dependency bundles from the
  thirteen source-facing inputs rather than assuming completed certificates.
- Conjectural, calculated, numerical, interpretive, and expected status is
  preserved.
- The ordinary time reverse, its reversed shear rate, and the distinct
  fixed-shear combined partner are explicit proposition-valued inputs.
- The ordinary-reversal countermodel retains nonzero shear and stress, proves
  the combined partner is fixed-shear/opposite-stress, and proves the
  ordinary partner is not.
- The proposed-measure countermodel retains a genuinely normalized
  equation-(1) readout without a fixed-shear opposite-stress candidate; the
  finite-production countermodel retains an actual negative member and the
  ensemble/pathwise separation; the slope countermodel retains a normalized
  two-segment measure, exact fit agreement, admissible direct observation,
  and the failed `1 / 2` versus `1 / 3` segment-weight equality.
- The opposite-stress countermodel retains the nonzero/positive equation-(7)
  domain and falsifies the thermostat relation itself; both grounding
  countermodels reuse the exact shared technical-route/grounding separation.
- Equation (8) consumes aggregated opposite-stress windows and their
  conditional production values rather than silently treating one paired
  segment as the whole probability distribution.
- Equation (1) retains both finite normalized forms and the pointwise
  inverse-stability/exponential identity; equation (8) retains the exact
  starred `N d <alpha_i>_tau tau` average.
- Established measure and ratio atoms project these formula packages, and
  countermodels prevent named predicates from substituting for them.
- The named countermodels retain a nonempty positive-duration segment family,
  positive expanding products and nonnegative Lyapunov sums, plus a
  nonempty stress window with positive `N`, dimension, duration, opposite
  stresses, and both probabilities. The sole-segment weight and starred
  exponential ratio can still fail; no constant proposition substitutes for
  either domain.
- The shared adapter assigns all thirteen context-owned selections, proves
  equality with the resulting unique model, and establishes independent
  theory/model/world grounding.
- The source-sensitive adapter retains the proposed finite-segment weight and
  fixed-shear aggregation as derivational content rather than inferring them
  from the leading ratio.
- The shared adapter extracts a complete source-native setup, bridges it to
  the shared setup for grounding, and derives the direct output-led endpoint
  while retaining the conjectural measure and indirect-test qualifiers.
- The second-law route concludes both the source-local assessment and a
  checked ensemble-versus-pathwise separation through the shared fluctuations
  paradigm; the complete result retains both.
- The source-shaped probability-weight calculation realizes the shared
  structural ratio explanation without an established ratio, second-law
  assessment, or output-led endpoint premise.
- Source, policy, build, formal-logic, and axiom audits pass.
