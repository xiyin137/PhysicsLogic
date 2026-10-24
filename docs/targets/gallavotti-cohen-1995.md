# Gallavotti-Cohen 1995

## Primary Source

- G. Gallavotti and E. G. D. Cohen, *Dynamical Ensembles in Nonequilibrium
  Statistical Mechanics*, Physical Review Letters **74** (1995), 2694-2697,
  DOI `10.1103/PhysRevLett.74.2694`.
- `references/paradigm/statistical-mechanics/gallavotti-cohen-1995/`
  contains the APS version of record, extracted reading text, provenance,
  and checksums.

The local primary source is the journal PDF; this archive contains no author
TeX. Source anchors use the original journal pagination.

## Target

Parse seven source-ordered routes:

1. select the thermostatted shearing fluid and retain dissipation and time
   reversal as distinct dynamical properties, while preserving that positive
   mean contraction rests on numerical evidence rather than a mathematical
   derivation;
2. apply the chaotic hypothesis while recording that hyperbolicity of the
   many-particle fluid is assumed rather than proved;
3. import Anosov/SRB results and construct the Markov-partition weights used
   as the dynamical ensemble, retaining journal Eqs. (2)--(3) as the
   value-level inverse-unstable-expansion product and normalized finite SRB
   average;
4. pair actual time-reversed tile weights, retain the transverse-volume
   factor and the separate true-SRB/finite-weight comparison, and derive
   `P(p) / P(-p) = C(tau,p) exp[p (2N-2) <sigma> tau t0]` with
   positive probabilities and computed correction `C`; require one common
   set of bounds across the observation family for the long-time result;
5. compare the predicted linear odd ratio with the earlier molecular-
   dynamics experiment;
6. retain the leading-long-time status, finite corrections, unproved fluid
   hypothesis, and proposed reversible-fluid extension;
7. combine the routes without turning the chaotic hypothesis or asymptotic
   estimate into an exact finite-time theorem.

## Logical Cautions

- The selected fluid is not proved to be Anosov or uniformly hyperbolic.
- Positive mean phase contraction is retained as numerically supported and
  not mathematically established in the Letter.
- Imported SRB and Markov-partition mathematics applies under the chaotic
  hypothesis; it does not establish that hypothesis for the fluid.
- Time-reversal pairing alone does not calculate the probability ratio.
- The surface-Jacobian/volume correction and the true-SRB/finite-weight
  comparison are distinct inputs. Weak convergence of fixed observables
  does not supply the latter for a time-dependent fluctuation observable.
- The exact-value representative class used in equations (4)-(5) is not an
  arbitrary finite bin. Its center cannot replace every value without a
  separate resolution-error estimate.
- Positive leading exponent does not alone imply finite-time preference.
  Separately positive correction bounds at each time are weaker than one
  positive lower and upper bound valid for the whole family.
- A named leading-ratio predicate does not count as the p. 2696 formula:
  `PrintedLeadingProbabilityRatioFormulaAt` retains the particle
  count, collision time, observation-interval count, normalized p and -p
  values, mean entropy-production rate, probability values, exponential, and
  bounded multiplicative factor.
- The leading reversal/Jacobian ratio calculation does not by itself supply
  finite negative-production admissibility or long-time suppression; the
  finite/long-time bridge is separate.
- The ratio is correct to leading order at long observation time, with an
  `O(1)` bounded correction, not as an exact finite-time identity.
- Agreement with the earlier simulation does not prove hyperbolicity.
- The extension to reversible fluid dynamics is proposed and untested.

## Lean Semantics

`PhysicsLogic/Papers/GallavottiCohen1995.lean` defines paper-local fluids,
dynamics, phase space, attractors, manifolds, partitions, tiles, SRB weights,
production values, probabilities, times, correction bounds, and comparison
experiments. Each physical assumption, imported mathematical result,
calculation, comparison, and scope qualifier remains an explicit proposition
used by a checked theorem.

The dissipative setup now keeps `MeanContractionPositivityStatus` alongside
the positive-contraction premise. The status records numerical support and
the absence of a mathematical establishment, matching footnote [16] rather
than silently treating property (A) as derived from the SLLOD equations.

The chaotic-hypothesis, SRB, fluctuation-window, and numerical-comparison
setups now contain only branch-local physical inputs. Certified dynamics,
chaotic-hypothesis, SRB, fluctuation, and comparison results are separate
predecessor outputs consumed explicitly by later calculations. The scope
route has no artificial setup wrapper: it directly consumes the certified
chaotic, fluctuation, and numerical results whose limitations it records.

The reversal-ratio calculation now returns
`SelectedWeightCalculationInputsAt` and an explicit formula-to-predicate
bridge, not the completed probability-ratio formula. `FiniteFluctuationWeights`
uses the actual equation-(2) weights, an involutive tile reversal, nonempty
exact-value selection, stable products, initial and final transverse-volume
factors, and separately normalized true SRB probabilities. The selected
fluctuation values are attached to sums of phase contraction on the same
`S^k x_j` iterates. Physical point reversal and both event-probability
readouts are explicit inputs.

The full-volume identity derives each pair ratio as `A_i*exp(E_i)` with
`A_i` the final/initial transverse-volume factor. Its bounds `l,u` and the
comparison `a*w_i/Z <= q_i <= b*w_i/Z` derive actual event-ratio bounds
`(a/b)*l*exp(E)` and `(b/a)*u*exp(E)`. The correction is computed as
`C=R/exp(E)`, not assigned independently. The checked theorem
`selected_weight_inputs_derive_the_printed_probability_ratio` derives
`PrintedLeadingProbabilityRatioFormulaAt` and the nonvacuous probability
result. Downstream adapters must consume this value formula before applying
the interpretation bridge.

The whole-family API retains the same four positive comparison constants
for all positive half-window indices. It derives uniform bounds on `C` and
the vanishing logarithmic remainder divided by the full interval count,
twice the half-window. Neither selected-window inputs nor pointwise bounded
corrections prove this uniform-family premise. Fixed collision time follows
the approximation in footnote [23]; no collision-time fluctuation calculation
is added.

The earlier weighted-reversal refinement introduced four fidelity boundaries.
Two actual finite-weight controls have normalized mean production one:
`E=log(2), R=1/3, C=1/6` separates leading exponent from finite preference;
`E=log(4), R=2, C=1/2` separates angular boundedness from unit correction.
A bin contains a value unequal to its center. A normalized two-event family
has positive corrections `exp(-2*n)` at every time but no uniform positive
lower bound. These are logical weight-level controls, not actual Anosov or
SLLOD systems, and they do not prove or disprove the fluid hypothesis.

The finite-resolution refinement strengthens the bin boundary and adds
four others, bringing the paper's inventory to nineteen. For an actual bin
`[lower,upper]`, reversal gives `[-upper,-lower]`. The original p. 2696
negative interval `[-p,-p+dp]` is preserved, not silently replaced: it is not
generally the reflection of `[p,p+dp]`. A density or boundary comparison
requires an additional argument. The exact-value sums remain separate.

Actual weights derive `|log(R)-p*scale| <= K+|scale|*r`, with
`K=max(|log L|,|log U|)` and `r=max(|lower-p|,|upper-p|)`. The physical
finite-bin adapter retains the same contraction readouts, the reflected
event, both positive event probabilities, and the bound. This is a
conditional corollary formalized by the library, not a quantitative error
estimate stated in the Letter.

A four-tile probability law with unit normalized mean gives ratio `7/3`
for `[2,3]` and its reflection, but `7/2` using `[-2,-1]`; its exact center
`5/2` has zero probability. The shrinking-bin family additionally requires
nonempty support at every time and the same comparison constants. A fixed
width can leave a leading-rate error; a sublinear logarithmic correction
can preserve the leading rate without uniform multiplicative bounds. The
two time-family controls are probability-level tests, not fluid realizations.

The reversal-pair boundary is likewise value-level. The finite
`reversalPairWithoutPrintedRatioModel` has two particles, one collision-time
interval, positive unit fluctuation and mean rate, the correctly reversed
negative fluctuation, positive unit probabilities, and a unit correction
factor within positive unit bounds. It therefore satisfies both the tile-pair
and complete formula-domain predicates. Its probability ratio is still one,
while the printed relation requires `exp(2)`, and Lean checks the
contradiction. Pairing and probability support alone do not perform the
stable/unstable-Jacobian weight calculation.

The leading-versus-exact boundary is also explicit. A finite model with two
particles, one collision-time interval, unit fluctuation and mean rate, and
correction factor two (within positive bounds one and two) realizes the
printed leading relation with ratio `2 exp(2)`, but fails the correction-free
exact finite-time equality `exp(2)`. A separate exact fitted/predicted slope
match retains explicitly reversible dissipative comparison dynamics without
stable, unstable, or transverse hyperbolic directions. The calculated slope
agreement cannot establish the chaotic hypothesis.

The early physical assumptions are now separated by finite models rather
than labels. `dissipativeReversibleWithoutHyperbolicity` has positive mean
contraction, inverse forward/backward maps, an involutive reversal satisfying
the reversal relation, and no stable, unstable, or transverse direction
data. `importedAnosovMarkovApplication` instead has a nonempty refined tile
family over a model with all three hyperbolicity data present; it cannot
upgrade the selected fluid. The positivity witness retains two actual
sampled contraction values `2`, estimate `2`, uncertainty `1`, and a
separately selected invariant mean `-1`. It therefore proves that finite
positive numerical samples do not establish the positive invariant mean
required by footnote [16]. Finally, the printed leading-ratio witness keeps
positive observation time, negative candidate production, and the exact
bounded ratio while its actual negative-tile weight is zero. A formal
negative-probability factor is not an admissible realized trajectory.
All values are countermodel data, not simulation results claimed by the
1995 Letter.

The earlier SRB route now separately retains
`SRBFinitePartitionFormulaReadout`. Its
`EquationTwoInverseUnstableWeightAt` stores every selected refined
tile weight as the product of inverse unstable-expansion factors over the
finite integer window from `-tau/2` through `tau/2 - 1`, while
`EquationThreeFiniteSrbAverageAt` stores the normalized weighted
finite expectation. The readout is tied to the selected SRB weight, refined
partition, attractor, and system through
`SelectedSRBFinitePartitionFormulaAt`. That binding also retains the
indexed refined tiles, selected phase points, explicit `S^k x_j`
dynamical iterates, unstable-expansion values, tile weights, observable
values, and finite SRB average rather than relying on the readout names.
Both the Markov calculation and established SRB result retain it. The checked
one-tile theorem verifies that the normalized average reduces to the tile
observable when the positive denominator has one term. The finite countermodel
`named_srb_construction_does_not_supply_equations_two_and_three`
blocks a named Markov/SRB construction from substituting for the printed
equations.

Together with Evans-Cohen-Morriss 1993, the paper realizes
`Framework/EntropyProductionFluctuationSymmetry.lean`. The shared model
retains the selected SRB weight as probability-construction data and qualifies
it through the chaotic-hypothesis and SRB-representation premises. The shared
adapter identifies long-time
positive-production dominance only through the paper's numerically supported
but not mathematically established positive mean entropy production and
long-time suppression of negative fluctuations. It records a
negative entropy-production window without importing Evans-Cohen-Morriss's
stronger paper-local description of such a window as a second-law violation.
Hyperbolicity, stable and unstable manifolds, the Markov-partition
construction of the SRB weight, angular corrections, and the fluid extension
remain paper-local.

The checked `gc_routes_establish_selected_reversible_temporal_asymmetry`
projection independently realizes the same narrow temporal-direction
paradigm. Its selected preparation retains the assumed chaotic/SRB
construction, while directionality retains only represented reversal-paired
windows, bounded leading-order scope, long-time negative suppression, and
positive-production dominance. It neither proves microscopic irreversibility
nor removes the paper's unproved-hyperbolicity qualification.

The source-anchored adapter additionally derives
`NonvacuousEntropyProductionFluctuationSymmetryAt`: journal pp. 2694-2697
jointly supply one inhabited selected endpoint containing dissipative reversible
dynamics, the assumed chaotic/SRB construction, paired tiles, the leading
long-time ratio, finite negative production, and asymptotic suppression. The
direct conjunction preserves the unproved-hypothesis and bounded-correction
scope rather than turning the result into an exact finite-time identity.

The adapter separately extracts `SelectedChaoticFluctuationSetup` from the
established dissipative, chaotic-hypothesis, SRB, and fluctuation routes. Its
bridge to `SelectedFluctuationSetupAt` retains the assumed chaotic hypothesis,
SRB representation, reversible contracting dynamics, reversal-paired tiles,
opposite production assignments, and the numerically supported but
mathematically unestablished positive mean contraction. Grounding consumes
this complete setup and exact model retention, but no represented-probability,
ratio, finite-negative-production, or asymptotic output. The shared established
result is conversely output-led and stores those outputs directly.

The paper's source-shaped SRB weight calculation also realizes a typed
structural explanation of the leading ratio. Its constraint consumes the
assumed chaotic/SRB setup, paired tiles, represented probabilities,
implication-valued time-reversal ratio calculation, and direct scope
qualifications, but no ratio output. The adapter signature contains no
`EstablishedFluctuationSymmetry`; the unproved fluid hypothesis, bounded
correction, and leading-long-time qualification remain explicit.

The stronger source-sensitive adapter first uses
`srb_inputs_realize_srb_weight_ratio_source` to extract a direct
`SRBWeightRatioSourceSetup` and calculation from Markov-partition existence
and refinement, inverse unstable-expansion weights, represented reversal-
paired probabilities, the stable/unstable Jacobian ratio, bounded angular
correction, and leading-long-time result. The typed derivation token is
`srbMarkovPartitionTimeReversalWeightRatio`. The separate
`gc_source_inputs_make_shared_qualified_ratio_route_applicable` theorem
constructs the raw shared qualified route, and
`gc_srb_weight_calculation_realizes_source_structural_ratio_explanation`
combines only those two inputs. It consumes neither the established shared
endpoint nor the ordinary explanation or finite/long-time bridge as a
terminal package.

`SourceMap.lean` records twenty-one atoms in seven routes. `Coverage.lean`
interprets every atom and certifies every route. Implication-valued
attractor, chaotic-hypothesis, Markov/SRB, reversal-ratio, numerical, and
scope calculations are now premise-free source contracts. Each result step
reconstructs its conclusion from the exact checked predecessor list instead
of extracting a completed route output out of band. The fluctuation route
also exposes the printed leading ratio and `FiniteAndLongTimeBridge` as
separate source atoms: equations (4)-(5)'s bounded leading ratio cannot
silently manufacture the finite negative-production branch and long-time
suppression.

## Acceptance

- The original APS paper and extracted text are checksum-audited.
- Actual weight aggregation derives the printed selected ratio, retains both
  corrections separately, and exposes a nonvacuous shared result without
  receiving the finished ratio as a calculation output.
- Uniform-family logarithmic control, actual unit-mean finite controls, and
  the finite-bin and nonuniform-time boundaries are checked independently.
- Every claim and substantive inference has a journal-page anchor.
- All seven routes terminate in checked semantic certificates.
- Early and late source-contract audits keep implication-valued calculations
  premise-free, while result-step audits require the exact physical
  predecessors.
- `downstream_setups_are_local_to_their_routes` and
  `dependent_routes_consume_certified_predecessor_outputs` prevent the
  chaotic, SRB, fluctuation, comparison, scope, and final routes from
  restating inherited conclusions as fresh assumptions.
- Assumed, imported, calculated, approximate, numerical, and proposed status
  is preserved.
- Positive mean contraction remains numerically supported and not
  mathematically established through the complete and shared routes.
- The shared adapter assigns all thirteen context-owned selections, proves
  equality with the resulting unique model, and establishes independent
  theory/model/world grounding.
- The shared adapter extracts a complete source-native setup, bridges it to
  the shared setup for grounding, and derives the direct output-led endpoint
  while preserving the unproved chaotic hypothesis and leading-long-time
  qualifier.
- The source-shaped SRB weight calculation realizes the shared structural
  ratio explanation without an established fluctuation-symmetry or output-led
  endpoint premise.
- The source-sensitive adapter retains the SRB/Markov-partition and
  time-reversal Jacobian derivation rather than inferring it from the shared
  leading ratio.
- `time_reversal_ratio_calculation_retains_printed_leading_formula`
  exposes the p. 2696 value relation from the exact SRB result, fluctuation
  setup, and reversal calculation, while
  `named_leading_ratio_does_not_supply_printed_probability_ratio`
  blocks a bare calculation label from supplying the formula.
- `time_reversal_pair_does_not_supply_probability_ratio` now retains a
  reversal-paired, positive-probability, bounded-correction model in the
  complete formula domain and falsifies the exponential equality itself.
- `leading_long_time_ratio_does_not_become_exact_finite_time_identity`
  realizes the printed bounded-correction formula and falsifies the
  correction-free equality; `numerical_agreement_does_not_prove_chaotic_hypothesis`
  retains exact slope agreement and reversible dissipative dynamics while
  the required stable, unstable, and transverse directions remain absent.
- Journal Eqs. (2)--(3) are proposition-valued finite sums and products over
  `SRBFinitePartitionFormulaReadout`, tied to the selected SRB
  construction; the established SRB result and coverage projection retain
  them before the later fluctuation-ratio route is used.
- The dissipative/reversible, numerical-positivity, and imported-Markov
  countermodels retain their actual maps, sampled and invariant contraction
  values, and independent hyperbolicity data; the printed-ratio witness
  retains a negative candidate but zero actual admissible tile weight.
  Both grounding countermodels reuse the exact shared
  technical-route/grounding separation.
- The named SRB and leading-ratio countermodels retain positive finite
  observation/tile weights and unstable factors, and positive time,
  fluctuation, mean rate, probabilities, and bounded correction data. They
  can still falsify the normalized SRB average or negative-fluctuation
  relation; no constant proposition substitutes for either domain.
- Source, policy, build, formal-logic, and axiom audits pass.
