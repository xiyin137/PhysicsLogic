# Bond, Cole, Efstathiou, and Kaiser 1991 Target

## Primary Source

J. R. Bond, S. Cole, G. Efstathiou, and N. Kaiser,
*Excursion Set Mass Functions for Hierarchical Gaussian Fluctuations*,
Astrophysical Journal **379** (1991), 440-460.

The complete original NASA ADS journal scan is archived at:

- `references/paradigm/cosmology/bond-cole-efstathiou-kaiser-1991/bond-cole-efstathiou-kaiser-1991-original.pdf`

No author TeX source is known. The archived PDF preserves original journal
pagination.

## Required Formal Content

`PhysicsLogic/Papers/BondColeEfstathiouKaiser1991.lean` must distinguish:

1. the hierarchical Gaussian initial field smoothed along a continuous
   resolution history, with the selected scale occurring in that history,
   from the physical interpretation of a filtered threshold excursion as
   collapsed mass;
2. filter scale from the model-dependent mass calibration;
3. raw one-scale threshold counting from the cloud-in-cloud problem;
4. the sharp `k`-space trajectory over that same resolution history and its
   independent-increment setup from general correlated filters, with the
   actual zero increment mean, zero past-increment covariance, and
   increment variance `Delta Lambda`;
5. the absorbing-barrier diffusion and reflection calculation from its
   first-crossing interpretation, retaining the unrestricted one-point
   Gaussian, equation-(3.1) reflected surviving density, equation-(3.5)
   diffusion and zero boundary, and the distinct logarithmic-wavenumber
   Langevin force, covariance, and power spectrum of equations
   (3.6a)-(3.6c);
6. the one-point Gaussian tail from the prior-crossing contribution that
   supplies the missing half, with equation-(3.7) surviving-path accounting
   and the actual equality between reflected prior crossings and raw tail;
7. normalized first-crossing abundance from the differential mass spectrum,
   including journal p. 446 equation (3.9) with separate physical and literal
   conventions: positive differential abundance equals the actual left-flux
   form with `+Lambda/2` and the reflection-consistent Gaussian expression on
   a positive-mass, positive-density, positive-barrier, positive-variance,
   decreasing-variance domain. The printed `-Lambda/2` is a signed cumulative
   derivative, not positive abundance. The misplaced threshold powers in the
   literal final expression and the extra log-mass slope printed in (3.8)
   remain separate source values, not asserted physical equalities;
8. exact sharp-`k` results from numerical general-filter trajectories over
   the same history and their crossing bounds. Footnote 5's unrestricted
   drift-only one-point Gaussian must not be confused with the history-
   restricted absorbing survival process; the source's
   `N_up >= N_1up >= N_ud`, `N_ud in {0,1}`, persistent first crossing
   after a downcrossing, and first-crossing rate bound must be retained;
9. mean mass-function agreement from particle-by-particle halo
   identification;
10. massive-halo correspondence from low-mass failure, limited simulation
    range, weak rare-object statistics, and unresolved filter selection;
11. the reported peak comparison: the sharp-`k` Press-Schechter abundance
    overestimates the peak by at most 20 percent, while the Gaussian and
    top-hat abundances underestimate it by comparable amounts;
12. one-barrier abundance from the two-barrier conditional-history,
    constrained-mass-function, merger, and bias route;
13. statistical high-mass usefulness from low-mass breakdown and the
    additional dissipative physics needed for galaxy formation.

## Shared Framework

Bond et al. 1991 and Press-Schechter 1974 independently realize
`Framework/ThresholdedCollapseAbundance.lean`.

The shared route contains only:

- a threshold-counting setup;
- a paper-local calculation of a raw threshold fraction;
- a separate setup-licensed paper-local calculation accounting for missing
  collapsed mass without consuming the raw fraction as a premise;
- a paper-local calculation of a normalized differential spectrum;
- explicit theory/model/world grounding.

Press-Schechter accounts for missing mass through its initially underdense
accretion correction. Bond et al. account for it through trajectories that
crossed the absorbing barrier at an earlier smoothing scale. The generic
shared route does not require either mechanism, while its source-valued
physical witness preserves the continuous sharp-`k` history, independent
increments, absorbing boundary, reflection, prior-crossing mass, and derived
factor of two. It also retains both equation-(3.9) forms, nonzero Gaussian and
top-hat increment covariances, their distinct numerical bounds, the reported
at-most-20-percent sharp-`k` peak bound and comparable Gaussian/top-hat
underestimates, low-mass particle misidentification, separate
halo-mass calibration, limited filter discrimination, and the additional
second barrier required for merger histories. Countermodels reject applying
the exact sharp-`k` formula to correlated filters, equating a mean
mass-function fit with particle-by-particle halo identity, deriving a unique
halo mass map or physical filter, and obtaining a two-barrier history from a
one-barrier abundance alone.

The sharp-`k` source-ordered route also directly realizes a scoped
`ReductionAndEmergence.RealizationContext`: its first-crossing count and
prior-crossing mass accounting support the equation-(3.9) normalized
differential spectrum. This projection does not extend sharp-`k` exactness to
general filters and does not infer particle-by-particle halo identity, galaxy
formation, or reduction of the full cosmological dynamics.

The paper-local `SharpKFirstPassageReadout` retains the two distributions
explicitly. Equation (3.1) is

`Pi(F, Lambda, f_v) = [exp(-F^2/(2 Lambda)) -
  exp(-(2 f_v - F)^2/(2 Lambda))] / sqrt(2 pi Lambda)`

below the absorbing barrier. Its boundary value is zero, while the
unrestricted Gaussian density at the same positive barrier is strictly
positive. The same readout retains zero-mean independent increments, their
variance `Delta Lambda`, absorbing diffusion, the logarithmic-wavenumber
Langevin covariance and power spectrum, equation-(3.7) surviving mass, and
the reflected-prior-crossing derivation of the factor of two.

The paper-local `EquationThreeNineMassSpectrumReadout` keeps the resulting
mass-spectrum conclusion value-level rather than nominal. Differentiating
equation (3.1) gives the physically consistent expression

`-(1 / sqrt (2 pi)) (f_v / sqrt Lambda)
  exp[-f_v^2 / (2 Lambda)] d ln Lambda / d ln M`.

The original journal's final printed right-hand side instead reads

`-(1 / sqrt (2 pi)) (f_v^2 / sqrt Lambda)
  exp[-f_v / (2 Lambda)] d ln Lambda / d ln M`.

The latter is retained as literal source typography only. The control uses
`Lambda(M)=M^(-2)`, selected `M=1`, and `f_v=2`; its actual logarithmic
variance slope is `-2` and its actual boundary derivative is negative.
It distinguishes positive abundance from the signed printed boundary term,
the literal Gaussian expression, and the squared-prefactor hybrid.
`EquationThreeNineMassSpectrumFormulaAt` binds these source values to the
exact initial field, sharp-`k` filter, collapse threshold, completed
fraction, scale, spectrum, calibration, and resolution history. The shared
abundance projection still exports only the genuinely reusable threshold-
counting structure and uses the reflection-derived physical expression in
its source-sensitive witness.

`CorrelatedFilterCrossingReadout` independently realizes both selected
Gaussian and top-hat filters. Their unrestricted one-point Gaussian remains
strictly positive at the collapse barrier and has a drift-only evolution,
while the survival density vanishes at that barrier and its next-step
probability depends on the prior history even when the latest field value
agrees. The finite repeated-crossing witness has `N_up = 2`,
`N_down = 1`, `N_1up = 1`, and `N_ud = 1`. A separate previously crossed
and later downcrossed witness has `N_up = N_down = N_1up = 1` but
`N_ud = 0`, so current threshold occupancy cannot erase historical first
crossing.

The established shared result directly exposes exact selected semantics,
setup, and all three outputs; the calculation contracts and route are
reconstructed from those facts. Typed countermodels exhibit raw counting
without prior-crossing accounting, accounting without raw counting, completed accounting without
differential-spectrum conversion, and all outputs without the setup that
licenses the route. Technical completion and theory/model/world grounding
remain independent in both directions. Grounding requires the selected
`SharpKFirstCrossingSetup` but no raw-tail, prior-crossing, or spectrum output.
Mutations observe the selected field,
population, spectrum, and all four relation families. The adapter binds the
initial density field, selected background, and sharp-`k` spectrum in the
context and uses its unique `selectedModel`; a candidate cannot substitute a
general-filter spectrum. The sharp-`k` route also exhibits a direct
nonvacuous proposition in which the setup, raw tail, prior-crossing
accounting, and normalized spectrum hold at that same model;
implication-valued bridges without setup do not count as such a route.

The paper-local route graph distinguishes route-local source assumptions from
certified predecessor results. Coverage reconstructs every full downstream
setup from an exact checked premise map: sharp-`k` and general-filter routes
combine their local filter assumptions with the established excursion-set
setup; the simulation route combines its local catalog comparison with the
sharp-`k` spectrum and general-filter assessment; the merger route combines
its local two-barrier history with the sharp-`k` spectrum; and scope combines
its local limitations with the declared predecessor outputs. Route
certificates provide those dependency claims, but never replace the
premise-by-premise reconstruction. A monolithic complete-result proposition is
not accepted as a substitute for independently certified route outputs.

All four source-facing calculation contracts are introduced independently
and applied only at their result steps. `EstablishedSharpKMassSpectrum`,
`EstablishedGeneralFilterAssessment`, `QualifiedNBodyAssessment`, and
`EstablishedMergerAndBiasResult` retain setup plus all direct outputs; none
stores the implication-valued calculation that produced it. Every shared
abundance compatibility adapter consumes `EstablishedSharpKMassSpectrum`
alone and recovers the shared setup and three calculation families from those
terminal outputs. A separate source-input adapter applies
`SharpKFirstCrossingCalculation` to `SharpKFirstCrossingSetup`, then projects
only the raw tail, prior-crossing completion, and normalized differential
spectrum into the shared route. It assumes neither the terminal sharp-`k`
result nor a shared abundance endpoint; the reflection, diffusion, Langevin,
and general-filter content remains paper-local.

The typed relation `bondExcursionSetAbundanceDerivationObtains` retains the
sharp-`k` setup and absorbing-barrier first-crossing calculation under
`sharpKAbsorbingBarrierFirstCrossingMassSpectrum`. The theorem
`bond_sharp_k_source_inputs_realize_source_abundance_derivational_reduction`
combines that relation with the independently constructed route. Agreement
with the Press-Schechter spectrum does not transfer Press-Schechter's
underdense-accretion provenance to this calculation.

Those same sharp-`k` inputs now also realize
`DirectStructuralThresholdedCollapseAbundanceExplanationAt` directly from
the raw shared route. The typed Bond source first reconstructs that route and
then realizes
`DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt`, retaining
the absorbing-barrier first-crossing, prior-crossing accounting, and
equation-(3.9) order. The shared normalized spectrum therefore does not turn
Bond's route into Press-Schechter's accretion argument or into a general halo
ontology.

## Logical Cautions

- A one-point Gaussian tail is not a first-crossing distribution.
- The unrestricted Gaussian density is positive at the absorbing barrier;
  only the distinct reflected survival density vanishes there.
- The literal printed final expression in equation (3.9) is not the
  reflection-consistent physical Gaussian spectrum.
- The signed cumulative derivative is negative on the hierarchical branch;
  positive differential abundance is its negative.
- A density clipped to zero above the barrier has a one-sided flux, not a
  two-sided derivative there. A totalized derivative value is not that flux.
- A constant variance curve cannot realize a negative logarithmic mass slope.
- A squared physical threshold prefactor with a squared Gaussian exponent
  is neither the printed expression nor the derived first-passage result.
- The unrestricted one-point drift equation does not create a Markov
  survival kernel for a correlated filter.
- Repeated upcrossings are not multiple first crossings, and a later
  downcrossing does not erase an earlier first crossing.
- A field smoothed at one selected scale is not a continuous resolution
  history or a trajectory through that history.
- A threshold excursion is not a halo without the mass and virial
  interpretation.
- Sharp-`k` Markov exactness does not transfer to Gaussian or top-hat filters.
- A normalized mean abundance does not identify which particles belong to a
  halo.
- Agreement in a calibrated massive-halo regime does not validate the
  low-mass excursion-to-halo map.
- A two-barrier conditional history is a separate calculation from the
  one-barrier mass function.
- Solving cloud-in-cloud accounting does not by itself supply baryonic galaxy
  formation.

## Printed-Formula Domain Audit

The sharp-`k` countermodel retains a positive selected mass, density, barrier,
and variance together with the decreasing-variance branch while withholding
equation (3.9). The nonunit barrier countermodel retains the full physical
source formula and separate literal typography while rejecting their
identification and the old squared-prefactor hybrid. The accepted tests now
also require actual density derivatives, both boundary-end limits, and an
actual nonconstant mass-variance calibration. Formula-table satisfiability
alone does not establish those properties.
No constant named-output predicate replaces the actual realization requirements.

## Acceptance Criteria

- All seven source routes terminate in substantive checked Lean theorems.
- Every source-map atom and route has exhaustive semantic realization.
- The sharp-`k`, general-filter, simulation, and merger calculations remain
  explicit proposition-valued theorem hypotheses.
- `SharpKFirstCrossingCalculation` retains
  `EquationThreeNineMassSpectrumFormulaAt` and
  `SharpKFirstPassageSourceFormulaAt`; the source-map
  `SharpKMassSpectrumResult` retains both beside the established first-
  crossing spectrum rather than reducing either to
  `spectrumEqualsPressSchechterFormula`.
- The equation-(3.9) readout retains a nonempty positive physical domain,
  positive abundance with its actual left boundary derivative, the `sqrt (2 pi)` normalization, the
  barrier-linear prefactor, the barrier-squared Gaussian exponential, the
  actual logarithmic variance derivative, the signed cumulative convention,
  and separately recorded literal boundary and Gaussian expressions.
- The sharp-k source package retains the reflected Gaussian, its zero
  absorbing boundary, the strictly positive unrestricted density at that
  boundary, equations (3.3), (3.5)-(3.7), stochastic-force covariance and
  power, and the first-passage derivation of doubled raw mass.
- Both correlated-filter source packages retain a drift-only unrestricted
  one-point Gaussian, a history-dependent absorbing survival kernel, two
  distinct pasts with the same present field, nonzero increment covariance,
  bounded up/down/first counts, and the source's rate inequality.
- The complete paper result retains the sharp-k first-passage package, both
  equation-(3.9) source values, and both correlated-filter packages.
- A finite countermodel shows that a named sharp-`k` spectrum does not imply
  the equation-(3.9) formula, and a nonunit-barrier countermodel separately
  rejects literal-typography identification and the earlier squared-
  prefactor hybrid. Coverage proves that the sharp-`k`, general-filter, and
  complete semantic atoms retain the corresponding source mechanisms.
- Their four established results retain all direct outputs but no
  implication-valued calculation contracts or proof-carrying route wrappers.
- The selected scale belongs to a typed resolution history, all three filters
  smooth the field along that history, and the sharp-`k` and general-filter
  trajectories are explicitly tied to it before Markov or non-Markov
  conclusions are used.
- Dependent routes extract established predecessor results from route
  dependencies through checked premise maps while accepting only their
  genuinely local setup, scope, and calculation hypotheses.
- The source map exposes both the exact direct predecessor graph and the exact
  transitive dependency closure, and each premise-bearing step names the
  precise local or inherited claims it consumes.
- General-filter and simulation conclusions retain numerical and qualified
  status.
- The N-body result retains the natural-percent value `20`, the bounded
  sharp-`k` peak overestimate, and both comparable general-filter peak
  underestimates.
- Both Bond et al. and Press-Schechter expose source-certified adapters to the
  shared abundance framework.
- Both independently expose a direct scoped derivational reduction from their
  source-ordered threshold-counting and missing-mass routes to the normalized
  differential spectrum, without identifying their paper-local mechanisms.
- The Bond source-input reduction actually applies
  `SharpKFirstCrossingCalculation` to `SharpKFirstCrossingSetup` and consumes
  neither `EstablishedSharpKMassSpectrum` nor a shared established endpoint.
- The same raw sharp-`k` inputs directly realize ordinary structural
  explanation, while the typed absorbing-barrier first-crossing relation
  realizes the stronger source-sensitive explanation; neither theorem
  consumes an established abundance or ordinary derivational reduction.
- The shared result has explicit theory/model/world grounding in each paper.
- Each adapter transfers all ten shared abundance claims, rather than only
  the normalized-spectrum conclusion.
- The Bond sharp-`k` adapter exhibits the direct nonvacuous shared
  proposition from `EstablishedSharpKMassSpectrum` alone, without replaying
  setup or calculation contracts; finite framework mutations make all three
  selected values and four relation families affect that proposition.
- A vacuity countermodel distinguishes an implication-valued calculation
  contract from a direct established result when setup is absent.
- Typed shared countermodels preserve the separation between one-scale
  threshold counting, independently licensed cloud-in-cloud accounting,
  normalized-spectrum conversion, and theory/model/world grounding.
- Countermodels separate one-point tails from first crossings, mean fits from
  particle identification, cloud accounting from halo calibration, and
  sharp-`k` exactness from general-filter exactness; a one-scale field also
  does not supply a continuous resolution history. Additional inhabited
  boundaries separate Gaussian increments from reflected survival, reflected
  survival from prior-crossing accounting, independent increments from
  stochastic-force covariance, unrestricted one-point drift from an
  absorbing boundary, history dependence from a present-only survival
  kernel, repeated upcrossings from first crossings, and later downcrossings
  from erasure of first-crossing history.
- The finite witnesses retain resolution-step and first-crossing counts,
  one-point tail fraction, selected scale and field value, first/last history
  scales, mean mass-function error and particle-mismatch count, unaccounted
  cloud fraction and halo-calibration residual, and separate sharp-`k` and
  general-filter increment covariances. None may regress to a route-feature
  label or a bare truth-value proposition.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving Gaussian stochastic-process or first-passage mathematics;
- deriving the spherical collapse threshold;
- proving numerical trajectory generation or N-body reliability;
- defining a universal halo or galaxy ontology;
- replacing the paper's calibrated model with a modern simulation result;
- importing merger trees, bias, or general-filter dynamics into the shared
  abundance framework.
## Actual Conditional Histories

The resolution-prediction refinement implements the distinction on original
pp. 445-447, equations (3.2)-(3.3) and footnote 5, using actual probability
measures. The shared framework compares the whole observed past with the
current state for every measurable integrable query. Gaussian band laws,
monotone variance, a zero baseline, and whole-history independence are
explicit preparation inputs; a Markov conclusion is not one of those inputs.

Arbitrary finite product-Gaussian bands realize this preparation and supply
the older scalar increment formula through an exact readout bridge. A
three-band realization has nonvacuous Markov prediction but no pointwise
deterministic update from the current sum alone.

The second realization uses Gaussian-window weights for two fixed bands
with squared wave numbers 1 and 2: at squared radius `-2 log(a)`, the field is
`F(a)=a Z0+a^2 Z1`. Every one-point law is exactly `N(0,a^2+a^4)`.
Nevertheless, `F(1)=-8 F(1/4)+6 F(1/2)`, and its residual relative to
`(12/5)F(1/2)` is independent of the current state with variance `1/5`.
The past therefore improves prediction and the actual history is not Markov.

Two independent fidelity boundaries retain these distinctions. The finite
controls neither classify all possible general-filter spectra nor construct
the continuum Gaussian field, continuous Brownian paths, reflection,
absorbing-barrier first passage, or a calibrated field-to-halo map.

## Actual First-Passage Measures

The original pp. 445-447 and Fig. 4 are now parsed with trajectory events:
ever crossing, surviving through the selected scale, and crossing before
returning below the barrier. Restricting the initial ensemble to survivors
and then mapping the current field gives a killed subprobability law.
Its mass and density integral are tied to actual survival probability, and
the readout bridge derives equation (3.7) from that measure.

The reflection premise specifies the actual first-hit value, no earlier hit,
unchanged pre-hit motion, and reflected post-hit motion. Its almost-sure
geometry does not assert law preservation; that is a separate mathematical
input. These two facts give equal probabilities for returned paths and the
strict endpoint tail. A nondegenerate Gaussian endpoint removes the barrier
atom, yielding the source factor of two.

Actual derivative bindings identify equation-(3.5) readout values with one
variance-indexed density family. Nearby slices represent the same killed
path law. The final source-contract bridge uses the actual Gaussian endpoint
at the readout's variance and derives the survival and missing-mass clauses,
while retaining the Gaussian image, diffusion, increment, and Langevin
calculations explicitly.

Four further fidelity boundaries use actual Gaussian measures. Independent
band addition and coherent rescaling have identical one-point laws and both
are Markov on indices 0, 1, and 2, but their absorbed probabilities differ.
A positive-measure rectangle supplies paths that crossed and returned.
The coherent control also distinguishes killed mass from normalized
conditioning, a density measure from its pointwise boundary value, and
Markov prediction from the reflection factor of two.

This is not a construction of continuous Brownian paths. Continuous-index
event measurability, reflection law preservation, and PDE calculations are
explicit mathematical obligations. The following refinements bind continuous
sampling and Gaussian field-gradient intensities under their own explicit
inputs. The two-barrier extension and calibrated halo identification still
require further actual-path interpretation.

## Actual Crossing Counts and Rates

Original pp. 448-449 distinguish the cumulative bounds from the separate
finite-window increment inequality. The Lean refinement computes sampled
up/down counts and first flags from the field values and derives their
bookkeeping contracts. A smooth cubic excursion shows why two below-barrier
observations need not detect a continuous first crossing.

The continuous-parameter representation counts positive-resolution barrier
roots with actual positive or negative derivative witnesses. First events
exclude strictly earlier upward crossings, not the current event.
Their counting measure is dominated by the complete upcrossing measure on
every window. An existing first event is one Dirac mass, not a finite
ordinary rate function at the crossing.

The mean measure is the actual integral of the random point measures under
the initial law. A measurable nonnegative intensity must realize this same
measure. Domination then gives the rate inequality almost everywhere;
continuity at the selected variance is required for the selected pointwise
readout. Normalization bounds the total mean first-event count by one.

A uniform shift of a smooth cubic gives roots with slopes 2, -1, and 2.
Its actual first, down, and up intensities are respectively the indicators
of (1,2), of (2,3), and the sum of those of (1,2) and (3,4).
All paths retain the cumulative count bounds, but the net rate exceeds the
first-event rate at 7/2 and is negative at 5/2. This is a constructed control,
not an author numerical result or a cosmological Gaussian field.

Seven further independent fidelity boundaries retain these distinctions,
including the closed endpoint at a downcrossing, the pre-event void,
one-point changes of an intensity representative, and the absence of a
unique finite difference from two separately divergent rates.

The smooth transverse interface does not cover the paper's singular
sharp-k process. Its one-sided derivative and divergent rates require a
separate regulator and cancellation input. Gaussian field-gradient
integration (3.14), the literal signed coherence definitions (3.15), the
full void-statistics expansion, and the physical halo interpretation are
not silently supplied by the count and intensity refinement.

## Continuous Counts and Gaussian Gradients

The next refinement of original pp. 448-449 binds finite natural readouts to
the actual up, down, and first counting measures on (0,Lambda]. A resolving
mesh must equate every interval's continuous crossing measure with its
sampled transition flag. No infinite measure is truncated to a natural
number. The cubic at shift zero has an explicit resolving five-interval
mesh and counts (2,1,1). The earlier one-scale/history boundary now uses
actual continuity of a real-indexed field, not unequal endpoint labels.

The field-gradient interface retains all finite-dimensional Gaussian laws,
actual derivatives at positive resolution, and an independent Gaussian
residual. The shared initial-ensemble query theorem computes the full
conditional kernel for every measurable integrable query. Its first and
second moments are actual integrals under the same law. This is stronger
than assuming Gaussian one-point marginals or declaring a covariance.

Four mathematical inputs remain explicit and distinct:

- `LowerGaussianHalfMomentCalculation`: the one-dimensional lower
  Gaussian half-moment integral used in (3.14).
- `GaussianCrossingWindowCalculation`: the equality of expected actual
  crossing counts and integrals of the canonical Gaussian fluxes, under
  the same field and regular-path hypotheses.
- `VarianceDerivativeInterchangeCalculation`: differentiating the actual
  second-moment integral gives twice the field-gradient moment.
- `GaussianTailDerivativeCalculation`: the derivative of the actual
  Gaussian tail as its variance changes.

The first three, a resolving mesh, exact count/rate readout bindings, and
the separate first-intensity realization compose into one theorem for the
same ensemble. It yields the integer contracts, (3.14), the selected
first-rate upper bound, residual dispersion, and the smooth positive mean
scale mu=2 Lambda. First-intensity continuity is not inferred from an
almost-everywhere density identity.

The literal minus in (3.15a) and the plus in the following residual definition
are retained together. They recover the independent residual with the
literal signed mean scale. They cannot simultaneously use the later
positive mean scale: an actual smooth Gaussian control has Cov(F,G)=1/2,
whereas its positive-scale printed residual has covariance 1 with F at
Lambda=1. The control is a rotating combination of two independent unit
Gaussians with a square-root variance envelope. It is not the paper's
cosmological Fourier-window construction, and no crossing-window calculation
for this control is inferred merely from its Gaussian derivative law.

A second actual control changes a normalized joint Gaussian density only
on the null line F=b. The joint law is unchanged but the positive barrier
flux doubles. The changed version fails continuity there. A third control
realizes the exact sharp-k two-time Gaussian pair: the same backward slope
has conditional mean zero given the earlier field and F/Lambda given the
current field. Its residual variance diverges as the step shrinks.

The signed sampled-count regulator is exactly a difference of endpoint-tail
probabilities. The explicit tail-derivative input gives half the canonical
current-conditioned velocity expression. Separately, actual first-hit
reflections preserving the same law at nearby resolutions double the
absorbed probability; differentiating that identity gives the source's
sharp-k first-passage normalization with mu=Lambda. Neither result identifies
these two regulators or constructs a consistent continuous Brownian path law.

Four new fidelity boundaries and targeted source/display mutations guard
these distinctions. The subsequent survivor-history refinement is described
below. The Gaussian Fourier-filter spectral coherence relation (3.18),
two-barrier histories, and halo calibration remain separate work.
Some older reduced scalar readouts still require replacement or explicit
reclassification; their assigned probabilities and derivatives are not
additional actual-law realizations.

## Actual Survivor-Conditioned Histories

Original p. 447, equation (3.10), tests every preceding field value and then
reads the next endpoint. The formalization therefore distinguishes the
pre-step event, its restricted initial measure pushed to the new field,
and killing at that new endpoint. The propagated measure has the actual
remaining mass, not automatically mass one. A separate normalized survivor
law requires positive remaining probability.

The finite joint-law identity is proved for the actual observed prefix.
The source's density form uses F_1,...,F_n, with F_0 below the barrier
almost surely; the fixed F_0=0 baseline is not a Lebesgue-density coordinate.
`RealizesPositiveHistoryDensity` explicitly equates the positive-resolution
pushforward with a measurable density measure. No nondegenerate joint
density is inferred for an arbitrary number of observations of a two-band
process.

The continuous control reuses F_a=a Z0+a^2 Z1 with independent unit Gaussian
bands. Here a is a filter-weight resolution coordinate, not the variance
Lambda=a^2+a^4 and not cosmic time. The event F_a<1 for every a in [0,1/2]
is measurable and has positive probability. Full-past prediction still
differs from current-only prediction after conditioning on this event.

For C=F_(1/2) and R=F_1-(12/5)C, the actual joint law is the product of
N(0,5/16) and N(0,1/5). Two cohorts use the same interval 0<C<1/10 and
respectively -1/2<R<-1/4 or 2<R<3. Both have positive probability among
continuous survivors and are measurable from the past observations.
Their current laws are exactly N(0,5/16) conditioned on (0,1/10).

Every low-cohort trajectory stays below the barrier through resolution 1.
Every high-cohort trajectory survives through 1/2 and is above the barrier
at 1. Consequently the actual conditional endpoint-crossing and
ever-crossed probabilities are each zero and one on the respective
cohorts. Those two events are not identified on the whole ensemble.
Both of their indicators have integrable conditional forecasts that fail
current-state sufficiency. Reconstruction of the whole initial sample
from two past observations is special to this two-band control.

The actual full-past and current forecasts nonetheless have the same
surviving-ensemble average. A measurable current-averaged first-passage
forecast exists and lies in [0,1] almost surely. The obstruction is failure
to reproduce the full-history forecast, not universal nonexistence of a
one-time kernel or PDE. The source's local-equation and numerical-scope
claims remain source-specific commitments.

The accepted correlated-history fidelity boundary now uses these actual
laws. Three further boundaries retain first-passage prediction, matching
ensemble means, and the existing current-averaged forecast. Older scalar
tests have been renamed `AssignedHistoryProbabilityContrastAt` and
`SingleValueFitsAssignedProbabilitiesAt`; they express assigned-number
consistency only. In particular, the old second prior value equals the
barrier and was never a realization of a strictly surviving history.

This refinement adds 69 paper-local theorems and no shared framework or
consumer claim. The general cosmological Fourier-window path law,
spectral coherence, two-barrier conditional laws, and calibrated halo
identification are not supplied by these constructed controls. The older
sharp-k scalar density/derivative witness and one-point-tail bookkeeping are
audited in the refinement below, not accepted as actual-law realizations.

## Actual Sharp-k Density and Mass Conventions

The original scan on pp. 445-446 is retained without repairing its typography
silently. The formalization now computes the image density
`H(b,V,x)=phi_V(x)-phi_V(2b-x)` and the globally nonnegative killed density
`K=H` for `x<b`, zero otherwise. For `V>0`, field and variance derivatives,
the heat equation, and the integral `integral_(x<b) K=1-2Q_b(V)` are checked
for those same functions. The old assigned-zero second derivative cannot
realize its own image density. The corrected table uses actual derivatives
and integrals, while identifying it with one path family's killed law is
still a separate realization obligation.

The physical boundary derivative is the left derivative
`D_-K(b,V,b)=-2b phi_V(b)/V<0`; the lower-end derivative tends to zero.
The right derivative is zero, so the killed density is not two-sided
differentiable at the barrier. Lean's totalized `deriv` there is zero and
cannot be substituted for the physical flux. The zero-variance initial
Gaussian law is a Dirac measure, not the zero density returned by the
positive-variance PDF expression.

For an actual calibration `V'(M)=V(M) ell/M`, nearby law-preserving
first-hit reflections and the explicit Gaussian-tail derivative calculation
give `M C'(M)=ell b phi_V(b)`. Here `C` is the actual first-passage
probability. Positive differential abundance is `A=-M C'`, hence
`A=ell (V/2) D_-K`. The literal negative variance factor in (3.9) gives
`M C'=-A`. The literal final Gaussian term still has the misplaced powers,
and the inner log-mass derivative printed in (3.8) leaves an extra `-ell`
factor. At the actual calibration `V(M)=M^(-2)`, `M=1`, `b=2`, these
differences are nonzero. A separate nearby identification
`Omega_v(M)=Omega C(M)` is needed to transport the derivative to halo mass.

The path-derived constructor supplies the mass-spectrum formula table from
those explicit inputs, without assuming that table as a premise. The
source-atom theorem also requires actual density and calibration realization
before distinguishing signed cumulative mass from positive abundance.
Both shared abundance controls have the corrected negative left derivative
and positive variance factor.

This refinement adds 64 primary theorems and one coverage theorem, retires
four scalar-only physical fidelity tests, adds seven tests, and strengthens
both nonunit typography tests with actual realization. The renamed scalar
increment, force, and tail/count records remain bookkeeping only. No new
framework or independent consumer is claimed. General spectral coherence,
two-barrier conditional histories, the full cosmological Fourier path law,
and calibrated halo identification remain unfinished source-semantic work.
