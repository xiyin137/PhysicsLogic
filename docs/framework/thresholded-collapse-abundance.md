# Thresholded Collapse Abundance

`PhysicsLogic/Framework/ThresholdedCollapseAbundance.lean` is earned by
Press-Schechter 1974 and Bond-Cole-Efstathiou-Kaiser 1991.

The shared route selects a fluctuation field, collapsed population, raw mass
fraction, completed mass fraction, differential spectrum, and counting regime.
It keeps four logically distinct ingredients: the threshold-counting setup, a
raw threshold calculation assigning the raw fraction, an explicit missing-mass
calculation mapping raw to completed fraction, and a normalized-spectrum
calculation consuming the completed fraction. The setup licenses the first two
calculations separately; only the final calculation consumes both outputs.

The context owns all six selected values and derives one exact `selectedModel`
carrying all four relation families. Press-Schechter binds its perturbation,
cosmological model, raw Gaussian-tail fraction, accretion-completed fraction,
analytic spectrum, and expansion scale. Bond et al. bind the initial density
field, background, one-point tail fraction, first-crossing completed fraction,
sharp-`k` spectrum, and filter scale. Exact-retention mutations reject every
changed selected value and relation under the original context's model
equality.

The model also exposes
`NonvacuousThresholdedCollapseAbundanceAt`: setup, raw count, raw-to-completed
mass accounting, and completed-fraction-to-spectrum conversion must all hold
directly at one selected model. `EstablishedThresholdedCollapseAbundanceAt`
is exactly the selected model together with this direct proposition; it does
not store the implication-valued route. The framework reconstructs all three
calculation contracts and route applicability from the direct setup and
outputs. A false-setup countermodel shows why the implication-valued
calculation bridges alone do not suffice. A second countermodel shows that
mass accounting can be setup-licensed even when no raw threshold result is
available, and a separate finite witness makes all six selected values and all
four relation families change the direct physical proposition when mutated.

The generic route is accompanied by source-valued physical witnesses rather
than treating the two historical derivations as interchangeable labels.
`PhysicalPressSchechterGaussianAccretionAbundanceAt` retains the positive
volume, mean-density/mass relation, equation-(7) maximum variance, original
expansion-ratio collapse threshold, equation-(11) half-erfc tail, separate
factor-two underdense-accretion completion, and equation-(13) spectrum
conversion. Its spherical accretion and shape preservation are assumptions;
boundary-overlap accounting is not rigorously controlled, no continuous
excursion-set history or first-passage derivation is inserted, and its two
1000-body experiments remain finite rather than proving nonlinear bootstrap.

`PhysicalBondSharpKFirstCrossingAbundanceAt` instead retains a continuous
resolution history, independent sharp-`k` increments, vanishing sharp-`k`
increment covariance, an absorbing barrier, reflection, prior first crossings,
and derived rather than imposed doubling. The value-bearing
`PhysicalBondEquationThreeNineMassFunctionAt` preserves the
absorbing-barrier derivative jump and the physically reflection-derived
Gaussian expression for positive abundance. The actual negative left
boundary derivative is multiplied by `+Lambda/2` and the negative
log-variance slope. The printed `-Lambda/2` instead gives the signed
cumulative derivative and remains separate in the paper module. Both the
unit and nonunit shared controls now have checked actual left derivatives;
their other scalar source records are not a construction of the full
cosmological path ensemble. The Gaussian prefactor is linear in the positive collapse
threshold, whereas the Gaussian exponent contains the squared threshold.
The original journal's final printed expression instead squares the
prefactor and leaves the exponent unsquared; that apparent typography is
retained separately in the paper-local source formalization, not imported as
a physically valid shared abundance formula. A nonunit-threshold shared
witness and countermodel reject the formerly undetectable squared-prefactor
hybrid. Gaussian and top-hat filters have nonzero increment
covariance and only numerical first-crossing fractions between distinct
analytic bounds. The independent simulation/calibration proposition retains
the at-most-20-percent sharp-`k` peak overestimate, comparable negative Gaussian and
top-hat shifts, low-mass particle misidentification, limited simulation range,
an externally supplied halo-mass map, and the absence of a uniquely selected
filter. A conditional merger history requires its own second barrier.

Both source witnesses have the same numerical completed-to-raw factor of two,
but their source contracts distinguish assumed accretion from prior-crossing
mass accounting. Actual Gaussian path and reflection realizations are
developed separately in the paper modules. The source controls reject wrong variance,
uncompleted raw tails, missing accretion, claimed exact boundary accounting,
retrofitted 1974 first crossing, conclusive nonlinear bootstrap, missing
resolution history, correlated sharp-`k` increments, absent barrier or
reflection, omitted prior crossings, imposed 1991 normalization, wrong
equation-(3.9) barrier derivative, a squared physical threshold prefactor,
allegedly Markov general filters, invented
exact general-filter formulas, failed crossing bounds, particle-level identity
from a mean fit, uniquely derived calibration, uniquely selected filter,
completed galaxy formation, and a missing second barrier. Their unresolved
overclaims remain explicit `EpistemicStatus.TentativeAt` propositions.

The raw threshold count has an additional precise role adapter to
`ProbabilityRoles.EnsembleProbabilityContext`. It uses a typed threshold-
counting ensemble, threshold-crossing event, paper-local fraction carrier, and
paper-local regime. The adapter requires both the selected setup and realized
raw count. It does not identify the completed fraction or differential spectrum
with that probability. Countermodels show that the raw ensemble probability
supplies neither missing-mass completion nor a spectrum, and that an ensemble
probability is not an observed sample frequency.

The completed route also realizes a typed
`ReductionAndEmergence.RealizationContext`. Its proof-free source description
retains the selected field, population, raw and completed fractions, candidate
spectrum, and regime; a distinct target description retains the selected
normalized abundance. Source support requires the direct raw count and
missing-mass accounting plus the normalized-spectrum calculation, while the
target exhibits the selected differential spectrum. The bridge applies that
calculation only in the inhabited threshold-counting setup. A countermodel
with completed mass accounting but no spectrum conversion has neither source
support nor target exhibition. Another has all three outputs but no threshold
setup; it has source support and target exhibition separately but no realizing
pair and hence no reduction. The claim is deliberately scoped to this one
abundance result, not the complete cosmological theory, halo ontology, or
galaxy formation.

Press-Schechter supplies a one-point Gaussian tail at its selected counting
scale and underdense-accretion accounting from its raw to completed fraction.
Bond et al. supply a sharp-filter first-crossing construction that distinguishes
the one-point tail fraction from the completed first-crossing mass fraction.
Each paper now has two deliberately different adapter paths. The source-input
path executes the paper-local calculation before constructing the shared
route. Press-Schechter applies `GaussianTailCalculation` to the selected
maximum-variance setup, independently applies
`UnderdenseAccretionCorrection` to that setup, and then feeds both outputs to
`AnalyticMassSpectrumCalculation`. Bond et al. apply
`SharpKFirstCrossingCalculation` to the selected sharp-`k` setup and project
only the resulting raw tail, prior-crossing completion, and differential
spectrum. These paths assume neither `EstablishedAnalyticMassSpectrum` nor
`EstablishedSharpKMassSpectrum`, and they assume no shared endpoint.

The compatibility paths remain output-led. They consume the corresponding
terminal paper result and reconstruct the shared calculation contracts from
its direct retained outputs, without replaying the implication-valued
paper-local calculation.
Both grounding adapters require the actual paper-local threshold-counting
setup but no raw-count, missing-mass, or spectrum output. A false setup cannot
be grounded, while a setup-complete model with no raw result can be grounded
without acquiring the technical route. The final grounded adapters then
combine that independent grounding with the terminal paper result and transfer
every setup, calculation, output, applicability, and established-result claim
to a selected theory and represented world. Both papers also expose
source-anchored adapters from their paper-local terminal results to the direct
proposition.
Their complete source-ordered routes additionally expose
`DirectThresholdedAbundanceDerivationalReductionAt`: Press-Schechter uses the
Gaussian-tail, underdense-accretion, and equation-(13) calculation, while Bond
et al. use the sharp-`k` first-crossing, prior-crossing, and equation-(3.9)
calculation. Policy checks forbid these source-input theorems from consuming
either terminal paper result or either shared established endpoint. These
different mechanisms remain paper-local.

The source-sensitive refinement makes that last distinction machine-visible.
`ThresholdedAbundanceDerivationSourceConstraint` pairs the selected accounting
description with a typed paper-local derivation and a proposition-valued
realization relation. Press-Schechter selects
`maximumVarianceGaussianTailAccretionAndSpectrum`; Bond et al. select
`sharpKAbsorbingBarrierFirstCrossingMassSpectrum`. Their raw adapters realize
`DirectSourceThresholdedAbundanceDerivationalReductionAt` only after supplying
the corresponding source relation and independently constructing the shared
route. The common normalized spectrum therefore does not identify the two
derivations. The source reduction exposes its derivation relation, and its
conservative refinement reconstructs the ordinary realization, support,
exhibition, and bridge after forgetting only that relation.

A finite countermodel has the complete setup, all three outputs, an established
abundance, a reconstructed applicable route, and the ordinary derivational
reduction, while its source relation is false. It cannot realize the
source-sensitive reduction. Endpoint agreement and route reconstructibility
do not manufacture historical or physical derivational provenance.

The same complete raw route now also projects to a typed structural
explanation, separately from the derivational reduction and established
abundance. The ordinary constraint is the proof-free
`ThresholdMassAccountingDescription`; the phenomenon is the selected
`ScopedNormalizedCollapseAbundance`. Exact model selection plus the raw
`ThresholdedAbundanceRouteApplicableAt` satisfy the constraint, and the
generic theorem executes the raw count, missing-mass accounting, and spectrum
conversion to exhibit `NonvacuousThresholdedCollapseAbundanceAt` directly.
It does not consume an established endpoint or an ordinary reduction.

The source-sensitive explanation reuses
`ThresholdedAbundanceDerivationSourceConstraint`, adding the typed
paper-local derivation relation to the same accounting description.
Press-Schechter reconstructs the raw route from its maximum-variance
Gaussian-tail/accretion/spectrum token; Bond et al. reconstruct it from their
sharp-`k` absorbing-barrier first-crossing token. The source explanation
exposes that relation and entails the ordinary explanation, but not conversely.
The finite false-source model therefore has the complete route, established
abundance, ordinary reduction, and ordinary structural explanation while
lacking source-sensitive explanation. Shared normalized spectra do not erase
the two papers' different missing-mass logic.

Press-Schechter's doubling remains a spherical accretion estimate with an
order-unity boundary-overlap qualification. Bond et al.'s exact factor of two
remains restricted to the sharp-`k` Markov route; general filters retain their
numerical and bounded status.

The generic inference still does not identify one-point tails with
first-crossing histories or mean mass functions with calibrated halos.
Source-valued readouts preserve filter choice, merger-history premises,
simulation limitations, and mass calibration as explicit source-local
semantics; they do not prove their mathematical calculations, promote their
interpretive assumptions to established conclusions, or add them to the
generic abundance contract.

The paper-local countermodels enforce those distinctions with source-shaped
values. Press-Schechter retains raw and completed fractions, volume/width and
abundance residuals, selected equations-(7)-(14b) readouts, numerical
experiment and growth-exponent evidence, competing observational fits, and
the absence of a perturbation distribution. Bond et al. retain one-point tail
fraction, resolution-step and crossing counts, selected and endpoint scales,
mass-function and particle-identification errors, cloud and halo-calibration
residuals, and independent sharp-`k`/general-filter increment covariances.
Thus the common normalized spectrum cannot erase accretion versus first-
crossing provenance or the papers' different simulation qualifications.
