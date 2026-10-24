# Brane Worldvolume Decoupling

`PhysicsLogic/Framework/BraneWorldvolumeDecoupling.lean` captures the narrow
low-energy decoupling route independently realized by Maldacena 1997 and
Itzhaki-Maldacena-Sonnenschein-Yankielowicz 1998.

The route selects a brane system, parent description, surviving worldvolume
description, asymptotic bulk description, and field-theory limit. The three
description roles are pairwise distinct. A
paper-local calculation must establish the open-string low-energy
decomposition and mutual decoupling.

The framework now also exposes
`NonvacuousBraneWorldvolumeDecouplingAt`. This direct model-native
proposition drops exact context equality while retaining the actual
brane-limit setup, surviving worldvolume sector, both low-energy sector
assignments, and both decoupling directions at one model. It stores no
implication-valued calculation. `EstablishedBraneWorldvolumeDecouplingAt` is
exactly selected semantics plus this direct proposition, and
`established_decoupling_exposes_calculation` reconstructs the calculation
contract from the realized outputs. Maldacena's D3 route and Itzhaki et al.'s
D2 route each derive this endpoint from their own paper-local calculations.

The same completed output now has a typed projection into
`Paradigm/ReductionAndEmergence`. Its parent object retains the selected brane
system, parent open-string description, asymptotic-bulk spectator, and
field-theory limit; its reduced object retains the surviving worldvolume
description at that limit. Realization requires the actual setup, survival,
and worldvolume-sector assignment. Micro support and macro exhibition require
the complete two-sector decomposition and both decoupling directions. The D3
and D2 adapters independently establish this direct derivational-reduction
endpoint. A surviving sector with no decoupling, and a one-way-decoupled
sector, are checked countermodels. The projection does not state AdS/CFT,
gauge/gravity duality, physical equivalence, emergence, multiple realization,
or unique microscopic recovery.

The ordinary projection is route-first:
`applicable_route_realizes_brane_worldvolume_derivational_reduction`
consumes `BraneWorldvolumeDecouplingRouteApplicableAt` directly rather than an
established or nonvacuous terminal result.

## Source-Sensitive Reduction

`BraneWorldvolumeDecouplingSourceDescription` is proof-free. It contains the
exact selected model and a typed paper-local derivation token, but no proof
that the token obtains and no survival or decoupling output.
`toSourceWorldvolumeDerivationalReductionContext` uses that source while
retaining the same surviving worldvolume description and decoupled behavior
as the ordinary projection. Source support requires both realization of the
typed derivation and the raw worldvolume calculation. The source reduction now
exposes that derivation relation and conservatively entails the ordinary
worldvolume reduction after erasing only provenance.

Maldacena's token is realized by the D3 setup, fixed-`U` limit,
superconformal specialization, and open-string low-energy calculation.
Itzhaki et al.'s distinct token is realized by the D2 setup, field-theory
limit, and D2 calculation. The D2 limit explicitly retains positive
`alpha'` tending to zero, fixed radial energy `U`, fixed field-theory energy,
and `gYM^2 = gs / sqrt(alpha')`. Each adapter constructs the applicable route
from these raw inputs before invoking the generic source-sensitive theorem.

`completed_decoupling_and_route_without_source_derivation_have_no_source_derivational_reduction`
realizes the complete route and ordinary reduction while making the source
relation false. It therefore blocks inference from common decoupling output
to either historical derivation.

## Structural Explanation

The same raw route now realizes an ordinary structural explanation.
`OpenStringLowEnergyDecouplingConstraint` is proof-free: it retains the
selected brane system, parent description, worldvolume description,
asymptotic bulk description, and field-theory limit, but no setup, survival,
or decoupling proof. Satisfaction requires exact selected semantics and the
complete raw brane-limit route.

`SurvivingMutuallyDecoupledWorldvolumePhenomenon` is a distinct output type.
Its occurrence requires survival of the selected worldvolume description and
the complete two-sector decomposition with both decoupling directions, but
not the setup that explains it. The generic route directly consumes the
implication-valued calculation at the actual setup to necessitate this
phenomenon; it does not use an established endpoint or either derivational-
reduction wrapper.

A source-sensitive refinement adds
`BraneWorldvolumeDecouplingExplanationSourceConstraint`, containing the same
proof-free construction, one typed paper derivation, and its proposition-
valued realization relation. Maldacena's fixed-`U`, superconformal D3 token
and Itzhaki et al.'s fixed-coupling D2 token each reconstruct the raw route
before invoking the generic source-explanation theorem. The source
explanation exposes its derivation and entails the ordinary explanation after
provenance is forgotten.

One finite countermodel makes survival, both sector assignments, and mutual
decoupling true while the selected brane setup is false: the phenomenon
occurs, but no structural explanation exists. Another retains completed
decoupling and the ordinary explanation while its source relation is false,
so common output cannot certify either paper history.

The context owns all five selected physical values and uses `modelAt` only as
the constructor behind its unique `selectedModel`. Exact semantics is equality
to that model, so a candidate cannot select a different brane, description
role, or limit by rebuilding itself. Maldacena's D3 adapter and the later
paper's D2 adapter assign their distinct paper-local values to those fields
before supplying either survival or decoupling calculations.

Theory-model grounding is bounded by exact selected semantics and the complete
brane-limit setup, including the distinct description roles. It does not
consume worldvolume survival, sector assignments, mutual decoupling, the
calculation contract, route applicability, or the established result. A
setup-complete countermodel is grounded while all decoupling outputs are false;
a separate false-setup model cannot be grounded even though its implication-
valued calculation holds vacuously.

The generic exhaustive transfer now returns full `theoryEntails` and `trueIn`
judgments, preserving the theory-use and world-representation evidence.
Maldacena's D3 adapter and the later paper's D2 adapter expose named
paper-level certificates for their selected decoupling models.

The component does not state a gauge/gravity duality, near-horizon
identification, effective-coupling window, supergravity approximation,
entropy relation, or energy-dependent description chart. Those conclusions
require additional paper-local routes. Countermodels block survival without
decomposition, one-way separation without mutual decoupling, vacuous
calculation implications, and theory/world declarations without the
technical route. They also show that false setup cannot be grounded and that
setup-bounded grounding does not supply survival or decoupling.

A thirteen-component mutation audit changes each selected value and each
route-used relation separately. Every changed model fails the original
context's exact semantics. A separate route-shaped finite model uses distinct
parent, worldvolume, and asymptotic-bulk descriptions and proves that all five
selected data and all eight relation families directly affect the nonvacuous
decoupling proposition.
