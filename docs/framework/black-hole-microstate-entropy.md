# Black-Hole Microstate Entropy

`PhysicsLogic/Framework/BlackHoleMicrostateEntropy.lean` records one narrow
inference independently used by Strominger-Vafa 1996, Callan-Maldacena 1996,
and Horowitz-Strominger 1996.

## Shared Route

The route requires valid macroscopic and microscopic descriptions in explicit
regimes, propositions identifying both descriptions with the same conserved
charge-and-energy sector, separate entropy calculations, a paper-local
comparison bridge, and a paper-local calculation establishing the stated
scope of agreement.

The established endpoint is output-led: exact selected semantics together
with the valid same-sector setup, both entropy results, comparison control,
and scoped agreement. Its agreement relation is abstract because the papers
establish different claims: extremal equality, leading near-extremal equality,
or leading large-charge agreement. The four implication-valued calculation
contracts and complete applicability route are reconstructed from the direct
facts.

`NonvacuousBlackHoleMicrostateEntropyMatchAt` removes the context-equality
certificate and all implication-valued wrappers. It retains the actual
same-sector setup and outputs of both entropy calculations, comparison
control, and scoped agreement. Thus vacuous contracts cannot count as
physical completion.

## Structural Explanation

The complete raw route also projects to
`Paradigm/ExplanationModes.lean`. The proof-free
`BlackHoleMicrostateEntropyMatchConstraint` selects the exact comparison
model, while the already existing `ScopedBlackHoleEntropyAgreement` is the
explained phenomenon. Satisfaction requires the complete same-sector,
macroscopic-calculation, microscopic-calculation, comparison-control, and
agreement route. Necessitation reconstructs the direct nonvacuous agreement
from those raw inputs rather than consuming an established match or an
entropy-level reduction.

The source-sensitive structural projection uses
`BlackHoleMicrostateEntropyMatchDerivationConstraint` to retain the same
ordinary constraint together with one typed paper-local microscopic counting
derivation and its proposition-valued realization relation. The generic
source theorem executes the raw route directly. Forgetting only provenance
recovers the ordinary structural explanation, while the source explanation
still exposes the selected derivation relation. A completed route and
ordinary explanation with an always-false source relation therefore have no
source-sensitive explanation.

## Scoped Derivational Reduction

The complete source route now projects directly to
`Paradigm/ReductionAndEmergence.lean`. Three proof-free role types keep the
claim narrow. `MicroscopicStateCountingDescription` retains the microscopic
description, conserved sector, calculated entropy, and microscopic regime.
`MacroscopicBlackHoleEntropyDescription` retains the corresponding
macroscopic data. `ScopedBlackHoleEntropyAgreement` retains both values and
both regimes in the selected sector.

The realization relation requires valid same-sector descriptions and the
paper-local comparison control. Microscopic support is the actual state-count
entropy calculation. Macroscopic exhibition requires the independent
black-hole entropy calculation and the scoped agreement. The generic
derivation bridge applies the paper-local entropy calculations and agreement
calculation in source order. It consumes
`BlackHoleMicrostateEntropyRouteApplicableAt` directly and never reconstructs
that route from `EstablishedBlackHoleMicrostateEntropyMatchAt` or
`NonvacuousBlackHoleMicrostateEntropyMatchAt`.

## Source-Sensitive Derivational Reduction

The ordinary projection deliberately forgets which microscopic calculation
produced the selected entropy. The stricter projection replaces its
microscopic role with
`BlackHoleMicrostateEntropyDerivationSourceConstraint`, which retains the
selected counting description, one typed paper-local derivation, and a
proposition interpreting that derivation. It stores no proof of a count,
comparison, or agreement.

Four source relations realize this projection from raw inputs. Strominger-
Vafa retain their BPS bound-state, symmetric-product/Cardy, elliptic-genus,
protected-transport, and leading large-charge chain. Callan-Maldacena retain
one extremal open-string species and partition-function count and a separate
balanced near-extremal excitation, entropy-addition, and T-duality count.
Horowitz-Strominger retain their charge-one massless-species and left/right-
moving thermodynamic effective-string count. The generic source theorem also
executes the complete shared entropy route; it does not consume the ordinary
reduction or any established endpoint. A checked conservative theorem then
forgets only the paper-local derivation relation and reconstructs the ordinary
microstate-entropy reduction, including its realization, support, exhibition,
and bridge obligations.

The same four source relations separately realize source-sensitive structural
explanations. They do so from the same raw inputs, without using either the
ordinary structural explanation or either derivational-reduction wrapper.
Thus the explanation mode preserves why the scoped agreement obtains, while
the reduction mode preserves the narrower microscopic-support/macroscopic-
exhibition relation; neither substitutes for the other.

This is reduction of one selected entropy prediction, not reduction of the
complete gravitational description, dynamics, horizon physics, or quantum
theory. It asserts no unique microscopic recovery, multiple realization,
emergent autonomy, finite-charge exactness, radiation mechanism, or
information-loss resolution.

Three finite countermodels delimit the projections. Both entropy outputs,
comparison control, and agreement can be true while both descriptions are
invalid; microscopic support and macroscopic exhibition then hold, but no
realization or derivational reduction does. Conversely, valid same-sector
descriptions, a microscopic count, comparison control, and an agreement label
do not suffice when the macroscopic black-hole entropy has not been
calculated. Finally, a completed entropy match, reconstructed route, and
ordinary derivational reduction coexist with an always-false source relation;
the source-sensitive reduction does not follow. Physical completion therefore
does not reconstruct derivational provenance. A parallel checked countermodel
keeps the completed match, reconstructed route, and ordinary structural
explanation while the source relation is false, so ordinary explanation also
does not manufacture microscopic provenance.

## Exact Model

`BlackHoleMicrostateEntropyContext` owns all seven physical indices selected
for one comparison: the macroscopic and microscopic descriptions, conserved
sector, two regimes, and two entropy values. Its `selectedModel` combines
those fixed indices with the context's nine relation families. Consequently,
`SelectedBlackHoleMicrostateEntropySemanticsAt model` is exact equality with
that unique context-owned model; a caller-selected candidate cannot certify
itself merely by being passed to a constructor.

The three adapters instantiate that boundary differently. Strominger-Vafa
select one extremal charge sector and compare a strong-coupling black hole
with a weak-coupling D-brane description. Callan-Maldacena construct distinct
context-owned models for the extremal and near-extremal cases. Horowitz-
Strominger select one near-extremal mass-and-charge sector while retaining the
qualified weak/strong comparison control. Their later no-transition
obstruction, expectation, and evidential interpretation of the already
established match remain paper-local rather than being smuggled into the
shared match premise.

Their derivation-token types are paper-local. In particular, the two
Callan-Maldacena constructors cannot be exchanged merely because both entropy
values agree with a five-dimensional black-hole formula: one represents an
extremal BPS count and the other a controlled but partly expectational
near-extremal non-BPS route.

Each adapter now exposes a source-native physical setup before entering the
shared layer. Strominger-Vafa retain `MacroscopicBlackHoleSetup` and
`DbraneBPSSetup`; Callan-Maldacena retain separate extremal setups or the
balanced controlled near-extremal setups; Horowitz-Strominger retain the
low-density black-string and thermodynamic D-string/fivebrane counting
setups. The validity relations in each exact model contain those physical
conjunctions rather than only description and regime labels.

Two mutation audits serve different purposes. The exact-selection audit
changes each of the seven indices and each of the nine relation families;
every changed model fails the original context's selected semantics. A
separate inhabited finite model realizes the direct nonvacuous match. Changing
any one of its seven selected values, or replacing any one of its nine
relation families by a false relation, destroys that completed match itself.

## Grounding

Theory/model/world grounding requires the exact selection certificate and
`SelectedEntropyComparisonSetupAt`. Each paper has a checked bridge from its
source-native setup to that shared boundary. Grounding therefore cannot
silently switch model or bypass the physical validity and same-sector facts,
while it consumes no entropy result, comparison control, scoped agreement, or
calculation contract.

## Exclusions

The framework does not define black holes, horizons, D-branes, BPS states,
Cardy asymptotics, coupling interpolation, antibranes, radiation, or
information loss. It does not infer a microscopic account from numerical
equality alone: the reduction requires valid same-sector descriptions, both
entropy calculations, and comparison control. It also does not turn an author
expectation about coupling into protected transport.
It also does not infer any paper-local counting route from a common entropy
value, completed match, or reconstructed shared applicability route.

Countermodels distinguish a macroscopic entropy from a microscopic count,
two calculations from same-sector identification, numerical agreement from
description validity, same-sector calculations from comparison control,
scoped agreement from exact finite-sector equality, entropy matching from an
information-loss resolution, and technical completion from grounding. A
false-setup model makes every implication-valued calculation contract true
without establishing the direct endpoint. A separate setup-complete grounded
model keeps every downstream output false.

The source boundary was rechecked against the original v1 PDFs: Strominger-
Vafa pp. 6-7, Callan-Maldacena pp. 7-11, and Horowitz-Strominger pp. 6-8.
