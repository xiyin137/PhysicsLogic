# Broken-Symmetry Mode Conversion

`PhysicsLogic/Framework/BrokenSymmetryModeConversion.lean` is independently
realized by Nambu 1960 and Anderson 1963.

## Shared Route

The generic conversion route starts with a selected gapless mode in an
uncoupled spectrum. A selected interaction is absent from that spectrum,
active in a distinct interacting spectrum, and couples the mode to another
sector. A paper-local conversion calculation then produces a finite-frequency
mode in the interacting spectrum while removing the original mode from that
final spectrum.

`NonvacuousModeConversionAt` is the direct stopping point for that generic
route. It retains distinct modes and spectra, the complete interaction setup,
and the complete final-spectrum change without asserting spontaneous
symmetry breaking.
`EstablishedModeConversionAt` is output-led: it is exactly selected model
semantics plus this direct endpoint. The implication-valued paper calculation
and complete conversion route are reconstructed from the retained setup and
outputs.

Nambu and Anderson also realize the stronger Goldstone-originated route. A
scoped broken-symmetry-spectrum calculation first establishes a nonvacuous
broken phase and gapless mode in the uncoupled spectrum; only then is the
generic conversion composed with it.
`NonvacuousGoldstoneOriginatedModeConversionAt` now retains the direct
nonvacuous Goldstone-spectrum child together with
`NonvacuousModeConversionAt`. A finite-frequency pole alone is therefore not
accepted as a broken-symmetry origin, even though generic conversion remains
a meaningful weaker endpoint. The stronger established result is likewise
output-led: it retains exact selection for the conversion model and embedded
Goldstone-spectrum child plus the direct originated endpoint. Both child
routes remain reconstructible.

## Mechanistic Explanation Projection

The generic direct endpoint also projects to
`Paradigm/ExplanationModes.lean` through typed physical roles. The component
is the original collective mode in its uncoupled spectrum; the activity is
that mode coupled by the selected interaction in the selected system; the
organization is the uncoupled/interacting spectrum pair in that system; the
phenomenon is replacement by the distinct finite-frequency mode in the
interacting spectrum; and the situation is the selected physical system.
`nonvacuous_mode_conversion_realizes_mechanistic_explanation` consumes the
interaction absence/activity split, actual mode coupling, conversion,
finite-frequency result, final-spectrum membership, and removal of the
original mode. It therefore derives `MechanisticallyExplains` rather than
using a conversion label as its own explanation.

This projection intentionally uses only `NonvacuousModeConversionAt`.
Spontaneous breaking and a Goldstone origin are neither premises nor
consequences of the mechanism; the stronger originated route can realize the
same explanation only by exposing its generic conversion child. A finite
countermodel retains conversion, finite frequency, final membership, and
removal of the original mode while deleting the selected coupling. Those
terminal outputs do not realize the mechanistic proposition.

## Source-Sensitive Mechanism

The ordinary mechanism intentionally forgets how the finite-frequency mode
was calculated. `CollectiveModeConversionDerivationSourceActivity` refines its
activity with a typed paper-local derivation and a separate proposition that
the derivation obtains. The component, coupling, spectra, and phenomenon are
otherwise unchanged.

Nambu's derivation requires the Ward/gauge-phase zero-mode setup, the matched
vertex calculation yielding the homogeneous bound-pair mode, and the later
Coulomb pair annihilation-creation and polarization-resummation route. The
source-order helper derives `CoulombPlasmaSetup` from those inputs instead of
assuming the assembled shared setup. Anderson's distinct derivation requires
the self-consistent electron-plasma response, gauge invariance and charge
conservation, the undressed-response pole criterion, the uncoupled Goldstone
calculation, and electromagnetic/long-range-Coulomb mixing in the
superconductor. Its helper likewise derives `SuperconductingConversionSetup`
from the Goldstone result and local coupling premises.

Both source theorems build `ModeConversionRouteApplicableAt` directly and are
forbidden by policy from consuming an established conversion or ordinary
mechanistic explanation. The checked theorem
`source_mechanistic_mode_conversion_explanation_entails_ordinary_explanation`
forgets only derivation provenance and recovers
`DirectMechanisticModeConversionExplanationAt` from the same original mode,
coupling activity, spectra, conversion production, and finite-frequency
prediction. A finite converse model retains the complete common route,
established output, and ordinary mechanism while assigning the source
relation false. Thus endpoint agreement cannot identify the two derivations.

## Source-Sensitive Goldstone Composition

`SourceSensitiveGoldstoneSupportedModeConversionAt` is stricter than either
the ordinary originated endpoint or the sourced conversion mechanism. It
retains the exactly selected conversion model, its exactly selected embedded
uncoupled-spectrum model, the inhabited
`NonvacuousGoldstoneOriginatedModeConversionAt` result, an independently
sourced Goldstone-spectrum explanation, an independently sourced conversion
mechanism, and a third paper-local joining derivation. Separate checked
projections recover all three derivations. The physical-result projection
retains moved distinct phase states, the selected original gapless mode,
distinct modes and spectra, absent versus active interaction, coupling,
conversion, positive-frequency membership, and removal of the original mode.

Anderson's joining adapter preserves the actual distinction between the
ordinary normal-conductor response and the broken superconducting matter
example. It retains printed equations (4), (7), and (8), the induced-field
self-consistency, charge conservation, gauge-invariant response,
longitudinal/transverse mode difference away from zero momentum, and the
nonrelativistic program scope. The absence of established non-Abelian and
baryon-conservation models remains explicit. Nambu's separate adapter
preserves the matched matrix Ward identity, the neutral Coulomb-omitted
acoustic pair and equation (6.11), Coulomb pair annihilation/creation and
polarization resummation, and the distinct shifted plasma formula (8.11). It
also retains the linear-response, weak-coupling, and Hartree-Fock limitations
and the absence of controlled higher-order extensions.

The physical missing-handoff countermodel keeps Nambu's neutral and coupled
superconductors distinct from Anderson's normal and superconducting systems.
It preserves the noncommuting Ward entry, neutral and zero-momentum
frequencies, distinct Nambu and Anderson plasma readouts, unequal
longitudinal/transverse conductor dispersion, and broken symmetry only for
Anderson's superconducting example. Even with the complete nonvacuous
originated endpoint and both sourced child explanations, an absent joining
derivation refutes the source-sensitive composition.

## Paper Realizations

Nambu uses the zero-energy quasiparticle-pair mode, Coulomb
annihilation-creation, and the polarization cloud to shift the pole to the
ordinary plasma frequency. Anderson uses the uncoupled superconducting
Goldstone mode, long-range Coulomb interaction, and electromagnetic coupling
to obtain the finite-mass plasmon.
`coulomb_polarization_realizes_mechanistic_mode_conversion_explanation` and
`superconducting_conversion_realizes_mechanistic_mode_conversion_explanation`
respectively discharge the same typed interface from those distinct
paper-local calculations.

Their finite formula countermodels now preserve the source-local distinction
between the two spectra. Nambu keeps positive mass/density data and the
Coulomb plasma-frequency equation while falsifying the Coulomb-omitted
collective dispersion; Anderson keeps a finite plasma-frequency square and
valid carrier domain while falsifying the conductor-response coefficient.
Thus a finite mode label cannot silently reconstruct either conversion route.

## Grounding And Transfer

The proof-free calculation model records the symmetry, phase, modes, spectra,
interaction, and system together with all six spectrum, interaction-absence,
and four conversion relation families. Each paper proves that its model
retains those eleven exact paper-local relations. A generic grounding
constructor requires exact model
retention and the selected physical conversion setup, together with explicit
theory use, explicit world representation, and claim-conditional transfer.
It assumes no conversion calculation, Goldstone route, conversion route, or
converted-spectrum result.

The shared context, rather than a candidate model, owns the selected symmetry,
phase, original and converted modes, uncoupled and interacting spectra,
interaction, and system. Exact selected semantics is equality with that one
context-induced model. Mutating any of those eight indices, or any of the
eleven retained relation families, is therefore rejected by the same semantic
predicate used in the deductive route. The generic
`NonvacuousModeConversionAt` proposition drops exact equality while retaining
distinct modes and spectra, the complete setup, and the complete final
spectrum change. The stronger
`NonvacuousGoldstoneOriginatedModeConversionAt` adds the direct nonvacuous
Goldstone-spectrum child. A generic typed audit proves that all eight selected
indices and the seven conversion-used relation families destroy the generic
endpoint when mutated. The four spontaneous-breaking provenance relations
instead preserve generic conversion when changed, while a stronger
nineteen-component audit proves that every one of those mutations destroys
the Goldstone-originated endpoint itself.

The embedded Goldstone-spectrum context independently owns the same selected
symmetry and phase and the uncoupled spectrum. It does not own a selected
Goldstone mode: that mode remains the existential output of the spectral
calculation and is only then identified with the conversion route's selected
original mode.

Anderson's grounding now explicitly consumes
`SuperconductingConversionSetup`, including the selected uncoupled gapless
mode, Coulomb absence/activity split, and electromagnetic coupling, but not
the fermion-gap-dependent conversion calculation. The named
`superconducting_conversion_setup_realizes_selected_mode_conversion_setup`
adapter exposes exactly that shared setup. Nambu analogously supplies
`CoulombPlasmaSetup` through
`coulomb_plasma_setup_realizes_selected_mode_conversion_setup`; its extra
polarization-resummation premise remains part of the calculation rather than
grounding. Nambu also retains the independent
premise that its quasiparticle vacuum represents the superconductor. The final
paper theorems combine grounding with their separately established routes,
realize all nineteen shared claims, and expose named all-claims transfers.

Countermodels establish both directions of independence: completing the
technical route does not supply grounding, and grounding the exactly selected
setup does not supply either technical route. An absent conversion setup
cannot ground at all. A separate wrong-selection model satisfies every direct
Goldstone and conversion output but cannot ground because its symmetry is not
the context-selected symmetry. Countermodels also show independently
that uncoupled-spectrum absence does not imply interacting-spectrum activity,
or conversely. A nineteen-component mutation audit covers all eight selected
indices and eleven retained relation families. The direct audit sharpens that
count: generic conversion is sensitive to its eight indices and seven
conversion relations, but not to the four Goldstone-provenance relations;
the stronger endpoint is sensitive to all nineteen components. A setup-free
model can retain an implication-valued conversion bridge while failing both
route applicability and both direct nonvacuous endpoints. A separate complete
generic-conversion model has distinct spectra, a gapless original mode,
coupling, conversion, finite frequency, and final-spectrum replacement while
its continuous symmetry premise is false; generic conversion therefore does
not reconstruct a Goldstone origin. Conversely,
`conversionOutputsWithoutCouplingModel` retains the terminal spectrum outputs
but fails the activity relation, so successful conversion-shaped output does
not reconstruct a mechanism.

## Exclusions

The framework defines no generic Higgs mechanism, gauge field dynamics,
current algebra, propagator, response kernel, approximation scheme, or
universal mass-generation theorem.
