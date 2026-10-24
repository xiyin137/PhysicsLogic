# Broken-Symmetry Spectrum

`PhysicsLogic/Framework/BrokenSymmetrySpectrum.lean` is independently realized
by Goldstone-Salam-Weinberg 1962, Nambu 1960, Anderson 1963, and Generalized
Global Symmetries 2014.

The context owns a symmetry, phase, and spectrum together with six relation
families: continuous and exact-law symmetry, phase membership, symmetry
action, gaplessness, and spectrum membership. Its unique `selectedModel`
retains those data without carrying proofs. Exact selected semantics is
whole-model equality with that context-owned model, so changing any index or
relation family fails the original semantic certificate. The direct
`NonvacuousBrokenSymmetrySpectrumAt` proposition drops that equality and
requires continuous exact symmetry, two distinct in-phase states related by
the symmetry, and a concrete gapless mode in the declared spectrum. A typed
finite audit proves that changing any of the three selected indices or six
relation families destroys this direct proposition itself.

The context deliberately does not select a mode. A paper-local spontaneous-
breaking realization and spectral bridge produce an existential gapless mode
in the selected spectrum. The established result retains the exact selected
model, breaking premise, bridge, and scoped mode conclusion. Separate
theory/model/world grounding consumes only exact model selection and explicit
paper-local interpretation bridges; it cannot manufacture the technical
route. A separate countermodel keeps the implication-valued spectral bridge
vacuously true when no broken phase exists while rejecting both route
applicability and the direct nonvacuous endpoint.

The module now projects the complete route into
`Paradigm/ExplanationModes.StructuralExplanationContext` at two levels.
The ordinary proof-free `BrokenPhaseSpectrumConstraint` retains the selected
symmetry, phase, spectrum, and breaking relation families, while
`ScopedGaplessModePhenomenon` separately retains the gapless and
spectrum-membership relations. An applicable route alone realizes
`DirectStructuralGoldstoneSpectrumExplanationAt`; ordinary physical
explanation does not require a paper name or derivation token.

`BrokenPhaseSpectrumSourceConstraint` wraps that ordinary constraint and
adds one typed paper-local derivation with its proposition-valued realization
relation. A separately realized derivation plus the same route realizes
`DirectSourceStructuralGoldstoneSpectrumExplanationAt`. Every source-sensitive
explanation exposes its derivation and entails the ordinary explanation when
provenance is forgotten. A finite countermodel keeps the established
broken-spectrum result and ordinary explanation while assigning `False` to
the source relation, so physical completion cannot manufacture historical
provenance.

Goldstone-Salam-Weinberg use a conserved-current spectral argument in the
physical spectrum. Nambu use a zero-transfer vertex solution in the ladder
pair spectrum. Anderson use the uncoupled superconducting matter spectrum.
Generalized Global Symmetries construct separate electric and magnetic
one-form contexts whose calculations identify the same massless photon as a
Goldstone witness. All four routes realize the ordinary structural
explanation, and four distinct source adapters retain their conserved-current,
zero-transfer-pair, uncoupled-matter, and higher-form-current derivations.
Coulomb conversion, plasmon generation, gauge-field mass, current algebra,
Ward identities, and detailed field-theory calculations remain paper-local or
in the separate mode-conversion framework.

The Nambu and Anderson paper-local formula boundaries are quantitative.
Nambu's reduced witnesses retain a positive pairing scale and gap, a valid
nonzero-wavevector longitudinal cancellation, and the Coulomb plasma formula
while separately falsifying the selected pairing equality, matrix Ward
identity, or Coulomb-omitted collective dispersion. Anderson's pole witness
retains positive carrier density and mass, nonzero charge, and a finite
plasma-frequency square while falsifying `K = n e^2 / M`. These are physical
partial data, not broken-symmetry or spectrum-label truth tables.

Goldstone-Salam-Weinberg's five paper-local countermodels are value-bearing as
well. The charge witness has one continuous generator that leaves the
Lagrangian invariant, two distinct in-phase vacua, broken-direction and local
current-field-commutator values one, integrated charge action zero, and no
controlled current product or convergent charge integral. The perturbative
witness has one field component, a nonzero broken direction, and a genuine
zero-momentum inverse-propagator null vector, but first-derivative contraction
one instead of equation (16)'s zero. The current-spectral witness has one
spinless zero-mass state in the physical spectrum and coupled to the current,
the commutator and coefficient chain equal to one, but positive mass-squared
one with spectral weight one and massless-delta weight zero; it therefore
violates equation (43)'s zero-mass support.

The pole witnesses retain the mechanism distinction from p. 970. A vacuum
expectation vector `(1, 0)` has perpendicular field `(0, 1)` and nonzero
one-particle residue while boson-mass anisotropy and two-boson residue are
zero. Conversely, a nonzero boson-mass-anisotropy value and two-boson residue
can coexist with zero vacuum-expectation, perpendicular-field, and one-particle
residues. No proposition pair, pole-lane status enum, or `Unit`-carrier truth
table replaces these physical distinctions.

## Independently Audited Source-Valued Spectrum Witnesses

The shared neutral route still selects only symmetry, phase, spectrum, and
their required relations. Its independently governed physical countermodels
now additionally expose four genuinely different source-valued mechanisms.

Goldstone-Salam-Weinberg's stationary witness has vacuum `(3,4)`, broken
direction `(-4,3)`, and Hessian `[[9,12],[12,16]]`; both Hessian rows
annihilate that nonzero direction, and the zero-momentum inverse propagator
is its negative. A separate conserved-current witness has nonzero
commutator and pole residue `5`, invariant momentum square zero, and an
explicit one-particle bridge. Singular inverse propagators are not promoted
to physical-particle proofs, and universal control of formal charge
integrals is explicitly rejected.

Nambu's witness separates a quasiparticle gap `2`, a two-quasiparticle
threshold `4`, and a neutral collective-pair energy `0`. Its bare and
collective longitudinal kernels `3` and `-3` cancel while transverse
Meissner response remains `2`. Anderson's independently coupled spectrum
instead retains `K = n e^2/M = 1`, plasma-frequency square `4 pi`, and
finite-momentum frequency square `4 pi + 1`; the neutral matter mode is not
a member of that final coupled spectrum.

The Maxwell witness now has its own selected electric one-form global
symmetry, Coulomb phase, shifted electric-flux vacua, massless photon, and
gauge-invariant spectrum. In four dimensions its charged Wilson operator is
one-dimensional, the generator support and conserved-current degrees are
both two, and its Wilson response has zero area coefficient but nonzero
perimeter coefficient. Separate Wilson and 't Hooft charges `(1,0)` and
`(0,1)` retain the electric-magnetic mixed anomaly and prohibit simultaneous
gauging. None of this breaks local gauge redundancy or claims that every
higher-form symmetry is anomalous.
