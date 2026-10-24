# Anderson 1963 Plasmons, Gauge Invariance, and Mass

## Primary Source

- P. W. Anderson, *Plasmons, Gauge Invariance, and Mass*, Physical Review
  130 (1963), 439-442.
- DOI: `10.1103/PhysRev.130.439`.
- `references/paradigm/symmetry/anderson-1963/` contains the
  publisher-hosted original article and provenance record.

## Target

Parse nine logical routes:

1. the broken superconducting matter system before long-range gauge
   interaction;
2. the zero-mass collective mode in that uncoupled matter spectrum;
3. the self-consistent plasma response and finite-frequency pole, retaining
   equations (4), (7), and (8) as value-level relations
   `K = n e^2 / M`, `m^2 = -p^2 = 4 pi K`, and
   `m^2 = omega^2 - k^2 = omega_p^2` with
   `omega_p^2 = 4 pi n e^2 / M`;
4. coexistence of gauge invariance, conservation, and absence of
   low-frequency transverse propagation;
5. the bare-response pole criterion placing zero-mass support in the
   undressed matter spectrum;
6. conversion of the uncoupled Goldstone mode into a finite-mass plasmon in
   the interacting physical spectrum;
7. separation of a noninvariant matter representation from gauge-invariant
   observable response;
8. the qualified massive-vector-boson analogy;
9. the unresolved non-Abelian and baryon-conservation extension.

## Logical Cautions

- The uncoupled matter spectrum and final interacting physical spectrum are
  different objects.
- Gauge invariance and charge conservation do not definitionally imply a
  massless observable vector mode.
- The paper's language that superconductivity "violates gauge invariance" is
  represented as noninvariance of the matter-state description, separately
  from gauge invariance of observable response.
- The Goldstone result is applied to the matter spectrum before the
  electromagnetic interaction.
- The paper's bare-response pole criterion concludes only that the undressed
  matter spectrum extends to zero mass; it does not assert a zero-mass
  excitation in the dressed physical spectrum.
- Long-range Coulomb coupling and a dynamical electromagnetic field are
  explicit premises of the finite-frequency mode-conversion route.
- The plasma example is nonrelativistic and has inequivalent longitudinal and
  transverse dispersions.
- The relativistic massive-vector comparison is an interpretation, not the
  calculated plasma result itself.
- Non-Abelian gauge groups are not analyzed and a finite-mass model of baryon
  conservation is not established.

## Lean Semantics

`PhysicsLogic/Papers/Anderson1963.lean` defines paper-local matter systems,
gauge fields, symmetries, states, modes, and two distinct spectra. Response
equations and Coulomb mode conversion remain explicit proposition-valued
calculation hypotheses.

The plasma branch now also keeps Anderson's printed p. 440 conductor-pole
content as `PlasmaPoleFormulaReadout` and
`EquationsFourSevenAndEightPlasmaPoleFormulaAt` rather than treating a
named finite-frequency pole as enough. The selected carrier density, charge,
mass, response coefficient, pole momentum square, pole mass square, wave
number square, angular-frequency square, and plasma-frequency square are
typed real values. `PlasmaResponseCalculation` must emit the equation
bundle before the gauge-invariant massive-response route can consume it. The
full tensor response algebra of equations (1)-(3), (5), and (6) remains an
explicit imported calculation rather than being silently replaced by this
scalar pole readout.

The finite-frequency countermodel now keeps genuine partial output data:
positive carrier density and mass, nonzero charge, and positive
plasma-frequency square. Its response coefficient is deliberately zero, so equation
(4)'s `K = n e^2 / M` fails and the pole package cannot be reconstructed.
No constant proposition or formula-label truth table is used.

Implication-valued Goldstone, plasma-response, Coulomb-conversion, bare-pole,
and analogy contracts remain independent hypotheses rather than consequences
of their own antecedent setups. The gauge, conversion, and analogy routes
reconstruct their complete setups from certified predecessor outputs plus
genuinely local inputs; they do not accept predecessor-bearing full setups
again as fresh assumptions.

`Coverage.lean` now makes those genuinely local inputs explicit source-map
claims: gauge invariance plus charge conservation, Coulomb/gauge mixing plus
the fermion gap, and the nonrelativistic unequal-dispersion qualification are
introduced premise-free before being combined with certified response or
Goldstone outputs. Every nonempty-premise step reconstructs its physics from
the checked premise map. In particular, the gauge-invariant massive-response
step assembles the certified finite pole and low-frequency exclusion with
retained invariance and conservation; it does not accept the plasma
calculation again as a hidden extra input.

The uncoupled matter route independently realizes
`Framework/BrokenSymmetrySpectrum.lean`, completing the second-paper test
against Goldstone-Salam-Weinberg 1962. The Coulomb conversion route and
Nambu 1960 independently realize
`Framework/BrokenSymmetryModeConversion.lean`. The stronger shared theorem
is output-led: it retains exact selection for Anderson's conversion model and
embedded Goldstone-spectrum child plus the direct nonvacuous spectrum change.
The complete dependency from spontaneous breaking and the uncoupled Goldstone
spectrum to the separately calculated finite-frequency mode is reconstructed
from those outputs. The lower-level conversion is likewise exact selected
semantics plus the direct generic endpoint. Anderson's field equations,
plasma response, fermion gap, and massive-vector interpretation remain
paper-local.

The uncoupled matter theorem first packages Anderson's broken-phase setup and
uncoupled Goldstone calculation as a named
`GoldstoneSpectrumRouteApplicableAt`. Its output-led established spectrum
result directly exhibits the moved vacua and the zero-mass collective mode in
the uncoupled matter spectrum before the separate Coulomb conversion argument
begins; the route remains reconstructible from that output.
Its theory/model/world grounding identifies the theory with the selected
superconductor and the represented world with the uncoupled matter spectrum.
The broken, Coulomb-decoupled matter setup is required to ground that scoped
model, while the Goldstone calculation and its mode output remain independent.
The
grounding transfers none of the later finite-frequency conversion physics.
`broken_symmetry_spectrum_model_retains_paper_selected_data` certifies that
the named model is exactly context-induced at Anderson's selected symmetry,
superconducting phase, and uncoupled matter spectrum, retaining all six
shared relation families rather than only object labels. The uncoupled
Goldstone mode is still supplied by Anderson's calculation rather than stored
as a selector in the spectrum context.
The paper-local `UncoupledGoldstoneResult` retains Anderson's selected mode
and its membership in the uncoupled spectrum before projection to the shared
existential `HasGaplessModeInSpectrumAt`.
The same uncoupled broken-matter setup directly realizes the neutral
continuous exact-symmetry predicate with a moved phase state: the selected
symmetry relates the superconducting vacuum to the paper's distinct
transformed vacuum, and both remain in the declared uncoupled
superconducting phase. This adapter neither classifies that transformation as
physical nor identifies the relation-level witness with absence of a
self-image without separate premises.
`uncoupled_superconductor_realizes_every_shared_goldstone_spectrum_claim`
certifies all six claims of the established uncoupled route, and
`grounded_uncoupled_matter_spectrum_transfers_every_shared_claim` transfers
exactly those claims to the selected superconductor and matter spectrum.
`uncoupled_superconductor_exhibits_nonvacuous_broken_phase_and_mode` further
exhibits Anderson's distinct symmetry-related matter vacua and the concrete
zero-mass collective mode in the uncoupled spectrum before Coulomb coupling.
`uncoupled_matter_inputs_realize_structural_goldstone_spectrum_explanation`
formalizes precisely that restricted explanatory claim. It does not move the
mode into the interacting physical spectrum or absorb the later plasmon
conversion into the shared Goldstone structure.
`uncoupled_matter_inputs_realize_source_structural_goldstone_spectrum_explanation`
retains Anderson's distinct uncoupled-matter derivation without making it part
of the ordinary explanation.

The separate conversion adapter must use a proof-free calculation containing
the selected Goldstone mode, plasmon mode, uncoupled and interacting spectra,
electromagnetic field, and superconductor together with all eleven exact
spectrum, interaction, and conversion relation families. Its exact-retention
certificate and theory/model/world grounding require the selected
`SuperconductingConversionSetup`: the uncoupled gapless mode, Coulomb
absence/activity split, and electromagnetic coupling. The named
`superconducting_conversion_setup_realizes_selected_mode_conversion_setup`
theorem realizes exactly the selected shared setup from those premises. The
fermion gap and conversion calculation remain explicit downstream premises. The final
grounded theorem must combine that setup-bounded grounding with the complete
uncoupled Goldstone and conversion routes; it must not infer a generic Higgs
mechanism or the paper's relativistic analogy.
`superconducting_conversion_exhibits_nonvacuous_shared_mode_conversion`
first exposes the generic direct two-spectrum endpoint: distinct zero-mass and
plasmon modes, distinct uncoupled and interacting spectra, active coupling,
and replacement of the original mode, without yet claiming a Goldstone
origin.
`superconducting_conversion_realizes_mechanistic_mode_conversion_explanation`
then projects exactly this generic endpoint to the mature typed mechanistic
interface. The original matter mode is the component, electromagnetic
coupling is the activity, the uncoupled/interacting spectra supply the
organization, and plasmon replacement is the phenomenon. The theorem neither
uses Goldstone provenance nor promotes Anderson's particle-physics analogy to
a generic Higgs mechanism.
`plasma_response_and_superconducting_gauge_mixing_realize_source_mechanistic_mode_conversion_explanation`
retains Anderson's distinct source route. It executes the self-consistent
electron-plasma response, the undressed-spectrum pole criterion, and the
uncoupled Goldstone calculation before deriving the superconducting
conversion setup from local electromagnetic and long-range-Coulomb premises.
It consumes neither the established shared conversion nor the ordinary
mechanism.
`broken_matter_coulomb_route_exhibits_nonvacuous_two_spectrum_conversion`
then retains the direct nonvacuous broken-symmetry spectrum together with
that generic conversion. It therefore exhibits distinct symmetry-related
matter states, distinct zero-mass and plasmon modes, and distinct uncoupled
and interacting spectra, with the original mode absent from the final
spectrum as stated on journal pp. 441-442.

`conductor_pole_undressed_goldstone_and_gauge_mixing_realize_source_sensitive_mode_conversion`
now composes those independently sourced Goldstone and conversion arguments
only after proving Anderson's additional paper-local joining derivation. That
join keeps the ordinary electron-conductor calculation separate from the
broken superconducting matter system: it retains printed equations (4), (7),
and (8), conducting response, the self-consistent induced field, preserved
gauge invariance and charge conservation, longitudinal and transverse plasma
modes, and the Coulomb-absent versus Coulomb-present superconducting spectra.
Its explicit nonrelativistic and unequal-dispersion scope does not prove a
relativistic vector-boson theory; its program scope explicitly withholds
non-Abelian and baryon-conservation models. The common finite plasmon cannot
therefore stand in for Nambu's matched Ward vertex, neutral acoustic
dispersion, or Coulomb polarization resummation.

The paper-local response criterion remains outside the shared conversion
framework. `UndressedResponseSpectrumCriterion` explicitly maps a bare
zero-mass response pole, under absence of long-range Coulomb coupling, to
zero-mass support in the selected undressed matter spectrum.
`bare_response_pole_places_zero_mass_support_in_undressed_spectrum` applies
that criterion without pretending to derive the response calculation.
`undressed_zero_mass_support_need_not_survive_in_physical_spectrum` then
combines this undressed conclusion with the separately calculated
Coulomb-converted physical spectrum, preserving Anderson's central distinction
instead of treating "massless before coupling" and "massless physically" as
the same proposition.

`SourceMap.lean` records nine routes. `Coverage.lean` interprets every atom
and proves a semantic certificate for every route.

The semantic route boundary is uniform across those nine routes. Each route
is certified from its declared dependency closure, while
`all_routes_are_semantically_realizable` starts from the fourteen raw
matter, response, conversion, representation, analogy, and scope inputs and
constructs every route certificate in source order. A predecessor certificate
only establishes availability; it is never accepted as a fresh physical
premise.

## Source-Valued Normal Plasma, Screening, And Gravitational Scope

An independently inhabited instance of equations (4), (7), and (8) uses
`n=1`, `e=2`, `M=1`, `K=4`, and `omega_p^2=16pi`. At selected momentum
`p^2=4pi`, the self-consistent denominator is `20pi`. External field `5`,
induced field `-4`, total field `1`, and current `-4` satisfy both the
field equation and the dressed ratio `A_total/A_external=1/5`. One
longitudinal and two transverse modes share their long-wavelength threshold;
their finite-momentum squared frequencies are separately `20pi` and `25pi`.

The original article explicitly states that a normal plasma's final matter
spectrum still reaches zero frequency. Accordingly, the normal conductor has
matter gap `0` despite gauge-sector gap `16pi`. The distinct superconducting
comparison has matter gap `4` and gauge-sector gap `16pi`; its uncoupled
Goldstone mode has gap `0`, while the converted physical mode has gap
`16pi`. Representation noninvariance does not produce any observable
gauge-symmetry violation.

The conducting spectral sum is `1`, so `Z=1-1=0`, whereas the ordinary
polarizable sum `1/2` gives `Z=1/2`. Bare charge `1` becomes localized
charge `0` plus surface charge `1`; the particle count remains `3` before
and after. The singularity is present at zero momentum and absent at the
selected nonzero momentum.

Anderson's gravitational analogy has positive scale `4pi G rho` but signed
mode frequency square `-4pi G rho`: the attractive interaction yields an
instability, not a positive massive excitation. The count `3 phonons+2
gravitons=5 tensor polarizations` therefore supplies no stable graviton.
Non-Abelian and baryon-gauge constructions both remain unestablished.
All numerical choices are reconstructed physical instances rather than
numbers attributed to the source. The independent fidelity certificate now
contains **thirty-four inhabited Anderson conductor boundaries**.

## Non-Goals

- proving dielectric response or dispersion relations;
- defining a generic superconductor or gauge theory;
- treating gauge redundancy as an observable broken physical symmetry;
- identifying every finite-frequency collective mode with a
  broken-symmetry conversion route;
- claiming that Anderson established a non-Abelian particle-physics model.

## Acceptance

- The original article is archived and checksum-audited.
- `routes_have_exact_predecessor_graph` fixes the direct source graph, and
  the exhaustive coverage theorem rebuilds its transitive closure from raw
  paper-local inputs rather than assumed route certificates.
- Matter and physical spectra are explicitly distinct.
- The uncoupled Goldstone route uses the shared spectrum framework.
- The uncoupled broken-matter setup realizes continuous exact symmetry with a
  moved phase state through its source-mapped distinct-vacuum witness, with
  both endpoints retained in the superconducting phase scope.
- The established uncoupled route exhibits those distinct vacua together with
  a concrete zero-mass collective mode in the matter spectrum.
- The source-mapped uncoupled result retains the selected Goldstone mode and
  its uncoupled-spectrum membership rather than weakening immediately to an
  anonymous existential mode.
- The bare-response pole criterion has its own source-mapped route and places
  zero-mass support only in the undressed spectrum; the final checked contrast
  retains that support alongside the absence of zero-mass physical
  excitations.
- The conversion calculation is grounded only when the selected
  `SuperconductingConversionSetup` holds; the fermion gap and conversion
  outputs remain downstream. Its named setup adapter exposes this boundary
  directly to the shared framework.
- The full Goldstone-originated conversion route is a checked shared theorem
  and retains both the broken-symmetry and conversion calculations, while
  grounding alone does not reconstruct either route.
- The established lower-level conversion is output-led; its paper-local
  Coulomb/gauge-field conversion route is reconstructed from setup and direct
  outputs.
- The self-consistent plasma response, undressed-spectrum criterion,
  uncoupled Goldstone calculation, and local gauge-field-mixing premises
  derive the shared conversion setup and realize the source-sensitive
  mechanism without consuming the established endpoint or ordinary
  mechanism.
- The setup distinguishes Coulomb absence in the uncoupled matter spectrum
  from Coulomb activity in the physical interacting spectrum; neither status
  is inferred from the other.
- Gauge, conversion, and analogy setups are rebuilt from certified response,
  Goldstone-mode, pole, and three-mode outputs plus local hypotheses; their
  source-map dependencies are not merely decorative.
- The local gauge, conversion, and analogy hypotheses are themselves
  premise-free source-map claims before setup assembly, and coverage recovers
  every dependent conclusion from its declared `ClaimsHold` premise list
  rather than extracting atom witnesses from route certificates.
- The composed route exhibits distinct original and converted modes and
  distinct spectra, and removes the zero-mass matter mode from the interacting
  spectrum rather than merely retaining an implication-valued calculation.
- `grounded_broken_matter_conversion_transfers_every_shared_claim` transfers
  the complete Goldstone-originated conversion route to the selected theory
  and represented superconductor.
- Gauge invariance, conservation, finite-frequency response, and mode
  conversion terminate in substantive checked theorems.
- Equations (4), (7), and (8) are value-level propositions over the selected
  conductor readout, and the gauge-invariant finite-frequency conclusion
  consumes that checked formula claim.
- A finite readout countermodel keeps the valid carrier domain and finite
  plasma-frequency square while falsifying equation (4), blocking named
  finite-frequency outputs from supplying the printed pole formulas.
- The normal plasma's full final matter spectrum remains gapless even though
  its gauge sector is gapped; only the independent superconducting comparison
  removes all zero-mass physical excitations.
- Spectral saturation, vanishing conductor renormalization, surface-charge
  relocation, particle conservation, gravitational instability, and the
  unfinished non-Abelian and baryon programs are protected by thirty-four
  independently inhabited physical boundaries.
- The nonrelativistic and unresolved qualifications remain visible.
- Every claim and step has a primary-source page anchor and semantic
  realization.
- Source, policy, build, formal-logic, and axiom audits pass.
