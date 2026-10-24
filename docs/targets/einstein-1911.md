# Einstein 1911 Formalization Target

## Primary source

Albert Einstein, *Über den Einfluß der Schwerkraft auf die Ausbreitung des
Lichtes*, Annalen der Physik 35 (1911), 898-908.

The archived original is:

- `references/paradigm/spacetime/einstein-1911/einstein-1911.pdf`

This is the University of Augsburg scan of the original German article. No
author TeX exists. Source anchors use the original journal pagination.
The ray-deflection route is anchored in section 4, especially pages 906-908.

## Required formal content

`PhysicsLogic/Papers/Einstein1911.lean` must distinguish:

1. a distinct-body, body-indexed universal-free-fall comparison in a
   homogeneous gravitational field, with free-fall-result equality explicit;
2. mechanical equivalence with a uniformly accelerated gravity-free frame;
3. the additional hypothesis extending that equivalence to all physical
   processes;
4. the limitation that one accelerated frame does not eliminate an arbitrary
   gravitational field;
5. radiation transfer between stationary locations at different potentials;
6. the Doppler and cyclic-energy calculations leading to gravitational mass
   of energy equal to inertial mass;
7. frequency comparison by equal local clocks at different potentials;
8. the accelerated-frame Doppler calculation and its transfer by the
   equivalence hypothesis;
9. the literal first-order frequency relations
   `nu_1 = nu_2 (1 + gamma h / c^2)` and
   `nu_1 = nu_2 (1 + Phi / c^2)`, with their selected frequency,
   acceleration-height, potential, and reference-speed readouts bound to the
   paper's physical comparison;
10. the reported solar relative-redshift relation
    `(nu_0 - nu) / nu_0 = -Phi / c^2 = 2 / 10^6`, with the potential
    identity derived from equation (2a) and nonzero emitted frequency rather
    than imported as an additional assumption, and positive redshift proved
    equivalent to negative potential difference;
11. unequal local clock rates and the predicted solar spectral redshift;
12. pressure and temperature line shifts as an independently supplied
    empirical obstacle to a conclusive solar test, not an output of the
    frequency calculation;
13. position-dependent coordinate light speed after choosing one stationary
    coordinate time, together with the literal printed first-order equation
    `c = c_0 (1 + Phi / c^2)` retained with the paper's own local-speed
    denominator;
14. the Huygens construction for a transverse light ray, including the local
    wavefront increment and the two curvature-per-path-length expressions
    `-(1/c)(partial c / partial n')` and
    `-(1/c^2)(partial Phi / partial n')`;
15. the literal path-integral equation
    `alpha = -(1/c^2) integral (partial Phi / partial n') ds`,
    the point-mass solar reduction
    `alpha = 2 k M / (c^2 Delta)`, and the reported
    `4 / 10^6 = 0.83 arcseconds` magnitude;
16. the first-order solar deflection value of 0.83 arcseconds and eclipse
    testability;
17. the paper's explicit first-order and foundational qualifications.

## Shared framework extraction

Einstein 1911 and Einstein 1916 independently realize
`Framework/GravitationalFrequencyShift.lean`.

They also independently realize the narrower accelerated-frame inference in
`Framework/AcceleratedFrameGravity.lean`. The 1911 adapter maps the declared
homogeneous-field/accelerated-frame setup and universal free fall into the
shared route; the mechanical calculation supplies free-fall motion agreement
through one bridge and mechanical equivalence through a second bridge. This
extraction stops before the separate
hypothesis extending mechanical equivalence to all physical processes.

Einstein 1911 also directly realizes
`Paradigm/EquivalencePrinciples.lean`. Its paper-local universal-free-fall
predicate is not an opaque label: it requires two distinct free bodies and
equality of the free-fall result for every pair of free bodies in the selected
gravitational frame and regime. Together with the selected homogeneous-field
premise, this yields the shared nonvacuous weak-equivalence proposition. The
later extension from mechanical equivalence to all physical processes remains
a separate paper-local hypothesis and is not part of that realization.

The adapter constructs a named proof-free model retaining the two selected
frames, body, regime, and all four paper-local relation families, then proves
an exact semantic-retention certificate before shared route applicability.
The complete route also projects to
`einstein_1911_route_exhibits_nonvacuous_shared_accelerated_frame_gravity`,
which directly retains setup, universal free fall, reproduced motion, and
scoped mechanical equivalence at the selected model rather than relying on
vacuously true bridge implications.
Its theory/world grounding uses that certificate, the selected theory/world
identities, the comparison setup, and universal free fall. It contains no
mechanical calculation, bridge, output, or completed route.

`Einstein1911AcceleratedFrameDerivation` names the original homogeneous-field,
matched-acceleration mechanical comparison. Its realization relation contains
only `EquivalenceSetup` and `MechanicalEquivalenceCalculation`; checked
theorems derive shared applicability and both ordinary and source-sensitive
structural explanations from those raw inputs. Policy forbids the relation and
source explanation from consuming the established shared result or ordinary
explanation.

The shared component contains only:

- validity in a declared approximation regime;
- a static gravitational comparison between two physically distinct
  locations;
- local clocks of the same construction;
- transfer of a selected signal;
- a paper-local bridge establishing the frequency relation;
- separate clock-rate and spectral-shift interpretation bridges.

The adapter constructs `firstOrderFrequencyShiftModel` with the six selected
objects and the context's seven relation families, then proves
`first_order_frequency_shift_model_retains_paper_semantics` by exact equality.

The paper adapter proves a named complete shared-route applicability theorem
before invoking the common inference. The established result directly retains
the entire route, including the accelerated-frame frequency calculation and
the separate clock-rate and spectral bridges, rather than only their outputs.
It also proves the framework's stronger theory-model-grounded result: the
calculated frequency relation belongs to the selected comparison model. A
separate paper-local interpretation identifies the theory role as
equivalence-based first-order gravity and the represented world as the
selected stationary local-clock comparison. The combined theory/model bridge
retains the exact named model and complete technical route. The independent
grounding theorem uses the equivalence hypothesis and primitive validity,
stationary-comparison, same-kind-clock, and signal-transfer facts; it consumes
neither the Doppler calculation nor either interpretation bridge, route
applicability, or the established result. The adapter proves this grounding
explicitly before combining it with the technical result. This does not
remove the paper's explicit qualification that the solar spectral test is
inconclusive.

The complete accelerated-frame Doppler derivation and selected atomic source
remain paper-local. The scalar first-order optical formulas no longer remain
opaque: the paper-local
`FirstOrderOpticalFormulaReadout` retains equations (2), (2a), the solar
relative-redshift number, and equation (3), while
`FrequencyFormulaPackageAt` and `CoordinateLightSpeedFormulaPackageAt` bind
their values to the selected signal, locations, frame comparison,
description, and phenomenon.

The shared frequency framework now independently retains the same source
logic in an inhabited value-bearing readout: equations (2), (2a), and (3),
the difference between coordinate and locally measured light speed, the
explicitly assumed extension beyond homogeneous gravity, and the
pressure/temperature confounds that leave the solar `2 / 10^6` redshift
unconfirmed. Its ray counterpart retains the original Huygens increment,
potential-gradient curvature, point-mass reduction, `0.83`-arcsecond report,
and proposed but not completed eclipse observation. Controls reject a missing
Doppler or Huygens step, a false potential sign, a locally measured speed
substitution, omitted systematics, retrofitted spatial-metric bending, and
retrospective confirmation.

The deflection formulas are likewise no longer opaque. The paper-local
`FirstOrderDeflectionFormulaReadout` retains the p. 907 Huygens
wavefront/curvature logic, equation (4), the p. 908 point-mass integral
reduction, and the reported radian/arcsecond magnitude.
`DeflectionFormulaPackageAt` binds those values to the selected ray,
first-order description, solar phenomenon, and the same reference light
speed used by the earlier optical readout. The path integral remains a
selected readout rather than a technical calculus proof.

`first_order_clock_and_huygens_realize_source_sensitive_composed_solar_optics`
then composes the actual local-clock frequency shift with the actual
Huygens solar-ray deflection while preserving three independently realized
derivations. The first is the accelerated-frame Doppler comparison, the
second is the valid first-order transverse-ray/Huygens calculation, and the
third is the paper-local optical handoff retaining the frequency formula,
coordinate-speed equation, deflection formula, and exact `0.83`-arcsecond
value. Both child models must equal their context-selected models. Neither
their ordinary composed result nor their two source-sensitive explanations
can replace the independent optical-handoff argument.

## Value-Level Countermodel Audit

The checked witnesses retain the paper's first-order physical
distinctions. The optical witness preserves the positive-speed/nonzero-
frequency domain, acceleration-potential identification, equations (2)/(2a),
and the printed solar `2 / 10^6` relative redshift while falsifying the
independent coordinate-speed equation (3). The deflection-formula witness
preserves the valid domain, wavefront increment, local curvature, equation
(4), and point-mass reduction while falsifying the independently reported
solar magnitude.

The equivalence witness has distinct gravitational and accelerated frames,
two distinct free bodies, equal acceleration value one for both bodies and
both frames, and one mechanically matched process; two physical processes are
selected but only one is matched, and an arbitrary field has two components
while one frame eliminates only one. The empirical fidelity witness uses
two additive shift decompositions for the same synthetic relative record
`2 / 10^6`: one has only a gravitational contribution; the other has zero
gravitational shift and pressure and thermal contributions `1 / 10^6`
each. Both satisfy the same total-contamination bound `2 / 10^6`.
Consequently those retained constraints entail neither positive gravity
nor its negation. A strictly smaller contamination bound supplies the
missing identification condition, and the calibrated class is inhabited.
These are diagnostic records at the printed prediction's scale, not a
reconstruction of historical measurements or a spectroscopic line model.
The shared measurement-record interface also distinguishes the calibrated
positive sign from an exactly identified gravitational contribution. With a
contamination bound `1 / 10^6`, gravitational contributions `2 / 10^6` and
`1 / 10^6` can give the same `2 / 10^6` record, the latter with a pressure
contribution `1 / 10^6`. The eighth fidelity boundary retains a positive
`RecordConstrainsValueAt` but rejects every proposed exact
`RecordDeterminesValueAt`. This is conditional identification logic, not a
claim that the 1911 solar test achieved that calibration.
The older count-based readout remains only as a compatibility diagnostic;
it is not the independent fidelity matrix's empirical witness. The Huygens
witness has positive reference speed one, potential difference `-2 / 10^6`,
distinct lower and upper coordinate speeds `1 - 2 / 10^6` and one, phase-
point separation one, and time increment one, but zero normal derivatives,
curvature, path integral, and angle; the wavefront increment is nonzero while
its Huygens right-hand side is zero. No proposition pair, status enum, or
`Unit`-carrier truth table replaces these value-level distinctions.

## Acceptance criteria

- Every substantive source claim and inference has an original-paper anchor.
- All six routes terminate in checked Lean theorems and have exhaustive
  semantic realization.
- Universal free fall is a quantified equality over a free-body scope with a
  distinct-body comparison, not an opaque proposition or a vacuous universal
  conditional.
- The Einstein 1911 setup realizes the shared nonvacuous weak-equivalence
  proposition without supplying local Lorentz invariance, local position
  invariance, their distinct-frame and distinct-place comparison scopes, or
  the all-process equivalence hypothesis. In particular, it does not realize
  the shared nonvacuous Einstein-equivalence package.
- Full physical equivalence is not inferred from universal free fall alone.
- The arbitrary-field limitation is retained.
- The energy calculation remains an explicit theorem hypothesis.
- Implication-shaped mechanical, all-process, energy, frequency, coordinate
  speed, and Huygens contracts are declared as independent paper hypotheses;
  source-map result steps apply them to the exact setup and inherited outputs
  they require instead of manufacturing the contracts from their antecedents.
- Every nonempty-premise source-map step reconstructs its exact semantic
  inputs from `ClaimsHold`; route certificates establish predecessor
  availability but are not mined for physical witnesses.
- Dependent semantic routes receive the exact `routeDependencyIds` bundle
  computed from the source graph; the raw all-routes theorem constructs those
  bundles in dependency order and preserves the legacy exhaustive name only
  as an alias.
- Frequency shift, unequal clock rates, and spectral displacement remain
  distinct propositions connected by explicit bridges.
- The frequency calculation retains `FrequencyFormulaPackageAt`, including
  equations (2), (2a), the nonzero-frequency/positive-reference-speed domain,
  and the reported solar `2 / 10^6` relative redshift. The checked optical
  countermodel retains that domain, the acceleration-potential identification,
  equations (2)/(2a), and the solar value while falsifying the independent
  coordinate-speed equation (3); frequency comparison cannot manufacture the
  separate light-speed relation.
- The coordinate-speed calculation retains
  `CoordinateLightSpeedFormulaPackageAt`, including the source's own
  equation (3) denominator, rather than only a named potential-dependence
  relation.
- Source-map claims `frequencyFormula` and `lightSpeedFormula` are explicit
  route outputs with exact-premise retention steps, and semantic coverage
  reconstructs both from the checked calculation premises.
- The Huygens calculation retains `DeflectionFormulaPackageAt`,
  including the local wavefront increment, both local-curvature expressions,
  equation (4), the point-mass `2 k M / (c^2 Delta)` reduction, and
  the reported `4 / 10^6 = 0.83 arcseconds` magnitude. The checked
  deflection countermodel retains the valid domain, wavefront, curvature,
  equation-(4), and point-mass relations while falsifying the independently
  reported solar magnitude.
- Source-map claim `deflectionFormula` is an explicit route output with
  an exact-premise retention step, and semantic coverage reconstructs it from
  the checked Huygens calculation premises.
- A predicted redshift is not upgraded to a conclusive observation.
- `SolarSpectralEvidenceStatus` is a separate raw input to the independent
  `solarSpectralAssessment` route. Its only dependency step and epistemic
  status are `retainRedshiftStatus` and `openObligation`; neither frequency
  comparison nor coordinate speed nor deflection depends on this route.
  Changing only `spectralTestConclusive` leaves the actual frequency setup
  and calculation propositions unchanged, as checked by definitional
  equality rather than inferred from source-map labels.
- Position-dependent coordinate light speed does not itself perform the
  Huygens calculation.
- The deflection route keeps the transverse-ray and Huygens inputs local,
  inherits first-order validity from the certified frequency setup, and
  consumes the certified coordinate-light-speed result before the solar
  prediction or final theory-scope projection.
- Exhaustive semantic coverage starts from thirteen raw setup, calculation,
  hypothesis, limitation, empirical, and optical inputs and constructs all six route
  certificates plus their exact dependency bundles rather than assuming
  completed routes.
- The deflection remains first-order and does not become the later 1916
  value.
- The shared framework is consumed substantively by both Einstein papers.
- The accelerated-frame route consumes
  `accelerated_frame_gravity_model_retains_paper_semantics` before using the
  paper-local setup, free-fall premise, or mechanical calculation.
- The adapter exposes the complete shared applicability route separately from
  the final established frequency-shift result.
- The exact thirteen-component frequency-shift model is named and its semantic
  retention is checked before route applicability. Its context owns the
  first-order description, regime, lower and upper locations, signal, and
  redshift phenomenon, and the named model is that context's exact
  `selectedModel`.
- `first_order_frequency_shift_model_retains_all_physical_indices` exposes
  those six selections directly.
- `frequency_comparison_setup_realizes_shared_selected_setup` maps the
  paper's primitive stationary comparison to the exact shared pre-output
  grounding setup.
- The route and final established result retain the primary paper's distinct
  emitter and receiver locations; nominal comparison predicates cannot make a
  same-location model applicable.
- The frequency route projects to
  `NonvacuousGravitationalFrequencyShiftAt`, anchored at journal pp. 903-905,
  equations (2)-(2a) and their clock/spectrum interpretation. The shared
  finite witness and vacuity countermodel prevent implication-valued bridges
  without an actual comparison setup from counting as a frequency shift.
- `first_order_source_inputs_realize_structural_gravitational_frequency_shift`
  is now the ordinary pre-endpoint explanation: it needs exact selected
  semantics and the applicable shared route, but no provenance token.
- `first_order_source_inputs_realize_source_structural_gravitational_frequency_shift`
  separately retains the 1911 accelerated-frame Doppler-plus-equivalence
  derivation, so the ordinary explanation cannot certify its own source.
- The paper-local interpretation and grounding theorem are explicit; the
  shared calculation does not manufacture the theory or represented world.
- `first_order_frequency_shift_model_inputs_establish_theory_model_grounding`
  consumes that setup bridge but contains no frequency, clock-rate, spectral,
  route, or established frequency-shift output.
- The grounded frequency-shift certificate transfers every selected shared
  setup, calculation, clock-rate, and spectral claim to equivalence-based
  first-order gravity and the represented stationary comparison.
- The accelerated-frame certificate transfers exact selected semantics and
  every shared comparison, free-fall, motion-reproduction bridge, reproduced
  motion, equivalence bridge, equivalence, applicability, and
  established-result claim through
  `grounded_einstein_1911_accelerated_frame_gravity_transfers_every_shared_claim`.
- The complete accelerated-frame route projects to
  `einstein_1911_route_exhibits_nonvacuous_shared_accelerated_frame_gravity`;
  the shared false-setup countermodel and direct eight-component mutation
  audit prevent vacuous bridge implications or inert retained data from
  counting as realized accelerated-frame gravity.
- `einstein_1911_model_inputs_establish_theory_model_grounding` consumes the
  exact selected-model certificate, the source-declared `EquivalenceSetup`
  (including universal free fall), and interpretation inputs. It contains no
  mechanical-equivalence calculation, motion/equivalence output, or completed
  shared technical result.
- The grounded ray-deflection certificate separately transfers every shared
  setup, Huygens-calculation, nonzero, and established-result claim.
- The first-order ray route projects to the direct
  `NonvacuousGravitationalRayDeflectionAt` proposition, anchored at journal
  pp. 906-908; the shared finite witness and vacuity countermodel prevent
  implication-valued bridges without a setup from counting as a deflection.
- `first_order_huygens_source_inputs_realize_structural_gravitational_ray_deflection`
  uses the coordinate-light-speed, transverse-ray, Huygens, and calculation
  inputs to realize the ordinary structural explanation without consuming the
  established or nonvacuous endpoint.
- `einstein_1911_ray_deflection_source_derivation_makes_shared_route_applicable`
  reconstructs the shared route from the typed 1911 Huygens derivation, and
  `coordinate_light_speed_huygens_solar_deflection_realizes_source_structural_gravitational_ray_deflection_explanation`
  realizes the stronger source-sensitive explanation. The shared
  missing-derivation countermodel shows that a complete bending result,
  reconstructed route, and ordinary explanation do not recover this source
  relation.
- The ray-deflection route consumes an exact eight-component named model, and
  its theory/world grounding consumes first-order validity,
  position-dependent coordinate light speed, and the selected transverse ray,
  but no Huygens calculation, nonzero result, route, or
  established-deflection premise.
- `gravitational_ray_deflection_model_retains_all_physical_indices` exposes
  the description, regime, ray, and 0.83-arcsecond value. The lifted
  calculation must reject any description other than the selected
  first-order description.
- Source, policy, build, formal-logic, and axiom audits pass.
