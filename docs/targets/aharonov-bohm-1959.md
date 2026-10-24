# Aharonov-Bohm 1959 Formalization Target

## Primary Source

Y. Aharonov and D. Bohm, *Significance of Electromagnetic Potentials in the
Quantum Theory*, *Physical Review* **115** (1959), 485-491.

The original APS journal PDF is archived as:

- `references/paradigm/quantum-mechanics/aharonov-bohm-1959/aharonov-bohm-1959.pdf`
- DOI `10.1103/PhysRev.115.485`
- SHA-256
  `b45637d30d32793825a168ea742df9197642d3452aada86386e5fba829086894`

No author TeX is known. Source anchors use the original journal pagination.

## Required Formal Content

`PhysicsLogic/Papers/AharonovBohm1959.lean` must distinguish and connect:

1. the classical field-only equations of motion from the potential-dependent
   quantum canonical equation;
2. gauge invariance from elimination of potentials;
3. the single Faraday-cage phase, which has no observable consequence by
   itself;
4. the split-packet, two-tube scalar-potential experiment;
5. potentials varied only while each packet is deep inside its tube, so no
   field acts on the packet;
6. the integrated scalar phases, retaining
   `S_1 = e integral phi_1 dt`,
   `S_2 = e integral phi_2 dt`, and the observable relative phase
   `(S_1 - S_2) / hbar`, together with coherent recombination and the
   force-free interference conclusion;
7. the relativistic closed-spacetime-loop organization of scalar and vector
   potential phases;
8. the split-beam magnetic experiment around a shielded solenoid;
9. the multiply connected exterior region, branchwise gauge removal, and
   failure of one globally single-valued gauge removal for generic flux;
10. the circulation-flux relation and relative magnetic phase, retaining the
    Gaussian-units value formula
    `Delta S / hbar = (e / hbar c) integral A dx = e Phi / hbar c`
    with explicit circulation, flux, phase, charge, reduced Planck constant,
    and light-speed values;
11. gauge invariance of the closed-loop phase;
12. coherent recombination and the flux-dependent fringe shift;
13. the paper-predicted dependence of the selected interference outcome on
    enclosed flux, with the phase retained as a calculational mediator rather
    than a uniquely selected physical cause;
14. preservation of the effect after a perfectly reflecting barrier excludes
    the electrons from the field region;
15. the periodic shielded-flux grating and its diffracted-momentum shift;
16. the proposed practical electron-interference test;
17. flux variation within one exposure and the qualified estimate that the
    transient induced electric field can be negligible;
18. the fixed-flux, zero-radius exact scattering setup;
19. the fractional-order Bessel expansion, incident-current condition,
    incident/scattered asymptotics, and flux-periodic cross section as an
    explicit imported calculation;
20. vanishing integer-flux and maximal half-integer-flux scattering;
21. single-valuedness of the exact wavefunction and recovery of the two-side
    phase difference when diffraction is neglected;
22. the final distinction between gauge-invariant physical effects and
    gauge-dependent representatives;
23. the two interpretive directions proposed by the authors: a nonlocal
    field account or a local theory with physically effective potentials;
24. the fact that the paper does not select one of those interpretations;
25. the deferred indefinite-charge gauge observable and superconductivity
    connection.

## Shared-Layer Decision

Aharonov-Bohm 1959 and Berry 1984 independently demonstrate the narrow shared
`PhysicsLogic.Framework.FieldFreeMagneticInterference` pattern:

- a charged quantum state has two coherent alternatives in an accessible
  region;
- the magnetic-field support is excluded from that region and the field
  vanishes throughout it;
- the alternatives compose a closed circuit enclosing the field support;
- a paper-local circulation calculation identifies the enclosed flux and a
  gauge-invariant relative phase;
- a separate coherent-recombination calculation makes interference depend on
  that phase;
- a separate interpretation bridge makes the observed interference depend on
  enclosed flux.

Aharonov and Bohm realize the alternatives with electron beams around a
shielded solenoid. Berry realizes them with transported and reference boxes
around a flux line and explicitly notes that his exact construction need not
be adiabatic.

The Aharonov-Bohm adapter constructs one named shared model retaining the
twelve selected objects and all seventeen route-used relation families. A
definitional theorem certifies those exact semantics before route assembly.
The paper's local quantum-electromagnetic theory and shielded experiment
ground that same model through a named adapter from
`MagneticInterferenceSetup` to the shared selected field-free setup. Grounding
requires that physical setup but remains independent of the phase calculation,
observation calculation, interpretation bridge, and completed shared result.
The established shared proposition records the realized setup and outputs;
the implication-valued calculation route is reconstructed from them.

The source-anchored adapter from original Physical Review pp. 486-487 also
proves `NonvacuousFieldFreeMagneticInterferenceAt` from the established
route plus explicit distinct-path and selected gauge-equivalence witnesses.
This keeps the shielded field-free setup, two genuinely different beam paths,
closed-loop flux phase, recombination, and flux-dependent fringes together at
one model, while preventing the universal gauge-invariance clause from being
satisfied by an empty gauge orbit.

The same pp. 486-487 inputs now realize the typed source token
`shieldedSolenoidSplitBeamClosedLoopPhase`. Its proposition-valued relation
contains only `MagneticInterferenceSetup`, the branch-wavefunction and
closed-loop `MagneticPhaseCalculation`, the recombination calculation, the
phase-to-flux interpretation, and explicit unequal-path and selected-gauge
witnesses. It contains no `MagneticInterferenceResult`, shared route,
established endpoint, or explanation. The adapter first reconstructs the
shared route and then proves
`DirectSourceStructuralFieldFreeMagneticInterferenceExplanationAt` directly.
The shared false-source countermodel keeps the complete field-free
interference phenomenon and ordinary explanation while denying derivation
provenance.

That direct route must additionally realize
`RepresentativeIndependentInterferometricFluxPhaseAt`. The selected field-free
region, excluded support, confined field, and flux form one physical
configuration represented by the selected gauge orbit of vector potentials;
the closed-loop phase must agree across every represented potential. The
phase/flux coupling, coherent recombination, and phase- and flux-sensitive
readouts remain separate obligations. A generic countermodel must retain the
representative-independent phase while denying those readouts, and no theorem
may infer that gauge-related local potentials are distinct physical states or
that the proposed experiment was performed.

The shared component excludes the scalar-potential experiment, exact
scattering cross section, solenoid-grating momentum shift, adiabatic theorem,
Berry curvature, spectral degeneracies, and any universal interpretation of
electromagnetic potentials.

The magnetic route also realizes the clause-exact coherence paradigm. Its
`CoherenceContext` contains only the coherent beam, phase-erased comparator,
their common upper/lower path components, and the interference prediction
relation. The interference witness consumes both description relations before
refuting prediction equivalence. It contains no fictitious preparation,
nonselective reduction, possible-outcome, or realized-history relation.

The practical route also directly exercises `Paradigm/Causality.lean`. A
paper-local intervention selects the enclosed flux and distinguishes a
reference pattern from the flux-dependent pattern. It counts as controlled
only after the practical setup establishes an available electron-optics
implementation and a within-exposure comparison, and the assessment makes
the transient induced-electric-field channel negligible. The magnetic route
supplies the predicted flux dependence; the practical route supplies the
intervention controls. The closed-loop phase remains a separately named
calculational mediator. It is not used to realize
`Paradigm/ExplanationModes.CausalExplanationContext`, because pages 490-491
leave the nonlocal-field and local-potential causal interpretations open. The
intervention context also sets `observedTogether` to false, preserving the
paper's statement that a direct experiment had not yet been completed.

## Acceptance Criteria

- Every substantive claim and inference has an original-paper anchor.
- All eight routes terminate in checked Lean theorems and have exhaustive
  semantic realization.
- Only the covariant, practical, and interpretation routes consume genuine
  predecessor outputs through checked premise maps. Route certificates certify
  predecessor availability only. Shielding, grating, and exact scattering
  remain independent technical branches rather than inheriting unrelated
  earlier results by paper order.
- Coverage reconstructs every substantive result from its checked premise
  map, and the exhaustive theorem begins from raw paper-local inputs rather
  than pre-supplied route certificates.
- All routes use one dependency-aware certification boundary; root routes
  explicitly certify an empty dependency list rather than taking a separate
  legacy shortcut.
- Function-shaped phase, observation, shielding, grating, practical,
  scattering, and interpretation contracts remain independent hypotheses;
  physical outputs consume the selected setup and contracts only where the
  paper applies them.
- The magnetic route keeps phase calculation, coherent-recombination
  observation, and phase-to-flux interpretation as three distinct claims;
  flux-dependent interference requires all three together with the field-free
  setup.
- `PrintedScalarTwoTubePhaseFormulaAt` retains the positive `hbar`
  domain, both charge-weighted time integrals, and the selected relative
  phase. `scalar_potential_result_retains_printed_two_tube_phase_formula`
  and `scalar_result_atom_retains_printed_two_tube_phase_formula` keep
  it attached to the scalar result rather than only a named time-integral
  relation. `equal_scalar_time_integrals_give_zero_relative_phase`
  checks the source formula's equal-integral/no-relative-shift consequence.
- `PrintedShieldedFluxPhaseFormulaAt` retains the positive denominator
  domain, circulation-flux equality, and both value-level forms of the
  closed-loop phase. The checked theorem
  `magnetic_phase_calculation_retains_printed_shielded_flux_formula`
  exposes it from the same selected magnetic setup and phase calculation
  contract used by the interference route.
- The scalar and magnetic effects remain separate.
- Field-free motion is not treated as sufficient for a phase or interference
  effect.
- Reduced value countermodels reject named scalar- and magnetic-phase
  calculations that do not satisfy the printed two-tube phase or
  `e Phi / hbar c` relations. The scalar witness retains positive `hbar`,
  nonzero charge, and both packet-action equalities; the magnetic witness
  retains positive `hbar,c`, nonzero charge and flux, and equal circulation
  and flux. Only the corresponding phase equality is falsified.
- Gauge invariance is not identified with a unique potential representative.
- Representative independence is not identified with an interferometric
  readout; the shared countermodel separates them.
- The approximate two-beam argument is not treated as the exact scattering
  calculation.
- The practical experiment remains a proposal with a controlled
  contamination estimate, not a reported observation.
- The predicted controlled-dependence theorem consumes the magnetic result,
  practical availability, within-exposure comparison, and induced-field
  control, while its observation relation remains false.
- Raw outcome-support change without control of an alternative physical
  channel is not accepted as interventionist influence.
- The gauge-invariant phase is retained as calculational mediation without
  being promoted to a uniquely selected physical causal mechanism.
- The interpretation fork remains an interpretation with deferred
  obligations, not a derived ontology.
- The interpretive assessment states that the nonlocal-field and
  local-potential directions are distinct. Its shared epistemic-status
  adapter proves that both are proposed and neither is uniquely selected,
  without asserting empirical equivalence or equal plausibility.
- The shared magnetic route is exposed separately from its established
  conclusion and theory/model/world grounding.
- Grounding the selected model cannot manufacture the magnetic calculation
  route, and changing any retained model field invalidates exact retention.
- The shared magnetic route also has a direct nonvacuity certificate anchored
  to pp. 486-487. Its distinct-path and selected gauge-orbit witnesses are
  explicit, and the generic finite witness loses the direct route under every
  one of twelve selected-object mutations and seventeen relation-family
  mutations.
- The source-sensitive explanation is obtained from the raw split-beam
  source relation and shared route, never from `MagneticInterferenceResult`,
  an established endpoint, or the ordinary explanation.
- A named certificate transfers every retained field-free magnetic
  interference claim to the selected quantum electromagnetic theory and
  shielded experiment.
- Source, policy, build, formal-logic, and axiom audits pass.
