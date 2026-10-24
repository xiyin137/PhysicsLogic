# Seiberg-Witten 1994

## Primary Source

- Nathan Seiberg and Edward Witten, *Electric-Magnetic Duality, Monopole
  Condensation, And Confinement In N=2 Supersymmetric Yang-Mills Theory*,
  hep-th/9407087v1, submitted July 15, 1994.
- Original author TeX:
  `references/seiberg-witten-1994/source-v1/9407087.tex`.
- Stable v1 PDF:
  `references/seiberg-witten-1994/seiberg-witten-1994-v1.pdf`.
- Original source bundle:
  `references/seiberg-witten-1994/seiberg-witten-1994-v1.tar.gz`.

The original paper, rather than a review or later lecture note, is the source
of every active route.

## Acceptance Criterion

- `bps_state_exhibits_nonvacuous_shared_charge_assignment` derives an
  inhabited electromagnetic charge route for an existing BPS state without
  assuming its masslessness, central-charge formula, or monopole identity.
- `Fidelity.fidelity_certificate` independently audits monopole-particle
  existence, magnetic-versus-electric locality, the exact solution,
  condensation, confinement, spectrum jumping, and seventeen independently
  inhabited physical boundaries without deriving its ledgers from the source
  map.

The formalization must distinguish the following claims and connect them by
checked Lean theorems:

1. the pure `N = 2`, `SU(2)` theory and its generic abelian low-energy
   description;
2. the obstruction to one globally positive electric coordinate and the use
   of local electric-magnetic duality patches;
3. concrete electromagnetic charges `(n_m,n_e)`, their Dirac pairing, and the
   exact central charge `Z = a n_e + a_D n_m`;
4. the infinity, monopole, and dyon monodromies and their matrix composition;
5. the infinity-monodromy explanation through the low-energy effective theta
   angle `theta_eff = 2 pi Re(da_D/da)`, Witten's electric charge
   `n_e + theta_eff n_m/(2 pi)`, the four-pi theta circuit,
   `T^{-2}` charge relabeling, and the separate charge-reversing `P` factor;
6. the exact three-singularity assumption: infinity, the monopole point, and
   the dyon point are pairwise distinct, all three are singular, and no
   additional selected singularity is admitted; together with the massless
   monopole and dyon assumptions at the two finite singularities, including
   the monopole-point scope `a_D(1) = 0` with the source-selected electric
   normalization `a(1) = 4 / pi`;
7. the elliptic curve, selected differential, period dictionary, deferred
   contour evaluation carrying those exact monopole-point values, and
   conditional uniqueness of the exact solution;
8. the `N = 1` mass deformation, exact local superpotential, separate F-term
   equations and D-flatness `|M| = |M_tilde|`, nonzero deformation `m`,
   nonzero `du/da_D`, and checked deduction of magnetic monopole
   condensation at `A_D = 0`;
9. separate physical bridges from the charged condensate to magnetic
   Higgsing, a mass gap, and electric confinement;
10. the microscopic `U(1)_R` anomaly leaving exact `Z8`, the separate
   mass-deformation restriction to exact `Z4`, the author-qualified
   spontaneous `Z4 -> Z2` expectation, and the independent two-vacuum
   calculation;
11. the wall-crossing caveat and the real-axis continuation from
    semiclassical solitons to the massless singularity states, with the
    real-axis paths, real electric period, purely imaginary magnetic period,
    and nonreal period ratio retained before the no-jump conclusion.

## What Counts As A Monopole

The active formalization may not use an uninterpreted particle atom as the
substance of the monopole claim. It must expose:

- charge `(1,0)` and nonzero magnetic charge;
- nonzero Dirac pairing with the electron `(0,1)`;
- an existing BPS hypermultiplet whose central charge is `a_D`;
- masslessness at the point where `a_D = 0`;
- the source-selected electric period `a(1) = 4 / pi`, which in particular
  is nonzero and is used with the charge and BPS formulas to exclude a
  simultaneous selected charge-`(0,1)` massless BPS state;
- the local monopole monodromy;
- the effective-theta/Witten-charge explanation of the `T^{-2}` infinity
  monodromy factor, rather than treating the infinity matrix as an
  unexplained label;
- elementary realization in the weak magnetic description;
- nonlocality with respect to the original electric photon, so the same light
  monopole is not silently treated as an elementary field of the original
  electric local description;
- a separate semiclassical gauge-potential and adjoint-Higgs configuration;
- finite energy and localized soliton behavior;
- `SU(2) -> U(1)` breaking at spatial infinity;
- the signed Bogomolny equation and boundary-energy saturation;
- degree-one asymptotic Higgs winding;
- nonzero quantized magnetic flux matching the magnetic charge;
- an explicit no-wall-crossing bridge to the infrared state.

Equality of charge labels alone does not identify states or local fields.

A four-pi effective-theta circuit does not leave the monopole's electric
charge label unchanged. The `T^{-2}` relabeling is required to preserve
Witten's physical effective electric charge, and the separate `P` factor
must not be silently folded into that relabeling.

## Explicit Inputs

The following remain named proposition-valued hypotheses:

- the exact minimal two-finite-singularity assumption, including pairwise
  distinct named points and exclusion of additional selected singularities;
- the massless-monopole/dyon interpretation;
- the nonzero electric period at the monopole point, retained separately from
  the vanishing magnetic period;
- the supersymmetry central-charge and BPS representation results;
- the one-loop and light-particle monodromy calculations;
- the effective-theta circuit and Witten electric-charge relabeling
  calculation;
- locality of an effective Lagrangian for mutually local elementary charges;
- nonlocality of the light monopole with respect to the original electric
  photon, separately from both monopole-dyon mutual nonlocality and the
  nonzero-electric-period exclusion of a light selected electron;
- infrared freedom of the magnetic theory;
- the contour and asymptotic period evaluation;
- uniqueness under the paper's global reconstruction assumptions;
- holomorphy and nonrenormalization of the deformed superpotential;
- the calculation producing the displayed F- and D-term equations;
- the magnetic-Higgs, mass-gap, and dual-superconductor principles;
- the semiclassical gauge-Higgs soliton construction and flux calculation;
- continuity of a BPS particle branch when no marginal-stability wall is
  crossed.
- the real-axis period analysis: paths from the semiclassical region to both
  finite singularities, real electric period, purely imaginary magnetic
  period, a calculation from those period-reality facts to a nonreal ratio,
  and a separate calculation from that analysis to no-jump continuation.

Their exact outputs must be used by downstream checked deductions.

## Required Routes

- `localDualityAndBPS`
- `singularityReconstruction`
- `exactSolution`
- `confinement`
- `vacuumMatching`
- `spectrumCaveat`

Every route must have a semantic realization theorem, and the exhaustive
coverage theorem must cover all six.

The premise-aware coverage boundary now applies to all six routes:
`localDualityAndBPS`, `singularityReconstruction`, `exactSolution`,
`confinement`, `vacuumMatching`, and `spectrumCaveat`. The local
route must introduce the pure-theory
asymptotic-freedom, quantum-`Z2`, and electric-metric calculations as
independent proposition-valued source contracts, then apply each contract to
the checked theory premise. The singularity route must likewise introduce the
original-electric-photon, Witten-effect, infinity-monodromy, monopole-loop,
mutual-locality, loop-composition, dyon-identification, duality, and
infrared-freedom contracts independently. The exact route must independently
introduce the curve/differential/period construction, analytic period
evaluation, conditional uniqueness, and BPS mass-dictionary contracts, then
rebuild the full reconstruction-input tuple from checked predecessor outputs.
The confinement route must independently introduce local-field
identification, nontrivial deformation data, nonrenormalization, vacuum
equation calculation, magnetic-Higgs, mass-gap, and dual-superconductor
confinement contracts. It must also retain the equation-derived fact that the
deformed vacuum lies at the monopole point. The vacuum-matching route must
independently introduce the pure-theory anomaly, mass-deformation Z4
selection, dyon-condensation, two-vacuum, and chiral-counting contracts, then
rebuild both vacuum counts and their agreement from checked predecessor
outputs. The spectrum-caveat route must independently introduce the
BPS-mass-to-jumping rule, jumping-to-global-obstruction rule, real-axis path
and period-reality setup, nonreal-ratio calculation, no-jump calculation,
semiclassical soliton evidence, and branch-continuity principle. It must
retain the intermediate real-axis period analysis before producing the
no-jump result and must use that checked result when connecting
semiclassical and singularity states. Every nonempty result step in all six
routes must reconstruct its
exact `ClaimsHold` premises; route
certificates establish dependency availability but may not extract or
precompute the semantic conclusion. In particular, magnetic QED may be
entered only after the checked massless-monopole input, nonzero electric
period, selected-electron exclusion, and original-photon obstruction have all
been recovered, and exactness may be concluded only after the checked period
calculation, all six reconstruction inputs, uniqueness contract, and mass
dictionary have been recovered. Confinement may be concluded only after the
checked local-field identification, condensate, and dual-superconductor
principle have been recovered. Vacuum agreement may be concluded only after
the checked effective count, chiral-breaking result, and independent chiral
counting rule have been recovered. Semiclassical support may be concluded
only after checked soliton evidence, checked no-jump result, branch
continuity, and checked massless singularity particles have been recovered.

## Required Shared Reuse

The paper must visibly retain the exact paper-local inference from nonzero
Dirac pairing and the paper's mutual-locality requirement to the obstruction
against one ordinary local effective description containing both the monopole
and dyon as elementary fields. This is explicitly separate from spacetime
signalling locality. The former generic sector-locality wrapper is archived
until an independent paper requires the same inference.

The paper must also visibly realize:

- `Framework.QuantumCurrentAnomalyContext` for the microscopic current-level
  obstruction. The selected paper-local system stores dimension four,
  `SU(2)`, supersymmetry order two, and zero matter hypermultiplets; the
  selected current stores continuous Abelian rank one and supersymmetry order
  two. Neither may be represented by `Unit` or recovered only from relation
  closures;
- `Framework.AnomalyRestrictedSymmetryContext` for the microscopic
  `U(1)_R -> Z8` anomaly route. Its selected model must retain that same
  microscopic system and current together with order eight;
- `Framework.AnomalySelectedVacuumContext` for the composite
  `Z8 -> Z4 -> Z2` route, with the `N = 1` mass deformation represented as
  the explicit selection of the exact order-four vacuum parent rather than
  being collapsed into either the anomaly or spontaneous breaking. The
  composite anomaly-system and symmetry indices must remain the structured
  microscopic system and current used by the upstream routes;
- `Framework.ChargeAssignmentContext` for BPS electromagnetic sectors; the
  adapter retains the exact state-charge map through route applicability and
  directly constructs the output-led established assignment, separately defines its model/theory/world
  interpretation, and delegates the grounding bridge. Each
  `bpsChargeContext state point` owns the selected BPS state, Coulomb-branch
  point, and complete `(n_m,n_e)` map; `bpsChargeModel state point` is exactly
  that context's `selectedModel`. The adapter delegates
  `bps_charge_model_inputs_establish_theory_model_grounding` to the generic
  conditional grounding constructor from exact selection and BPS-state
  existence, without assuming functional realization or a completed
  assignment. Its named `bpsChargeModel` is certified first. It
  exhaustively realizes and transfers all seven shared assignment claims, and
  then projects exact sector occupancy and
  well-definedness;
- `Framework.DiscreteSymmetryVacuumContext` for the independent
  `Z4 -> Z2` vacuum count. Its child system must retain dimension four,
  `SU(2)`, and zero matter hypermultiplets, while its deformation regime must
  separately retain parent supersymmetry order two, preserved supersymmetry
  order one, and preserved discrete chiral order four. Neither child index may
  be represented by `Unit`;
- `Paradigm.ScaleAndRegime.ValidityContext` for the local magnetic
  description.

No new generic monopole, duality, confinement, or special-geometry framework
is extracted from this one paper. Wilson's area-law confinement route and the
Seiberg-Witten condensate route share a conclusion word but not yet a common
demonstrated inference interface.

The infinity-monodromy route now preserves the paper's physical explanation
of its quantum `T^{-2}` factor. A selected effective-theta circuit stores
the low-energy period-ratio relation, before/after theta values, and charge
labels. Lean checks that a four-pi theta shift together with `T^{-2}`
relabeling preserves
`n_e + theta_eff n_m/(2 pi)`, while a counterexample shows that shifting theta
without relabeling changes the monopole's effective electric charge. The
separate `P` charge reversal is then checked to compose with `T^{-2}` into
the displayed infinity matrix alongside the independently deferred one-loop
monodromy result.

The local magnetic route now also preserves the source's preceding
original-photon obstruction. `OriginalElectricPhotonMonopoleObstruction`
states that the light charge-`(1,0)` monopole is not elementary in the
original electric Abelian description. This is distinct from
`MonopolePointHasNonzeroElectricPeriod`, which excludes a simultaneous
selected light charge-`(0,1)` BPS state, and from
`NoCommonLocalDescriptionForMonopoleAndDyon`, which concerns the mutually
nonlocal monopole and dyon. `WeakMagneticMonopoleDescription` retains the
negative original-electric statement together with validity, weak coupling,
and monopole elementarity in the dual magnetic description. A projection
theorem exposes the electric-versus-magnetic contrast, while a finite
countermodel shows that positive magnetic-patch facts alone do not imply the
original-photon obstruction.

The seventeen independently audited paper-local boundaries retain the
source's value-level distinctions. The singularity-support witness uses
projective coordinates
`(1 : 0)`, `(1 : 1)`, `(-1 : 1)`, and `(2 : 1)`, so the extra finite support
is explicit. The particle witness keeps both printed monodromy matrices, the
fixed charges `(1,0)` and `(1,-1)`, the monopole and dyon period values,
vanishing central charges, and `M^2 = 2 |Z|^2`, while both BPS-candidate
counts remain zero. The isolation witness has both periods and both BPS mass
values zero. A separate wrong-normalization witness retains `a_D(1) = 0` and
nonzero `a(1)` while substituting `8 / pi` for the printed `4 / pi`.
Charge-label witnesses retain a monopole charge while withholding unit Higgs
winding, or retain unit winding while withholding quantized magnetic flux.
Concrete local vacua separately remove `m`, remove `du/da_D`, violate
D-flatness while satisfying all F-term equations, or replace magnetic
condensation by electric condensation. Additional value-level witnesses
separate a magnetic condensate from a magnetic Higgs mass and that Higgs mass
from electric confinement. The local-description witness keeps distinct electric and
magnetic patches, weak magnetic coupling `1/10`, an elementary monopole in
both assignments, and nonzero monopole-electron Dirac pairing. The real-axis
path witness keeps an exterior interval and a real ratio. Finally, the
four-pi theta circuit does not preserve Witten charge without `T^{-2}`
relabeling, and `T^{-2}` does not itself perform the separate Weyl `P`
charge reversal. No `Unit`-carrier, empty-state framework, or
proposition-valued truth table replaces these distinctions.

## Non-Goals

- proving special geometry or the BPS representation theorem;
- evaluating quantum beta functions or monodromy loop integrals in Lean;
- proving the represented cubic is a genus-one Riemann surface;
- evaluating the period contour integrals in Lean;
- proving the massless-monopole/dyon assumption from microscopic dynamics;
- constructing an explicit analytic monopole solution;
- proving nonrenormalization;
- proving the dual-superconductor principle;
- determining the exact curve of marginal stability.
- proving that every electrically charged state remains massive from the
  selected charge-`(0,1)` probe alone.

## Completion Checks

```bash
python3 scripts/check_sources.py
python3 scripts/check_policy.py
lake build PhysicsLogic
lake env lean scripts/CheckFormalLogic.lean
```

The active files must contain no `sorry`, `admit`, custom `axiom`,
proof-carrying claim registry, or structure field that merely stores a desired
conclusion.

The connected infrared monopole sector must retain both
`MonopolePointHasNonzeroElectricPeriod` and
`NoMasslessSelectedElectronAtMonopolePoint`. The latter must be deduced from
the former together with the exact charge dictionary, central-charge formula,
and BPS mass principle; it may not be inserted as an unexplained local-QED
label. The source-mapped weak magnetic description must therefore use
`MonopoleOnlyWeakMagneticDescription`, not the bare magnetic-description
predicate without electric isolation. A separate countermodel must show that
`a_D = 0` alone does not imply `a != 0`.

The weak magnetic description must also retain
`OriginalElectricPhotonMonopoleObstruction`: the light monopole is not an
elementary local field of the original electric photon description. This
cannot be inferred merely from validity, weak coupling, and monopole
elementarity of the dual magnetic description; a separate countermodel must
keep those positive magnetic facts while rejecting the original-photon
obstruction.

The spectrum route must not use an opaque real-axis no-jump label. Its
source-mapped evidence must retain the two real-axis path connections, the
real electric periods and purely imaginary magnetic periods for both monopole
and dyon branches. The source-integral and positivity premise remains
paper-local, but the complex-valued step is now checked: for each exterior
sample, `Im(a)=0`, `Re(a) != 0`, `Re(a_D)=0`, and `Im(a_D) != 0` imply
`Im(a_D/a) != 0`. The route still supplies its explicit bridge from that
checked readout to the selected nonreal-ratio predicate. A second
calculation must turn that
period analysis into the no-jump continuation result before branch continuity
connects semiclassical and infrared states. Path connection alone must not
imply a nonreal period ratio.

The vacuum-matching route must not conflate three logically different
statements: anomaly reduction to exact `Z8`, explicit restriction by the
`N = 1` mass perturbation to exact `Z4`, and spontaneous breaking of that
`Z4` to `Z2`.

The microscopic current-level calculation must first establish the complete
shared `CurrentAnomalyRouteApplicableAt` proposition. Its established result
must directly retain the selected classical-current setup, performed quantum
calculation, failed conservation, and identified anomaly, then reconstruct
the quantum-obstruction bridge, anomaly criterion, and exact route before the
separate residual-order route derives exact `Z8`.
`n2_current_anomaly_calculation_realizes_structural_quantum_current_anomaly_explanation`
must realize the ordinary explanation from that complete route.
`seibergWittenQuantumCurrentAnomalyDerivationObtains` must identify
`microscopicUOneRInstantonCurrentObstruction` with the microscopic current
anomaly, coefficient eight, and nontrivial instanton sector. Candidate-`Z8`
measure invariance, larger-subgroup obstruction, residual-order calculation,
and the exactness bridge must remain outside this upstream source relation.
`microscopic_uone_r_instanton_inputs_realize_source_structural_quantum_current_anomaly_explanation`
must retain that derivation while projecting only the shared current-anomaly
phenomenon. It must not conclude exact `Z8`, the later mass-deformation
restriction, confinement, or vacuum structure.
The downstream residual-symmetry route separately realizes
`DirectStructuralAnomalyRestrictedSymmetryExplanationAt` through
`n2_chiral_anomaly_calculation_realizes_structural_anomaly_restricted_symmetry_explanation`.
`SeibergWittenAnomalyRestrictedSymmetryDerivation.microscopicUOneRInstantonPhaseRestriction`
and `seibergWittenAnomalyRestrictedSymmetryDerivationObtains` retain the full
`N2ChiralAnomalyCalculation`: current anomaly, coefficient eight, nontrivial
instanton sector, candidate-`Z8` invariance, obstruction of larger candidates,
residual order, and exactness bridge.
The theorem
`microscopic_uone_r_instanton_phase_restriction_realizes_source_structural_anomaly_restricted_symmetry_explanation`
adds this full-route provenance without consuming the established exact-`Z8`
endpoint or ordinary explanation. The generic false-source countermodel keeps
that provenance logically independent of the completed residual-symmetry
result.
The original author TeX §2 is the source boundary: the classical microscopic
theory has `SU(2)_R x U(1)_R`, while the quantum theory generally breaks
`U(1)_R` by an anomaly. The subsequent `Z8` statement is retained in the
separate anomaly-restricted-symmetry calculation, not folded into the shared
current-level anomaly.
An explicit theory/model/world interpretation must additionally ground that
current-level result in the microscopic pure four-dimensional `N = 2`,
`SU(2)` Yang-Mills theory, without importing the later infrared-duality,
mass-deformation, confinement, or vacuum conclusions into the anomaly model.
That grounding uses the selected pure microscopic theory, exact model
retention, classical `U(1)_R` current conservation, and explicit
interpretation bridges. It does not consume `N2CurrentAnomalyCalculation`,
quantum nonconservation, or the identified anomaly.
The established and grounded current-anomaly routes must also provide
exhaustive certificates for all nine shared claims.
`n2_current_anomaly_calculation_exhibits_nonvacuous_shared_anomaly` must
additionally expose selected classical setup, the quantum calculation, actual
conservation obstruction, and identified microscopic current anomaly without using exact
model equality as the conclusion. The generic finite audit must show that
changing either selected index or any of the six retained relations destroys
that direct proposition.
The adapter fixes both context-owned current-anomaly indices to the selected
microscopic pure `N = 2`, `SU(2)` theory/current slot and obtains its named
model from `selectedModel`. Framework mutation theorems reject either changed
index and all six changed relation families rather than allowing a candidate
model to select itself.
The source-sensitive explanation must expose the typed microscopic derivation
and entail the ordinary explanation. A checked generic countermodel must show
that the complete route, established anomaly, and ordinary explanation can
all hold while the source relation is false.

`N2ChiralAnomalyCalculation` must state the paper-local current anomaly,
coefficient `4N_c-2N_f=8`, a nontrivial instanton sector, calculated residual
order eight, invariance of the candidate `Z8` under the instanton-measure
phase, obstruction of larger candidates, and the phase-to-exactness bridge.
Its shared current-anomaly foundation has no phantom background type or
unrelated mixed-anomaly relations.
A separate theorem must assemble these facts into the complete shared
`AnomalyReductionRouteApplicableAt` proposition. The established shared
result must retain exact selected microscopic semantics and the direct
completed `Z8` outputs. Checked projections must reconstruct the exact-law
interpretation bridge, embedded established current anomaly, and complete
route before the independent mass deformation selects exact `Z4`. A
paper-named theorem must realize all fourteen
shared claims and another must expose the coefficient and phase tests.
Its theory/model/world grounding must embed the grounded microscopic current
anomaly and transfer the exact `Z8` result in that same pure `N = 2`, `SU(2)`
theory and represented world. It must not treat the later `N = 1`
mass-deformed theory as the theory that produced the `Z8` anomaly result.
The named order-eight model retains the three selected indices, exact
upstream current model, and all six downstream relation families, with a
checked equality to the microscopic context-owned `selectedModel`. Its
embedded current context fixes the selected system/current slot and its parent
fixes `selectedOrder := 8`; all three index mutations and all seven model-
family mutations fail exact semantics. It is grounded
separately from the proof that eight is the calculated maximal anomaly-free
order: only that retention certificate, the microscopic pure-theory scope,
exact current-model grounding, and explicit theory/world interpretation are
grounding premises.
The named grounded residual-symmetry certificate must exhaustively transfer
every shared coefficient, anomaly-sector, phase, anomaly-reduction, and
exact-`Z8` claim to that microscopic theory and world, without importing the
later mass deformation, spontaneous breaking, or vacuum count.

A further named theorem must assemble the complete
`AnomalySelectedVacuumRouteApplicableAt` proposition from the anomaly route,
mass-deformation selection and bridge, spontaneous `Z4 -> Z2` breaking,
residual-order calculation, proper residual order, subgroup arithmetic, coset
bridge, and the exact child-model certificate for the structured mass-deformed
gauge system, structured deformation regime, and fixed counting data
`(4, 2, 2)`. A named
retention theorem must expose every system, regime, and counting field. The
final shared realization must consume the route theorem, and its established
result must retain exact selection of both child models together with direct
anomaly restriction, parent selection, and proper two-vacuum output. Checked
theorems reconstruct the anomaly child, established two-vacuum child, parent
bridge, and complete composite route. The
paper adapter must also expose
`chiral_breaking_exhibits_nonvacuous_shared_vacuum_prediction`, where the
order-two residual subgroup is properly below the order-four parent and the
direct model-level result contains more than one vacuum. The composite
adapter must separately expose
`anomaly_deformation_and_breaking_exhibit_nonvacuous_shared_chiral_vacua`,
where the microscopic anomaly restriction, mass-deformation selection
`Z8 -> Z4`, and proper `Z4 -> Z2` two-vacuum prediction are jointly active.
The independent monopole/dyon calculation must be joined only by the separate
agreement theorem, whose result retains both routes.
The underlying order-four/order-two/two-vacuum calculation model is grounded
earlier from the presence of the `N = 1` mass deformation and explicit
theory/world interpretation. Grounding does not consume the stronger `Z4`
selection bridge, spontaneous breaking, proper residual order, subgroup
arithmetic, coset bridge, multiplicity, or calculated two-vacuum result.
That adapter must construct one named context-induced finite-vacuum model and
prove exact retention of its selected system, regime, parent order four,
residual order two, predicted count two, and all five route-used relation
families before either counting applicability or grounding. Those five
indices are owned by the context, and the named model is its
`selectedCalculation`, so a changed candidate cannot select itself.
The established composite result must realize all nineteen declared shared
claims. A grounded paper theorem must transfer that complete claim family to
the microscopic anomaly theory/world and the distinct mass-deformed vacuum
theory/world; transferring only the final two-vacuum statement is
insufficient.
The composite theory/model/world interpretation must embed both mature parent
groundings while keeping their endpoints distinct: microscopic pure
`N = 2`, `SU(2)` supplies the anomaly-model endpoint, and mass-deformed
`N = 1`, `SU(2)` supplies the vacuum-model endpoint. Composite model grounding
requires only the microscopic pure-theory scope, the presence of the mass
deformation, the two route-independent parent groundings, and the explicit
composite interpretation. Classical `U(1)_R` conservation, exact `Z8`, selection of exact
`Z4`, its breaking to `Z2`, and the two-vacuum prediction remain conclusions
of the separate technical route. The composite theorem must not collapse the
two endpoints into one unchanged theory or world.
The finite-vacuum theory/model/world interpretation must use distinct
mass-deformed `N = 1` theory and world labels and require only the presence of
the mass deformation. It must not use the stronger restriction selecting
exact `Z4`, or ground the `Z4 -> Z2` two-vacuum count in the microscopic
`N = 2` theory. The later agreement with the monopole/dyon calculation remains
a separate route.
`grounded_chiral_breaking_transfers_every_discrete_vacuum_claim` must transfer
the complete finite-breaking and two-vacuum counting route to the selected
mass-deformed theory and world, independently of the composite anomaly route.

`mass_deformed_monopole_and_dyon_singularities_realize_source_sensitive_anomaly_selected_vacua`
now joins three independently sourced anomaly, finite-vacuum, and composite
explanations to a separate physically substantive section-5 derivation. That
handoff requires the exact `Z_8 -> Z_4 -> Z_2` sequence, pairwise distinct
monopole and dyon singularities, their massless charged sectors, the exact
local monopole superpotential, nonzero mass and modulus derivative, the F-term
and D-flat vacuum equations, the resulting nonzero monopole condensate at
`a_D = 0`, charges `(1,0)` and `(1,-1)` with nonzero Dirac pairing, an
independent dyon condensate, and an independently calculated two-vacuum count
matching the symmetry-breaking prediction.

`source_sensitive_seiberg_witten_vacua_retain_monopole_dyon_physics` projects
these physical consequences from the realized joining relation. The external
downstream client likewise recovers the exact superpotential, vacuum
equations, distinct singularities, nonlocal charges, both condensates, and
two-vacuum agreement. A concrete original-source countermodel distinguishes
this route from Witten's conditional gluino-condensate interpretation and
retains the paper's explicit warning that the semiclassical monodromy
coefficient two follows from monopole charge/multiplicity, not from the
`Z_2` moduli-space symmetry.
