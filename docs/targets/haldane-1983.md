# Haldane 1983 Target

## Primary Source

F. D. M. Haldane, *Fractional Quantization of the Hall Effect: A Hierarchy of
Incompressible Quantum Fluid States*, Physical Review Letters 51 (1983),
605-608.

The archived original APS Letter is:

- `references/paradigm/condensed-matter/haldane-1983/haldane-1983.pdf`
- SHA-256:
  `a81533dc607fb6e241ec80d48a8651623be23334af9785f3674587799134f31f`

No author TeX is available for this 1983 paper. The stable journal PDF is used
for semantic parsing and pagination.

## Formal Scope

`PhysicsLogic/Papers/Haldane1983.lean` must capture:

1. the two-dimensional electron-gas, perpendicular-field, low-temperature
   quantum Hall scope;
2. the paper's characterization of a quantum fluid without gapless
   excitations as incompressible with suppressed low-temperature dissipation;
3. the parent-fluid excitation gap as an explicit author assumption rather
   than a derived general theorem;
4. finite particles on a sphere in a radial monopole field, Dirac-quantized
   flux, lowest-Landau-level kinematics, rotational homogeneity, and recovery
   of the planar droplet in the limit;
5. the odd-exponent spherical Jastrow state, suppressed close-approach pair
   sectors, exact hard-core ground-state status, and only variational status
   for a general short-range interaction;
6. separate particle and hole operators, localized excitation states,
   symmetric exchange of like defects, noncommuting particle-hole operators,
   and the fixed-field counting calculation of fractional charge;
7. a grounded shared charge assignment for the selected hole excitation and
   the stronger shared fractional-Hall result `q = nu e`, obtained from the
   parent-filling identification and fixed-field counting calculation;
8. the parent approximation, parent gap, low-energy excitation manifold,
   weak excitation-interaction approximation, and even bosonic hierarchy
   exponent required by the recursive construction;
9. the conditional nature of the hierarchy: a child fluid requires its
   parent and iteration additionally requires a sufficiently strong child
   gap;
10. the continued-fraction filling, odd denominator, excitation charge, Hall
    resistance relation, and organization of the observed anomaly sequence;
11. the absence of a direct interaction-dependent existence criterion and
    the proposed finite-size gap-scaling program.

## Original source-valued witnesses

Four positive paper-local witnesses now inhabit the original equations. A
spherical `N=3`, `m=3` parent has `2S=6`, radius `sqrt(3)`, radial field
`1`, and seven lowest-Landau-level states. Its exact finite filling is `1/2`,
whereas its infinite particle-number family has the separately proved
thermodynamic limit `1/3`. Fixed-field electron addition produces three holes;
their fourfold degeneracy and opposite particle/hole charges `-/+ e/3` remain
distinct from the parent-gap assumption.

The independent hierarchy witness uses `m=3`, bosonic `p=2`, and `N=6`.
Its parent flux is `15`; the positive and negative child fluxes are `19` and
`11`, giving finite fillings `6/19` and `6/11`. The thermodynamic continued
fractions are `[3,+2]=2/7` and `[3,-2]=2/5`, with respective excitation
charges `e/7` and `e/5` and Hall resistances `7/2` and `5/2` in units of
`h/e^2`. The actual certified hierarchy-observable conclusion retains the
entire readout. Most importantly, another inhabited model satisfies all of
those printed hierarchy formulas with zero child gap; neither the assumed
positive parent gap, weak excitation interaction, nor complete hierarchy
calculation proves child-state existence.

Thirty-two inhabited Haldane hierarchy boundaries independently distinguish
the radial field, Dirac total flux, Landau degeneracy, magnetic length, finite
parent flux, finite and thermodynamic fillings, particle/hole flux and
angular-momentum shifts, fixed-field hole count and degeneracy, both hierarchy
branches, branch-specific charges and Hall resistances, and the still-open
child-gap obligation.

## Shared Framework Boundary

Haldane 1983 and Laughlin 1983 independently realize
`Framework/GappedIncompressibleFluid.lean`. The shared component contains only
the selected quantum-fluid setup, explicit gap establishment, a separate
physical interpretation bridge, incompressibility, and suppressed low-energy
dissipation. Haldane supplies the parent gap as a named assumption; Laughlin
supplies it through a compression and excitation-energy calculation.
Haldane's adapter constructs `sharedGappedFluidModel` from the exact
paper-local validity, parent-fluid, gap, incompressibility, and dissipation
predicates together with the context-owned parent description, fluid, and
regime. The named model is the context's unique `selectedModel`; replacing any
of those indices fails exact semantics. The adapter then proves
`gapped_fluid_model_retains_paper_semantics` before using the shared route. Its
theory/model/world grounding explicitly consumes that certificate and the
parent-fluid setup, without assuming the parent gap or its interpretation.
A separate finite framework witness realizes the complete selected gap and
interpretation route, while direct activity theorems make every retained index
and relation destroy the direct
`NonvacuousGappedIncompressibleFluidAt` proposition. Haldane's named
projection keeps the selected parent-fluid setup, assumed gap,
incompressibility, and suppressed dissipation together without turning the
author assumption into a calculation.

The source-sensitive projection makes that epistemic status part of the Lean
logic. `HaldaneGappedFluidDerivation.assumedParentGapAndNoGaplessExcitationInterpretation`
is realized only from the selected parent fluid, the explicit parent-gap
assumption, and `GapInterpretationPrinciple`. The theorem
`assumed_parent_gap_realizes_source_structural_gapped_fluid_explanation`
constructs the complete shared route from those raw inputs and consumes
neither the established endpoint nor the ordinary explanation. It therefore
keeps the journal p. 605 no-gapless-mode interpretation distinct from the
journal p. 607 parent-gap assumption and from the later hierarchy recursion.

Haldane also realizes `Framework/Charge.lean` for the selected hole. The
paper-local charge-magnitude function is the exact realizing map, and the
context itself owns `holeExcitation`, `parentRegime`, and that full map;
`holeChargeModel` is its unique `selectedModel`. The adapter separately proves
applicability and directly constructs the output-led assignment and
well-definedness.
Its `hole_charge_model_inputs_establish_theory_model_grounding` theorem
constructs conditional theory/model/world grounding from exact selection and
the hole's admissibility, without the fractional-charge calculation,
functional realization, or completed assignment, before
the shared combination theorem joins both sides. It also exhaustively realizes
and transfers all seven shared technical assignment claims from the named
exact `holeChargeModel`.

Haldane is also a third independent client of
`Framework/FractionalHallQuasiholeCharge.lean`, after Laughlin 1983 and
Arovas-Schrieffer-Wilczek 1984. Its exact model selects the spherical parent
fluid, the localized hole, parent filling, electron-charge magnitude, and
parent regime. The paper-local inputs remain visible: the parent type-`[m]`
filling is `1/m`, and fixed-field electron addition plus excitation degeneracy
gives `m q = e`. The checked adapter derives `q = nu e`, the selected charge
sector, and `0 < q < e`. Its output-led established result retains those
outputs directly and reconstructs the identification route. Theory/model/world
grounding consumes the exact model, Hall-quasihole setup, proper filling, and
positive reference charge, but neither the charge assignment and calculation
nor the parent spectral gap. The fixed-field route also exposes the direct
`NonvacuousFractionalHallQuasiholeChargeAt` endpoint, so the selected parent
fluid, localized hole, inhabited charge relation, exact value and sector, and
bounds hold together rather than only behind route applicability.
It additionally exposes
`DirectStructuralFractionalHallChargeExplanationAt`: Haldane's selected
parent-fluid setup, functional assignment, filling identification, and
fixed-field count satisfy the typed constraint and necessitate the distinct
localized occupied `q = nu e` phenomenon with strict subelectron bounds. The
projection consumes neither the parent gap nor the hierarchy construction.

The stronger source-sensitive theorem records Haldane's actual derivation.
`haldaneFractionalHallChargeDerivationObtains` requires the spherical
geometry and kinematics, parent-state setup and calculation, finite overlap
evidence, excitation setup and calculation, fixed-field fractional-charge
calculation, parent filling, selected-hole admissibility, and charge
conventions. The adapter first reconstructs the paper-local sphere, parent,
and excitation certificates and only then builds the shared route. The source
relation itself stores no `EstablishedExcitationsAndCharge`, shared charge
endpoint, parent gap, hierarchy recursion, or Hall observable.

The paper-local route graph retains its own established results rather than
replaying upstream setup assumptions. The spherical route outputs
`EstablishedSphericalGeometry`; the parent-state calculation consumes that
certificate and outputs `EstablishedParentState`; excitation and fixed-field
counting consume the certified parent result and output
`EstablishedExcitationsAndCharge`; the hierarchy calculation consumes both
the certified gapped-fluid result and the certified excitation result; and
the continued-fraction calculation consumes
`EstablishedHierarchyConstruction`. The even hierarchy exponent is an
explicit implication-valued calculation contract applied to the established
bosonic-excitation result, not a free downstream exponent premise. These
retained packages preserve the local
calculation hypotheses and conclusions while keeping setup declarations local
to the route where the paper introduces them.
The shared fractional-charge step separately retains the parent-filling
identification, selected-hole admissibility, proper-fraction condition, and
positive reference-charge convention instead of deriving the shared sector
from the excitation conclusion alone.

At the coverage boundary, dependent routes now receive only the certified
predecessor bundle named by their route graph. Every inherited physical
result is still recovered inside a declared result step from its checked
`ClaimsHold` premises; no route certificate is unpacked into ambient facts.
The exhaustive theorem constructs all seven routes from raw paper-local
scope, gap, geometry, parent-state, excitation, hierarchy, observable, and
open-existence hypotheses in dependency order.

Spherical monopole geometry, Jastrow states, excitation operators, hierarchy
recursion, continued fractions, Hall resistance, and interaction-dependent
existence remain paper-local. The comparison does not earn a generic quantum
Hall, topological-order, or hierarchy framework.

## Logical Cautions

- The parent excitation gap is an assumption in the hierarchy argument.
- Finite-system homogeneity and rotational invariance do not establish a
  thermodynamic spectral gap.
- Exactness for the hard-core interaction does not imply exactness for a
  general interaction.
- A recursive hierarchy construction does not establish that every candidate
  child fluid exists.
- Weak excitation interactions are a controlled physical approximation.
- Fractional charge alone does not establish a Hall plateau.
- Neither the gapped-fluid result nor fractional charge is inferred from the
  other; they are independent inputs to the later hierarchy construction.
- The proposed finite-size scaling test records an open program, not a
  completed existence calculation.

## Acceptance Criteria

- `admissible_hole_exhibits_nonvacuous_shared_charge_assignment` exposes an
  inhabited selected-hole charge route before the fixed-field counting,
  hierarchy, and Hall-response conclusions are used.

- Every declared route ends in a substantive Lean theorem.
- Every source-map atom has a paper-local proposition-valued interpretation.
- Every route has an exhaustive semantic realization theorem.
- Dependent routes accept exact certified dependency bundles, and the
  exhaustive theorem builds those bundles from raw paper-local hypotheses.
- Imported kinematic, spectral, counting, hierarchy, and observable
  calculations occur as explicit theorem hypotheses.
- Source-supplied calculation contracts remain independent hypotheses; result
  steps explicitly apply them to the local setup and certified predecessor
  outputs they consume.
- Downstream setup atoms are local introductions; certified spherical,
  parent-state, excitation, gapped-fluid, and hierarchy outputs are
  reconstructed from checked `ClaimsHold` premise maps and consumed by later
  calculations; route certificates establish availability only.
- The even-exponent contract is independent, while its result application
  retains the physical dependence on the established bosonic-defect result
  rather than appearing as a free hierarchy exponent assumption.
- The shared fractional-charge output consumes an explicit paper-local
  fixed-field/filling/sector input proposition as well as the certified
  excitation result.
- Parent-gap expectation, controlled weak-interaction approximation, finite
  evidence, and open existence obligation retain distinct epistemic status.
- Shared gapped-fluid, charge-assignment, and fractional-Hall results expose
  complete technical routes and explicit theory/model/world grounding; the
  gapped-fluid endpoint stores direct outputs and reconstructs its route, the
  gapped-fluid grounding proof uses only the selected parent-fluid setup, and
  fractional-charge grounding uses no parent-gap premise.
- The fixed-field route independently exposes the typed structural
  explanation of the localized occupied fractional-charge sector.
- The fixed-field route also exposes its spherical source derivation from raw
  geometry, parent-state, excitation, and counting contracts before an
  established excitation bundle or hierarchy conclusion is available.
- The parent-fluid route projects to
  `NonvacuousGappedIncompressibleFluidAt`, so the assumed gap and interpreted
  outputs hold directly at the selected model without becoming a derived
  spectral calculation.
- A named certificate transfers every shared parent-fluid claim without
  absorbing monopole geometry, hierarchy construction, or child-fluid
  existence.
- The source-sensitive gapped-fluid theorem requires the explicit assumed-gap
  token and separate interpretation principle; it does not reinterpret the
  parent gap as a calculated spectral theorem or consume later hierarchy
  conclusions.
- Countermodels reject construction-to-existence, finite-homogeneity-to-gap,
  and fractional-charge-to-plateau shortcuts.
- The finite witnesses retain parent-fluid count, hierarchy filling residual,
  and child interaction gap; finite particle count, total angular momentum,
  and separate finite-size and thermodynamic gaps; and the `e/Q` charge
  relation with an independent Hall-response deviation. None of these
  distinctions is represented by a bare truth value.
- The spherical-monopole, parent-filling, and fixed-field formula witnesses
  each satisfy their physical formula domain (including the full positive
  finite family for the parent filling) before refuting the corresponding
  source equations; their setup predicates are nonvacuous.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving lowest-Landau-level or monopole-harmonic mathematics;
- proving the parent or child many-body spectral gaps;
- deciding which interaction realizes a hierarchy fluid;
- proving the finite-size scaling program converges;
- deriving modern topological-order or effective-field-theory descriptions;
- promoting Haldane's conditional hierarchy into an unconditional existence
  theorem.
