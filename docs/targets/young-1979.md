# Young 1979 Formalization Target

## Primary Source

A. P. Young, *Melting and the Vector Coulomb Gas in Two Dimensions*,
*Physical Review B* **19** (1979), 1855-1866.

The original APS article is archived as:

- `references/paradigm/condensed-matter/young-1979/young-1979.pdf`
- DOI `10.1103/PhysRevB.19.1855`
- SHA-256
  `6cf75c4cba28d16247709d33321099efc3f82126d3137d8e5ba03b2feb693fca`

No author TeX is known. Source anchors use original journal pagination.

## Required Formal Content

`PhysicsLogic/Papers/Young1979.lean` must distinguish and connect:

1. the triangular two-dimensional solid and continuum-elastic setup;
2. the vector-Coulomb-gas description with radial and angular interactions;
3. unit Burgers vectors and vector-charge neutrality;
4. bound dislocation pairs, screening, and renormalized long-distance
   elasticity;
5. power-law positional correlations below the transition;
6. self-consistency of both the coupling and fugacity equations;
7. the triangular-lattice composite-charge process;
8. the value-level triangular-lattice equations (25a)-(25b), including the
   `12 pi^3 y^2` stiffness flow, the `I_0(pi K)`/`I_1(pi K)`
   combination, and the composite-charge `2 pi I_0(pi K) y^2` term;
9. the reduced variables, coefficient, near-critical flow, and separatrix
   equations (26a)-(29), from merely naming a critical calculation;
10. the physical recursion relations and their general vector-gas extension;
11. stable low-temperature and unstable high-temperature flows;
12. the separate interpretation of the unstable flow as dislocation
    unbinding and loss of shear rigidity;
13. exponential positional and power-law angular correlations above the
    transition;
14. the universal critical radial coupling and physical exponent;
15. variation of the exponent with the radial/angular interaction ratio;
16. shear and bulk elastic behavior, the universal inverse-elastic relation,
    and essential singularities;
17. the periodic-substrate derivation as an independent consistency check;
18. the incomplete square-lattice treatment;
19. the dilute-density, continuum, and unit-vector approximations;
20. the possible alternate high-density flow and the explicitly unanalyzed
    later disclination transition.

## Shared-Layer Decision

Young 1979 is independent evidence, alongside Halperin-Nelson 1978, for
`Framework.DefectUnbindingTransitionContext`. The extracted context contains
only the repeated logic:

- a controlled bound-defect phase with nonzero long-distance rigidity;
- low-regime fugacity flow to zero;
- high-regime fugacity growth and stiffness flow to zero;
- a separate interpretation bridge to defect unbinding and lost rigidity.

Vector Coulomb gases, Burgers vectors, elastic moduli, correlation laws,
triangular composite charges, critical exponents, and the hexatic
identification remain paper-local.
The solid setup now also consumes
`Framework.NeutralDefectConfiguration`: the selected rank-two integer
Burgers components obey componentwise vector neutrality and contain a
nonzero opposite-charge pair in the valid low-temperature regime. This makes
the source's `sum_i b_i=0` and actual vector-gas pair premise value-bearing;
the angular interaction, self-consistent screening, and recursion calculation
remain local. Its source-sensitive neutral token retains `SolidSetup`;
it does not infer Young's vector-Burgers derivation from the shared
neutral-pair endpoint.
It also consumes `Framework.LogarithmicDefectThermodynamics`: the valid
two-dimensional vector gas retains core energy, bare logarithmic binding,
positional entropy, and weaker binding from pair screening. The shared
`F=E_core+(binding-T*entropy) log(L/a)` relation preserves Young's explicit
entropy gain and dielectric-screening premise, including the finite-size/core
qualification, without replacing the self-consistent recursion calculation.
Its source-sensitive thermodynamic token retains `SolidSetup`; it does
not infer Young's finite-core vector-gas derivation from the shared
screened-threshold endpoint.
The solid setup now also consumes `Framework.DipoleScreeningResponse`: a
finite bound-dipole shell with nonnegative measure, density, and
polarizability increases susceptibility and dielectric response, while
`K_eff=K_bare/epsilon` weakens the larger-scale logarithmic binding. This is
the linear-response step shared with the original KT scalar-vortex
calculation; Young's angular forces, pair-density integral, and vector-gas
recursions remain local. Its source-sensitive token retains `SolidSetup`
and independent positive measure, density, and polarizability; it does not
infer Young's derivation from the shared strict-binding endpoint.
The complete route also realizes a typed mechanistic explanation whose
component is the bound dislocation pair, activity is the selected recursion-
flow output, organization is the ordered-to-unbound phase data, and phenomenon
is unbinding with rigidity loss. It does not claim a generic RG mechanism or
the later disclination transition.

The source-sensitive version retains Young's own derivation type. It requires
the solid setup and bound-pair screening calculation, an independently stated
dilute-continuum recursion scope, self-consistent coupling and fugacity
recursions, flow and unbinding bridge, plus the independent periodic-substrate
setup and calculation. The recursion setup is assembled from the selected
solid model and that local scope rather than being inferred from the completed
renormalized-solid result. The source theorem executes the consistency bridge
to establish that the substrate and general vector-gas derivations give the
same recursions before realizing the source activity. It does not obtain
provenance from the established transition or ordinary mechanism.

The neutral, thermodynamic, and transition routes now also assemble into a
source-sensitive composition. Its fourth token retains the solid setup,
physical and general vector-gas recursions, their recovery relation,
equations (25), and the separate unbinding bridge; it is not inferred from
the three completed shared endpoints. The composed theorem therefore keeps
all four source obligations distinct while forgetting back to the ordinary
physical composition.

## Acceptance Criteria

- Every substantive claim and inference has an original-paper anchor.
- All seven routes terminate in checked Lean theorems and have exhaustive
  semantic realization.
- The twenty-two source claims and twenty-two sourced steps distinguish premise-free
  setup, local-scope, calculation, bridge, and assessment contracts from
  consequence steps. Every nonempty consequence step reopens exactly the
  declared `ClaimsHold` premises.
- The selected triangular recursion calculation retains equations (25a)-(25b)
  as value-level propositions over explicit imported modified-Bessel
  functions, and the critical calculation separately retains equations
  (26a)-(29).
- A finite value-level countermodel retains the admissible critical domain,
  fugacity recursion, reduced-variable definitions, and near-critical flow
  while falsifying the independent inverse-stiffness recursion and
  critical-coefficient/separatrix relations.
- The recursion route consumes the selected solid setup together with an
  independent `RecursionLocalSetup`; it does not pretend that dilute
  continuum assumptions follow from the renormalized-solid result.
- The periodic-substrate setup retains orientational bias without
  translational pinning, three selected elastic-modulus slots, and the
  vector-gas form of its dislocation Hamiltonian with radial and angular
  interactions not identified.
- Appendix B is an independent substrate-elasticity derivation. Only the
  later consistency route compares its recursion result with the general
  vector-gas recursion result; neither the derivation nor the scope caveats
  depend on transition or critical conclusions.
- A proposition-valued countermodel shows that the substrate consistency
  check can hold without the downstream transition and critical-response
  results.
- The recursion calculation remains distinct from its physical unbinding
  interpretation.
- The physical equal-interaction model remains distinct from the generalized
  vector gas.
- The selected recursion inputs first construct the complete shared
  `DefectUnbindingRouteApplicableAt` proposition before the shared transition
  theorem is invoked.
- The output-led established shared transition retains exact selected
  semantics and the realized bound-to-unbound phase physics. The calculated
  flow and paper-local unbinding bridge remain reconstructible route views
  rather than stored result fields.
- The paper exposes a named theorem projecting the established shared route
  to `NonvacuousDefectUnbindingTransitionAt`, where the ordered and unbound
  phase relations hold together at the selected model.
- `young_route_realizes_mechanistic_defect_unbinding_explanation` exposes the
  typed mechanism without absorbing Young's vector-Coulomb-gas construction,
  correlation laws, or substrate calculation.
- `self_consistent_vector_gas_and_substrate_check_realize_source_mechanistic_defect_unbinding_explanation`
  retains the self-consistent vector-gas derivation and its independent
  substrate-elasticity consistency check without consuming shared outputs.
- `self_consistent_vector_gas_realizes_source_sensitive_composed_defect_unbinding`
  retains the neutral, finite-core thermodynamic, transition, and cross-stage
  handoff derivations simultaneously.
- The established shared transition realizes all 17 canonical claims without
  identifying Young's vector-Coulomb-gas recursion with the
  Halperin-Nelson quadratic-fugacity calculation.
- The grounded Young adapter transfers every canonical claim to the selected
  vector-Coulomb-gas theory and represented triangular two-dimensional solid.
- The selected calculation is distinguished from the vector-Coulomb-gas
  melting theory using it and from the represented triangular
  two-dimensional solid. Both interpretation bridges retain the selected
  triangular lattice, continuum elasticity, and vector-Coulomb-gas
  description. The self-consistent triangular recursion, dislocation
  unbinding, orientational phase, and lost shear rigidity remain in the
  technical route.
- The adapter constructs a named 16-field model, proves exact semantic
  retention by reflexivity, and consumes that certificate before route
  applicability.
- Its shared context owns and binds the long-distance description, solid and
  orientational phases, low- and above-transition regimes, dislocation,
  fugacity, and renormalized coupling. The named model is the resulting unique
  `selectedModel`; the vector-Coulomb-gas construction and recursion remain
  paper-local.
- `defect_unbinding_model_inputs_establish_theory_model_grounding` consumes
  the exactly selected inhabited bound-dislocation phase, lattice and
  long-distance interpretation inputs, and conditional claim transfer. It does
  not assume the high-temperature flow, unbinding bridge, unbound phase, or
  lost rigidity.
- Typed framework countermodels show that exact selection without the bound
  phase cannot ground, while the inhabited bound phase can be grounded with
  the defect-unbinding route false; the final paper theorem joins grounding to
  the separately established route.
- A completed technical transition does not itself supply the theory/world
  bridges, and even declarations of all 16 theory/world claims do not
  reconstruct the technical route.
- An implication-valued unbinding bridge is not treated as applicable without
  the actual high-regime flow calculation.
- The 16-field mutation audit detects changes to every selected index and
  route-used relation family.
- The solid-to-hexatic transition is not promoted to the later disclination
  transition.
- Approximation and high-density caveats survive in the final conclusion.
- Twenty-one inhabited Young melting boundaries independently retain the
  triangular lattice, angular interactions, distinct defect-fusion channel,
  critical response, true bulk modulus, and restricted paper scope.
- The equations-(25a)-(25b) witness uses genuine angular-integral modified
  Bessel functions, nonzero fugacity `y=1/10`, and strictly positive
  triangular quadratic fugacity contribution; constant fake Bessel values or
  `y=0` do not witness the original defect mechanism.
- Primitive triangular vectors `(1,0)+(0,-1)=(1,-1)` all have unit length
  for the triangular metric. Square vectors `(1,0)+(0,1)=(1,1)` have
  composite squared length `2`, so the triangular-only quadratic fusion
  channel cannot be silently imported into the square lattice.
- Equal radial/angular forces retain the printed exponent `nu=0.3696...`.
  Free dislocations eliminate shear but preserve orientational correlations;
  vacancy/interstitial contributions distinguish the true bulk modulus from
  dislocation-only `B_R` without asserting a sign not fixed by the source.
- The actual calculation remains on the solid side `T<=T_c`; it neither
  completes the later disclination transition nor excludes competing
  first-order melting.
- Source, policy, build, formal-logic, and axiom audits pass.
