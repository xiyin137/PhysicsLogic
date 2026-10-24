# Halperin-Nelson 1978 Formalization Target

## Primary Source

B. I. Halperin and David R. Nelson, *Theory of Two-Dimensional Melting*,
*Physical Review Letters* **41** (1978), 121-124.

The original APS article is archived as:

- `references/paradigm/condensed-matter/halperin-nelson-1978/halperin-nelson-1978.pdf`
- DOI `10.1103/PhysRevLett.41.121`
- SHA-256
  `c5f3abfe16c4661352ff780d2ac911dd2450fcdca08aa0caf9602b6b37f4bcc8`

No author TeX is known. Source anchors use the original journal pagination.

## Required Formal Content

`PhysicsLogic/Papers/HalperinNelson1978.lean` must distinguish and connect:

1. the smooth-substrate triangular-solid setup;
2. power-law translational order and true long-range sixfold orientational
   order in the solid;
3. bound low-temperature dislocation pairs and renormalized elastic
   constants;
4. displacement-field decomposition and Burgers-vector neutrality;
5. the dislocation recursion calculation through quadratic fugacity order;
6. low-temperature fugacity flow to zero;
7. high-temperature fugacity growth and elastic-coupling flow to zero;
8. the interpretation of that instability as dislocation-pair unbinding;
9. exponential translational decay, finite Bragg-point structure factor,
   and vanishing long-wavelength Lame coefficients above the first
   transition;
10. surviving algebraic sixfold orientational order, the intervening
    liquid-crystal phase, and the explicit relation between the sixfold
    exponent and orientational stiffness in that regime;
11. critical coupling, essential correlation-length divergence, weak
    specific-heat singularity, finite limiting elastic constants, and the
    universal elastic relation at the first melting transition rather than
    generically throughout the above-melting regime;
12. the orientational stiffness and the higher disclination-unbinding
    transition to an isotropic fluid;
13. disclination-vortex analogy, screening by free dislocations, and the
    dislocation-as-bound-disclination-pair interpretation;
14. the explicitly expected, rather than derived, universality class and
    quarter orientational exponent at the higher transition;
15. floating versus epitaxial solids on a periodic substrate;
16. substrate relevance, the floating-solid stability window, dual
    transitions, and the unresolved transition away from the dual point;
17. the orientational-bias qualification;
18. perturbative fugacity scope, self-consistency, deferred detailed
    derivation, and unexcluded alternative or first-order melting
    mechanisms.

## Shared-Layer Decision

This paper uses the mature regime-validity paradigm for its explicitly
perturbative fugacity analysis. Young 1979 independently demonstrates one
narrow reusable route, now extracted as
`Framework.DefectUnbindingTransitionContext`: a bound rigid phase, low-regime
fugacity suppression, a high-regime fugacity/stiffness instability, and a
separate bridge to defect unbinding and lost rigidity. Burgers-vector
semantics, disclinations, orientational stiffness, floating solids, substrate
locking, correlation laws, and critical constants remain paper-local.
The smooth-solid result now also consumes
`Framework.NeutralDefectConfiguration`: the selected rank-two integer
Burgers components obey componentwise vector neutrality and contain a
nonzero opposite-charge pair in the valid low-temperature regime. This makes
the source's `sum_R b(R)=0` and actual dislocation-pair premise value-bearing;
the elastic Hamiltonian and quadratic-fugacity calculation remain local. Its
source-sensitive token retains `SmoothSolidSetup` and
`SmoothSolidResult`; it does not infer the source's Burgers route from
the shared neutral-pair endpoint.
It also consumes `Framework.LogarithmicDefectThermodynamics`: the valid
two-dimensional dislocation setup retains core energy, bare logarithmic
binding, positional entropy, and weaker screened binding. The shared
`F=E_core+(binding-T*entropy) log(L/a)` relation preserves the entropy
argument and its finite-size caveat without replacing the paper's elastic
or quadratic-fugacity calculation. Its source-sensitive thermodynamic token
retains `SmoothSolidSetup` and `SmoothSolidResult`; it does not
infer the finite-core calculation from the shared screened-threshold
endpoint.
The complete first-transition route also realizes a typed mechanistic
explanation whose component is the bound dislocation pair, activity is the
calculated fugacity/stiffness flow, organization is the selected phase data,
and phenomenon is unbinding with lost rigidity. This does not promote the
route to a generic RG or universal melting mechanism.

The source-sensitive version retains Halperin-Nelson's own derivation type.
It requires the smooth-solid setup and calculation, the recursion explicitly
calculated through quadratic order in fugacity, the dislocation-unbinding
bridge, and the separate perturbative-scope proposition. It is proved from
those inputs rather than from the established shared transition or ordinary
mechanism. A framework converse model shows that the common endpoint cannot
reconstruct this source route.

The neutral, thermodynamic, and transition routes now also assemble into a
source-sensitive composition. Its fourth token retains the smooth-solid
result, quadratic-fugacity recursion, equations (3)-(5), and the distinct
unbinding bridge; it is not inferred from the three completed shared
endpoints. The composed theorem therefore preserves all four source
obligations while still forgetting back to the ordinary physical
composition.

## Original triangular defects, hexatic correlations, and substrate tests

The smooth-solid source now retains triangular basis vectors
`e_1=(1,0)` and `e_2=(1/2,sqrt(3)/2)` with `e_1 dot e_2=1/2`. The opposite
integer Burgers charges are `(1,0)` and `(-1,0)`, so `sum b=0`. The
positive core energy `E_c=log(10)` gives the nonzero source fugacity
`y=exp[-E_c/(k_B T)]=1/10`.

The independent recursion witness has `K=16 pi` and
`mu_bar=mu_bar+lambda_bar=8 pi`. Its shear derivative is
`(3 pi/100) exp(-2) I_0(2)`, its strictly larger bulk derivative is
`(3 pi/100) exp(-2)[I_0(2)+I_1(2)]`, and its fugacity derivative is
`(pi/50) exp(-1) I_0(1)`. Both modified Bessel functions are defined by
their genuine angular integrals, with their required positivity proved in
Lean rather than replaced by invented constant values. A separate critical
witness has `y=0`, exact `K_c=16 pi`, and the actual solid-side limit
`1/(4 pi)`, so a zero-fugacity fixed point is not mistaken for the
nonzero-fugacity flow calculation.

The selected hexatic has `T_m=1`, `T=3/2`, and `T_i=2`. Its translational
correlation is `exp(-2)`, while the sixfold correlation is algebraic with
`eta_6=18 k_B T/(pi K_A)=1/8` and `K_A=216/pi`.
`psi_6=exp(6 i theta)` is invariant under `theta -> theta+pi/3`. One free
dislocation coexists with zero free disclinations in the intermediate phase;
the separately stated upper-transition expectation `eta_6(T_i)=1/4` is
not derived from the selected intermediate-temperature value.

The essential singularity retains
`xi_+(T)=a exp[b/(T/T_m-1)^nu]` and bounds
`0.44816 < nu < 0.44818`; it neither sets `nu=1/2` nor promotes
`nu=0.44817...` to an exact truncated decimal.

The floating-solid witness has substrate exponent `eta_M=6`, eigenvalue
`lambda_M=2-eta_M/2=-1`, elastic coupling `K_R=20 pi`, and shortest
reciprocal vector `9 pi`. Stability requires both `lambda_M<0` and
`K_R>16 pi`. The separate commensurate witness retains the same stable
elasticity but has `eta_M=2`, relevant `lambda_M=1`, and shortest vector
`7 pi`.

Twenty-four inhabited Halperin-Nelson melting boundaries distinguish charge
neutrality from defect binding, the three independent recursion equations,
hexatic from isotropic correlations, approximate from exact critical
exponents, and substrate locking from dislocation stability.

## Acceptance Criteria

- Every substantive claim and inference has an original-paper anchor.
- All six routes terminate in checked Lean theorems and have exhaustive
  semantic realization.
- The first dislocation transition is not collapsed into the higher
  disclination transition.
- The calculated exponent-stiffness relation in the intervening phase does
  not establish the separately expected quarter exponent at the higher
  transition.
- Calculated conclusions are distinguished from author expectations.
- The periodic-substrate phase structure remains distinct from the smooth
  substrate route.
- The selected dislocation inputs first construct the complete shared
  `DefectUnbindingRouteApplicableAt` proposition before the shared transition
  theorem is invoked.
- The output-led established shared transition retains exact selected
  semantics and the realized bound-to-unbound phase physics. The
  high-temperature calculation and paper-local interpretation bridge remain
  reconstructible route views rather than stored result fields.
- The paper exposes a named theorem projecting the established shared route
  to `NonvacuousDefectUnbindingTransitionAt`, where the ordered and unbound
  phase relations hold together at the selected model.
- `dislocation_route_realizes_mechanistic_defect_unbinding_explanation`
  exposes the typed mechanism while leaving elastic, correlation, substrate,
  and later disclination physics local.
- `quadratic_fugacity_dislocation_rg_realizes_source_mechanistic_defect_unbinding_explanation`
  retains the paper's elastic-decomposition, quadratic-fugacity, and
  perturbative-scope derivation without deriving provenance from shared
  outputs.
- `quadratic_fugacity_dislocations_realize_source_sensitive_composed_defect_unbinding`
  retains the neutral, finite-core thermodynamic, transition, and cross-stage
  handoff derivations simultaneously.
- The established shared transition realizes all 17 canonical claims, from
  exact selected semantics and every bound-phase premise through both RG-flow
  outputs, the interpretation bridge, dislocation unbinding, the orientational
  phase, lost rigidity, the direct endpoint, and the established transition.
- The grounded Halperin-Nelson adapter transfers every canonical claim to the
  selected melting theory and represented triangular two-dimensional solid.
- The selected calculation is distinguished from the
  dislocation-mediated melting theory using it and from the represented
  triangular two-dimensional solid. Both interpretation bridges retain the
  two-dimensional triangular system and selected smooth substrate. The
  quadratic-fugacity recursion, unbound dislocations, orientational phase,
  and lost long-wavelength rigidity remain in the technical route.
- The adapter constructs a named 16-field model, proves exact semantic
  retention by reflexivity, and consumes that certificate before route
  applicability.
- Its shared context owns and binds the triangular-system description, solid
  and orientational phases, low- and above-melting regimes, dislocation,
  fugacity, and elastic coupling. The named model is the resulting unique
  `selectedModel`, while smooth-substrate physics remains in the paper-local
  predicates and interpretation bridges.
- `defect_unbinding_model_inputs_establish_theory_model_grounding` consumes
  the exactly selected inhabited bound-dislocation phase, system and substrate
  interpretation inputs, and conditional claim transfer. It does not assume
  the high-temperature flow, unbinding bridge, unbound phase, or lost rigidity.
- Typed framework countermodels show that exact selection without the bound
  phase cannot ground, while the inhabited bound phase can be grounded with
  the defect-unbinding route false; the final paper theorem joins grounding to
  the separately established route.
- A completed technical transition does not itself supply the theory/world
  bridges, and even declarations of all 16 theory/world claims do not
  reconstruct the technical route.
- An implication-valued unbinding bridge is not treated as applicable without
  the actual high-temperature flow calculation.
- Calculation contracts and author expectations enter the source map as
  independent inputs; every non-root result step reconstructs its exact
  smooth-solid, dislocation, orientational, substrate, or scope premises from
  checked ClaimsHold data before applying the paper-local theorem.
- A finite countermodel blocks promotion of the calculated
  exponent-stiffness relation into the expected quarter exponent.
- The recursion-formula countermodel retains positive elastic/critical
  scales, nonnegative fugacity, the bulk and fugacity flows, and the
  inverse-elastic coupling definition while falsifying the independent shear
  flow and critical elastic relation.
- The 16-field mutation audit detects changes to every selected index and
  route-used relation family.
- The paper's perturbative scope and alternative-mechanism caveat survive in
  the final formal conclusion.
- Source, policy, build, formal-logic, and axiom audits pass.
