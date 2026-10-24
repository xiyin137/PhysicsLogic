# Abrahams-Anderson-Licciardello-Ramakrishnan 1979 Formalization Target

## Primary Source

E. Abrahams, P. W. Anderson, D. C. Licciardello, and T. V. Ramakrishnan,
*Scaling Theory of Localization: Absence of Quantum Diffusion in Two
Dimensions*, Physical Review Letters **42** (1979), 673-676.

The original APS article and searchable extracted text are archived under:

`references/paradigm/condensed-matter/abrahams-anderson-licciardello-ramakrishnan-1979/`

## Formal Scope

`PhysicsLogic/Papers/AbrahamsAndersonLicciardelloRamakrishnan1979.lean`
must distinguish:

1. the zero-temperature finite hypercube and boundary-condition sensitivity
   from macroscopic conductivity;
2. the Thouless energy over level spacing from its dimensionless-conductance
   interpretation;
3. the one-parameter composition hypothesis from the differential beta
   function defined from it;
4. continuity and monotonicity assumptions from calculated small- and
   large-conductance asymptotics;
5. the localized exponential asymptotic from the diffusive Ohmic asymptotic;
6. the three-dimensional unstable fixed point and critical scaling from the
   two-dimensional always-negative flow;
7. logarithmic-to-exponential crossover from a sharp mobility edge or a
   universal conductivity jump;
8. derived conditional conclusions from the unresolved equivalence,
   mean-free-path, and fuller-paper obligations.

The source graph must also keep source-facing contracts separate from inherited
route outputs. Boundary sensitivity, one-parameter composition, asymptotic,
topology, dimensional-flow, crossover, and scope assessments are independent
paper hypotheses or calculations. Full scaling, regularity, and scope setups
are reconstructed only from checked premise maps that combine certified
predecessor results with their genuinely local assumptions.

The literal source equations (3)-(5) are a separate checked obligation, not
just labels attached to those abstract relations. A paper-local
`ScalingFlowFormulaReadout` owns real-valued families for the boundary-energy
shift, mean level spacing, finite conductance, Thouless number, blocked scale,
block-composition law, logarithmic derivative, and beta function. The
propositions `EquationThreeThoulessNumberFormulaAt` and
`EquationsFourAndFiveScalingFlowFormulaAt` retain

- `g(L) = Delta E(L)/(dE(L)/dN) = G(L)/(e^2/(2 hbar))`;
- `g(b L) = f(b, g(L))`; and
- `d ln g(L)/d ln L = beta(g(L))`.

Every real-valued family is connected to the paper-local abstract vocabulary
only through an explicit representation proposition. A named
one-parameter-flow output alone is therefore not allowed to stand in for the
printed equations.

The asymptotic source equations (6)-(9) are retained separately by
`AsymptoticFormulaReadout`. They state the large-conductance limit,
positive-side small-conductance logarithmic asymptotic, locator expansion, and
large-conductance logarithmic-scale derivative:

- `lim_[g -> infinity] beta_d(g) = d - 2`;
- `lim_[g -> 0] beta_d(g) = ln[g/g_a(d)]`;
- `beta = ln(g/g_a)[1 + alpha g + ~ g^2 + ...]`; and
- `dg/d ln L = g(d - 2 - alpha/g + ...)`.

The equation-(7) right side diverges as `g -> 0`, so Lean records the
source statement as a positive-side vanishing-difference asymptotic instead of
misstating it as a finite limit. The two ellipses become explicit remainder
families whose selected quadratic and inverse-square coefficients are
controlled by `Filter.Tendsto` propositions. Those are imported mathematical
outputs, not proofs of a convergent microscopic expansion.

The two-dimensional crossover equations (15)-(16) are retained by
`CrossoverFormulaReadout`:

- `g ~= g_0 - A g_c ln(L/L_0)`; and
- `L_1/L_0 = exp[(1/A)(g_0/g_c - 1)]`.

Equation (15) is printed with an approximate sign and is described as an
extrapolation, so Lean records an explicit nonnegative tolerance family and
an absolute-error inequality on the selected extended-side scales. Equation
(16) retains the printed equality together with the paper's crossing
condition `g(L_1) = g_c`. The later exponential branch remains a separate
physical output of the crossover calculation.

## Shared Framework Boundary

Together with MacKinnon-Kramer 1981, this paper earns:

- `PhysicsLogic/Framework/OneParameterLocalizationScaling.lean`

The shared component retains only finite-scale disordered-system selection,
single-variable scale closure, a separately specified flow function,
continuity and monotonicity, localized and diffusive asymptotics,
two-dimensional negative flow with a qualified localized branch, and a
three-dimensional unstable separator. This paper realizes scale closure by
its paper-local analytic block-composition calculation. The Thouless-number
definition,
perturbative estimates, crossover length, conductivity exponent, and detailed
epistemic status of the assumptions remain paper-local.

The adapter context must own all eight selected values and fourteen relation
families, construct its unique named shared model, and prove
`one_parameter_localization_scaling_model_retains_paper_semantics`. The
applicability theorem consumes that exact-semantics certificate, including the
relations expressing that microscopic derivation, unconditional
infinite-volume localization, and exact critical data have not been
established. The theory/world interpretation must require equality with this
named model, including its analytic-composition predicate functions. Its
model-use and world-representation
predicates must require only the source-anchored finite hypercube setup and
explicit paper-local interpretation relations, not block composition,
beta-flow, dimensional calculations, or the complete shared result. A named
grounding theorem must consume that setup and explicit theory/world claim
transfer bridges before a separate theorem combines grounding with the
established scaling route.

The complete analytic route also projects to the direct shared
`NonvacuousOneParameterLocalizationScalingAt` proposition. Thus the selected
finite hypercube, one-parameter closure, defined beta flow, regularity,
asymptotics, dimensional conclusions, qualified scope, and three denied
overclaims are jointly present. The implication-valued block-composition and
flow calculations are consumed rather than stored in that endpoint and are
reconstructed from its direct outputs. The separate theorem
`finite_hypercube_inputs_make_shared_finite_scale_setup` supplies the exact
setup needed for grounding without consuming any scaling conclusion.

The same raw route now yields an ordinary
`DirectStructuralDimensionalLocalizationFlowExplanationAt` without making
paper provenance part of the physical constraint. The stronger
`analytic_source_inputs_realize_source_structural_dimensional_localization_flow`
retains the typed finite-hypercube block-composition derivation separately.
Neither explanation consumes the output-led shared endpoint.

## Logical Cautions

- One-parameter scaling is a physical hypothesis, not derived microscopically.
- The Thouless-number/conductance equivalence is not claimed as precisely
  proved in the paper.
- Continuity and monotonicity are explicit assumptions.
- The possible relevance of the mean free path is not definitively excluded.
- The two-dimensional conclusion is conditional on the scaling assumptions.
- A crossover resembling a mobility edge is not a true metallic phase.

## Acceptance Criteria

- Every main route terminates in a substantive Lean theorem.
- Every source-map atom and route has exhaustive semantic coverage.
- Source-facing calculation and assessment contracts are premise-free claims;
  no nonempty-premise step is certified by ignoring its premise map.
- The one-parameter scaling setup, flow-regularity assumptions, and scope
  setup are assembled from exact local and inherited propositions rather than
  accepted as opaque downstream inputs.
- Equations (3)-(5) are exposed as separate premise-aware route outputs, with
  exact source anchors and a checked countermodel showing that a named
  scaling-flow output does not supply their value-level content.
- Equations (6)-(9) are exposed as a separate premise-aware asymptotic route
  output, with explicit one-sided limits and remainder families rather than
  prose labels or unjustified convergence claims.
- Equations (15)-(16) are exposed as a separate premise-aware crossover route
  output, preserving the approximate sign through a tolerance inequality and
  retaining the printed crossover-length equality.
- Paper-local established results retain their setup and direct physical
  outputs, including the denied microscopic derivation and open-scope facts,
  but do not store the implication-valued contracts that produced them.
- The source map checks both the exact direct predecessor graph and the exact
  transitive dependency closure.
- The shared adapter retains all assumptions needed for each shared output.
- The context owns all eight selected indices and all fourteen route-used
  relation families; changing any one destroys the direct nonvacuous scaling
  endpoint as well as failing its exact semantics.
- Theory/model/world grounding is constructible from the finite hypercube
  setup and explicit semantic bridges without any scaling-route result.
- Ordinary and source-sensitive structural explanations are separate: the
  former uses the shared qualified scaling route, while the latter retains
  the typed 1979 block-composition derivation.
- A checked countermodel grounds the model and declares all theory/world
  claims while the technical scaling route is false.
- Countermodels preserve every logical caution above.
- The named flow, asymptotic, and crossover countermodels retain positive
  Planck normalization, nonzero charge/level spacing, positive block factor,
  positive selected dimension/reference conductance, and positive crossover
  scales with nonnegative tolerance, while falsifying the Thouless relation,
  positive-correction domain, or crossing condition. No constant proposition
  substitutes for these distinctions.
- Source, policy, build, formal-logic, and axiom audits pass.

## Actual Scale-Trajectory Refinement

The 2026-09-01 review read the complete archived article and visually checked
pp. 674-675. Equation (5) now means an actual derivative of a positive curve
calibrated to the selected Thouless values and positive physical scales.
`logarithmicConductanceDerivativeValueAt` is computed by `deriv`, not stored
as independently assignable data. The established one-parameter result and
shared adapter retain that actual derivative.

The two-dimensional route separately declares continuation on every future
scale and monotonicity of the actual beta function. The source map labels
this reconstructed premise as a physical principle, checks that the 2D
and crossover routes use it, and checks that the 3D route does not. Negative
beta and this continuation now imply an actual zero limit and exclude an
eventually positive lower bound on conductance. Neither conclusion is a
supplied structure field or calculation output.

Constructed controls retain exponential localization with source-shaped beta
asymptotics, block composition without the asserted derivative, and a finite
positive branch that fails global continuation despite a negative monotone
beta function. They do not reconstruct an Anderson Hamiltonian or all
perturbative corrections of equations (8)-(9).

The printed subscript of equation (7) appears to say large g although its
surrounding paragraph derives a small-g asymptotic. The reconstruction follows
that stated small-conductance argument; the archive itself is unchanged.
