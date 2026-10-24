# Bogner-Furnstahl-Perry 2007

## Primary Source

- S. K. Bogner, R. J. Furnstahl, and R. J. Perry, *Similarity
  Renormalization Group for Nucleon-Nucleon Interactions*,
  arXiv:`nucl-th/0611045v1` (2006), published in Physical Review C **75**,
  061001 (2007), DOI `10.1103/PhysRevC.75.061001`.
- `references/paradigm/nuclear/bogner-furnstahl-perry-2007/` contains the
  original v1 PDF, source archive, author TeX, and extracted reading text.
- PDF SHA-256:
  `34027558abb34c117fa58e4a40ec67980cd509c7c0bc35613a15e663547282a7`.
- Source-archive SHA-256:
  `4b8fab9879f41c81c4e7389ee3ae4b2f1f73cfd6972f20755eb293122878a2b3`.

Source anchors use author-TeX line numbers and stable v1 PDF pages. In the
rendered v1 paper, the author-TeX label `eq:diffeq` is equation (6); equation
(4) is the generator choice `eta = [T_rel,H_s]`.

## Target

Parse seven source-ordered routes:

1. diagnose strong short-range repulsion, the tensor force, correlations, and
   nonperturbative behavior in unevolved NN interactions;
2. construct the unitary flow with explicit continuity in the selected flow
   parameter, actual two-sided unitary Hamiltonian similarity, the
   anti-Hermitian kinetic-energy generator, both actual matrix commutators,
   and the inverse-fourth-root resolution relation `lambda^4 s = 1`;
3. derive the partial-wave momentum equation and far-off-diagonal
   exponential suppression, retaining equation (6)'s selected derivative,
   `-(k^2-k'^2)^2 V_s(k,k')` term, `2/pi` radial integral kernel, and the
   dominance-qualified `exp(-s (k^2-k'^2)^2)` leading-term formula;
4. retain exact unitary observable preservation separately from numerical
   phase-shift and deuteron checks;
5. retain the actual nonpositive-energy free-resolvent eigenproblem,
   nonzero Weinberg eigenvector, strict `|eta|<1` infinite Born-series
   criterion, and separately qualified finite-basis numerical evidence;
6. identify running two-body-only triton energies with an omitted evolving
   three-body interaction and retain the unperformed operator evolution;
7. combine the results without promoting numerical evidence or future work
   into exact deductions.

## Logical Cautions

- Unitarity and off-diagonal suppression are independent inputs.
- Selecting a unitary transformation and naming a flow parameter does not by
  itself supply continuity in that parameter. The paper-local flow setup
  retains this relation explicitly before the differential equations are used.
- Anti-Hermiticity alone does not select the source kinetic-energy
  commutator, and the correct generator alone does not establish the
  double-commutator Hamiltonian derivative.
- A nonunitary congruence can preserve the syntactic form `U H U†` while
  changing the actual Hamiltonian determinant and spectrum.
- The source resolution is an inverse fourth root; an inverse square root
  gives a different physical scale.
- Every downstream setup is local to its paper branch; the established
  nuclear problem or unitary-flow result is an explicit calculation or
  assessment input, not a hidden field of the setup.
- Observable preservation consumes the established unitary flow, not the
  momentum-suppression result.
- Convergence evidence consumes the evolved unitary flow, not either the
  momentum-suppression route or the phase-shift/deuteron
  observable-preservation route.
- The two-body-only triton scope diagnosis consumes the evolved unitary flow,
  not the selected fixed-basis convergence evidence.
- The displayed phase-shift agreement is explicitly qualified by numerical
  errors.
- Improved perturbativeness and convergence are supported by selected
  numerical diagnostics, not proved for every nuclear Hamiltonian.
- The Weinberg Born series converges only for the strict bound
  `|eta| < 1`: negative eigenvalues, reduced magnitudes, the boundary
  `|eta|=1`, or computed finite partial sums are individually insufficient.
- The source eigenproblem requires `E <= 0`, the stated resolvent-potential
  order, and a nonzero eigenvector.
- A two-body unitary transformation does not preserve a three-body
  calculation when induced three-body operators are omitted.
- Consistent three-body and non-Hamiltonian operator evolution is proposed,
  not performed in this paper.

## Lean Semantics

`PhysicsLogic/Papers/BognerFurnstahlPerry2007.lean` keeps the nuclear problem,
unitary flow, suppression, observable, convergence, and scope routes separate.
The unitary-flow setup binds the selected transformation and selected flow
parameter to an explicit continuity proposition, rather than relying on the
route name to carry that physics.
The source-ordered presentation is not treated as a single logical chain:
after the continuous unitary flow, momentum suppression, two-body observable
preservation, selected convergence evidence, and three-body omission diagnosis
are independent branches. Each implication-valued calculation or assessment
contract is introduced as a premise-free raw hypothesis. Its result step then
recovers the exact selected predecessor result, local setup, and contract from
the checked `ClaimsHold` premises before applying the substantive paper
theorem; predecessor route certificates establish availability only.
Value-bearing countermodels witness that
unitarity with a selected parameter need not supply parameter continuity,
two-body preservation and fixed-basis convergence evidence can each hold
without far-off-diagonal suppression, and that two-body-only triton running
can expose omitted three-body physics without a selected fixed-basis
convergence result.
Together with Głazek-Wilson 1993 it realizes
`Framework/UnitarySimilarityDecoupling.lean` through the selected
parameterized unitary flow itself, without a duplicate route tag.

The generator, momentum-space differential equation, selected NN channels,
phase shifts, deuteron data, Weinberg eigenvalues, oscillator-basis
calculations, and three-body omission remain paper-local.
The momentum branch now keeps a value-level scalar shadow of author-TeX
equation (6): the selected partial-wave channel, two selected relative
momenta, `hbar^2/M = 1`, the derivative, the first kinematic term, and the
restricted radial integral's
`q^2 (k^2+k'^2-2q^2) V_s(k,q)V_s(q,k')` kernel are explicit, while
integrability remains an imported analytic hypothesis.
The far-off-diagonal exponential equality is retained only together with the
separate dominance premise; it is not promoted to an exact solution of the
full nonlinear equation.

The continuous-flow route now exposes equations (1)-(5) as an actual
finite-dimensional operator model. Its positive witness retains
`T_rel = diag(0,1)`,
`H_s = [[0,1],[1,5/4]]`,
`eta = [[0,-1],[1,0]]`, and
`dH_s/ds = [[-2,-5/4],[-5/4,2]]`. The source resolution relation
`lambda^4 s = 1` is checked both at the shared readout and at the
nontrivial `(s,lambda)=(1/16,2)` example; `lambda=4` incorrectly
implements an inverse square root. The separately selected Weinberg
readouts satisfy both free-resolvent inverse identities and the actual
eigenvector equation. For `E=-1`, the initial `eta=-2` mode has finite
third-order partial sum `-5` but a divergent infinite Born series,
whereas the evolved `eta=-1/2` mode has third-order partial sum `5/8`
and a genuinely convergent series. Lean proves the exact equivalence
between summability and `|eta|<1`; the `-1` boundary, the reduced
`-3/2` mode, positive source energies, reversed noncommuting kernels,
and zero vectors are all independently rejected.

The five paper-local dependency countermodels retain the relevant scalar
physics. The selected boundary witness has `s=1`, off-diagonal momenta
`(0,1)`, equal initial/evolved matrix elements, and zero derivative/integral
contribution, so equation (6) and its leading exponential fail while the
named momentum domain remains valid. Zero unitary defect coexists with a
`(0,1,1)` continuity jump. Equal two-body observables within tolerance and a
size-four basis with errors `2 -> 1` and Weinberg magnitude `2 -> 1/2` each
coexist with absent suppression. The two-body-only triton energies `(-7,-8)`
at `lambda=(2,1)` retain an omitted-three-body contribution difference of one
while convergence remains absent. No proposition wrapper or dependency-status
truth table replaces these distinctions.
All nineteen source-valued countermodels are now independently required by
`Fidelity.BoundaryId`, including the actual operator-generator, resolution,
unitarity, resolvent, eigenvector, Born-series, two-body/three-body,
suppression, and finite-basis distinctions. Thus formula erasure, a
discontinuous selected unitary parameter, incorrect operator equations,
false geometric-series shortcuts, and invented dependencies between the
four post-flow branches fail the compiled independent fidelity audit rather
than surviving merely as unused paper-local theorems.

The author-TeX lines 158-295 / PDF pp. 1-2 adapter also projects to the
model-native `NonvacuousUnitarySimilarityDecouplingAt` result. The shared
conclusion therefore requires an actual selected continuous unitary flow,
suppression, band interpretation, preserved two-body content, and stated
scope, without turning numerical evidence or omitted operator evolution into
the theorem. The adapter consumes the established suppression and observable
routes separately; neither branch supplies the other. The established shared
endpoint is exact selected semantics plus this direct result, with its
calculations and route reconstructed from realized outputs.

The same independent suppression and observable-preservation routes directly
realize `RouteStructuralUnitaryBandDecouplingExplanationAt`. The selected
continuous unitary flow satisfies the structural constraint and necessitates
the distinct phenomenon only for the selected off-diagonal momentum sector,
selected two-body content, and stated regime. The adapter does not consume the
established or nonvacuous shared endpoint; it neither preserves omitted
induced three-body operators nor turns numerical convergence evidence into an
explanatory premise.

The established route also realizes
`DirectSelectedContentPhysicalEquivalenceAt`. The continuous unitary flow
supplies the selected mathematical isomorphism, while the separate observable
evolution calculation supplies physical equivalence only for the selected
two-body content and stated scope. It does not infer preservation after
discarding induced many-body operators.

Grounding instead
consumes only the continuous unitary-flow setup, selected momentum sector, and
selected observable/two-body scope. It assumes no momentum suppression,
band-diagonal result, preservation calculation, or preserved observable
output.

## Acceptance

- All seven routes end in substantive Lean theorems.
- Every claim and inference has an original TeX/PDF anchor.
- The momentum-suppression result retains both
  `EquationSixPartialWaveMomentumFormulaAt` and
  `EquationSixFarOffDiagonalExponentialFormulaAt`; their conjunction is
  `EquationSixMomentumSuppressionFormulaPackageAt`, projected as the
  source-map output `suppressionFormula` by
  `retainMomentumSuppressionFormula`. Projection theorems and a countermodel
  show that named suppression relations alone do not supply either source
  formula.
- Numerical, interpretive, and open statuses propagate to the complete result.
- Downstream setup nodes and implication-valued calculation or assessment
  contracts are premise-free, while result steps explicitly consume exactly
  their selected semantic inputs.
- Source-map audits enforce the exact predecessor graph, premise-free contract
  introductions, exact result-step inputs, and the flow-only observable,
  convergence, and three-body-scope dependencies.
- Semantic coverage reconstructs every result from checked raw inputs and
  `ClaimsHold`; it does not mine predecessor certificates for physical atoms
  or assume completed route certificates in the all-routes theorem.
- Countermodels block reconstruction of momentum suppression from unitary
  two-body preservation or numerical convergence evidence, and block
  reconstruction of convergence evidence from three-body scope. A separate
  countermodel blocks reconstruction of parameter continuity from a unitary
  flow carrying only a selected parameter.
- All five dependency countermodels retain source-shaped flow, momentum,
  equation-(6), observable/tolerance, Weinberg/basis, or triton/three-body
  values and contain no enum-to-`Prop` truth table or bare proposition field.
- The shared exact-model adapter, qualified pre-output setup adapter, direct
  nonvacuous adapter, route-bounded structural-explanation adapter, and
  setup-bounded grounding compile.
- Source, policy, build, formal-logic, and axiom audits pass.
