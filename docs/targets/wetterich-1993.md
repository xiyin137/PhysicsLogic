# Wetterich 1993 Target

## Primary source

Christof Wetterich, *Exact evolution equation for the effective potential*,
Physics Letters B 301 (1993), 90-94.

The archived original PDF and author TeX are under:

`references/paradigm/qft/wetterich-1993/`

## Formal scope

`PhysicsLogic/Papers/Wetterich1993.lean` must capture:

1. The scale-dependent quadratic term, generating functional, average field,
   connected two-point function, modified Legendre transform, and inverse
   propagator-Hessian identity are separate construction premises.
2. Differentiation at fixed average field and subtraction of the regulator
   term supply the connected-propagator trace calculation. Lean then uses
   the separately supplied inverse identities to derive the exact flow with
   the actual inverse of the full regulated Hessian; the final formula is
   not the imported calculation's value-level output.
3. Regulator positivity, the infrared vanishing condition, ultraviolet
   divergence, and momentum-shell localization have different logical roles.
4. Separate endpoint calculations establish convergence to the full
   effective action and classical action. Their combination supports the
   interpolation and complete-flow-solution interpretation; the endpoint
   calculations and bridges remain explicit source inputs.
5. The derivative expansion, constant-field expansion, and quadratic
   fluctuation calculation lead to an exact potential equation retaining the
   full `Z` and `Y` dependence.
6. Neglecting `Y` and derivatives of `Z` yields the approximate potential
   equation. The zero-anomalous-dimension statement remains an author
   expectation, prior applications remain evidence, and quantitative error
   control remains open.
7. Regulator zero-mode qualifications distinguish noncommuting infrared
   limits for shapes `beta > 1` from the commuting, masslike preferred
   choice `beta = 1, a = 1/2`. The softer `0 < beta < 1` ultraviolet
   warning retains the source's finite limiting wavefunction normalization.
   The open exact constrained-average-action correspondence remains in
   the final theorem.
8. Theory/model/world grounding is explicit and does not follow from the
   technical calculation alone.

## Actual inverse realization

The general formula uses one unital ring of kernels, which may be
noncommutative and infinite-dimensional. Its addition and composition are
the mathematical operations, and its propagator is `Ring.inverse` of
`Gamma^(2) + R`. The supplied connected propagator must satisfy both
`G * (Gamma^(2) + R) = 1` and `(Gamma^(2) + R) * G = 1` on the same
calculation domain. These identities imply invertibility and identify the
actual inverse with `G`; substitution into the earlier connected trace
derives the final equation. Two-sided admissibility is the formal
realization of the source's inverse notation, not a claim that the original
paper separately prints two inverse equations.

The source anchors are the Legendre identity at author-TeX lines 198-212,
cutoff subtraction at 221-225, and connected trace followed by inverse
substitution at 226-231. General functional integration, Hessian and trace
realization, and analytic domains remain explicit obligations. The same
connected family is tied to the selected average-action and regulator
families, and the paper-supplied shared relation retains the full formula.
No Wetterich-specific inverse or trace convention is added to the neutral
shared framework.

Coherent scalar controls use the quadratic coefficient `m >= 0`, `R=e^t`,
`W(J)=J^2/[2(m+e^t)]-log(m+e^t)/2`, and
`Gamma(phi)=m phi^2/2+log(m+e^t)/2`. Mean fields, both Hessians,
Legendre subtraction, and the scale derivative are checked from these
same functions. A separate two-mode matrix test constructs its own action,
Hessian, regulator, and trace before invoking the public substitution
theorem. These are interface controls, not a construction of the continuum
functional integral or witnesses of the entire endpoint route.

Negative controls distinguish a genuine invertible domain without the flow
equality, a connected trace equality with a false inverse interpretation,
and a totalized inverse identity at a singular Hessian. In particular,
`Ring.inverse 0 = 0` cannot certify an admissible physical flow.

## Reuse decision

Together with the original Wegner-Houghton 1973 paper, Wetterich 1993
instantiates `Framework/ExactRegulatedScaleFlow.lean`. The shared component
contains the regulated scale-dependent family, exact full flow calculation,
actual selected scale, selected sector, exact projected equation, and
theory/model/world grounding.
The paper adapter must state proposition-valued relations for use of the
shared model, representation of the selected scalar-field system, and
transfer of every shared claim; the technical calculation alone supplies none
of these relations. The shared model must also exactly retain the two
scale-dependent families, selected scale, both equations, the selected sector,
and all four scale-indexed route relations.

The same pair independently exercises the generator/integration distinction
in `Paradigm/RenormalizationGroup.lean`. Wetterich's exact flow realizes the
infinitesimal-generator predicate. Infrared convergence and the adequate
finite-cutoff ultraviolet initial value form an explicit paper-local
condition, and the complete-solution implication realizes the separate
integration bridge. Only their checked composition establishes the shared
integrated scale flow.

The paper independently realizes `Paradigm/OrderedLimits.lean` through its
original regulator family
`f_k(q) = exp[-a(q^2/k^2)^beta]` and inverse average propagator
`P(q) = q^2 / (1 - f_k(q)^2)`. Both orders use the same actual function,
nontrivial positive-side approach filters, and extended-real outcomes.
For `beta = 1, a = 1/2`, the formalization proves the normalized remainder
`[P-(k^2+q^2/2)]/q^2 -> 0` at fixed positive `k`, as well as both iterated
limits zero. The finite leading-expression values are not asserted to equal
the exact propagator at nonzero momentum.

For every `a > 0, beta > 1`, momentum first gives positive infinity and
scale first gives zero after the outer limit. Transferring that result from
`P` to `R_k(x)=Zhat(x)[P_k(x)-x]`, `x=q^2`, requires a nonzero positive
finite limit of `Zhat`. This is an explicit compatibility condition, not a
new premise attributed to the author. The actual control `Zhat(x)=x`,
`beta=2, a=1/2` has positive regulators whose two infrared orders both give
zero even though the inverse-propagator orders differ.

For every `a > 0, 0 < beta < 1`, finite `Zhat(x)->z0` gives a zero mode
that stays zero as `k -> infinity`. This finite-normalization qualification
is explicit in the original TeX. With `Zhat(x)=1/sqrt(x)` and the softer
representative `beta=1/2, a=1/2`, the actual zero-mode regulator is instead
`k` and diverges in the ultraviolet. Direct totalized evaluation at `x=0`
also differs from the physical positive-side limit. Source-map atoms retain
these actual profile, asymptotic, and conditional parameter contracts; no
independently assigned outcome field remains.

Wetterich does not instantiate `Framework/CoarseGrainedScaling.lean`. That
component requires controlled elimination, explicit rescaling, and
selected-sector prediction equivalence. The Wetterich-specific modified
Legendre transform, endpoint interpolation, derivative expansion, useful
truncation, and regulator qualifications remain paper-local.

## Acceptance criteria

- Exact, endpoint, potential, truncation, and scoped-grounding routes are
  distinct.
- Every route terminates in a substantive Lean theorem.
- Every source-map route has a semantic realization theorem.
- Raw construction facts, calculations, endpoint bridges, projection
  calculations, truncation bridges, and grounding bridges enter as
  premise-free source hypotheses; only genuine result steps compose them.
- Every composed result reconstructs its exact named `ClaimsHold` premises
  before invoking the paper-local theorem or assembling the exact output.
- A named exact-model retention theorem is consumed before shared
  applicability. Grounding uses the exact selected model, realized regulated
  functional setup, paper-local theory-use and represented-system facts, and
  claim-by-claim transfer; it requires no exact-flow output, projection setup,
  or potential-projection route.
- The shared context owns the average-action family, regulator family,
  ultraviolet scale, exact effective-action equation, derivative-expansion
  sector, and exact potential equation; the adapter uses the unique resulting
  `selectedModel`.
- The established shared projection exposes a named
  `NonvacuousExactProjectedScaleFlowAt` theorem, so the selected setup,
  exact full equation, projection setup, and exact potential equation hold
  together rather than only behind implication-valued calculations.
- The raw regulated-Legendre route realizes
  `DirectStructuralExactRegulatedFlowExplanationAt` before any established
  wrapper is consumed. A typed `WetterichExactFlowDerivation` relation
  retains the regulated functional setup and exact-flow calculation and
  yields `DirectSourceStructuralExactRegulatedFlowExplanationAt` without
  borrowing the shared established full-flow endpoint.
- The derivative-expansion potential route separately realizes
  `DirectStructuralExactProjectedScaleFlowExplanationAt`. Its
  source-sensitive token retains the raw regulated functional setup,
  exact-flow calculation, derivative-expansion setup, and potential
  projection calculation, then yields
  `DirectSourceStructuralExactProjectedScaleFlowExplanationAt` without
  identifying the projected route with the full-flow derivation.
- The exact-potential projection adapter must recover the local established
  full flow from the shared full-flow certificate and recover the derivative-
  expansion setup from the shared projection setup; it may not ignore those
  inputs and rerun cached paper-local premises.
- Exact selected setup is required inside shared model use and representation,
  while entailment retains exact selection, so grounding rejects a bare model
  or one with altered route relations.
- Exact-selection and direct-endpoint mutation countermodels cover all six
  selected indices and four retained relation families.
- Imported functional and limit calculations occur as explicit theorem
  hypotheses with exact logical outputs.
- The inverse source atom retains actual two-sided kernel identities. The
  exact-flow calculation supplies the earlier connected trace, and the
  final formula theorem must consume the inverse source premise.
- The established shared exact flow retains that derived equation, its
  invertible domain, and the selected connected-propagator family.
- The finite-cutoff statement `Gamma_Lambda` approximately equals `S` is a
  separately anchored source-map premise, not hidden inside exact flow or
  interpolation, and the complete-solution route consumes it explicitly.
- The approximate flow is not promoted to a controlled approximation without
  an actual target prediction in the selected observable sector and
  prediction-level accuracy data.
- The original regulator profile and inverse propagator retain positive
  momentum and scale domains, distinct shape exponents, actual leading
  expressions, candidate versus certified ordered outcomes, finite versus
  divergent results, and separate ultraviolet qualification. Both limits are
  limits of the same represented function, not a table of chosen outcomes.
- All positive `a` and the full sharper/softer `beta` ranges are retained.
  Finite normalization in the softer warning and nonzero normalization in
  the sharper inverse-to-regulator transfer cannot be omitted.
- The preferred correction is an actual asymptotic remainder; a totalized
  zero-momentum function value is not a physical zero-mode limit.
- The preferred-shape commuting result cannot be transferred to the sharper
  shape; conversely, sharper-shape noncommutation cannot be transferred to
  the preferred source-selected shape.
- Countermodels separate exact flow from endpoints, useful truncation from
  quantitative control, technical completion from grounding, and complete
  grounding from a technical route. They also show that missing full-flow or
  projection setup cannot hide behind an implication-valued calculation.
  Declared theory/world claims do not reconstruct a missing exact-flow route.
- The paper-local countermodels are value-backed rather than feature truth
  tables. The exact-flow formula witness retains logarithmic scale,
  differentiability, the represented regulator derivative, genuine inverse
  identities, and finite trace while falsifying the trace-flow equality.
  Two further certified boundaries reject a false connected propagator and
  a singular Hessian even when a weaker trace equality holds. The route
  witnesses separately retain IR/UV action mismatches, ultraviolet growth,
  finite-cutoff initial mismatch/tolerance, both interpolation endpoints,
  the zero-anomalous-dimension truncation relation, prediction error and
  tolerance, and an indexed scalar-system representation relation. A useful
  approximate equation can therefore fail its explicit prediction-level
  accuracy inequality even when the exact and endpoint routes are complete.
- All source, policy, build, formal-logic, and axiom audits pass.
