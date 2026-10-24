# Ozawa 2003 Formalization Target

## Primary Source

Masanao Ozawa, *Universally valid reformulation of the Heisenberg uncertainty
principle on noise and disturbance in measurement*, *Physical Review A* 67,
042105 (2003), DOI `10.1103/PhysRevA.67.042105`.

The original arXiv v1 author TeX, six-page PDF, and layout-preserving text are
archived under:

- `references/paradigm/quantum-mechanics/ozawa-2003/`

The author TeX is the semantic parsing source. Later experiments and later
revisions of measurement-error definitions are outside this target.

## Formal Scope

`PhysicsLogic/Papers/Ozawa2003.lean` captures:

1. the distinction among prepared-state dispersion, operational
   noise-disturbance, and joint-measurement noise relations;
2. the sequential-apparatus reduction and both reasons it does not establish
   a universal noise-disturbance law, with the two combined-apparatus noises
   kept distinct and identified separately with the original noise and
   disturbance;
3. the indirect object-probe measurement model, including separate prepared
   object and composite interaction-input states;
4. rms output-deviation error and rms observable-change disturbance, together
   with their zero-value operational criteria;
5. the noise/disturbance-operator commutator identity and the universal
   correlation-term tradeoff, with equation (14) retained as
   `epsilon(A) eta(B) + correlationMagnitude / 2 >= commutatorHalfBound`;
6. independent intervention as a sufficient condition recovering the
   product-only law, with the recovered equation (2) retained as
   `epsilon(A) eta(B) >= commutatorHalfBound`;
7. the imported state-dispersion bounds used to derive the generalized
   error-disturbance relation, with equation (15) retained as
   `epsilon(A) eta(B) + epsilon(A) sigma(B) + sigma(A) eta(B) >=
   commutatorHalfBound`;
8. the back-action-evading amplifier as an independent-intervention
   benchmark with its vacuum-probe minimum-product condition;
9. the dependent-intervention noiseless transducer, its violation of the
   product-only law, its nearly sharp probe condition for near
   nondisturbance, and retention of the generalized relation;
10. the five-step optical construction and its status as an experimental
    proposal rather than a completed confirmation.

The three printed inequalities are not represented only by named
`...CalculatedAt` predicates. `TradeoffFormulaReadout` carries real values
for the selected error, disturbance, two input-state dispersions, the
already-halved commutator right-hand side, and the absolute correlation
numerator before equation (14)'s explicit factor of one half. The framework
provides value maps for each paper-local carrier, and the universal,
generalized, and independent-intervention calculations each emit the
corresponding proposition-valued inequality. A finite countermodel shows that
nonnegative rms/magnitude data and a strictly positive commutator half-bound
can all be present while equations (2), (14), and (15) fail.

The remaining five countermodels are also value-level. A valid prepared-state
dispersion product coexists with zero device error/disturbance and a failed
product bound; a noiseless follow-up has a nonzero joint-output bias; a
dependent-intervention readout violates equation (2) while satisfying both
equations (14) and (15); a linear interaction retains nonzero object
disturbance coupling; and a specified five-step optical process with ideal
homodyne residual has no completed experimental trial. No constant
proposition, truth table, or assumed countermodel conclusion replaces these
preparation/device, correlation, intervention, and evidence distinctions.

## Shared Extraction

Together with Heisenberg 1927, this paper earns:

- `PhysicsLogic/Framework/OperationalErrorDisturbance.lean`

The shared component retains a selected preparation, measurement interaction,
apparatus, measured and disturbed observables, operational error and
disturbance representations, a quantitative paper-local tradeoff calculation,
qualified operational scope, an explicit product-state bridge from the
prepared object state to the composite interaction input, and explicit
non-identification with prepared-state dispersion. The selected object-probe
states, intervention, apparatus, observables, RMS quantities, commutator
bound, and exact calculation predicates distinguish Ozawa's universal relation
from Heisenberg's microscope estimate without a route label. The adapter fixes
all sixteen values of the object-probe measurement instance in the shared
context and constructs the named model from its unique `selectedModel`; a
direct audit shows every value affects a route-used predicate.

The shared adapter retains equation (14) together with Ozawa's paper-local
universal-tradeoff predicate, but the scalar readout is not promoted into
`OperationalErrorDisturbance`: Heisenberg's independently earned route has a
different numerical calculation. The exact equations (2), (14), and (15)
therefore remain paper-local until another primary paper demonstrates genuine
reuse of the same value-level relation.

The established shared endpoint stores the selected setup and quantitative
and scope outputs directly, then reconstructs its calculation and scope
functions. The separate grounding proof consumes the selected
`GeneralMeasurementModelSetup`, including the prepared-object-to-product-input
bridge, but no RMS-definition result, universal or generalized inequality,
scope result, or established endpoint.

The source-native measurement route also directly proves
`universal_measurement_route_realizes_structural_operational_tradeoff_explanation`.
Its typed constraint retains the complete selected object-probe apparatus
instance, while the distinct phenomenon retains only the observable- and
apparatus-indexed RMS error/disturbance tradeoff. Route satisfaction requires
equations (7)-(8), the universal relation, its qualified scope, and explicit
separation from Robertson preparation dispersion; no established terminal
result is consumed.

Ozawa's commutator identity, correlation term, generalized inequality,
independent-intervention criterion, quadrature models, optical factorization,
and experimental proposal remain paper-local.

## Logical Cautions

- Robertson's prepared-state relation does not directly constrain apparatus
  accuracy.
- A noiseless follow-up measurement does not guarantee that the combined
  apparatus is jointly unbiased.
- Independent intervention is sufficient for the product-only relation; it is
  not the definition of measurement itself.
- Violation of the product-only relation does not violate the generalized
  relation.
- Linearity of the interaction does not imply independent intervention.
- A proposed optical implementation is not an experimental observation.

The source map now makes the source order premise-aware rather than mining
physics from route certificates. Universal-correlation, generalized,
independent-intervention, BAE, transducer, and optical assumptions are six
separate local-setup atoms. Checked setup-assembly steps combine each local
setup with the exact predecessor claim it needs. Sequential assessment,
operational definitions, operator, cross-term, cancellation, quadrature,
transducer, and optical calculations remain independent implication-valued
contracts until their result steps reopen the exact `ClaimsHold` premises.
The complete synthesis similarly consumes its eight checked conclusions
through the source-map premise map.

## Acceptance Criteria

- All eight source routes and the complete scoped synthesis terminate in
  substantive Lean theorems.
- The six dependent setup families expose local assumptions separately from
  checked predecessor outputs, and setup-assembly steps consume exactly those
  two inputs.
- Every nonempty source-map step reconstructs its exact semantic inputs from
  `ClaimsHold`; route certificates establish availability but are not mined
  for hidden operational-definition, tradeoff, example, violation, or
  proposal witnesses.
- Every source atom has proposition-valued semantics and every route has a
  compile-checked realization theorem.
- The prepared object state and composite interaction-input state remain
  distinct model components.
- The selected apparatus, joint apparatus, BAE amplifier, and noiseless
  transducer retain distinct error and disturbance quantities.
- Equations (2), (14), and (15) are value-level `Real` inequalities with
  nonnegative rms/magnitude domains, and each source route exposes its
  corresponding formula atom through a premise-aware retention step.
- The shared adapter uses explicit theory/model/world bridges and does not
  consume the BAE, transducer, or optical-proposal routes.
- The shared model retains all sixteen selected indices and eleven route-used
  relation families; every index or relation mutation fails exact selected
  semantics, and every selected datum is directly active in a route-used
  predicate.
- The source-anchored definitions, universal/generalized tradeoffs, and
  formulation distinction establish the model-level nonvacuous operational
  proposition.
- Those same source-native inputs directly realize the typed structural
  explanation without consuming the established or nonvacuous shared result.
- Every selected value and relation family changes that completed proposition
  in the finite activity audit, including the negative state-dispersion
  identification relation.
- Theory/model/world grounding is bounded by the general measurement setup but
  remains independent of the quantitative and scope outputs and of the
  completed technical route.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving operator-domain, commutator, norm, or quadrature calculations;
- proving the scalar inequalities from operator algebra rather than retaining
  those derivations as explicit paper-local calculation hypotheses;
- formalizing Hilbert-space or spectral-measure foundations locally;
- treating the product-only law as universally valid;
- identifying operational error/disturbance with state dispersion;
- treating the proposed experiment as already performed.
