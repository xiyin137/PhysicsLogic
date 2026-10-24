# Generalized Entropy Balance

`PhysicsLogic/Framework/GeneralizedEntropyBalance.lean` is the narrow shared
technical inference independently required by Bekenstein 1973 and Hawking
1975.

The proof-free model retains eight components:

- one selected black-hole process;
- the full exterior-entropy-change function;
- the full black-hole-entropy-change function;
- process selection;
- definition of the exterior entropy account;
- definition of the black-hole entropy account;
- entropy exchange across the horizon;
- negligibility of statistical fluctuations.

The model does not carry proofs of any of these claims. Each paper-local
context owns one selected process and constructs its unique `selectedModel`.
Bekenstein fixes `bodyCaptureProcess`; Hawking fixes
`generalizedEntropyProcess`. Each paper proves exact equality with that
context-owned model before route applicability can be established. The
theory/model semantics require exact selection and the inhabited physical
process setup in model membership and world representation. Model entailment
is the direct shared claim. The generic
`theory_model_inputs_establish_grounding` theorem consumes that selected
pre-output setup, explicit theory use, world representation, and conditional
claim-transfer bridges. It assumes no compensation calculation or inequality,
nondecrease, applicable route, or established balance; both paper adapters
delegate to it.

For the selected process, a paper-local calculation must establish

```text
- exteriorEntropyChange <= blackHoleEntropyChange.
```

Lean derives that the sum of the two changes is nonnegative. The output-led
established result is definitionally exact selected semantics plus
`NonvacuousGeneralizedEntropyBalanceAt`: complete setup, compensation
inequality, and final nondecrease hold directly. It stores no
implication-valued compensation calculation or route. Checked eliminators
reconstruct both from the realized compensation output, and the exhaustive
claim theorem includes the semantic-retention certificate as a first-class
claim.

The module also defines `NonvacuousGeneralizedEntropyBalanceAt`. It requires
one actual model to satisfy the full selected-process setup, compensation
inequality, and generalized-entropy nondecrease directly, rather than letting
the calculation hold only as an implication from a false setup.
`established_balance_exhibits_nonvacuous_generalized_entropy_balance`
projects this direct content from every established route. Bekenstein and
Hawking each derive it at their named model from their own paper-local route.

## Structural and Source-Sensitive Explanation

The framework's ordinary structural explanation separates a proof-free
`GeneralizedEntropyCompensationConstraint` from a proof-free
`GeneralizedEntropyNondecreasePhenomenon`. The constraint retains the selected
process and its two signed entropy changes. The phenomenon retains those same
changes and their combined change. A structural explanation obtains only when
the exactly selected model realizes the complete process setup and
compensation route; the generic theorem then derives the situated nondecrease.

`GeneralizedEntropyCompensationDerivationConstraint` adds a typed paper-local
derivation and a proposition-valued realization relation without storing a
proof. The source-sensitive theorem requires both that source proposition and
the complete common route. Bekenstein instantiates it with
`bodyCaptureInaccessibleInformationCompensation`; Hawking uses
`steadyThermalEmissionTemperatureAreaEntropyCompensation`. These tokens have
different types and different realization predicates even if their selected
entropy changes happen to agree.

Bekenstein's source relation reconstructs the mechanical analogy, inaccessible-
information interpretation, body-capture setup, information-compensation
calculation, statistical qualification, and paper-local generalized-law
interpretation from raw premises. Hawking's relation reconstructs
semiclassical validity, collapse Bogoliubov production, horizon ray tracing,
late-packet thermality, the surface-gravity temperature, quarter-area entropy,
and thermodynamic compensation. Hawking's heuristic pair picture is absent
because the paper expressly does not use it as the mathematical derivation.
Neither source relation contains a shared route, established endpoint, or
ordinary structural explanation.

## Statistical Second-Law Foundation Projection

The framework directly imports
`Paradigm/EntropyAndIrreversibility.lean` and maps each balance model to a
`StatisticalEntropyChangeContext`. The mapped entropy change is the actual
real-valued sum of exterior and black-hole changes. Process admissibility
retains both the selected black-hole-process predicate and horizon exchange;
account definition retains both entropy-account predicates; statistical scope
is exactly the model's fluctuation qualification.

`nonvacuous_generalized_entropy_balance_realizes_nonvacuous_statistical_second_law`
projects the output-led endpoint to
`NonvacuousStatisticalSecondLawAt`. Thus the foundation result contains an
admissible process, defined account, statistical scope, and nonnegative change
as direct facts. Bekenstein and Hawking independently export this proposition
for `bodyCaptureProcess` and `generalizedEntropyProcess` through their complete
technical routes.

The foundation contract is pointwise. It asserts neither an ensemble average
nor nondecrease along every trajectory. A selected zero-sum model with all
physical setup predicates false satisfies numerical nondecrease but fails the
foundation proposition, so the projection cannot be obtained from arithmetic
alone.

Bekenstein's adapter interprets the calculation through information made
inaccessible when a body crosses the horizon. Hawking's adapter interprets it
through steady thermal emission and black-hole entropy. Those mechanisms
remain distinct and paper-local.

The compensation adapters replay the model-native selected-process setup
instead of accepting it and invoking a cached paper-local setup. Bekenstein
rebuilds his body-capture setup from the shared black-hole-process, account,
horizon-exchange, and fluctuation facts together with the paper-local fact
that the captured body falls through the horizon. Hawking rebuilds his
thermodynamic setup from the same shared process/account/exchange/fluctuation
shape together with his paper-local mechanical-first-law and area-second-law
analogies. The two compensation mechanisms remain different even though the
final arithmetic route is shared.

The primary anchors are Bekenstein p. 2339, Sec. V and Eq. (19), for captured
matter, compensation, and the statistical qualification; and Hawking p. 203
for steady emission together with the temperature and quarter-area entropy
identifications confirming the generalized second law.

Countermodels show that setup does not imply compensation, a positive
black-hole entropy increase can be too small, total nondecrease does not make
each contribution nondecreasing, an implication-valued calculation can be
vacuous without setup, and technical completion does not manufacture
theory/model/world grounding. A converse countermodel uses the generic
constructor to establish grounding for a complete selected process setup while
compensation and the technical route are false. A separate countermodel proves
that exact selection without process setup cannot ground at all. A
component-wise mutation audit changes the process, both entropy functions,
and each of the five predicates independently. Changing the process yields a
candidate that fails the original context's exact semantics, just as changing
any retained function or predicate does.

The foundation layer separately supplies countermodels showing that a
nonnegative numerical change without an admissible defined statistical scope
is not a second-law instance, that an admissible defined nondecreasing process
still needs its statistical qualification, and that a statistically scoped
defined account does not supply nondecrease.

A separate finite direct witness now realizes the full balance with a genuine
setup and zero net generalized-entropy change. Its three-index activity
theorem changes the process or either entropy-change function, and its
five-relation theorem changes each setup predicate; every mutation breaks
`NonvacuousGeneralizedEntropyBalanceAt` itself. The stronger audit therefore
tests route-used physics, not only exact record identity. A further finite
countermodel realizes an established balance and its ordinary structural
explanation while assigning `False` to the selected source relation; the
source-sensitive explanation is then impossible. Thus completion of the
common arithmetic route cannot manufacture derivational provenance.

The module does not define horizon area, black-hole temperature, information
entropy, particle creation, matter capture, or the coefficient relating area
to entropy. It also does not assert that exterior entropy or black-hole
entropy must separately increase, or that the pointwise statistical result is
an ensemble or pathwise law.
