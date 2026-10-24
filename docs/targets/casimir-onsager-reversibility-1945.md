# Casimir 1945 Microscopic-Reversibility Formalization Target

## Actual Heat-Operator Route

The p. 348 test-function argument is now part of the main route. Its input is
reciprocity of actual bulk operators on every regular test function, together
with coefficient regularity. Coordinate probes derive zero column divergences
of the antisymmetric part. Actual current nonuniqueness requires an inhabited,
positive-temperature body and a witnessed difference between the original
current and the current after an independent admissible tensor addition.
The addition need not be the original tensor's antisymmetric part, and a
symmetric original tensor is not excluded. The physical-equivalence
bridge remains an explicit interpretation, not a conclusion about all boundary
measurements. The convention-selected tensor is separately identified with the
symmetric part; no symmetry of the original representative is inferred.
Kernel/Fourier reciprocity and vacuum/shape selection remain external inputs.

The independent `CasimirHeatRouteClient` now realizes the full heat route
without assuming any of its setup, calculation, bridge or selection premises.
Its positive-conductivity family has actual energy evolution and distinct
normal currents. It also keeps local reciprocity and bare vacuum/common-interior
shape agreement while rejecting selection for a nonsymmetric representative;
the sample field has a nonzero interface jump. Global distributional interface
compatibility remains outside this local test. Unrelated statistics and electrical
routes are explicitly not asserted by its common paper context.

## Primary source

H. B. G. Casimir,
*On Onsager's Principle of Microscopic Reversibility*,
Reviews of Modern Physics 17 (1945), 343-350.

The archived original publisher PDF is:

- `references/paradigm/statistical-mechanics/casimir-1945/casimir-1945.pdf`

## Actual Correlation and Moment Realization

The pp. 344-345 reversal argument uses actual integrals of centered,
square-integrable observables over a normalized stationary ensemble.
Microscopic reversal transports its measure to the reversed field, reverses
the trajectories, and acts with the selected observable parities. The
correlation law is derived by changing variables at the evolved endpoint.
`CorrelationParityCalculation` provides these ensemble inputs at zero and
magnetic field rather than providing the desired correlation equation.

The coefficient calculation requires actual finite-lag moments at both
paired fields. Its clock is the same one used by the intermediate-window
conditions, and the Boltzmann scale is positive. Exact moments derive exact
reciprocity; bounded residuals give only the corresponding quantitative
defect bound. This realizes the moment consequence of equation (15), not
a proof of the full conditional-regression hypothesis or of its applicability.

A normalized Gaussian oscillator computes its actual correlation matrix,
energy conservation, and Hamilton equations. Its even autocorrelation has
zero initial slope yet nonzero change at a half-period and zero change at a
full period. A mixed-parity correlation has nonzero initial slope. Further
controls separate bounded regression error from exact coefficient equality
and field-paired correlation symmetry from same-field symmetry. Failure of
global exponential relaxation is not a claim that every intermediate-time
approximation fails. The reversal-odd rotation control is not a fitted Hall
conductor. These constructed controls are not attributed to Casimir.

## Required formal content

`PhysicsLogic/Papers/Casimir1945.lean` must distinguish:

1. thermodynamic and macroscopic-symmetry arguments from the microscopic
   reversibility principle used to obtain reciprocal coefficients;
2. the quadratic entropy expansion from the Gaussian equilibrium
   fluctuation distribution and conjugate-variable covariance;
3. variables even under velocity reversal from variables odd under velocity
   reversal;
4. the local zero- and magnetic-field reversal conditions from the inherited
   fluctuation-statistics result and selected parity calculation used to
   assemble the correlation problem;
5. equal-parity correlation symmetry from opposite-parity correlation
   antisymmetry;
6. ordinary time reversal at zero field from simultaneous velocity and
   magnetic-field reversal at nonzero field;
7. microscopic reversibility from the separate hypothesis that the
   macroscopic linear equations govern ensemble-average fluctuation
   regression;
8. the microscopic lag and macroscopic relaxation scales from an
   instantaneous derivative at zero time;
9. the correlation calculation and regression coefficient identification
   from the parity-sensitive Onsager-Casimir relation;
10. equations (18a), (18b), and (18c) as selected even-even, odd-odd, and
    mixed-parity zero-field coefficient equalities, together with the
    `(18 prime)` reversed-magnetic-field continuations and the explicit fact
    that zero field is fixed by reversal;
11. a universally stated law satisfied only by diagonal identity from the
   selected off-diagonal relation between literally distinct even- and
   odd-parity variables;
12. the thermomolecular pressure calculation from the pseudo-thermostatic
   procedure whose success is explained but not justified by thermodynamics;
13. a physically meaningful current divergence from a unique local current
   tensor representative;
14. the divergence-free antisymmetric heat coefficient from the convention
   that the coefficient vanishes in vacuum and is independent of sample
   shape;
15. one reciprocal electrical four-pole from reciprocity for every four-pole;
16. the all-four-pole calculation from symmetry of the local resistance
   tensor;
17. zero-field resistance symmetry from the field-reversed relation
    `R_ik(H) = R_ki(-H)`;
18. the field-even symmetric resistance tensor from the field-odd Hall
   response.

## Original source-valued witnesses

A scalar formula-integrity witness uses Boltzmann constant `1`, entropy
curvatures `2` and `4`, and unit fluctuations. It retains
`Delta S=-3`, `W/W_0=exp(-3)`, conjugates `2` and `4`, fluctuation
covariances `1/2` and `1/4`, vanishing cross covariance, and both conjugate
covariances equal to `1`. The same physical readout separately records the
intermediate regression window `tau_micro=1 < tau=2 < T_macro=10`, an
instantaneous mean derivative of `0`, finite-time displacement `2`, and
coarse regression derivative `1`. Complete Gaussian statistics do not supply
the regression window, and the regression window does not supply positive
entropy curvature.

These assigned readouts check the source formulas; they are not an actual
Gaussian trajectory ensemble. The separately constructed oscillator above
supplies the actual-ensemble regression boundaries.

The orifice witness has mean free path `2`, small and large diameters `1`
and `4`, heat capacity `C_v=3/2`, gas constant `R=1`, and temperature `4`.
It retains `Q_small=(C_v+R/2)T=8` and
`Q_large=(C_v+R)T=10`. Temperatures `1` and `4` and pressures `3` and `6`
satisfy Knudsen's `p^2/T` relation. Its virtual entropy variation vanishes
while actual irreversible entropy production is positive.

The electrical witness has fields `+1` and `-1`, zero-field reciprocal
coefficients `1`, positive-field cross coefficients `2` and `0`, and
negative-field cross coefficients `0` and `2`. Thus
`R_12(+H)=2=R_21(-H)` while same-field symmetry fails; the symmetric part
is `1` at both fields, and the Hall parts are `+1` and `-1`. One selected
four-pole is strictly fewer than the two-element required family.

Thirty-eight inhabited Casimir transport boundaries independently separate
entropy expansion, Gaussian probability, conjugate variables, fluctuation and
conjugate covariance, both intermediate-time bounds, instantaneous reversal,
lagged regression, both aperture energies, Knudsen pressure, virtual versus
irreversible entropy, reversed-field coefficients, even resistance, odd Hall
response, and selected versus complete four-pole coverage, together with the
actual correlation, parity, finite-lag error, and global-relaxation distinctions.

## Shared-framework decision

Onsager 1931 and Casimir 1945 independently require the same narrow route:

- a near-equilibrium process has equilibrium fluctuations;
- the selected process and field, a selected even/odd variable pair,
  field-reversal map, parity assignment, kinetic-coefficient family, and all
  seven route-used physical relation families are retained as proof-free
  calculation data;
- microscopic reversal explicitly relates dynamics at the selected field to
  reversed dynamics at the reversed field and gives a parity- and
  field-reversed correlation relation;
- regression is applied only in the intermediate interval longer than the
  microscopic lag and shorter than macroscopic relaxation;
- ensemble-average regression follows the macroscopic law only through a
  separate physical assumption;
- a paper-local coefficient calculation converts the correlation relation
  into `L_ij(H) = epsilon_i epsilon_j L_ji(-H)`.

This repeated inference is extracted in
`PhysicsLogic/Framework/ReciprocalTransport.lean`.

The chemical triangle, anisotropic-crystal calculation, thermomolecular
pressure calculation, pseudo-thermostatic critique, current-representation
ambiguity, four-pole construction, resistance-tensor argument, and Hall
specialization remain paper-local.

## Acceptance criteria

- Every substantive claim and inference step has a page anchor to the
  original 1945 paper.
- Every declared route has a checked semantic realization theorem.
- `CorrelationReversalConditions` contains only the local zero- and
  magnetic-field reversal facts; the checked setup builder combines them
  with the selected fluctuation-statistics result and parity calculation
  instead of accepting an already assembled correlation setup.
- premise-free source steps introduce raw setups, principles, and
  implication-valued calculation contracts, while
  `early_result_steps_apply_exact_semantic_inputs` and
  `late_result_steps_apply_exact_semantic_inputs` pin every result-step
  premise list.
- `all_routes_are_semantically_realizable` rebuilds all seven route
  certificates from raw paper-local inputs; predecessor certificates establish
  availability only, and the reciprocal route recovers its correlation and
  regression results from checked premise maps.
- The regression principle is an explicit theorem hypothesis and is not
  inferred from microscopic reversibility.
- Same-field microscopic reversibility is not substituted for Casimir's
  field-paired reversal relation, and the intermediate-time scope is consumed
  by the shared route rather than recorded only as provenance.
- The checked shared field-reversal-boundary witness retains nonzero magnetic
  field one and reversed field minus one, forward/paired trajectory weights
  one and fixed-field reverse weight two, even/odd parities, and selected
  cross coefficients one, zero, and minus one. Equations (8')-(18') therefore
  realize the mixed-parity minus sign at the reversed field while both
  fixed-field microscopic balance and same-field reciprocity fail.
- The selected zero- and magnetic-field setups realize the same typed physical
  field-reversal symmetry as Onsager's route. The projection uses the
  microscopic relation and the independent admissibility premise, while a
  shared countermodel keeps symmetry short of regression and reciprocity.
- The zero- and magnetic-field adapters each construct the complete shared
  `RouteApplicableAt` proposition before deriving the reciprocal coefficient
  relation.
- The two routes construct distinct contexts whose owned field values are,
  respectively, zero field and magnetic field. Their common admissible-field
  predicate does not allow either field to satisfy the other's exact selected
  semantics.
- Each adapter certifies the exact selected transport data, so a relation for
  an unrelated process, field, reversal, parity assignment, coefficient
  family, setup predicate, regression predicate, or correlation predicate
  cannot substitute for Casimir's calculation.
- Exact zero- and magnetic-field model selection and theory/model/world
  grounding are established with the selected reversible setup at the chosen
  field but independently of the regression and reciprocity outputs.
- Each established shared result directly retains the setup, regression,
  correlation, universal reciprocity, and selected off-diagonal outputs. Its
  correlation and coefficient calculation interfaces and complete route are
  reconstructed from those facts, and the paper theorem obtains both zero-
  and magnetic-field conclusions through the named reciprocal-relation
  projection.
- The pp. 344-345 parity, regression, and coefficient argument derives the
  model-level `NonvacuousReciprocalTransportAt` proposition for either
  selected field context. A finite opposite-parity witness makes all four
  selected indices, three retained functions, and seven physical relation
  families active in route-used propositions.
- Implication-valued correlation and coefficient calculations do not count as
  applicable without the selected setup and independent regression premise.
- No-setup semantics cannot be grounded, while setup-complete grounding can
  remain false for regression, correlation, coefficient reciprocity, and the
  complete technical route.
- The parity sign and field reversal occur in the exact shared reciprocal
  relation.
- `GeneralReciprocityResult` retains
  `SelectedEquationEighteenFormulaPackage`: the selected value-level
  equations (18a), (18b), (18c), and their `(18 prime)` magnetic-field
  continuations, rather than only a proposition named reciprocity.
- `CorrelationReversalConditions` includes
  `ZeroFieldReversalInvariant`, so the zero-field equations are derived from
  the field-reversed relation only after checking
  `reverseField zeroField = zeroField`.
- `reciprocal_result_retains_selected_equation_eighteen_formula_package`
  reconstructs that package from raw statistics, parity, reversal,
  correlation, regression, setup, and coefficient inputs, while
  `named_reciprocity_output_does_not_supply_selected_equations_eighteen`
  retains five of the six selected parity/field coefficient relations and
  violates the remaining zero-field even relation, giving a substantive
  countermodel to incomplete formula retention.
- The shared context selects `selectedEvenVariable₁` and
  `selectedOddVariable`; their different calculated parities prove literal
  inequality before either zero- or magnetic-field setup is applicable. The
  established result exposes the selected off-diagonal relation as well as
  the universal coefficient family.
- The shared claim interpretation includes exact selected semantics, route
  applicability, and the established reciprocal-transport result.
- Heat-current representative ambiguity is retained and is not silently
  replaced by coefficient symmetry: two explicit current-derivative pairs
  have the same divergence and different longitudinal components.
- One-four-pole reciprocity is not used to infer a local tensor theorem
  without the all-four-pole calculation: one explicit transfer matrix has
  equal off-diagonal entries while a second does not.
- The pseudo-thermostatic countermodel retains two nonzero virtual changes
  and cancelling entropy variations while the two cross coefficients remain
  unequal; stationarity therefore cannot serve as a thermodynamic proof of
  reciprocity.
- No constant proposition or enum truth table substitutes for these
  paper-local distinctions.
- The field-specific structural-explanation adapter takes selected parity,
  near-equilibrium fluctuations, microscopic and admissible field reversal,
  the regression-scope premises and independent hypothesis, an actual
  correlation-reversal result, and the coefficient calculation. It derives
  `SharedSetupAt` and `RegressionScopeResult` internally rather than accepting
  either packaged proposition as a premise.
- `casimir_field_calculations_realize_source_structural_reciprocity_explanation`
  retains this route under
  `parityFieldReversalIndependentRegressionAndCoefficientIdentification`.
  Its raw relation includes the selected field, even/odd parity calculation,
  field-paired reversal, regression-scope setup, independent-regression
  assessment, correlation result, and coefficient calculation; it does not
  accept `SharedSetupAt`, `RegressionScopeResult`, or a completed endpoint.
- The explained output remains the parity-sensitive field-reversed universal
  law and its selected even/odd instance. It supplies neither arbitrary
  same-field symmetry nor validity beyond the intermediate regression window.
- The active formalization contains no `sorry`, `admit`, custom axiom, or
  proof-carrying source-assumption wrapper.
