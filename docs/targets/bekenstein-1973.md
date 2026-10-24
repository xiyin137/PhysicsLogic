# Bekenstein Black-Hole Entropy Target

## Primary Source

Jacob D. Bekenstein, *Black Holes and Entropy*, *Physical Review D* **7**
(1973), 2333-2346.

The original APS version-of-record PDF is archived in:

- `references/paradigm/black-hole-thermodynamics/bekenstein-1973/`

No author TeX source is available.

## Formal Scope

`PhysicsLogic/Papers/Bekenstein1973.lean` must capture:

1. the classical area theorem, irreducible mass, degraded-energy, and Kerr
   first-law analogies, retaining journal Eqs. (1)--(9) as a value-level
   selected Kerr-mechanics readout rather than only named predicates;
2. the information-theoretic interpretation of black-hole entropy as
   inaccessible interior information;
3. rejection of square-root area scaling through the Schwarzschild-merger
   mass contradiction;
4. selection of linear area scaling and the Planck area by consistency and
   dimensional reasoning, retaining journal Eq. (14) as the value-level
   relation `S_bh = eta * alpha / planckArea`;
5. the finite-radius particle-capture calculation, quantum size bound,
   one-bit matching, journal Eq. (15)'s minimum rationalized-area increase,
   journal Eq. (16)'s semiclassical `eta = (1/2) ln 2` specialization, and the
   explicitly nonexact status of that proposed coefficient;
6. additivity for several black holes and the paper's characteristic
   temperature, without promoting it to a physical radiation temperature;
7. the generalized second law as compensation between exterior and
   black-hole entropy, retaining journal Eq. (19)'s value-level combined
   entropy change and nonnegativity relation, including its
   statistical-fluctuation qualification;
8. the thermal nonrelativistic oscillator test;
9. the geometrical-optics thermal-beam test;
10. the filtered low-temperature apparent violation and its resolution by
    sparse occupation and dominant fluctuations;
11. the replacement quantum-by-quantum entropy account;
12. the finite-radius resolution of Geroch's apparent unit-efficiency engine,
    its reversible-engine comparison, and its generalized-entropy check.

## Shared-Layer Boundary

Bekenstein 1973 and Hawking 1975 independently earn only
`Framework/GeneralizedEntropyBalance.lean` for their common generalized-law
route.

The common route contains:

- a selected black-hole process;
- separately defined exterior and black-hole entropy changes;
- explicit physical and statistical applicability;
- a paper-local calculation of
  `- exterior change <= black-hole change`;
- the checked conclusion that their sum is nonnegative;
- separate theory/model/world grounding.

Bekenstein and Hawking each construct a named proof-free model retaining the
selected process, both full entropy-change functions, and all five route-used
predicates. Bekenstein's paper-local context fixes `bodyCaptureProcess` and
exposes it through one `selectedModel`; Hawking independently fixes his
generalized-entropy process. Each adapter must prove exact equality with its
context-owned model before route applicability. Model membership and world
representation additionally require the inhabited selected process setup;
model entailment is the shared claim itself. Bekenstein's grounding theorem
delegates to the generic constructor using exact selection plus the inhabited
body-capture setup, explicit paper-local theory/world bridges, and conditional
claim transfers. It assumes no compensation calculation or inequality,
nondecrease, route applicability, or established balance.

Bekenstein supplies the compensation calculation through inaccessible
information carried by captured matter. Hawking supplies it through steady
thermal emission and the quarter-area entropy identification. The framework
does not identify these mechanisms.

The stronger source-sensitive adapter gives Bekenstein's route the typed token
`bodyCaptureInaccessibleInformationCompensation`. Its realization relation
contains raw mechanical-analogy setup, calculation, and interpretation;
information setup and interpretation; the body-capture generalized-law setup;
the information-compensation calculation; the statistical generalized-law
interpretation; and the bridge to the shared inequality. A checked theorem
first reconstructs `InformationResult` and `GeneralizedSecondLawResult`, then
constructs the common compensation route, and only then invokes the generic
source-sensitive explanation theorem. The source relation itself contains no
shared route or established endpoint.

Separately, Bekenstein 1973 and Jaynes 1957 exercise the smaller
`Paradigm/EntropyAndIrreversibility.EntropyInformationContext`. Bekenstein's
paper-local information route must relate the selected black hole to its
inaccessible-information description and explicitly identify their entropy
values. This is not an identification with ordinary thermal entropy:
Bekenstein explicitly denies that reading on p. 2336. Jaynes reaches the same
neutral shared proposition through a heat-bath and thermometer dictionary,
so their epistemic routes remain distinct.

The area-functional-form route separately realizes
`Paradigm/DimensionalAnalysis`. The nonempty selected inputs are rationalized
area and Planck area; the selected supports are square-root merger exclusion
and area monotonicity. This yields only the scoped linear Planck-area form. The
dimensionless coefficient is admissible but explicitly unresolved, and the
one-bit estimate does not provide the separate bridge to an exactly
normalized physical law.

At the paper-local level, Sec. V branches from `InformationResult`: its body
capture argument uses inaccessible information, two entropy accounts, horizon
crossing, and statistical scope, but not the tentative one-bit coefficient.
The coefficient route rejoins only in the later oscillator, beam, quantum,
and Geroch tests where Eqs. (15)--(18) are quantitatively reused.

The paper-local `EntropyFormulaReadout` keeps the selected rationalized area,
Planck-area factor, dimensionless coefficient, black-hole entropy, particle
mass and proper radius, minimum area increase, and the three entropy changes
as real values. `EquationFourteenAreaEntropyFormulaAt`,
`EquationFifteenMinimumAreaIncreaseFormulaAt`,
`EquationSixteenSemiclassicalEntropyFormulaAt`, and
`EquationNineteenGeneralizedEntropyBalanceFormulaAt` retain the literal
equations (14), (15), (16), and (19) without promoting them into the shared
framework. The finite countermodel
`named_entropy_outputs_do_not_supply_equations_fourteen_fifteen_sixteen_and_nineteen`
blocks treating the old named predicates as if they already carried the
printed values.

The independent paper-local `KerrMechanicalFormulaReadout` keeps the selected
horizon area, irreducible masses, two-hole degraded energy, thermodynamic
reference differential, rationalized area, Kerr-Newman radii and parameters,
mass differential, and the three first-law coefficients as real values.
`EquationOneIrreducibleMassAt`,
`EquationTwoMultiHoleDegradedEnergyAt`,
`EquationThreeThermodynamicFirstLawAt`,
`EquationFourRationalizedAreaAt`,
`EquationsFiveThroughSevenKerrGeometryAt`, and
`EquationsEightAndNineKerrFirstLawAt` retain journal Eqs. (1)--(9) without
pretending to prove the imported Kerr calculation. Equation (1) is retained
for the selected Kerr hole and both holes in the equation-(2) comparison, and
`equation_two_area_and_irreducible_mass_forms_agree` checks that equation (2)'s
two degraded-energy presentations agree. The selected formula is bound to the
route's chosen Kerr hole, horizon, and two-hole comparison, and both
`MechanicalAnalogyCalculation` and `MechanicalAnalogyResult` retain it.
The finite countermodel
`named_kerr_mechanical_outputs_do_not_supply_equations_one_through_nine`
blocks treating labels such as "Kerr differential calculated" as substitutes
for the printed formulas.

Every dependent result step recovers its inherited result from the checked
`ClaimsHold` map for that step. Route certificates establish predecessor
availability only; they are not mined for semantic conclusions. Local setup
propositions contain only the physical premises introduced at that stage; they
do not hide `MechanicalAnalogyResult`, `InformationResult`,
`FunctionalFormResult`, the generalized-law result, or the coefficient result
as conjuncts. The complete route likewise reconstructs its ten outputs from
one checked premise map rather than taking the outputs as unrelated theorem
parameters or extracting them from certificates.

Checked source-map guards now pin this branching structure exactly. They
require every setup step to remain local, require calculation,
interpretation, and assessment contracts to remain premise-free source inputs,
require each result step to name every selected predecessor, setup, and
contract it consumes, and require the resulting claims to rely on the
predecessor-producing steps. In particular, a future edit cannot quietly make
the Sec. V generalized-law route depend on the one-bit coefficient before the
quantitative tests rejoin the two branches.

## Logical Cautions

- Classical area increase is an analogy, not by itself a thermodynamic
  entropy identification.
- The one-bit argument proposes a coefficient only semiclassically and
  explicitly retains order-one uncertainty.
- Bekenstein's characteristic temperature is not Hawking's later physical
  radiation temperature.
- The generalized second law is statistical and is not asserted through
  fluctuation-dominated events.
- An apparent violation obtained from an invalid continuous-beam
  approximation is not a counterexample.
- Subunit efficiency alone does not resolve the Geroch engine; the
  wavelength-size bound and reversible-engine comparison are required.

## Printed-Formula Domain Audit

The Kerr and entropy countermodels retain positive mass, rationalized and
Planck-area scales, nonnegative physical areas and particle scales, and the
Kerr discriminant while withholding the printed formulas. No constant
named-output predicate replaces these distinctions.

## Acceptance Criteria

- Every route terminates in a substantive Lean theorem.
- Every source-map atom has a proposition-valued interpretation.
- Every named route has an exhaustive semantic realization theorem.
- Kerr, capture, oscillator, beam, fluctuation, and box calculations are
  explicit theorem hypotheses used downstream.
- The proposed coefficient and characteristic temperature retain their
  original epistemic qualifications.
- Equations (14), (15), (16), and (19) are proposition-valued equalities or
  inequalities over `EntropyFormulaReadout`, and their route projection
  theorems expose them before later shared adapters are used.
- Equations (1)--(9) are proposition-valued equalities over
  `KerrMechanicalFormulaReadout`, tied to the selected Kerr hole, horizon,
  and two-hole degradation comparison; the mechanical result and coverage
  projection retain them alongside the qualitative analogy.
- The equation-(16) formula remains paired with
  `exactCoefficientNotEstablishedByArgument`; no later Hawking normalization
  is imported into the 1973 source.
- The generalized-law route consumes the information interpretation rather
  than the one-bit coefficient assessment, while later tests that reuse
  Eqs. (15)--(18) explicitly retain their coefficient dependency.
- Every inherited paper result is recovered from the exact checked
  `ClaimsHold` map of the consuming step, and no dependent local setup
  proposition restates an upstream result as a local premise.
- Calculation, interpretation, and assessment contracts are explicit
  proposition-valued source atoms with premise-free source-map steps.
- Exact route-graph, local-setup, independent-contract, selected-result-step,
  and certified-consumption guards preserve the information/coefficient
  branch point and the later quantitative rejoin.
- The merger, dimensional, and one-bit routes realize a scoped dimensional
  form with an open coefficient and do not establish an exact normalized
  entropy law.
- The shared entropy-balance theorem is realized independently by Bekenstein
  and Hawking. Its endpoint retains exact selected semantics plus direct setup,
  compensation, and nondecrease; it reconstructs the complete route and
  transfers every shared claim through Bekenstein's explicit theory/world
  interpretation.
- Bekenstein's raw mechanics, inaccessible-information, and body-capture
  premises realize a typed source-sensitive structural explanation of the
  selected generalized-entropy nondecrease. A completed common balance cannot
  reconstruct a false or absent source derivation.
- The compensation adapter rebuilds Bekenstein's local body-capture setup from
  the shared black-hole-process, entropy-account, horizon-exchange, and
  fluctuation facts plus the paper-local horizon-crossing fact before invoking
  the information calculation; it does not accept and ignore the shared setup.
- Bekenstein's complete body-capture route derives
  `NonvacuousGeneralizedEntropyBalanceAt` at the named selected model, so
  process setup, both entropy accounts, horizon exchange, fluctuation scope,
  compensation, and nondecrease hold directly rather than only through an
  implication-valued calculation.
- The information route realizes the scoped shared entropy-as-information
  proposition using an explicit quantitative identification; neither mere
  numerical equality nor an information-description relation suffices alone.
- Bekenstein's named shared model has a checked exact-semantics certificate,
  its selected process is fixed by the context rather than read from a
  candidate model, and route applicability consumes that certificate.
- Theory/model/world grounding is independent of the completed compensation
  route; the adapter delegates to the generic setup-bounded constructor.
  Countermodels reject exact selection without process setup and ground a
  complete selected setup while compensation and the route remain false.
- The shared mutation audit proves that changing the selected process, either
  entropy-change function, or any of the five applicability predicates fails
  the original context's exact semantics.
- The shared component also contains a finite direct witness whose three index
  mutations and five setup-relation mutations each break the realized
  nonvacuous balance itself.
- Declared theory/world balance claims do not reconstruct the physical setup
  or paper-local compensation calculation.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the area theorem or Kerr mechanics in Lean;
- proving the capture, cross-section, oscillator, or box inequalities;
- replacing the 1973 coefficient by Hawking's later exact quarter-area
  normalization;
- importing later entropy bounds or later generalized-second-law proofs;
- asserting a microscopic black-hole state count.
