# Zerilli 1970

## Primary Source

- Frank J. Zerilli, *Effective Potential for Even-Parity Regge-Wheeler
  Gravitational Perturbation Equations*, Physical Review Letters **24**
  (1970), 737-738, DOI `10.1103/PhysRevLett.24.737`.
- `references/paradigm/general-relativity/zerilli-1970/` contains the original
  APS Letter, extracted reading text, provenance, and checksums.

No author TeX is available. Source anchors use the original journal pages.

## Target

Parse six source-ordered routes:

1. adopt the inherited even-parity Schwarzschild setup;
2. correct the coupled even equations and verify their consistency;
3. solve the master-variable transformation and retain the printed
   coefficient functions and tortoise coordinate;
4. derive the explicit Zerilli effective potential and homogeneous master
   equation;
5. retain transformation nonuniqueness, expected radiation use, and the
   absence of stability or nonlinear conclusions;
6. combine the routes without attributing later stability results to this
   two-page Letter.

## Logical Cautions

- The tensor-harmonic setup is imported from earlier work.
- Transformation coefficients are paper-local calculation outputs.
- The displayed equations (2)-(5) are retained as imported value equalities;
  Lean does not claim to differentiate or solve the radial system.
- The effective-potential equation is homogeneous and does not solve a sourced
  radiation problem.
- An effective potential by itself is not a stability theorem.
- Simplification of radiation calculations is an author expectation.

## Lean Semantics

`PhysicsLogic/Papers/Zerilli1970.lean` keeps corrected equations,
transformation construction, master reduction, and application scope separate.
It independently realizes the even route of
`Framework/SchwarzschildMasterEquationReduction.lean`.

The even-master route now retains the literal p. 738 content in
`PrintedEvenMasterEquationsTwoThroughFive`: the definition
`lambda = (L - 1)(L + 2)/2`, the four complex transformation coefficients,
`dr/dr* = 1 - 2m/r`, the logarithmic tortoise coordinate, the transformed
first-order pair, Zerilli's rational effective potential, and the displayed
second-order homogeneous equation. These are paper-local imported readouts,
not mathematical differentiation or ODE-solving claims. The extraction
theorem
`even_master_calculation_retains_printed_equations_two_through_five` and the
source-map step `retainPrintedEvenMasterEquations` keep the formula bundle
on the dependency path to the established reduction.

The source-map coverage layer separates local validity/setup propositions
from inherited route outputs. Corrected-system, transformation, master, and
application local setups do not carry their predecessor conclusions; each
full setup is reconstructed only inside the checked result step. The expected
radiation simplification and the no-stability/no-nonlinear limitation are
distinct proposition-valued contracts rather than two names for one bundled
assumption. Every nontrivial step recovers its exact `ClaimsHold` atoms before
applying the paper-local theorem, and dependent routes consume exact
transitive `routeDependencyIds` bundles. The raw
`all_routes_are_semantically_realizable` theorem builds all six routes from
ten source-facing inputs and certifies `routedArgument.routeIds`; the old
exhaustive name is its checked alias.

The shared adapter retains even parity, the corrected coupled equations,
transformed system, even potential, master equation, and regime directly. It
does not add an `evenZerilli` label duplicating those physical data. It
also derives NonvacuousSchwarzschildMasterEquationReductionAt: the inherited
linear setup, corrected coupled equations, calculated transformation and
tortoise coordinate, effective potential, homogeneous master equation, and
retained no-stability scope must all hold together at one model. This does
not turn the two-page Letter into a stability or sourced-radiation theorem.
The established shared result pairs exact selected semantics directly with
that output conjunction; its route certificate is reconstructed rather than
used as the meaning of success. The grounding bridge consumes only the
inherited linear parity setup and validity of the even-master regime. Corrected
equations, the solved transformation, potential, equation, and application
scope remain technical outputs, not grounding assumptions.

The established even reduction also realizes the typed derivational-reduction
interface in `Paradigm/ReductionAndEmergence`. The inherited Schwarzschild
background, even perturbation sector, gauge, and corrected coupled equations
form the microdescription; the Zerilli master variable and tortoise coordinate
form the macrodescription; the even potential and homogeneous equation form
the reduced behavior. This theorem retains the Letter's explicit absence of a
stability conclusion and does not promote expected radiation use to a solved
sourced problem.

The source-input adapter executes the Letter's dependency chain rather than
starting from these completed results. It first applies the corrected-system
calculation, then the nonunique transformation calculation, then the even
potential/master-equation calculation, and finally the application-scope
assessment. Only the coupled system, transformed variable, tortoise
coordinate, potential, homogeneous equation, and no-stability output enter the
shared route. Correction bookkeeping, transformation freedom, expected
radiation use, and the nonlinear non-claim remain paper-local. The direct
theorem therefore realizes derivational reduction without consuming a
completed shared endpoint.

The same source-ordered chain now earns the structural-explanation interface.
`zerilli_source_inputs_realize_structural_master_equation_explanation` uses
the corrected coupled system, solved transformation, potential calculation,
and retained homogeneous/no-stability scope to necessitate the selected
scoped master-equation phenomenon. The typed
`zerilli_source_derivation_makes_shared_master_equation_route_applicable`
reconstructs this route from
`correctedCoupledSystemNonuniqueTransformAndPotential`, rather than from an
already packaged even reduction.
`zerilli_source_inputs_realize_source_structural_master_equation_explanation`
therefore preserves the Letter's corrected-even provenance while explaining
only the homogeneous master equation, not radiation, stability, or nonlinear
behavior.

`SourceMap.lean` records seventeen atoms in six routes. `Coverage.lean`
interprets every atom and certifies every route.

## Acceptance

- Original APS Letter and extracted text are checksum-audited.
- Every claim and substantive inference has a journal-page anchor.
- Local downstream setups remain independent from inherited route outputs;
  full setups are rebuilt only from checked premise maps.
- The radiation-use expectation and the no-stability/no-nonlinear limitation
  remain distinct source contracts, and no route may treat either as a
  completed application result.
- The raw all-routes theorem constructs exact dependency bundles from ten
  source-facing inputs rather than assuming completed route certificates.
- Imported, expected, and open statuses remain transitive to the conclusion.
- The shared adapter assigns every context-owned selected value, proves exact
  equality with the resulting unique shared model, and establishes independent
  grounding.
- The shared adapter derives the direct nonvacuous master-reduction endpoint;
  the framework audit makes every retained index and relation family affect
  that completed endpoint.
- The p. 738 transformation, tortoise, potential, and second-order formulas
  remain explicit value-level content; a named even master equation cannot
  replace them. Its countermodel retains the positive exterior and angular
  domain together with a nonzero homogeneous master mode but violates the
  printed even potential.
- The even master reduction independently realizes direct derivational
  reduction without adding stability, autonomy, or emergence.
- The source-sensitive adapter separately requires the corrected coupled
  system, nonunique transformation, tortoise coordinate, potential, and even
  master-equation derivation; the common endpoint does not acquire the odd
  Regge-Wheeler provenance.
- The raw even source chain separately earns ordinary and source-sensitive
  structural explanations of the scoped homogeneous master equation without
  consuming a completed shared endpoint or adding radiation or stability.
- The seven finite countermodels retain the two corrected radial residuals
  separately from the algebraic-identity residual, the coupled-system
  residuals separately from transformation determinant and master residual,
  and the homogeneous residual separately from a nonzero radiation source.
  They also retain the printed even potential and unresolved boundary
  behavior. Both grounding directions reuse the shared master-equation
  countermodels rather than paper-local truth tokens.
- The shared master/stability-boundary witness retains the printed positive
  even exterior potential `110 / 729`, nonzero transformed variable, and
  homogeneous residual zero, but zero boundary calculations, unresolved outer
  decay, and one admissible growing mode. The p. 738 Letter supplies an even
  master equation, not a boundary-stability theorem.
- Setup-bounded grounding does not reconstruct either the technical route or
  the established reduction.
- Source, policy, build, formal-logic, and axiom audits pass.
