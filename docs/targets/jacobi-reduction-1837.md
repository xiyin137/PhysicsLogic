# Jacobi 1837 First-Order PDE Reduction Target

## Primary source

C. G. J. Jacobi, *Ueber die Reduction der Integration der partiellen
Differentialgleichungen erster Ordnung ...*, *Journal fuer die reine und
angewandte Mathematik* 17 (1837), 97-162.

Archived artifacts:

- `references/paradigm/classical-mechanics/jacobi-reduction-1837/jacobi-1837-original-article.pdf`
- `references/paradigm/classical-mechanics/jacobi-reduction-1837/jacobi-1837-ocr.txt`

Source anchors use printed journal pages. The scan, rather than the imperfect
Fraktur OCR, is authoritative.

## Formal scope

`PhysicsLogic/Papers/JacobiPDEReduction1837.lean` must capture these distinct
routes:

1. the endpoint variation of the mechanical principal function and its
   time-dependent first-order partial differential equation;
2. Jacobi's theorem that any complete integral, not only Hamilton's
   endpoint-defined one, yields momenta and complete trajectory integrals by
   configuration and parameter differentiation;
3. constrained mechanical systems and the extension to explicitly
   time-dependent force functions;
4. the autonomous reduced characteristic function, energy parameter, and
   recovery of elapsed time and motion integrals;
5. the precise critique that Hamilton's two-equation endpoint construction is
   sufficient but unnecessarily restrictive for trajectory recovery;
6. homogeneous-force identities, Newtonian specialization, and necessary
   stability conditions;
7. the Kepler/Lambert calculation, verification of the characteristic
   equation, and limiting branches;
8. reduction of a general first-order PDE to one characteristic ODE system,
   including the required quadrature;
9. the converse recovery of complete characteristic-system integrals from a
   complete PDE integral; and
10. the broader Pfaffian comparison, where a general one-form problem still
    requires a sequence of reduced systems.

## Logical cautions

- A complete integral combines satisfaction of the selected PDE with a
  complete parameter family. Neither PDE satisfaction nor parameter content
  alone supplies the complete integral used for reconstruction.
- The endpoint-defined principal function and Jacobi's arbitrary complete
  integral are separate selected scalar functions. The complete-integral
  recovery route must use the latter while retaining the former only as the
  upstream derivation of the time-dependent equation.
- Parameter derivative equations select trajectories; configuration
  derivatives supply momentum data. Neither follows from the other alone.
- The printed p. 104 Hamilton-Jacobi equation is retained as a selected
  real-valued proposition with an explicit imported coordinate-sum operator,
  positive coordinate masses, and selected configuration/time evaluation.
- Positive mass, zero coordinate derivatives, and a zero imported kinetic sum
  do not themselves supply the time-dependent Hamilton-Jacobi balance.
- The printed pp. 107-109 reconstruction equations retain one selected
  parameter derivative/constant equality, coordinate derivative, momentum,
  velocity, acceleration, and potential derivative. The velocity, momentum,
  and Newton relations do not supply the independent parameter-constant
  relation.
- The structural explanation must consume the time-dependent setup, principal-
  variation calculation, separately selected arbitrary complete integral, and
  recovery calculation; an established recovery output is not itself an
  explanatory premise.
- Reconstructing a selected motion does not establish deterministic or unique
  forward evolution.
- Explicit time dependence invalidates the autonomous energy reduction but
  not the time-dependent principal-function theorem.
- Hamilton's second equation is not refuted as false; Jacobi argues it is
  unnecessary and restrictive for the stated reconstruction task.
- General first-order PDE reduction and the mechanical specialization are
  distinct routes.
- The general Pfaffian problem does not collapse to one characteristic system
  in the same way as the first-order PDE case.

## Acceptance criteria

- Every route ends in a substantive checked theorem.
- `PrincipalEquationFormulaReadout` retains
  `U = partial_t S + (1/2) sum_q ((partial_q S)^2 / m_q)`
  at a selected configuration and time, with the coordinate sum left as an
  explicit imported analytic operation.
- `CompleteIntegralRecoveryFormulaReadout` retains
  `partial_alpha S = beta`, `qdot = (partial_q S)/m`,
  `p = partial_q S`, and `m qddot = partial_q U`
  for the separately selected arbitrary complete integral.
- Finite value-level countermodels retain the positive-mass/zero-gradient
  principal domain and the velocity/momentum/Newton recovery relations while
  respectively falsifying the Hamilton-Jacobi and parameter-constant
  equations.
- Every source claim and inference step has a printed-page anchor.
- Differentiation, elimination, characteristic integration, quadrature, and
  stability calculations remain explicit theorem hypotheses.
- Source-map coverage is exhaustive and preserves route dependencies.
- Every implication-valued calculation contract is premise-free in the source
  map. The principal, autonomous, and general-PDE results consume their setup
  and calculation only through exact checked premises.
- Complete-integral, extension, Hamilton-scope, homogeneous, Kepler,
  converse, and Pfaff setups are assembled from their checked predecessor
  result plus separately sourced local data. A completed setup is never
  injected from a route certificate.
- Every nonempty result step reconstructs its exact `ClaimsHold` premises
  before applying the paper-local theorem, and direct route dependencies name
  only predecessor outputs actually consumed by those steps.
- The shared adapter exports only the complete-integral trajectory-recovery
  inference common to Hamilton and Jacobi.
- Jacobi's shared adapter selects the arbitrary complete integral, not the
  endpoint-defined principal function, and a checked theorem retains both
  solution roles without identifying them.
- A source-anchored theorem realizes
  `NonvacuousCompleteIntegralDynamicsAt` from Jacobi's arbitrary
  complete-integral reconstruction theorem on printed pp. 104-109.
- A separate source-anchored theorem builds the shared structural explanation
  from the granular setup and calculation contracts without assuming
  `EstablishedCompleteIntegralRecovery` or the output-led shared endpoint.
- The shared finite audit realizes the complete route, and changing any
  selected field or relation family destroys its active semantics.
- Theory/model/world grounding requires Jacobi's time-dependent mechanical
  setup, arbitrary first-order solution, and complete parameter family, while
  remaining independent of every derivative/recovery output and the completed
  shared route.
- Countermodels distinguish PDE satisfaction, completeness, momentum
  representation, trajectory selection, endpoint-principal data, arbitrary
  complete-integral data, actual dynamics recovery, and name-only formula
  outputs.
- All repository source, policy, build, formal-logic, and axiom audits pass.

## Non-goals

- proving PDE or ODE existence and uniqueness internally;
- identifying Jacobi's general characteristic theory with every later
  Hamiltonian or symplectic construction;
- promoting the paper's homogeneous-potential, Kepler, or Pfaffian formulas
  into shared classical-mechanics infrastructure.
