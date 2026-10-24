# Onsager 1931 Formalization Target

## Primary source

Lars Onsager,
*Reciprocal Relations in Irreversible Processes. I.*,
Physical Review 37 (1931), 405-426.

The archived original is:

- `references/paradigm/statistical-mechanics/onsager-reciprocal-relations-1931/onsager-reciprocal-relations-i-1931.pdf`

## Actual Correlation Realization

The pp. 417-419 argument now uses a normalized stationary measure, measurable
microscopic evolution and reversal, and actual centered energy-fluctuation
observables. `CorrelationSymmetryCalculation` supplies this physical
realization, not the desired symmetry. The shared change-of-variables theorem
derives the all-time correlation law; even parity and reversal-fixed zero
field specialize it to the heat-correlation symmetry. Both displayed
cross-correlation functions in (4.9)-(4.10) are identified with these integrals.

The lag readout equals the selected physical clock. Both scale comparisons
use one explicit relative tolerance strictly between zero and one; the
numeric window excludes zero and microscopic observation lags. This is a
stated regime bound, not a derivation of regression accuracy. The original
conditional-regression, heat-law representation, and coefficient-identification
calculations remain separate hypotheses. No complete microscopic crystal
model is claimed.

## Actual Dissipation And Constrained Variation

Sections 5-6, pp. 420-425, use an actual temperature-weighted bilinear
resistance pairing `B`, quadratic dissipation `Phi(J)=B(J,J)/2`, and a linear
entropy supply `s(J)`. The constitutive equation is the all-variation identity
`s(v)=B(v,Jphysical)`. Reciprocity derives the exact difference
`F(Jphysical+v)=F(Jphysical)-Phi(v)` for `F=s-Phi`; nonnegativity gives a
maximum and strict positivity gives uniqueness. No variational maximum is an
input to `VariationalCalculation`.

The spatial readout owns temperature, inverse conductivity/resistance
matrices, linear flux profiles, coordinate derivatives, volume and boundary
measures, and normals. The system entropy rate is the volume integral of
`-div(J)/T`; boundary entropy exchange is the boundary integral of `J_n/T`.
Differentiability and integrability domains, integral representations, and
Green's identity remain precise inputs. Isolation of a flow derives zero
boundary exchange. The isolated boundary selects a whole trial-flow family;
it does not additionally isolate the same selected open-boundary steady flow.

The stationary comparison requires `div(J)=0` and `Sboundary(J)=2*Phi(J)` for
the constrained flow, using the same frozen temperature and resistance
functional. Its actual obstacle normal flux vanishes. Least dissipation
requires the same prescribed normal trace for the physical and trial flows,
not merely the unnumbered zero-net-flux compatibility condition on p. 424.
Equation (6.7), on p. 425, prescribes that full trace.

Nine additional fidelity boundaries test the on-shell/off-shell entropy
distinction, incorrect substitution before variation, unconstrained entropy
maximization, reciprocity, nonnegative versus strict dissipation, uniqueness,
antisymmetric force information absent from the quadratic form, and the
temperature weight. The semidefinite control omits inverse resistance and
tests nonnegativity alone, not the complete original conductivity setup.
An independent finite-component client constructs different matrices,
temperature, force, and current and reuses the functional deductions. These
controls do not construct the continuum crystal or prove Green's theorem.
The variational API stays paper-local until another independent primary
paper needs it.

## Required formal content

`PhysicsLogic/Papers/Onsager1931.lean` must distinguish:

1. linear phenomenological coupling from reciprocity of the transport
   coefficients;
2. positivity of entropy production from coefficient reciprocity;
3. existence of chemical equilibrium from detailed balance of every reverse
   transition pair;
4. a cyclic stationary transition current from pairwise detailed balance;
5. the chemical triangle as an analogy from the general fluctuation proof,
   including equation (3.7)'s ideal-solution free energy, equation (3.8)'s
   equilibrium displacements and force variation, equation (3.9)'s exact
   logarithmic forces and separately marked near-equilibrium approximations,
   and equation (3.10)'s three rate equations with all six transition rates;
6. statistical equilibrium with fluctuations from a literally motionless
   equilibrium state;
7. macroscopic regression of the ensemble average from deterministic
   evolution of every microscopic realization;
8. microscopic reversibility from the two-time correlation symmetry used in
   the transport calculation;
9. the physical regression assumption and paper correlation calculation
   from the checked deduction of reciprocal heat-conduction coefficients;
10. a merely diagonal coefficient identity from reciprocity between two
    distinct indexed force components, including the selected
    `L_12 = L_21` instance;
11. reciprocal anisotropic heat coefficients from the ellipsoid-determined
    orthogonal principal-axis consequence, and that consequence from the
    separate conditional spiral-flow prediction and Soret-Voigt null search;
12. the positive-time macroscopic conduction law from its invalid extension
    through the microscopic time lag;
13. the large-body and intermediate-time approximation regime from global
    validity of the conduction law;
14. reciprocal resistance coefficients from the quadratic dissipation
    potential and its variational formulation;
15. the general prescribed-temperature variational principle from the
    isolated-boundary specialization;
16. stationary divergence-free flow from the obstacle monotonicity and
    prescribed-flux least-dissipation specializations;
17. ordinary time-reversal invariance from the modified reversal operation
    that also reverses an external magnetic field;
18. the zero-field reciprocal relation from same-field reciprocity in a
    magnetic or rotating system;
19. the fully treated anisotropic heat-conduction theorem from the announced
    and deferred general transport theorem.

## Acceptance criteria

- The original paper anchors every substantive claim and inference step.
- Every declared source route has a semantic realization theorem.
- `all_routes_are_semantically_realizable` constructs the route-indexed
  certificate family from raw Part I setups, calculations, assessments, and
  qualifications; exhaustive coverage only projects that checked family to
  an arbitrary route identifier.
- The intermediate-time approximation route is a local regime
  qualification, not a conclusion inherited merely because it follows the
  reciprocity proof in the paper.
- Dissipation, stationary flow, magnetic qualification, and the Part I scope
  route reconstruct their predecessor-bearing setups from exact `ClaimsHold`
  reciprocity, dissipation, or crystal-result atoms plus explicit local
  hypotheses; route certificates establish availability only, and the routes
  do not accept those completed setups again as unrelated parameters.
- The source map gives those four local hypotheses their own atoms, claims,
  and steps, and separately records the isolated-boundary zero-exchange fact
  used by the variational theorem. Zero exchange and the isolated trial-flow
  restriction are derived from the isolated-boundary predecessor; exhaustive
  coverage must not accept them again as independent inputs.
- Imported entropy, detailed-balance, regression, correlation, principal-axis,
  magnetic, Coriolis, and scope calculations or assessments remain explicit
  source contracts. Dissipation and stationary-flow inputs retain actual
  integral/constitutive data and boundary constraints, not assumed extrema
  or desired comparison inequalities.
- Source-map guards check the exact predecessor graph, independent source
  inputs, reconstructed downstream setup packages, and early and late
  result-step premise lists.
- Coverage policy rejects certificate-output extraction, premise-ignoring
  helpers, ignored premise maps, and reuse of the raw magnetic/Coriolis
  composite theorem where the source graph declares only the two checked
  intermediate results.
- Thermodynamic positivity does not prove reciprocal coefficients: the
  countermodel keeps an explicit two-channel entropy-production quadratic
  form nonnegative for every force pair while retaining unequal cross
  coefficients.
- Equilibrium existence does not prove detailed balance: the countermodel
  keeps three positive populations, six positive transition rates, and all
  three stationary flux-balance equations while a circulating component
  violates pairwise reverse-flux equality.
- The chemical linearization route retains equations (3.7)-(3.10) as a
  selected proposition-valued value bundle, proves that the three printed
  rate equations conserve total displacement rate, and rejects a name-only
  phenomenological-law substitute.
- Microscopic reversibility does not prove macroscopic reciprocity without
  the fluctuation-regression and correlation calculations.
- The selected heat-conduction result is proved only in its declared
  near-equilibrium, macroscopic regime.
- The p. 409 ellipsoid consequence is retained explicitly: reciprocal heat
  coefficients supply at least one principal heat axis, determine orthogonal
  principal heat axes, and make a temperature gradient along any such axis
  give parallel heat flow. The low-symmetry
  fixed-angle and spiral-flow prediction remains conditional on a nonzero
  antisymmetric coefficient.
- The sensitive Soret-Voigt null search is a separate evidence claim. It is
  inherited by the qualified Part-I conclusion but does not prove reciprocal
  coefficients; a countermodel retains a positive finite sensitivity
  threshold, a subthreshold spiral coefficient, and a nonzero reciprocity
  residual to block that converse.
- The dissipation and stationary-flow principles are derived for actual
  functionals from exact imported continuum calculations and declared
  physical constraints; neither proof fields nor named result predicates
  may supply the desired extrema as input.
- Magnetic and Coriolis exceptions remain distinct: modified field reversal
  belongs to the magnetic route, while rotating-frame Stokes flow carries a
  separate Coriolis qualification. Their final conjunction is formed only
  from the checked magnetic and Coriolis result premises.
- The general transport extension remains deferred to Part II.
- The remaining paper countermodels retain value-level physical content:
  two realization rates with the correct ensemble mean but an incorrect
  pathwise rate; an explicit intermediate lag interval and excluded
  microscopic lag; zero-field symmetric and magnetic field-reversed but
  same-field-asymmetric cross coefficients; a nonzero rotation rate with an
  antisymmetric Coriolis contribution; distinct heat and general-transport
  coefficient pairs; equal microscopic forward/reverse rates with a failed
  regression identification; and a positive chemical rate/formula domain
  that still violates equation (3.7). No constant proposition or enum
  truth table substitutes for these distinctions.
- The independently formalized Casimir 1945 paper realizes the same narrow
  regression-and-correlation inference, so the exact shared
  parity-sensitive field-reversed relation is consumed through
  `Framework/ReciprocalTransport.lean`.
- The shared setup represents microscopic reversal as a relation between the
  selected field and its reversed field. Onsager's adapter proves that the
  selected zero field is fixed by reversal and uses the time-even parity of
  the energy-displacement variables before deriving ordinary same-field
  reciprocity.
- That selected setup realizes the shared typed physical field-reversal
  symmetry at zero field. This premise-level projection neither assumes nor
  concludes the separate regression and reciprocal-coefficient results.
- The shared model retains `selectedForce₁` and `selectedForce₂`, the paper
  setup requires them to be literally distinct, and the established result
  exposes the corresponding off-diagonal coefficient relation. A singleton
  variable model satisfying only diagonal identity is not an Onsager route.
- The paper-local microscopic-reversibility premise represents trajectory
  reversal as an involution and requires every admissible motion to have an
  admissible reverse occurring equally often at equilibrium. It is not
  encoded through the entropy-production pairing used by Crooks 1999.
- The selected reversal witness retains the involution, reverse-motion
  admissibility, and equal-frequency relation; no opposite-production
  predicate is inserted into Onsager's argument.
- The checked shared field-reversal-boundary witness retains nonzero magnetic
  field one and reversed field minus one, forward/paired trajectory weights
  one and fixed-field reverse weight two, even/even parities, and
  Righi-Leduc/Hall-shaped cross coefficients one, minus one, and one. The
  section-7 relation holds only at the reversed field; both fixed-field
  microscopic balance and same-field reciprocity fail.
- The shared regression premise consumes the paper's explicit
  microscopic-lag-to-macroscopic-relaxation time window; a bare macroscopic
  regression label is insufficient.
- The Onsager adapter explicitly constructs the complete shared
  `RouteApplicableAt` proposition from the selected setup, regression,
  correlation, identification, and coefficient calculation before invoking
  the shared reciprocal conclusion.
- The shared calculation model retains Onsager's selected heat-conduction
  process, context-owned zero field, and distinct selected force pair; the
  field-reversal map, parity
  assignment, and kinetic-coefficient family; and the exact near-equilibrium,
  equilibrium-fluctuation, field-paired microscopic-reversal, admissible-reversal,
  intermediate-time, regression, and correlation-reversal predicates used by
  the route.
- The paper adapter proves exact model equality independently of the
  regression and coefficient calculations. Theory/model/world grounding also
  requires the selected fluctuation setup, near-equilibrium condition, and
  reversal-invariant zero field, but does not presuppose the regression,
  correlation, coefficient, or reciprocal outputs.
- Exact field selection is stronger than field admissibility: the context owns
  zero field as its value, and a different admissible field cannot satisfy the
  same selected semantics.
- The established shared result is selected semantics plus the direct setup,
  regression, correlation, universal reciprocity, and selected off-diagonal
  outputs. It reconstructs the paper-local correlation and coefficient
  calculation interfaces and complete route from those facts, and the final
  paper theorem uses the named reciprocal-relation projection.
- The pp. 417-419 heat-displacement argument derives the model-level
  `NonvacuousReciprocalTransportAt` proposition after stripping only exact
  selection. A finite shared witness makes all four selected indices, the
  reversal, parity, and coefficient functions, and all seven physical
  relation families active in route-used propositions.
- The shared claim interpretation includes exact selected semantics, route
  applicability, and the established reciprocal-transport result as checked
  propositions rather than metadata labels.
- Implication-valued correlation and coefficient calculations are not treated
  as applicable without the selected near-equilibrium setup and independent
  regression premise.
- No-setup semantics cannot be grounded, while setup-complete grounding does
  not supply regression or reciprocal-transport outputs.
- The source-shaped zero-field fluctuation, regression-window, correlation,
  identification, and heat-coefficient calculation realizes
  `RouteStructuralFieldReversedReciprocityExplanationAt` directly. Its
  signature contains no established shared transport or direct terminal
  reciprocity result.
- `onsager_heat_calculations_realize_source_structural_reciprocity_explanation`
  retains that same raw route under the typed token
  `zeroFieldHeatFluctuationRegressionAndCorrelationSymmetry`. Its relation
  includes the reversal-fixed zero field and paper-local regression,
  correlation, identification, and coefficient calculations rather than an
  established shared result.
- The explanation necessitates the universal zero-field law and selected
  cross-force instance; it does not infer exactness outside the retained
  near-equilibrium regression regime or a generic linear-response theorem.
- No broader Kubo, Green-function, susceptibility, or generic linear-response
  framework is inferred from this comparison.
- The active formalization contains no `sorry`, `admit`, custom axiom, or
  proof-carrying source-assumption wrapper.
