# Runge-Gross 1984

## Primary Source

- Erich Runge and E. K. U. Gross, *Density-Functional Theory for
  Time-Dependent Systems*, Physical Review Letters 52 (1984), 997-1000.
- DOI: `10.1103/PhysRevLett.52.997`.
- `references/paradigm/condensed-matter/runge-gross-1984/` contains the
  original APS version-of-record PDF, extracted reading text, provenance, and
  checksums.

The formalization follows the original four-page article. No author TeX
source is known to be available.

## Target

Parse the paper's four named theorems and its explicit scope:

1. fix one initial many-body state, interaction, initial time, and admissible
   regime;
2. retain time analyticity, required spatial derivatives, and density falloff
   as hypotheses of the potential-density theorem;
3. separate gauge-equivalent potentials from genuinely distinct potentials;
4. expose the Taylor-current, continuity-density, and boundary-reductio
   calculations as separate imported propositions;
5. retain the printed equation (6) relation
   `∂_t^(k+2)(n-n')|t0 = -div(n(r,t0) grad(∂_t^k(v-v')|t0))`
   together with the p. 999 nonvanishing reductio, rather than replacing it
   by a named “distinguished derivative” predicate;
6. derive that non-gauge-equivalent admissible potentials produce distinct
   density histories;
7. derive density-history determination of the potential only up to an
   additive function of time, and wave-function recovery only up to phase;
8. derive the density-functional hydrodynamic equations of theorem 2 and
   retain their initial-value determination of the selected density and
   current;
9. derive the stationary density-action principle of theorem 3 while denying
   that the paper supplies a general minimum principle;
10. derive the exact time-dependent effective-orbital construction of theorem
   4 from the established action and density-determination routes; and
11. retain v-representability, fixed-initial-state dependence, interaction
    dependence, the stationary limit, and the absence of practical exact
    functionals as explicit scope claims.

## Logical Cautions

- The potential-to-density map is relative to a fixed initial state and fixed
  interaction. It is not a global map across arbitrary initial conditions.
- Potentials differing by a purely time-dependent function are physically
  equivalent for the theorem and need not be literally equal.
- The density theorem applies to the paper's time-analytic potential class
  with the declared spatial regularity and boundary behavior.
- Invertibility on the v-representable image does not establish that every
  candidate density is v-representable. The size of that domain remains an
  open question in the paper.
- The action theorem supplies stationarity. It does not supply a general
  minimum principle, and the formalization does not strengthen this to the
  claim that a selected exact density is never a minimizer.
- The exact Kohn-Sham construction proves a formal single-particle
  representation. It does not provide a usable approximation to the unknown
  action functionals.
- The stationary-ground-state comparison is a later, conditional calculation:
  the initial state must be allowed to vary over nondegenerate ground states.
  It is not a premise of the fixed-initial-state uniqueness theorem.

## Lean Semantics

`PhysicsLogic/Papers/RungeGross1984.lean` defines a paper-local
`TimeDependentDensityFramework` containing physical data and
proposition-valued relations, but no proof fields and no stored conclusions.
Each substantial calculation has a named proposition and enters the relevant
theorem as an explicit parameter.

The theorem-one route constructs an
`EquivalenceQualifiedDeterminationContext`. Its full descriptions are potentials,
its reduced descriptions are density histories, its condition is the fixed
initial-value problem, and its equivalence relation is addition of a time-only
gauge term. The paper-local theorem proves both that equal densities imply
gauge-equivalent potentials and that gauge-equivalent potentials have equal
densities, hence a complete classification on an explicitly inhabited selected
admissible domain; it never asserts literal potential equality. Hohenberg-Kohn
1964 independently realizes the equality special case, which licenses this
narrow shared contract without merging the papers' physical vocabularies.

The central p. 998 calculation is no longer represented only by
`densityDerivativeDistinguishedAt`. `PrintedEquationSixDensitySeparationFormulaAt`
retains the minimal Taylor order, equality of the two initial densities, the
actual `(k + 2)`nd density-difference derivative, the divergence of the
initial density times the gradient of the `k`th potential-difference jet, and
the p. 999 conclusion that this right-hand side is nonzero somewhere. The
spatial gradient, divergence, scalar-vector multiplication, and time jets are
explicit imported mathematical operations; the paper layer does not pretend
to prove their analytic properties. `BoundaryReductioCalculation` supplies
the formula, the theorem
`taylor_continuity_boundary_route_retains_printed_equation_six` extracts it
for every admissible non-gauge pair, and the established theorem-one result
retains that family before using it in the gauge-qualified classification.

The same theorem-one route now projects to
`DirectStructuralGaugeQualifiedDensityDeterminationExplanationAt`. Its
proof-free constraint retains the fixed initial state, interaction, initial
time, selected potential, and regime; its direct phenomenon separately
retains gauge-qualified classification, wave-function recovery up to phase,
and the selected observable as a density functional. The stronger
`DirectSourceStructuralGaugeQualifiedDensityDeterminationExplanationAt`
adds the typed
`timeAnalyticTaylorCurrentContinuityBoundaryReductio` derivation. Its
proposition-valued source relation is exactly the potential-domain, gauge,
Taylor-current, continuity-density, boundary-reductio, and functional-
consequence chain from pp. 997-999. It contains neither the established
theorem-one endpoint nor the ordinary explanation. A checked false-source
separation theorem shows that completed outputs and ordinary explanation do
not reconstruct that paper-local provenance.

The six checked countermodel theorems now retain value-level distinctions.
The equation-(6) witness keeps Taylor order zero, unit initial density and
potential-jet gradient, unit weighted gradient and divergence, right-hand
side `-1`, but zero density-difference derivative, so a named separation
claim does not supply the printed equation. The gauge witness compares
spatial potential values `(0,1)` and `(2,3)`: the time-only shift and phase
shift are both two and the densities agree, yet the potentials are not
literally equal. The action witness has zero first variations, Hessian
directions `2,-2`, stationary action zero, and a nearby action `-1`, so it is
a stationary saddle rather than a minimum. The exact-functional witness has
zero exact density/action/exchange-correlation residuals but approximation
order zero, error one, and requested tolerance `1/10`. The fixed-initial-state
witness has distinct states and initial densities one and two, with
determination residual zero only for the selected state. Finally, the
provenance converse uses explicit nonzero Taylor-current, continuity,
boundary-reductio, and gauge-classification residuals. No proposition pair,
status enum, or `Unit`-carrier truth table replaces these distinctions.

The hydrodynamic, action, and effective-orbital routes remain separate. Their
setup propositions contain only route-local physical choices: selected
density/current and representability for hydrodynamics, gauge fixing for the
action, and the noninteracting reference action for the orbital construction.
The theorem-one determination result and theorem-three action result are
separate certified inputs to the calculations that use them, rather than being
hidden inside downstream setup bundles. Exact-scheme comparison has no empty
setup wrapper: its calculation consumes the certified hydrodynamic, action,
and orbital outputs directly. The complete route combines all four theorem
outputs with the paper's qualified scope rather than hiding those
qualifications in metadata.

The source map now mirrors those theorem signatures exactly. Gauge, Taylor,
continuity, boundary, functional-consequence, hydrodynamic, action, orbital,
exact-scheme, and ground-state-extension calculations enter as independent
implication-valued contracts; only the corresponding result steps apply them
to the physical setup and certified predecessor outputs. The representability
restriction, unknown domain size, fixed-initial-state scope, interaction
dependence, and missing practical functional are likewise separate source
inputs before the qualified-scope result composes them. This prevents a setup
node or earlier theorem output from appearing to manufacture a calculation
contract.

The action route also retains equation (10)'s relation between the total
density action, the interaction-dependent universal action, and the selected
external potential. The universal action cannot be an unrelated object merely
carried beside stationarity. The closing extension is an implication from an
explicit nondegenerate-ground-state initial domain to extended-map
invertibility, preservation of theorems 2-4, and recovery of stationary
ground-state density-functional theory.

`SourceMap.lean` records eight routes in paper order with page anchors on
997-1000: the four theorems, exact-scheme comparison, the conditional
ground-state extension, qualified scope, and complete synthesis.
`Coverage.lean` gives every source atom an exhaustive semantic
interpretation and proves `RouteSemanticallyCertified` for every route.
Route certificates establish only dependency availability: each nontrivial
result step reopens its exact `ClaimsHold` map, recovers the selected setup,
calculation contracts, inherited theorem outputs, and scope inputs, and then
applies the corresponding paper-local theorem. Deferred and open statuses
remain visible in the route dependencies.

`Fidelity.lean` now adds the first Lean-native paper-fidelity certificate.
Its hand-written ledger checks that theorem one still depends on the eight
potential-domain, gauge, Taylor-current, continuity, boundary, printed
equation-(6), functional, and conclusion steps; that the complete result
still depends on all thirty source-map steps; that deferred and open statuses survive into the
complete result; and that the eight-route predecessor graph has not drifted.
The certificate also packages exhaustive semantic coverage with five concrete
countermodel boundaries, including the name-only separation boundary. The expected ledgers are not computed from
`rawSteps`, so changing the source graph cannot silently rewrite its own
audit.

## Printed source equations and physical countermodels

The theorem-one Taylor calculation now retains its actual derivative orders:
a potential difference first appearing at order `k` produces a current
difference at order `k+1`, and the signed continuity equation produces a
density difference at order `k+2`. An inhabited source witness has `k=1`,
initial density two, spatial potential gradient three, current derivative
six, weighted divergence four, and density derivative `-4`. A nonzero
current with the wrong derivative order and a density derivative with the
wrong sign are independently rejected. A Taylor-flat nonanalytic comparison
has every initial coefficient zero but later potential difference one,
showing why the original analyticity hypothesis cannot be omitted.

The p. 999 reductio keeps the actual identity
`int(u div(n grad u))=-int(n|grad u|^2)+surface`. Its physical witness has
occupied density two, gradient three, bulk integral eighteen, zero surface
flux, and weighted divergence integral `-18`; Lean derives the strict
negative conclusion. A surface term eighteen cancels the same positive bulk
and makes the divergence zero. A nonconstant gradient on zero density
support likewise gives zero bulk, while occupied support and falloff alone
cannot manufacture the imported integration-by-parts identity.

The theorem-two route retains both fixed initial density and fixed initial
current together with equations (7)-(8). The theorem-three route retains
equation (10), `A[n]=B[n]-int(nv)`, and equation (11), stationary first
variation. Its finite witness has external coupling six, universal action
ten, total action four, and second variation `-2`; changing the selected
particle interaction changes the universal action to fourteen.

The theorem-four route retains equations (15)-(17) as actual real and
imaginary orbital components: `n=sum_j |phi_j|^2`,
`i dt phi_j=(-laplacian/2+v_eff)phi_j`, and
`v_eff=v+int(nw)+delta A_xc/delta n`. Its two occupied orbitals give density
two, external potential one, Hartree potential two, exchange-correlation
derivative three, and exact effective potential six. Countermodels exclude
reconstructing density without the orbital evolution equation, dropping the
exchange-correlation derivative, or replacing the Hartree interaction
integral with an unrelated named value. The independent fidelity certificate
now checks twenty-one inhabited physical boundaries; the original
five-boundary certificate remains a strict subset.

## Non-Goals

- proving the many-body Schrodinger evolution or its analytic regularity;
- proving the commutator and Taylor-derivative calculations;
- proving the continuity equation or boundary integration argument;
- characterizing all v-representable densities;
- carrying out functional variation of the density action;
- constructing or approximating the exact exchange-correlation action; or
- proving existence and regularity of the effective orbital equations.

Their exact logical outputs are explicit theorem hypotheses used by checked
downstream deductions.

## Acceptance

- The original APS article and stable pagination are archived and audited.
- All four paper theorems terminate in substantive checked Lean deductions.
- Gauge-qualified determination is realized through the shared neutral
  philosophy interface without converting equivalence into equality.
- The shared `DensityPotentialGaugeDetermination` realization retains the
  actual fixed initial state, interaction, time-analytic potential domain,
  additive function-of-time gauge, and independent Taylor-current,
  continuity, boundary-reductio, and printed equation-(6) calculations.
- Its source-sensitive explanation recovers all six original theorem-one
  inputs, while the complete scoped result separately preserves the open
  representability domain and absence of a practical exact functional; no
  static energy minimum is imported into the dynamic theorem.
- The theorem-one structural explanation is reconstructed from the six raw
  source-order inputs, and its source-sensitive refinement exposes the typed
  pp. 997-999 derivation without consuming the terminal determination result.
- Stationarity remains distinct from minimization.
- The v-representable domain and practical-functional limitations remain
  explicit open obligations.
- Every source-map route has exhaustive semantic coverage and a realization
  theorem.
- Coverage reconstructs theorem, comparison, scope, and complete outputs from
  checked premise maps; legacy route-certificate extraction is rejected by
  policy.
- The source map keeps calculation contracts and closing scope inputs
  independent, and checked route-shape theorems require result steps to apply
  those contracts only to their selected setups and certified predecessor
  outputs.
- The printed equation (6) is a value-level proposition with an exact
  source-map step from domain, Taylor, continuity, and boundary inputs; a
  reduced countermodel blocks a bare “density separation” label from
  supplying that formula.
- The Lean-native fidelity certificate checks independent dependency,
  epistemic, route, semantic-coverage, and countermodel ledgers.
- Countermodels protect the main scope distinctions.
- The full source, policy, build, formal-logic, and axiom audits pass without
  `sorry`, `admit`, custom axioms, or proof-carrying source wrappers.
