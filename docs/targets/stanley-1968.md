# Stanley 1968 Formalization Target

## Primary source

H. E. Stanley, *Spherical Model as the Limit of Infinite Spin
Dimensionality*, Physical Review 176 (1968), 718-722.

The archived original journal PDF and extracted search text are:

- `references/paradigm/statistical-mechanics/stanley-1968/stanley-1968.pdf`
- `references/paradigm/statistical-mechanics/stanley-1968/stanley-1968.txt`

## Required formal content

`PhysicsLogic/Papers/Stanley1968.lean` must distinguish:

1. the Berlin-Kac spherical model and its one global constraint from the
   finite-component vector-spin family and its local site constraints,
   retaining original p. 718 equations (1b) and (2b) as actual finite sums
   `sum_i sigma_i^2 = N` and
   `sum_alpha S_(i alpha)^2 = nu` separately for every site;
2. spin dimensionality from lattice size and temperature;
3. the normalized partition setup from the auxiliary-integral,
   factorization, stationary-point, normalization, and remainder
   calculations;
4. equation (24)'s explicit
   `-beta psi_infty = -1/2 - 1/2 ln(2K) + F/N + remainder`
   accounting, with positive reduced coupling and the aggregate
   normalized-log fluctuation remainder retained separately from its
   vanishing and from the assembly step that identifies the complete
   free-energy limit;
5. the exact output of equations (3)-(27), namely pointwise convergence of a
   finite-spin free-energy sequence to a spherical-model free-energy value in
   the selected noncritical temperature sector;
6. that convergence from exact equivalence at a chosen finite spin dimension,
   and noncritical-temperature convergence from convergence at every
   thermodynamic temperature;
7. the first ten free-energy and susceptibility high-temperature terms as
   finite-order support rather than an all-order proof;
8. the rigorous one-dimensional Bessel-function check, including equation
   (28)'s finite-spin Gamma/Bessel formula and equation (29)'s limiting
   square-root/log free energy, from claims about two- and three-dimensional
   lattices;
9. the imported `m`-spherical theorem and inverse-site-order energy estimate
   from the paper's expectation that the theorem continues after selected
   couplings are removed;
10. use of the infinite-component result as an anchor and proposed
   approximation scheme from quantitative finite-component control;
11. pointwise noncritical free-energy convergence from equality or continuity
    of critical indices, retaining the unestablished order-of-limits step in
    equations (A1)-(A3).

## Paradigm integration

The paper realizes `Paradigm/LargeParameterLimit.lean`, whose neutral context
contains only a parameter-indexed family and regime-indexed observable
availability. The selected sector is nonempty and the family actually varies.
Convergence remains paper-local: an explicit finite-spin free-energy value
sequence and a spherical-model value enter an actual real-valued `Tendsto`
statement. Its mathematical derivation is an explicit calculation input.
No generic large-parameter
route turns asymptotic ordering into convergence.

It also independently realizes
`Framework/LargeComponentSphericalCorrespondence.lean` with
Wegner-Houghton 1973, but only through the noncritical thermodynamic
free-energy branch. Its source-sensitive explanation retains the actual
global and every-site local spin constraints, the selected spherical
free-energy value, the normalized equation-(24) remainder, and the original
`T != T_c` restriction. A two-site countermodel satisfies the single global
spherical constraint while violating one local vector-spin constraint.
The distinct Wegner-Houghton branch concerns already-infinite-component
critical exponents; it does not fill Stanley's missing critical-limit
interchange or prove convergence of finite-spin critical indices.

The paper also realizes the neutral asymptotic-contribution contract. Its
selected contribution is the aggregate normalized-log fluctuation remainder,
which is genuinely nonleading and vanishes in the joint spin-dimension and
site-count limit. The normalized partition, stationary-point, normalization,
and limit-identification calculations supply the separate assembly bridge.
This paper-local bridge is stronger than merely ordering correction terms.

`Paradigm/LargeRankLimit.lean` is now a specialization of that neutral core.
Its fixed rescaled coupling, contribution topology, and rank suppression are
appropriate to the 't Hooft and Witten gauge-theory clients but are not
imposed on Stanley's spin-dimensionality limit.

The appendix realizes the independently reused
`Paradigm/OrderedLimits.lean` contract together with Mermin-Wagner 1966,
Witten 1995, and Wetterich 1993. Both critical-limit orders remain source-specific candidate
procedures, but neither a commuting calculation nor a physically
noncommuting result is established. The former single-client generic
iterated-limit prototype remains retired; the replacement was extracted only
after distinct physics families supplied actual semantic clients.

`CriticalFreeEnergyFamily` binds the appendix's functional to the same
thermodynamic functions represented in the body, with existence and value
uniqueness rather than an empty representation relation. Finite-component
critical temperatures may vary, and an above, below, or two-sided punctured
approach is chosen explicitly. In (A3), applying the functional to the limiting
free energy is distinct from the component limit of finite-model diagnostics.
Only `DiagnosticTransportAt` identifies the former with the other actual
iterated diagnostic limit. The paper does not supply that missing inference.

At the route level, model definitions, family variation, noncritical
temperature, normalized partition data, and each implication-valued
calculation are separate proposition-valued source inputs. The model route
exports the checked definitions, variation, temperature, and shared
large-parameter setup; downstream free-energy and high-temperature steps
recover those exact atoms from `ClaimsHold` rather than mining route
certificates.

The free-energy endpoint is assembled from the checked shared setup,
asymptotic organization, constraint, stationary-point, normalization,
equation-(24) accounting, remainder, and limit-identification outputs. The
heuristic, proposed-use, and critical-appendix routes likewise expose their
calculation or assessment contracts before projecting their conclusions. Route certificates establish
predecessor availability only, and exhaustive coverage starts from raw
paper-local inputs rather than completed route certificates.

## Acceptance criteria

- The original 1968 paper anchors every substantive claim and inference.
- Every source-map route has a compile-checked semantic realization theorem.
- Integral, saddle-point, normalization, asymptotic, Bessel, and series
  calculations remain explicit theorem parameters.
- Calculation and assessment contracts remain premise-free source atoms;
  result steps reconstruct their exact selected inputs from `ClaimsHold`.
- Finite partition, stationary-point, and normalization data carry a distinct
  site-count index, and equation (24)'s remainder is an explicit joint
  spin-dimension/site-count convergence statement.
- `FluctuationRemainderFamily` computes `log R/(nu N)` and uses a product
  filter: spin dimension and admissible site cardinality grow independently.
  Cofinal site sizes prevent a bounded or empty thermodynamic approach;
  eventual positivity excludes Lean's totalized logarithm on negative factors.
  The source remainder atom implies rectangular error bounds, and every
  cofinal path inherits the same limit.
- `EquationTwentyFourLimitIdentificationAt` binds the recorded remainder
  value to that same actual limit. Its zero value is derived by uniqueness,
  not supplied by the identification calculation. The contour evaluation and
  stationary-phase estimate remain explicit mathematical inputs at the
  selected coupling; no uniform-temperature estimate is claimed.
- Independent diagnostic families distinguish joint vanishing from exact
  finite vanishing, agreeing iterated limits, and one diagonal limit.
  `R=exp(nu+N)` grows while its normalized logarithm vanishes. The positive
  ridge family `R=exp(nu N 1_{N=2nu})` has both iterated limits and its diagonal
  limit zero, but has normalized value one on `N=2nu`. These are tests of the
  inference, not claimed microscopic spin-model fluctuation factors.
- The independent downstream client constructs its own odd site sizes
  `N=2k+1` and factor `exp(3nu+2N)`. Seven theorems check a nonzero finite
  remainder, its actual joint limit, cofinal-domain nontriviality, rectangular
  thresholds, path transport, and uniqueness. Four public API uses are
  checked from elaborated dependencies, excluding production countermodels.
- `EquationTwentyFourFreeEnergyFormulaAt` retains the displayed beta,
  limiting-free-energy, logarithmic `2K`, stationary, and normalized-log
  remainder terms as a real-valued relation. The established limit projects
  the full accounting, and
  `equation_twenty_four_accounting_reduces_to_stationary_term` uses the
  separately retained vanishing remainder rather than erasing it by name.
- A countermodel blocks a named noncritical convergence result from supplying
  equation-(24) accounting without the retained source formula. The witness
  retains spin dimension three, site count two, distinct temperatures,
  reduced coupling `1/2`, inverse temperature one, a nonzero finite-spin
  correction, zero convergence/remainder residuals, and the failed
  stationary accounting.
- The linear-chain route retains equation (28)'s positive spin dimension,
  reduced coupling, inverse temperature, Gamma value, modified-Bessel value,
  and printed logarithmic formula, then equation (29)'s limiting
  square-root/log formula explicitly identified with the selected spherical
  free energy. Its countermodel retains a one-dimensional,
  spin-dimension-two witness with nonzero two- and three-dimensional
  residuals.
- The ten-term countermodel retains both thermodynamic series through order
  ten and explicit unequal free-energy/susceptibility coefficients at order
  eleven.
- The critical controls use actual thermodynamic functions, not assigned
  residuals or indices. For `a_n=1/(n+1)` and `t=T-1>0`,
  `F_a(T)=-(4/3)a t^(3/2)-(16/21)t^(7/4)` has positive specific heat
  `C_a=T(a t^(-1/2)+t^(-1/4))`. The family converges uniformly on `[1,2]`
  and agrees at `T=1`, yet the actual logarithmic-slope index is `1/2` for
  every finite `n` and `1/4` for the limiting potential. At the shrinking
  crossover `t=a_n^4`, the actual diagnostic tends to `3/8`.
- A second positive-specific-heat control,
  `F_n(T)=-T^2-cos((n+1)(T-2))/(n+1)^2`, has uniformly convergent free energy
  and first derivative. At `T=2`, its specific heat is always `2`, whereas
  the limiting potential `-T^2` has specific heat `4`. Thus derivative
  transport is an additional condition even away from a singular point.
  These are constructed potential controls, not the microscopic spin models;
  neither their exponents nor their nonagreement is asserted for Stanley's
  model. The former scalar-only critical readout is archived under
  `deprecated/paper-controls/` and no longer certifies physics fidelity.
- The main result realizes nonvacuous asymptotic organization and supplies an
  explicit paper-local assembly bridge before establishing the spherical
  free-energy limit.
- No finite spin model is declared exactly equivalent to the spherical model
  merely because the selected limit converges.
- The ten-term and one-dimensional checks remain support with their original
  scope.
- The `m`-spherical continuation retains author-expectation status.
- The critical-index appendix retains open order-of-limits obligations and
  asserts neither equality nor discontinuity.
- Exact route-graph, independent-contract, result-premise, and transitive
  predecessor audits preserve the noncritical/critical boundary.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
- All source, policy, build, formal-logic, and axiom audits pass.
