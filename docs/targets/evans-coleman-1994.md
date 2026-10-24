# Evans-Coleman 1994 Target

## Primary Source

Charles R. Evans and Jason S. Coleman, *Observation of Critical Phenomena and
Self-Similarity in the Gravitational Collapse of Radiation Fluid*, Physical
Review Letters 72 (1994), 1782-1785; `gr-qc/9402041v1`.

The archived original PDF and author source are:

- `references/paradigm/spacetime/evans-coleman-1994/evans-coleman-1994-v1.pdf`
- `references/paradigm/spacetime/evans-coleman-1994/evans-coleman-1994-v1-source.tar.gz`
- `references/paradigm/spacetime/evans-coleman-1994/source-v1/9402041.tex`

## Formal Scope

`PhysicsLogic/Papers/EvansColeman1994.lean` captures:

1. spherical perfect radiation fluid with `p = (gamma - 1) rho`,
   `gamma = 4/3`, and the derived radiation specialization `p = rho / 3`;
2. initially static Gaussian density data
   `rho_eta(r) = (1/2) pi^(-3/2) r0^(-2) eta exp(-r^2/r0^2)`,
   together with `M(eta) = eta r0 / 2` and `eta = 2 M(eta) / r0`;
3. the numerical threshold separating dispersal and black-hole formation;
4. the approximate fitted black-hole mass law
   `M_BH ~= K (eta - eta_c)^beta`, positive coefficient and exponent, and
   the separate numerical approximation `beta ~= 0.36`;
5. the independent continuously self-similar ansatz, ODE reduction,
   regularity conditions, and selected similarity index;
6. the explicit failure of asymptotic flatness and resulting restriction to
   a local critical-region representation;
7. approach of near-critical evolutions to that solution, exact-critical
   retention, and eventual departure of noncritical evolutions;
8. actual curvature and lapse limits from explicit asymptotic calculations,
   a separately exposed index-calibration obligation, qualified nakedness,
   and a chosen-measure nullity claim retained only under the author's expectation;
9. cross-model exponent agreement interpreted as a deep gravitational
   property but not a mathematically proved universal exponent;
10. exact realization and grounding of the shared critical-collapse route.

## Shared Framework

Evans-Coleman 1994 and Choptuik 1993 independently realize
`Framework/CriticalCollapseScaling`. `CriticalThresholdMassCurve` now derives
an actual one-sided mass limit from a positive exponent and one common
near-threshold relative-error bound. `CriticalCollapseMassFamily` separately
identifies that curve with positive-mass evolutions and ideal horizons.
Its `NonvacuousThresholdMassScalingAt` result contains the derived zero limit,
arbitrarily small physical masses, and absence of a positive mass floor. Both
primary adapters consume this result in their qualified conclusions.
Fluid equations, similarity ansatz, regularity,
critical-attractor language, and singularity interpretation remain local.

The shared established result is output-led: it retains exact selected
semantics, the actual threshold setup, and the six realized physical outputs.
Its threshold-outcome calculation, mass-scaling calculation, and limiting
bridge are reconstructed only for route-valued claims. Typed
countermodels show that threshold outcomes do not imply the fitted law, the
positive law does not itself imply the paper's limiting interpretation, and
completed outputs do not reconstruct an absent setup. Technical completion
and theory/model/world grounding are independent in both directions, and all
nine selected indices plus twelve relation families are mutation-audited. The
paper route additionally derives the direct
`NonvacuousCriticalCollapseScalingAt` proposition, which retains an actual
threshold setup and every completed output at one selected model. A
route-shaped finite witness makes all nine data and twelve relations directly
active in that physical proposition. Theory/model/world grounding requires
the paper's threshold setup but none of the three calculations, route
applicability, or terminal result.

The source-sensitive projection uses the distinct
`radiationFluidThresholdSearchAndMassFit` token. Its realization requires the
raw radiation-fluid threshold setup, outcome calculation, mass calculation,
and limit bridge. The independently constructed regular self-similar ODE
solution is deliberately absent from this token and remains paper-local. A
false-derivation countermodel retains every shared output and the complete
technical route but has no source-sensitive explanation.

## Numerical Evidence And Continuum Extrapolation

The original author TeX and Fig. 3 report a fitted critical strength
`1.018828234`, coefficient `3.27`, exponent `0.36`, minimum mass fraction
approximately `0.001`, two mass decades, and grid spacings `0.0033` and
`0.001`. They do not supply exact zero grid residuals, certified numerical
error bars, or a measured failure at a selected extrapolated range.
`RadiationThresholdNumericalFitReadout` contains only those report labels and
scope. `SelectedPrintedThresholdNumericalFitAt` uses separately supplied,
nonnegative calibration budgets to compare them with physical parameters.
Neither the intermediate-scale adapter nor the mass route identifies a
rounded reported exponent with the exact physical exponent by default.

`RadiationFluidThresholdFormulaReadout` uses actual absolute-error inequalities,
not arbitrary approximation predicates. The actual curve is anchored to the
selected mass and parameter. `VanishingMassBridge` supplies common relative
control at the physical threshold plus `NearThresholdBlackHoleFamily`; it
contains no supplied zero-limit conclusion. This reconstructed continuum
premise is conjectural and is not inferred from the finite numerical report.
The independently constructed self-similar solution is not a dependency.

The finite polar-slice readout computes `m(r)=r(1-a^(-2))/2`. For finite
`a>1` and positive radius, Lean proves `2m(r)<r`. An explicit estimator budget
relates this enclosed mass to a final black-hole mass; the finite slice is
not identified with an exact apparent horizon. A checked example has `r=1`,
`a=2`, enclosed mass `3/8`, final mass `1/2`, and error `1/8`.

Synthetic diagnostics now carry actual coarse and fine mass functions and a
nonempty finite set of positive gaps. A continuous example fits gaps one and
two exactly but tends to mass four at the threshold. It shows why two finite
grid fits alone cannot supply either an all-scale law or the mass limit.
These functions are not reconstructed historical measurements or solutions
of the Einstein-fluid equations. A separate calibrated-threshold example
satisfies a positive error budget without exact equality to the reported label.

The framework-only external consumer supplies a new nonexact curve and its
own algebraic Schwarzschild mass/horizon readouts. It tests actual shared
deductions without importing either paper or production counterexamples;
it is not held-out-paper validation or a Cauchy-evolution existence result.

## Value-Level Local-Scope And Interpretation Countermodels

`ReducedRadiationCriticalScopeReadout` retains actual profile and evolution fields,
a comparison time, and independent radiation-fluid, scalar-field, and
matter-family exponents. Local correspondence, finite comparisons and critical
continuation now use actual evolution fields, not assigned similarity residuals.

The countermodel has `a_evolution(t,r)=16/15+t^2` and the calibrated kinematic
profile's other three fields. All four rescaled fields converge to that same
profile at every fixed positive similarity coordinate. At `t=-1` its radial
metric tends to `31/15`, not one, as radius tends to infinity. The local limit
therefore does not imply the necessary flat radial tail or exact equality of
the evolving metric with the profile. This is not an Einstein-fluid solution.

The singularity proxies have been removed in favor of actual function limits
and a separate chosen-measure expectation. The remaining reduced readout's
fitted radiation and scalar exponents are `9 / 25` and
`37 / 100`, respectively, and agree within tolerance `1 / 50`; a separate
matter-family counterexample prevents their finite numerical agreement from
becoming a universal exponent theorem. The readout stores physical values
and functions, not proof-carrying fields or an enum-to-`Prop` scope table.

## Actual Similarity Construction

The source-valued radiation geometry retains `c_s^2=1/3`,
`xi=r/[C(-t)^n]`, `rho=Omega(xi)/(4*pi*r^2)`,
`alpha=n*r*N(xi)/t`, and separate metric/matter homothety equations.
Center regularity, similarity-boundary regularity, and acoustic sonic-point
regularity at `xi=1` are independent conditions selecting a numerically
reported `n ~= 1.1485`.
This reported similarity index is not the fitted black-hole mass exponent
`beta=0.36`.

The reported nonflat asymptotics are `a(infinity) ~= 1.07`,
`m(r)/r ~= 0.0596`, and `Omega(infinity) ~= 0.00956`; these rounded values
must not be imposed as simultaneous exact geometric identities.
The numerical fit retains
`eta_c=1.018828234`, `K=3.27`, `beta=0.36`, independent grids `0.0033`
and `0.001`, minimum observed mass fraction `0.001`, and only a two-decade
observed mass range. No all-scale law follows from that finite sample.

For a nonzero threshold gap the departure scale is reported as
`r_1 ~= K|eta-eta_c|^beta`. Significant scale separation and finite profile
agreement must be distinguished from exact critical persistence.

The main route now uses `Construction.lean`: actual C1 profile ODEs,
the explicit analytic PDE-ODE correspondence, all three regularity conditions,
and actual exterior limits. Its setup retains positive parameters and the
selected-index binding, but no solved profile or reported value. The checked
construction theorem derives the selected profile's radiation PDEs, and the
admissibility theorem exhibits that same profile as a regular boundary-value
solution. Neither theorem claims uniqueness or proves existence without the
supplied calculation.

`GeometryEstimates` compares the actual index and exterior limits with the
reported values using four explicit nonnegative budgets. The exterior mass
ratio is `(1-a_inf^(-2))/2`, not an independently assigned decimal. Metric
and index calibration margins exclude unity. Nonflatness is derived from the
actual metric tail and its necessary asymptotically-flat limit, not supplied
as an independent raw premise. Local density is the selected `Omega(xi)`
divided by `4*pi*r^2`; metric and stress homothety follow from the actual
ansatz, without scalar residuals.

The kinematic profile `n=23/20`, `C=3`, `a=16/15`, `U^r=0`,
`Omega=239/25000`, `N=-1` has consistent nonzero report budgets and exact
metric-derived mass ratio `31/512`, but fails the radial Einstein constraint.
Thus calibration does not certify dynamics. This model is not the original
numerical solution. The four reduced ODEs are a reconstruction of the printed
PDEs; analytic equivalence, boundary-value existence, and numerical budgets
remain explicit inputs, not newly proved facts about the original solution.
The intermediate route now imports and uses actual field comparisons from
`Intermediate.lean`. Full paper fidelity is still not claimed.

## Actual Field Regularity

The local-asymptotic relevance of the constructed solution is an author
expectation: the paragraph following the exterior asymptotics says it is
anticipated to describe the central region. Non-asymptotic flatness does not
establish correspondence with the collapse evolution. The formal source step
and independent epistemic ledger retain that status.

`SelectedLocalCriticalAsymptoticsAt` now means `PointwisePersistence` of the
selected family's actual critical-strength evolution toward the very same
`selectedSimilarityProfile` used in construction. There is no freely assignable
local-representation relation. The checked consequence gives each component of
`(a,U^r,4*pi*r^2*rho,t*alpha/(n*r))` approaching its profile value along
`(t,r)=(-tau,C*tau^n*xi)`, for every fixed `xi>0` as `tau` tends to zero from
above, and proves that these paths approach the physical critical point.
Here `tau=-t` is remaining coordinate time, not central proper time.
Common polar coordinates, common time normalization, and fixed-coordinate
pointwise convergence are explicit reconstruction conventions. No uniform
convergence, convergence of derivatives, or convergence along all paths is
inferred. The separate only-critical expectation uses exactly this same limit;
it additionally restricts which nearby strengths can have it.

`finite_numerical_comparison_establishes_transient_similarity` uses only the
actual finite-comparison calculation. It does not require the local-scope
expectation or a solved-profile certificate. Its result retains the physical
data bindings, approximate departure fit, nonzero actual parameter gap, and
ordered finite field witnesses. The complete paper result separately retains
the expected local representation. Exact sampled metric agreement with the
positive-radiation `homotheticNonSolution` still fails the actual radial
Einstein constraint, so numerical comparison cannot certify the profile's
dynamics.

`Regularity.lean` reconstructs the Cartesian spatial metric as
`g_ij=delta_ij+(a^2-1)*x_i*x_j/r^2` and fluid velocity as
`U^i=U^r*x_i/r`, with `r=sqrt(sum_i x_i^2)`. For every `t<0`, center
regularity requires a C2 metric/lapse and C1 density/velocity extension
matching those actual fields in a physical neighborhood of `(t,0)`.
The center lapse is positive, the spatial metric is Euclidean, and the
fluid spatial velocity vanishes there. No uniform bound as `t` approaches
zero is assumed.

At every positive radius, similarity-boundary regularity instead requires
C2 metric/lapse and C1 fluid extensions through `t=0`, matched on the
precritical side. Positive metric and lapse exclude a degenerate boundary.
The point `(t,r)=(0,0)` is not part of this condition. The C2/C1 choice is an
explicit reconstruction convention, not a smoothness theorem in the Letter.

At `xi=1`, sonic regularity requires physical profile parameters, positive
radial metric and density, negative `N`, smooth profiles, and the actual
acoustic-alignment equation. Smoothness alone does not make the point sonic;
the fluid principal-symbol identification is now derived from the actual
constitutive flux functions. Neither condition supplies a solution of the
Einstein-fluid equations.

`AcousticCharacteristics` differentiates the same energy, volume, momentum,
and pressure expressions used in `EnergyEquationAt` and `MomentumEquationAt`.
With frozen metric coefficients, fluid variables `(rho,U)`, `U=a*U^r`,
`W=sqrt(1+U^2)`, and `h=4*rho/3`, the derivative matrices are
`A=[[a*W,a*h*U/W],[4*a^2*W*U/3,a^2*h*(W+U^2/W)]]` and
`B=[[alpha*U,alpha*h],[alpha*a*(4*U^2/3+1/3),2*alpha*a*h*U]]`.
The pressure times volume-derivative term and separate pressure gradient
are essential. The principal symbol is `P(s)=B-s*A`, not an assigned
characteristic polynomial. Its determinant is
`a*h*((a*s*W-alpha*U)^2-(alpha*W-a*s*U)^2/3)`.

For positive lapse, radial metric, and density, its only roots are
`s_minus=alpha*(U-c_s*W)/(a*(W-c_s*U))` and
`s_plus=alpha*(U+c_s*W)/(a*(W+c_s*U))`, with `c_s=sqrt(1/3)`.
Lean derives `-alpha/a<s_minus<s_plus<alpha/a` and equivalence of determinant
zero with a nonzero density/velocity principal amplitude. The selected
`xi=1` condition identifies `n*r/t` specifically with `s_minus`, on an
inhabited physical surface. A separate main claim retains this consequence
from construction setup and calculation alone, without inheriting the
local critical-attractor expectation or curvature/redshift assumptions.
This is a checked reconstruction of the fluid block, not a printed
Jacobian calculation, the full gauge-coupled Einstein principal symbol,
a global wave solution, smooth sonic crossing, or an eigenvalue proof.

Three controls distinguish an outgoing characteristic from the incoming
branch, proper sound speed from coordinate characteristic speed, and a
vacuum-degenerate determinant from an acoustic speed. At the physical rest
state `(alpha,a,rho,U)=(3,2,5,0)`, `det P(c_s)=-200/9`. At
`(1,1,0,0)`, every speed has zero determinant, including zero, which is
neither acoustic root. These are local fluid-state diagnostics, not critical
spacetimes. An independent moving state `(4,3,6,3/4)` has
`A=[[15/4,72/5],[45/4,612/5]]`, `B=[[3,32],[13,144]]`, and
`det P(s)=297*s^2-360*s+16`. Both coordinate modes move outward while
remaining inside the light cone: incoming/outgoing labels refer to the
fluid frame. Their nonzero principal amplitudes are kernel checked.

The main construction result and complete-paper conclusion retain all three
conditions for the same selected profile. The former scalar regularity
residual fields and three freely assignable regularity relations are removed.
A kinematic model has `a=1`, `U^r=0`, `Omega=xi^2`, `N=-1/xi`, and `n=C=1`.
Its lapse is one and its density is `1/(4*pi*t^2)`. It is regular at each
negative-time center, but has divergent density at the positive-radius
`t=0` boundary and fails the radial Einstein constraint. Another kinematic
profile with `Omega=1` is regular at every positive-radius boundary.
A smooth acoustic-sonic profile with index two lies outside a `1/1000`
budget about the reported index. These are consistency/countermodels,
not original numerical data or claimed field-equation solutions.

## Intermediate Fields And Continuation

The infrastructure reconstructs `(a,U^r,4*pi*r^2*rho,t*alpha/(n*r))` from
actual fields and compares declared observed components against
`(a(xi),U^r(xi),Omega(xi),N(xi))`. Figure 4 actually plots only the radial
metric, so the main numerical contract selects `{radialMetric}`. It does not
infer the three unplotted fields. The caption of Figure 1 uses the local
velocity `V`, not coordinate `U^r`; the full vector here uses the author's
similarity-ansatz variables, not four certified numerical curves.
Observed discrepancies have nonnegative budgets at a nonempty set of
physical samples; the Letter does not certify these error budgets.
The fit is `|r1-K*gap^beta| <= delta1`, with positive
gap, coefficient, exponent, and departure scale; `delta1` is not forced to zero.
Bindings use actual parameters, not equality to the printed rounded labels.
A chosen `0<epsilon<1` must give `r1/epsilon < epsilon*r0`, and sample radii
lie between those separated bounds. A later physical field mismatch occurs
after every sample time at radius `r1`, the same actual departure scale used
by the approximate fit. This identifies a selected departure event, not the
first breakdown time or an exact horizon. An unrelated exterior mismatch is
insufficient: a countermodel agrees at all samples, differs only beyond
`r0=100`, and never differs at `r1=1/100`.
The checked result retains all finite comparisons
and constructs ordered early/late witnesses, not a permanently divergent limit.

`PointwisePersistence` states convergence of all four dimensionless fields
at every fixed `xi>0`, along `(t,r)=(-tau,C*tau^n*xi)` as `tau -> 0+`.
The rays themselves are proved to approach the critical point. No uniform
convergence topology or rate over `xi` is silently added.
The separate continuation expectation requires persistence at the actual
critical strength and says that only this strength persists in a nonempty
positive-parameter neighborhood `|eta-eta_c|<Delta`, `0<Delta<eta_c`.
Its radius and limit claims are not certified by the finite numerical plot.
Noncritical nonpersistence is derived only after this author expectation is
supplied. Its source ancestry is separate from the finite-comparison result.

Two smooth metric perturbations, `f(t)=(t+1)^2*(t+2)^2` and `t^2*f(t)`,
vanish at the same two sample times and are nonzero at a later sample.
The first tends to four and obstructs persistence; the second tends to zero
and permits return to the profile. Another example keeps the sampled metric
fixed while doubling the density, so metric agreement does not establish
fluid agreement. A separate parameterized field family
realizes the only-critical expectation, so that expectation is not vacuous.
These are field-consistency countermodels, not Einstein-fluid solutions or
reconstructed historical simulation data.

## Curvature, Lapse, Redshift, And Measure

The main singularity route now binds its central density and lapse to radial
limits of the same selected profile at each negative coordinate time.
`SingularityFields.CentralClock.IsProperFor` requires local inverse clocks
approaching zero from above and `d tau/ds=alpha_c(s)>0`, where `s=-t`
is remaining coordinate time and `tau` is remaining proper time.
The explicit calculation inputs `tau(s)/s^n -> A_T>0` and
`s^(2*n)*rho_c(s) -> A_rho>0`, together with the actual inverse-clock density
binding, imply `tau^2*rho_readout(tau) -> A_T^2*A_rho`. The proper-time
scaling is derived, not silently obtained by relabelling the coordinate.

The separate supplied `R_munu R^munu=(256/3)*pi^2*rho^2` identity now concerns
the actual metric curvature. `Curvature.metricJet` differentiates the full
Cartesian metric functions, and the shared real-coefficient geometry backend
constructs Ricci and raises both indices with the inverse metric. Interior
C2 regularity and jet coherence remain explicit geometric conditions.
The central curvature readout must equal the radial limit evaluated at
the inverse proper clock. Uniqueness of that limit transports the pointwise
identity to the readout; density scaling then gives divergence. The radiation
identity is not proved from the Einstein-fluid PDEs here.
The boundary lapse is now the actual `t->0-` limit at every
fixed positive radius; neither `r=0` nor `t=0` is substituted directly
into a singular polar expression. The result retains all seven field/clock/geometry
bindings in `SelectedSingularityFieldBindingsAt`.
The imported `alpha ~ A r^(1-1/n)` asymptotics have a free positive
amplitude. An explicit calibration margin keeps the actual index above one,
so the actual lapse tends to zero. The paper's approximate index is not
silently made exact, and the missing certified calibration bound is marked
as an open obligation in the source graph.

The four calculation/calibration/result steps do not depend on nakedness or
measure-zero expectations. The measure claim is a proposition about a real
critical-data set and a selected mathematical measure, introduced separately
with author-expectation status. The Letter does not choose that measure.
A single critical parameter is Lebesgue-null but has unit Dirac measure;
fine tuning therefore cannot establish measure-independent nullity.
Another countermodel obeys the radiation curvature identity with positive
bounded curvature but has no divergent limit. A vanishing lapse can have
normalization two rather than one. These are diagnostics of the logical
inputs, not asserted solutions of the Einstein-fluid equations.

Three additional boundaries separate proper clocks from coordinate clocks,
density scaling from same-field identification, and lapse scaling from
actual boundary matching. The profile `n=2,C=1,a=1,U^r=0,Omega=xi^2,N=-1/xi`
has central lapse `2s` and density `1/(4*pi*s^4)`. The proper clock is
`tau=s^2`; the identity clock fails its derivative law. A doubled density
readout has its own inverse-square limit but cannot equal this trace in
proper time. A different profile's boundary lapse is one, while the readout
`2*r^(3/23)` equals two at `r=1`. These tests do not assert Einstein-fluid
dynamics or the radiation Ricci identity.

The source interprets vanishing lapse as infinite redshift. The observer
comparison now uses the polar metric and normalized coordinate-stationary
observers `u=(1/alpha,0)`. Outgoing radial photon endpoints have
`k=(E/alpha^2,E/(alpha*a))`; Lean checks `g(u,u)=-1`, `g(k,k)=0`, future
orientation, `E=-k_t`, and the measured frequency `nu=-g(u,k)=E/alpha`.
There is no assumed conservation of `E` in the time-dependent spacetime.

`PhotonPropagation` now supplies actual continued lapse/radial-metric
functions and photon position and coordinate-energy histories. On the affine
segment `0 <= lambda <= 1`, position derivatives equal the outgoing null
tangent. Both covector equations
`dp_mu/dlambda=(1/2)*partial_mu(g_ab)*k^a*k^b`, for `mu=t,r`, use derivatives
of these metric functions; `p_t=-E` and `p_r=a^2*k^r`. Positive lapse,
radial metric, radius and energy, plus C2 metric regularity, are required
along the entire segment. A null curve with a non-affine tangent does not
satisfy this photon-momentum transport condition.

The continued metric agrees with the selected profile for `t<0,r>0`.
Emission occurs at `(0,r)` and reception at one fixed positive areal radius.
Lean derives `t_reception>0`: the precritical profile alone cannot cover
the signal trajectory. Continuity and the selected boundary-lapse limit
derive emission matching. Endpoint data are computed from the trajectory;
they are no longer independent fields in `CriticalObserverFrequencyReadout`.
The main result retains the continued-profile match, actual propagation,
and future reception. Existence of the required critical continuation and
photon family is still an explicit obligation, not a result of the Letter.

The actual ratio factors as
`nu_rec/nu_emit = alpha_emit * [(E_rec/E_emit)/alpha_rec]`.
The emitting lapse is explicitly matched to the selected solution. A finite
positive limit for the bracketed transport factor is a sufficient additional
open obligation. Under it, Lean derives `nu_rec/nu_emit -> 0` and
`z=nu_emit/nu_rec-1 -> +infinity`. Neither curvature divergence nor nakedness
is a premise of this deduction. The Letter does not establish the transport
condition. Endpoint nullness is not a proof of null-geodesic propagation
between endpoints; the new route therefore requires the actual propagation
equations separately. Stationarity along the trajectory suffices to derive
coordinate-energy conservation, but is not assumed in the general route.

An inhabited endpoint model uses nonunit receiving lapse `3` and energy
transfer `4/2`, giving transport amplitude `2/3`. Countermodels show that
unbounded coordinate-energy gain can cancel lapse suppression, and that even
equal coordinate photon energies do not suffice if the receiving lapse also
vanishes. These are kinematic consistency tests, not Einstein-fluid solutions.

The standard independent consumer constructs a different continued metric
`alpha=3,a=2` and a family reaching `R=2`, with
`q(lambda)=((2/3)*(2-r)*lambda,r+(2-r)*lambda)` and `E=6*(2-r)`.
It proves both covector equations and obtains the actual endpoint matching,
future reception, and transfer amplitude `1/3` through the public API.
A second consumer uses `alpha=t+1,a=1` on the regular patch `t>-1`,
`q(lambda)=(sqrt(1+2*lambda)-1,1+lambda)`, and `E=sqrt(1+2*lambda)`.
It satisfies actual affine transport for `0<=lambda<=1`, but coordinate
energy increases from `1` to `sqrt(3)` while measured frequency stays `1`.
This rejects an implicit stationarity or coordinate-energy conservation
requirement. Square-root derivative arguments use a neighborhood inside
the regular patch, not an invalid identity on all real parameters.
These independent models are not the critical radiation-fluid spacetime.

Two metric-level controls use a regular flat geometry with the separately
assigned density `1/(4*pi*t^2)`. The actual curvature is zero. A fictitious
readout `16/(3*tau^4)` has the correct density and the abstract radiation
formula and diverges, but cannot satisfy the geometric binding. Radiation
pressure alone likewise cannot establish the geometric identity. These are
kinematic diagnostics, not radiation-fluid field solutions.

The updated independent certificate has **forty-six inhabited
Evans-Coleman boundaries**. Its regularity and intermediate entries still
include source-scoped conditional claims. Actual central-density, clock,
boundary-lapse, profile-index, geometric-curvature, and photon-propagation
bindings are retained. The radiation-curvature calculation, critical
continuation and photon-family existence, and asymptotic transfer bound
remain explicit inputs. Three new controls reject non-affine null momentum,
propagation in a different selected metric, and precritical-only reception.

## Logical Cautions

- a local self-similar critical region is not a global asymptotically flat
  collapse spacetime;
- near-critical approach is not exact persistent self-similarity;
- a calculated curvature singularity plus a suggestion of nakedness is not a
  proof of a naked singularity;
- agreement of two numerical exponents is not a theorem of universality;
- the numerical and self-similar construction routes are independent before
  their intermediate-asymptotic comparison.

## Acceptance Criteria

- every named route has a checked semantic realization;
- the threshold setup retains a selected
  `RadiationFluidThresholdFormulaReadout` tied to the same supercritical
  strength, critical strength, length scale, black-hole mass, exponent,
  density, pressure, mass, mass curve, and explicit error budgets used by the context;
- `SetupSourceFormulaAt` keeps the radiation equation of state, Gaussian
  density family, mass normalization, and dimensionless-strength relation as
  propositions, while `MassScalingSourceFormulaAt` keeps both source
  approximation signs rather than changing them into equalities;
- `radiation_equation_of_state_specializes_to_one_third_density`,
  `gaussian_density_is_positive_for_positive_strength`, and
  `initial_mass_formula_reconstructs_dimensionless_strength` check
  substantive consequences of the printed formulas;
- `threshold_and_mass_scaling_retain_selected_formula_package` projects the
  attached formula package from the actual threshold setup and mass
  calculation, while
  `named_critical_scaling_does_not_supply_printed_radiation_fluid_formulas`
  retains the radiation equation of state, exact Gaussian density and mass
  normalization, dimensionless strength, positive supercritical domain, and
  zero-budget exponent estimate while blocking a false mass-fit
  replacement;
- raw numerical, regularity, local-scope, and intermediate
  calculations remain premise-free source contracts rather than pretending to
  derive themselves from prior route outputs;
- finite intermediate evidence uses actual fields, nonempty sample sets,
  separated scales, nonzero parameter gaps, and an approximate departure fit;
- the Figure 4 contract selects only the plotted radial metric; unobserved
  fluid agreement is not inferred from it;
- precise-critical convergence and only-critical necessity remain a separate
  author expectation, and eventual nonpersistence explicitly depends on it;
- finite later departure is not strengthened into permanent nonconvergence;
- every nonempty result step reconstructs its exact declared semantic inputs
  from checked `ClaimsHold` premises, while route certificates establish
  predecessor availability only;
- the complete-result step reopens the checked threshold setup and mass-fit
  calculation when retaining the paper-local formula package; it does not
  pretend that the narrower shared critical-scaling endpoint still contains
  those source-specific formulas;
- the local/global scope distinction occurs in Lean propositions and theorem
  dependencies, not only in prose;
- all calculations remain explicit theorem hypotheses;
- singularity and exponent interpretations preserve their nonproof status;
- exact shared-model retention and complete shared-claim transfer are checked;
- all three shared calculation stages are separately reconstructed by the
  established result;
- the radiation-fluid threshold route derives the direct nonvacuous shared
  critical-collapse proposition and the actual nonvacuous mass-family result;
- the finite fit report contains no synthetic residual or out-of-range-failure
  premise, and physical parameter identification uses explicit calibration;
- continuum control is quantified at the actual threshold and does not
  silently substitute the rounded printed label;
- finite polar-slice estimation is separate from ideal horizon realization;
- typed countermodels block output-to-setup reconstruction, grounding without
  setup, and both directions of technical-result/physical-grounding inference;
- all nine indices and twelve relation families are directly
  mutation-sensitive for the nonvacuous route;
- the radiation-fluid numerical token is realized directly from the four raw
  shared-route premises without consuming the self-similar construction;
- the exact Gaussian normalization, `G=c=1` convention, and approximate
  critical-mass fit remain Evans-Coleman-local and are not promoted into
  `Framework/CriticalCollapseScaling`;
- all source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the radiation-fluid field equations or numerical code;
- proving existence or uniqueness of the regular self-similar solution;
- establishing global asymptotic flatness, nakedness, or cosmic-censorship
  violation;
- proving a matter-independent critical exponent.
