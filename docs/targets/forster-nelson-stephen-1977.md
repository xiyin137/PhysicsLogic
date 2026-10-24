# Forster-Nelson-Stephen 1977 Target

## Primary source

Dieter Forster, David R. Nelson, and Michael J. Stephen,
*Large-Distance and Long-Time Properties of a Randomly Stirred Fluid*,
Physical Review A 16 (1977), 732-749.

The archived original publisher PDF is:

`references/paradigm/limits/forster-nelson-stephen-1977/forster-nelson-stephen-1977.pdf`

## Formal scope

`PhysicsLogic/Papers/ForsterNelsonStephen1977.lean` must capture:

1. The target is jointly infrared, long-distance, and long-time behavior of
   randomly forced incompressible Navier-Stokes models with a cutoff.
   Journal p. 736 equation (3.5) remains an actual value-level transverse
   Fourier projector `P_ij(k) = delta_ij - k_i k_j / |k|^2` at a nonzero
   wave vector; a positive-amplitude velocity correlation is proved both
   transverse and nonzero.
2. A dynamic RG step eliminates a momentum shell, averages the eliminated
   force, rescales space, time, velocity, and force, and compares the reduced
   velocity correlation with the original one. The selected scalar component
   of p. 737 equation (3.9) remains a literal value-level proposition:
   `G_ij(k, omega; lambda_0) = exp(alpha(l))
   G_ij(exp(l) k, exp(alpha(l)) omega; lambda(l))`.
3. Model A has conventional hydrodynamic scaling above two dimensions,
   logarithmic corrections at two dimensions, a stable nontrivial fixed point
   below two dimensions, and derived long-time-tail corrections.
4. Model B, whose forcing is nonzero at zero wave number, has a distinct
   four-dimensional threshold and hydrodynamic breakdown below four
   dimensions.
5. Finite-band model C is distinct from model A and flows into model A's
   infrared class after the forcing pulse is integrated out. Their selected
   agreement is restricted to the infrared sector and does not by itself
   quantify over every forcing model.
6. The proposed extension from Model C to every force autocorrelation cut off
   above and below is an author expectation, not a result derived by the
   selected shell-elimination route.
7. Galilean invariance and the Ward identity support the model A all-order
   exponent statement.
8. The paper does not establish the analogous model B result to all orders,
   does not exclude every other finite-coupling fixed point, and does not use
   infrared weak coupling to control ultraviolet turbulence.

## Original source-valued witnesses

The `StatisticalModeProjection` refinement computes actual low-mode laws on
a dimension-general regulated Fourier-field space. This space explicitly
imposes `sum_j k_j v_j = 0`, Fourier reality under `(k,omega) -> (-k,-omega)`,
and an ultraviolet cutoff. Restriction to `0 < |k| < Lambda exp(-ell)`
preserves its selected real pair readout and, with integrability, its mean.
The normalized field law and the interpretation of these regularized
readouts in terms of distribution-valued source spectra remain explicit
inputs or representation obligations. The refinement does not construct
Navier-Stokes solutions or derive equation (3.9).

Original journal pp. 736-737 distinguish elimination from rescaling and
explicitly discuss generated higher powers of velocity and gradients.
Neglect of these couplings is qualified by irrelevance and approximation
order, including Model A above two dimensions and first order in `2-d`
below two dimensions. Exact projection alone must not be read as exact
closure within the original Navier-Stokes form.

The positive equation-(3.5) witness selects `k=(3,4,0)`, `|k|^2=25`,
spectral amplitude `25`, `P_12=-12/25`, and `C_12=-12`. A separate
equation-(3.9) witness has shell parameter `l=1`, time exponent
`alpha(l)=2`, bare coupling `1`, running coupling `2`, nonzero selected
correlation `exp(2)`, and genuinely different rescalings `exp(1)` and
`exp(2)`.

The forcing witness has `D_0=2`, lower cutoff `1`, upper cutoff `4`,
selected infrared wave number `1/2`, and pulse wave number `2`. It keeps
`D_A(k)=2k^2`, `D_B(k)=2`, and
`D_C(k)=2` exactly when `1<|k|<4`. Consequently
`D_A(0)=D_C(0)=0`, `D_B(0)=2`, `D_C(2)=2`, and the generated infrared
force is `1/2`; the shell-elimination depth is `log(4)`. The separate
fluctuation-dissipation normalization is `D_0=nu k_B T/rho`.

At physical dimension `d=3`, Model A is above its critical dimension `2`
and has `z_A=2`, while Model B is below its critical dimension `4` and has
`z_B=2-(4-d)/3=5/3`. Its established perturbative order remains strictly
below the all-orders target even though Model A has higher-order Ward
protection. The certified A/B/C conclusions retain these actual readouts.

Thirty-nine inhabited Forster-Nelson-Stephen fluid boundaries distinguish the
projector, its spectral amplitude and cross correlation, distinct RG
rescalings and running couplings, zero-mode and finite-band forcing, both
cutoffs, generated infrared noise, shell-elimination depth,
fluctuation-dissipation normalization, both critical dimensions and
exponents, Model A versus Model B proof scope, infrared versus ultraviolet
control, and the selected Model C calculation versus the broader
finite-band-universality expectation.

## Force Response And Leading-Log Scope

The selected response coefficient is an actual derivative with respect to
force amplitude. Equations (3.14)-(3.16) require both `v_old=zeta*v_new`
and `f_old=exp(-alpha)*zeta*f_new`; the target amplitude is therefore
`exp(alpha)/zeta` times the original. Their derivative consequence, followed
by the separate Model-A relation `G=(D0/nu0)(G_R+conj(G_R))`, gives (3.9) on
the existing inhabited infrared domain and at the updated coupling.

The bare kernel `exp(-nu0*k^2*t)` is integrated only over positive delay,
yielding `G_R=1/(-i*omega+nu0*k^2)`. A Gaussian shell with wave factor 2,
time factor 4, and field factor 8 realizes the whole probe route: at
`k=1/8, omega=0`, response is 64 and correlation is 128. A separate
countermodel keeps the same causal response while changing the noise
spectrum; another retains velocity rescaling but rejects the wrong force
map. No interacting dynamics or arbitrary causal reconstruction is inferred.

Equation (4.11) keeps its remainder `r(k)` explicitly. Differentiating
`nu(k)^2 + chi*log(k)/(8*pi)` gives `2*nu(k)*r(k)`. Positivity, continuity up
to the cutoff, `nu(Lambda)=nu0`, and the explicit choice `r=0` determine
(4.12)'s positive square-root branch. This agrees with the existing running
ansatz at cutoff 1 and unit-advection normalization. A supplied bound
`|2*nu*r| <= M` on `[k,Lambda)` yields squared-viscosity error at most
`M*(Lambda-k)`. The source's order symbol does not supply this uniform bound.
A positive-viscosity differential diagnostic retains a nonzero remainder
and rejects the leading truncation.

The shared regular-kernel response contract is independently used by Nakano;
it does not confer the full equilibrium-to-conductivity transport contract
on this fluid paper.

## Shared infrastructure

The paper independently realizes the separate
`Framework/IncompressibleVelocityCorrelation.lean` component with
Kolmogorov 1941. Forster's branch retains its original equation-(3.5)
Fourier projector, strictly positive wave-number square, positive spectral
amplitude, actual transverse velocity-correlation tensor, and independently
supplied infrared source derivation. Lean proves `tr P = 2`, so the tensor
cannot vanish identically. The explicit witness `k = (3, 4, 0)` has
`P_12 = -12/25` and `C_12 = -12`; reversing the projector cross-term sign
is rejected. Kolmogorov instead supplies a local radial equation-(12)
increment derivative in a high-Reynolds regime. Neither branch supplies a
shared inertial exponent, proved cascade, whole-flow isotropy, arbitrary
forcing universality, or infrared control of ultraviolet turbulence.

The paper independently realizes
`Framework/CoarseGrainedScaling.lean` with Kadanoff 1966. Momentum shells,
stochastic forces, recursion equations, fixed points, Ward identities,
dimensional thresholds, and fluid observables remain paper-local. Its
infrared setup and shell calculation jointly realize the shared route
applicability proposition. The output-led established result stores exact
selected semantics and the direct inhabited controlled-sector output; named
projections reconstruct the complete momentum-shell route. The model A
deduction uses the named shared sector-prediction projection. No result is
transferred to another scale, observable sector, forcing model, or
ultraviolet regime.
The theorem `infrared_setup_realizes_selected_scaling_setup` uses the velocity
correlation as a concrete member of the selected infrared sector before the
shell calculation is used. Together with the later calculation, the
established result records
the stored shell-elimination and rescaling outputs, both controls, regime
membership, and reexpressed prediction equivalence in an inhabited sector.
`momentum_shell_source_inputs_realize_structural_scale_matching` realizes
the ordinary route explanation. The typed
`FNSScaleMatchingDerivationObtains` relation reconstructs that route
through `fns_scale_matching_source_derivation_makes_shared_route_applicable`,
and
`momentum_shell_velocity_reexpression_realizes_source_structural_scale_matching`
realizes the stronger source-sensitive explanation without consuming the
completed endpoint or ordinary explanation.
The shell calculation is a model distinct from the dynamic-RG theory and the
selected randomly stirred fluid. Explicit paper-local predicates state theory
use, physical representation, and the infrared interpretation of the selected
regime, selected controlled setup, shell-elimination control, rescaling
control, the momentum-shell scaling bridge, sector-wide velocity-correlation
scaling, the direct nonvacuous result, and the established result.
`InfraredRGSetup` establishes setup-bounded grounding independently of the
shell calculation. These predicates assert
that the selected shell model is sound for the selected fluid; they do not
make shell elimination a literal fluid process.

Section III A's separate shell-elimination and rescaling steps also directly
realize `Paradigm/RenormalizationGroup.ReexpressedScaleMatchingContext`.
Velocity correlations and their values are compared only after the paper's
space, time, velocity, and force rescaling. The adapter therefore proves
reexpressed prediction matching in the selected infrared sector; it does not
claim equality of raw observable symbols at different scales, nor does one
selected-shell result imply matching at every shell.
The paper-local `EquationThreeNineFormulaReadout` separately retains the
printed p. 737 homogeneity law as a quantified real-valued relation on a
nonempty small-wave-number and small-frequency domain. It keeps the
`exp(l)` wave-number rescaling distinct from the `exp(alpha(l))`
frequency rescaling and correlation prefactor, and keeps `lambda_0`
distinct from `lambda(l)`. The selected shell calculation and the
source-map velocity-scaling atom retain this formula alongside, rather than
inside, the shared coarse-grained-scaling result. A finite countermodel shows
that an inhabited bounded small-wave-number/small-frequency domain merely
named velocity scaling does not supply equation (3.9): its selected velocity
component is zero at the bare coupling and one at the running coupling. No
constant proposition or all-domain predicate is used.

The paper also directly exercises
`Paradigm/ReductionAndEmergence.lean`. Its model-C route proves agreement of
two distinct forcing models on the selected infrared behavior. The neutral
adapter deliberately records this as selected cross-realizer agreement, not
as universal agreement over every model in the regime; that stronger claim
requires a separate generalization bridge.

The paper now directly exercises
`Paradigm/ContinuumAndHydrodynamicLimits.lean` as well. Section II C supplies
the selected transverse-momentum mode, its conservation and slow infrared
behavior, and its retention in the coarse description. The calculated Model C
flow supplies the separate coarse-graining relation to Model A. Lean combines
these with the joint long-distance/long-time setup to prove a nonvacuous
hydrodynamic reduction. This theorem does not identify the microscopic models
or promote retained modes to constitutive prediction matching.

The source anchors follow the printed journal pagination: p. 735 contains the
conserved slow-mode discussion, p. 736 contains shell elimination and force
averaging, and p. 737 contains the second rescaling step and equation (3.9).

The same calculated case now directly exercises
`Paradigm/ExplanationModes.lean`. The explanation context has Model A and
Model C as two distinct realizers of the selected Model A infrared
macrodescription. Membership in that selected infrared class is the shared
feature, Model A's established homogeneity result is the behavior being
explained, and the Model C flow plus prediction bridge supplies support for
the second realizer. The neutral definition itself requires multiple
realization, so a robust singleton cannot pass as universality. The adapter's
realizer relation is intentionally restricted to Model A and the calculated
Model C case.

The broader finite-band statement is represented by a separate
`BroadFiniteBandUniversalityExpectation`, using a distinct
`expectedToFlowIntoInfraredClassOf` relation. It is an explicit expectation
output of the source-map route and is not converted into the derived
`BroadFiniteBandUniversalityClaim`.

The source map now keeps every implication-valued calculation or bridge as an
independent proposition-valued source contract. In particular, the shell,
Model A, Model B, Model C, class-bridge, and Ward-identity contracts are not
falsely presented as consequences of the assumptions they later consume. The
broad finite-band expectation is independent of the selected Model C result.
Every nonempty result step reconstructs its exact semantic inputs from a
checked `ClaimsHold` map. The hydrodynamic route consumes only the checked
Model A setup and checked selected Model C universality result through
`model_a_setup_and_model_c_result_realize_hydrodynamic_reduction`; it does not
receive hidden Model C setup, flow calculation, or class-bridge arguments
alongside predecessor certificates.

The calculated Model A/Model C case also directly realizes
`Paradigm/ReductionAndOntologyPositions.lean`. The same restricted
realization relation has an explicit derivation bridge, two distinct
realizers, and robust support for the selected infrared behavior. Lean
therefore derives derivational reduction and autonomous emergence together;
the theorem does not cover the broader finite-band expectation.

## Acceptance criteria

- Model A, model B, model C, hydrodynamic slow-mode reduction, symmetry, and
  scope are separate routes.
- Shell integration and recursion calculations are explicit theorem
  hypotheses.
- Every source-map route has a checked semantic certificate.
- Implication-valued calculations, the infrared-class bridge, and the broad
  finite-band expectation are premise-free source contracts; result steps
  apply them only to checked source-map premises.
- Every nonempty source-map step reconstructs its exact semantic inputs from
  `ClaimsHold`, and the seven-route predecessor graph is audited explicitly.
- The grounded velocity-scaling theorem retains both the complete shell route
  and explicit theory/model and model/world interpretation bridges.
- The selected shell calculation retains
  `EquationThreeNineVelocityCorrelationFormulaAt`, and the source-map
  velocity-scaling output retains both established sector scaling and the
  p. 737 equation-(3.9) formula.
- Equation (3.9) is quantified over the selected nonempty small-`k`,
  small-`omega` domain and retains `exp(l)`,
  `exp(alpha(l))`, `lambda_0`, and `lambda(l)` as distinct
  value-level data; a bounded inhabited-domain velocity-scaling predicate
  cannot certify it.
- The established dynamic-scaling route terminates in a direct
  reexpressed-scale-matching theorem while retaining its selected shell,
  infrared regime, and velocity-correlation sector.
- The dynamic-RG route establishes nonvacuous controlled-sector content with
  velocity correlation as an actual selected observable; it cannot be
  discharged through an empty sector or inactive shell transformation.
- Ordinary route explanation and typed FNS provenance remain separate: the
  source-sensitive explanation exposes its derivation and entails ordinary
  explanation, not conversely.
- The shared model retains all six selected data components and ten map or
  relation families exactly.
- Every shared scaling invocation constructs a context whose selected
  microscopic description is that particular fluid model, together with the
  selected shell, infrared regime, and velocity-correlation sector. A route
  for one forcing model therefore cannot certify another.
- `dynamic_scaling_model_inputs_establish_theory_model_grounding` assumes the
  infrared setup but no shell calculation, scaling bridge, route, direct
  nonvacuous output, or established result.
- `grounded_dynamic_scaling_transfers_every_shared_claim` transfers all nine
  shared claims to the dynamic-RG theory and selected randomly stirred fluid.
- Dimensional, perturbative, and universality qualifications are preserved.
- Model distinctness is a premise and output of the model-C route, and its
  cross-realizer adapter cannot certify class-wide universality.
- The hydrodynamic route depends on both the Model A construction and the
  calculated Model C flow, contains an actual transverse-momentum mode, and
  proves its conservation, slowness, and retention without asserting total
  prediction matching.
- The hydrodynamic coverage theorem receives only predecessor certificates;
  its reduction is rebuilt from the checked Model A setup and selected Model C
  result rather than injected through extra raw arguments.
- The selected universality-explanation theorem depends on the established
  Model A behavior, Model C's calculated flow, and the explicit prediction
  bridge, and requires two distinct realizers.
- The reduction/emergence theorem exposes both imported predicates in its
  signature and is restricted to the same calculated two-model relation.
- The broad finite-band extension retains `authorExpectation` provenance and
  never supplies a derived flow or class-wide explanation theorem.
- All source, policy, build, formal-logic, and axiom audits pass.

## Iteration and Running State

The two-shell theorem uses the same velocity-correlation family at both
steps, identifies the second bare coupling with the first running coupling,
and checks the second small-wave-number/small-frequency domain at the
transformed point. Its time exponent is the sum of the two state-specific
exponents. The shared API preserves these arguments and composes supplied
residual budgets with the first spectral prefactor.

A Gaussian transverse component with unit noise and viscosity realizes the
literal scaling law. At shell `log(2)`, the point `k=1/8, omega=0` survives
two steps; `k=3/8, omega=0` survives only the first declared window.
This is a Gaussian test, not an interacting-fluid realization.

Separately, at `d=2`, `r=A_d*lambdaBar^2` obeys the one-loop equations
`r'=-2 r^2` and `alpha'=2-r`. Lean checks the explicit solution
`r(l)=r0/(1+2 r0 l)` and `alpha(l)=2 l-log(1+2 r0 l)/2`, its derivative
and initial conditions, and its composition at the updated state. Starting
from `r0=1/100`, two steps of length `100` give `1/300` and `1/500`.
Resetting `r0` for the second time exponent gives a different result.
Neither this calculation nor the Gaussian test supplies quantitative bounds
on the omitted generated couplings.

## Response Reconstruction and a Coupled Zero-Frequency Ansatz

The p. 739 equation-(3.37) refinement computes
`R=chi/(-i*omega+k^2*nu_R)` and the real scalar spectral coefficient `S=2 Re R`.
Complex viscosity retains both dissipative and dispersive parts. Positive
susceptibility, positive wave number, and positive real viscosity give a
finite denominator and positive scalar coefficient. Equation-(3.38) viscosity
reexpression yields full-response and then spectral reexpression.

The converse uses full-response equality, not just equal spectra, and keeps
its nonzero-wave-number and finite-denominator inputs. The explicit retarded
and advanced controls have equal real-axis spectra but different complex
responses; the advanced control has a pole in the upper half plane. Literal
zero-wave-number substitution erases viscosity even from a nonzero response.
Causal reconstruction and continuation from nonzero wave number remain open
inputs rather than conclusions of pointwise algebra.

At `d=2`, the source's `A_2=1/(16*pi)` and ultraviolet cutoff `Lambda=1`
are used literally. The positive-square-
root running coupling realizes the previously checked squared-coordinate
flow without losing the bare-coupling sign. The leading-log zero-frequency
ansatz `nu_R=nu0*sqrt(1+2*r0*log(1/k))`, motivated by the `d=2` limit of
(3.42), satisfies the scaled-viscosity identity with the updated coupling.
It supplies an inhabited equation-(3.9) readout only for `omega=0` and
`0<k<exp(-l)`. Unit-advection bare normalization gives a genuinely running,
positive selected spectrum. These are ansatz consistency statements, not
an exact Navier-Stokes solution, a finite-frequency viscosity construction,
or quantitative bounds on omitted terms. Thermal interpretation of `chi`
still requires the separate equilibrium/fluctuation-dissipation premise.
