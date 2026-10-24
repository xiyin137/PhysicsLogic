# MacKinnon-Kramer 1981 Formalization Target

## Primary Source

A. MacKinnon and B. Kramer, *One-Parameter Scaling of Localization Length and
Conductance in Disordered Systems*, Physical Review Letters **47** (1981),
1546-1549.

The original APS article and searchable extracted text are archived under:

`references/paradigm/condensed-matter/mackinnon-kramer-1981/`

## Formal Scope

`PhysicsLogic/Papers/MacKinnonKramer1981.lean` must distinguish:

1. the finite quasi-one-dimensional Anderson bar, disorder distribution,
   transverse boundary conditions, and resolvent definition of localization
   length;
2. exact recursive identities from numerical stabilization, stopping, and
   statistical-error procedures;
3. raw finite-size data from the inferred scaling collapse
   `lambda(W,M)/M = f(lambda_infinity(W)/M)`;
4. the two-dimensional finite localization-length branch from the
   three-dimensional localized and conducting branches;
5. the estimated critical disorder and exponents from exact identities;
6. transmission and Landauer assumptions from the derived conductance beta
   function;
7. numerical support for one-parameter scaling, continuity, and monotonicity
   from an infinite-volume proof of localization;
8. the sampled disorder and width ranges from claims outside those ranges.

The paper-local route must also retain the original printed equations rather
than only naming their outputs. Equation (1) keeps the literal positive
logarithmic rate as a comparison target; the physical route separately
assumes the negative decay normalization and derives their incompatibility
at positive localization length. Equation (2) retains exact matrix recursion. Equations
(3)-(4) keep the finite-size scaling equality and the conducting-branch
large-width approximation. Equations (5)-(9) keep exponential transmission,
the large-conductance approximation, reciprocal conductivity, logarithmic
conductance differential, and beta-chain formula. The source's approximation
signs remain explicit approximation relations, not exact equalities.

## Shared Framework Boundary

Together with Abrahams et al. 1979, this paper earns:

- `PhysicsLogic/Framework/OneParameterLocalizationScaling.lean`

Together with Anderson 1958, it independently earns:

- `PhysicsLogic/Framework/ResolventDecayLocalization.lean`

The paper realizes the shared route through recursive finite-strip
localization lengths, two- and three-dimensional data collapse, and a
separate conductance reconstruction. Finite-size numerical status is retained
by paper-local collapse, reconstruction, regularity, and scope predicates, not
by a shared mode tag. The recursion, error control, Landauer relation, fixed-
aspect-ratio and dominant-channel assumptions, critical disorder, fitted
exponents, and finite-range qualifications remain paper-local and explicit in
the adapter.

The adapter context must own all eight selected values and fourteen relation
families, construct its unique named shared model, and prove
`one_parameter_localization_scaling_model_retains_paper_semantics`. The
applicability theorem consumes that exact-semantics certificate, including
the negative statements that finite data do not establish a microscopic
derivation, unconditional infinite-volume localization, or exact critical
data. The theory/world interpretation must require equality with this named
model, including its finite-size numerical predicate functions. Its model-use
and world-representation predicates
must require only the source-anchored finite Anderson-bar setup and explicit
paper-local interpretation relations, not recursion, data collapse,
conductance reconstruction, beta-flow, extrapolation, or the complete shared
result. A named grounding theorem must consume that setup and explicit
theory/world claim-transfer bridges before a separate theorem combines
grounding with the established scaling route.

The complete finite-size numerical route also projects to the direct shared
`NonvacuousOneParameterLocalizationScalingAt` proposition. The selected bar,
one-parameter closure, reconstructed flow, numerical regularity, sampled
dimensional outputs, retained scope, and three denied overclaims therefore
hold together. The implication-valued collapse and reconstruction contracts
are consumed rather than stored in the endpoint and can be reconstructed from
its direct outputs. The separate theorem
`finite_bar_inputs_make_shared_finite_scale_setup` witnesses the exact setup
needed for grounding without consuming any numerical scaling result.

The same finite-size route now yields an ordinary
`DirectStructuralDimensionalLocalizationFlowExplanationAt` without encoding
provenance in the physical constraint. The stronger
`finite_size_source_inputs_realize_source_structural_dimensional_localization_flow`
retains the typed recursion/collapse/conductance derivation separately.
Neither explanation consumes the output-led shared endpoint.

The resolvent-decay adapter is narrower. It retains the selected bar resolvent,
the resolvent definition of localization length, controlled recursive output,
sampled two-dimensional localization, and the explicit failure to establish
every disorder value. Controlled numerical status remains in the paper-local
calculation and scope rather than a duplicate shared route tag. It does not
import the scaling collapse, conductance reconstruction, beta function,
Landauer assumptions, critical disorder, or fitted exponents into the shared
localization component.

Its shared context owns the description, disordered system, bar resolvent,
finite-bar localization length, and sampled two-dimensional regime. The
adapter uses exactly that `selectedModel`; it cannot replace the selected
resolvent or descriptor, silently move to the unsampled weak-disorder region,
or assert an infinite-volume conclusion.
Its sampled route realizes the output-led shared
`NonvacuousResolventDecayLocalizationAt` proposition. Thus the selected finite
bar, calculated resolvent descriptor and decay, sampled localization, retained
numerical scope, and explicit denial of an all-disorder conclusion must hold
together, not merely as vacuous implication-valued contracts. The shared
theorem reconstructs the calculation and interpretation contracts from those
direct outputs.

`SharedResolventDecayLocalizationGroundingSetup` separately contains only the
finite Anderson-bar setup and sampled two-dimensional range. The grounding
adapter consumes that setup plus theory-use, world-representation, and
claim-transfer bridges; it consumes no recursive output, kernel decay,
localization result, scope conclusion, or established shared endpoint.
Framework countermodels additionally show that all direct outputs at a
non-selected model cannot ground it, while setup-complete grounding still
does not supply recursion, decay, or localization.

`MacKinnonKramerResolventDecayDerivation` separately names the stabilized
recursive-resolvent and sampled finite-size route. Its raw realization
relation contains the finite-bar setup, recursion and error-control
calculation, separate decay-normalization interpretation, both sampled
dimensional ranges, finite-size-scaling calculation,
and qualified two-dimensional branch calculation. Checked theorems construct
controlled finite-bar data, the collapse, and sampled localization before the
shared route is applicable. The source-sensitive explanation therefore does
not identify this numerical chain with Anderson's probabilistic locator
argument.

The source map now keeps implication-valued recursion, collapse, dimensional,
conductance-flow, numerical-support, and scope contracts as independent
proposition-valued inputs. The sampled disorder/width ranges and the
Landauer/fixed-aspect/channel assumptions are separate local-data atoms.
`finite_bar_result_and_sampled_ranges_yield_sampled_data_setup` and
`scaling_collapse_and_conductance_data_yield_reconstruction_setup` assemble
the two dependent setups only from checked predecessor outputs and those
local inputs. Every nonempty source-map step reconstructs its exact semantic
premises from `ClaimsHold`; route certificates establish availability but
are not mined for hidden finite-bar, collapse, transport, or scope witnesses.

The selected formula readout is attached to the same disorder, critical
disorder, width, length, finite and infinite localization lengths, transmission, conductance,
conductivity, fitted scaling function, beta function, recursive matrix, and
the whole norm sequence of the selected resolvent used by the paper routes.
The controlled finite-bar result retains the physical decay normalization
and equation (2), the collapse result retains equations (3)-(4), and the conductance
result retains equations (5)-(9). A reconstruction theorem exposes the full
reconstructed formula from those three checked results and rejects its
identification with literal equation (1), while a finite countermodel
blocks a merely named scaling output from supplying any printed equation.

## Logical Cautions

- Exact recursion relations do not make finite numerical extrapolation exact.
- A data collapse supports but does not prove one-parameter scaling.
- Two-dimensional data cover `W >= 4`; the paper explicitly notes where an
  unseen transition would have to lie.
- Conductance reconstruction assumes a transmission-to-conductance relation
  and fixed aspect ratio.
- The critical disorder and exponents carry stated uncertainties.
- Numerical support for continuity and monotonicity is not a microscopic
  derivation of them.

## Acceptance Criteria

- Every main route terminates in a substantive Lean theorem.
- Every source-map atom and route has exhaustive semantic coverage.
- Implication-valued numerical and scope contracts are premise-free source
  inputs; sampled ranges and transport assumptions remain separate local
  data until checked setup-assembly steps consume them.
- Every nonempty source-map step reconstructs its exact semantic inputs from
  `ClaimsHold`, and the eight-route predecessor graph is audited explicitly.
- The shared adapter does not erase finite-size or numerical status.
- The context owns all eight selected indices and all fourteen route-used
  relation families; changing any one destroys the direct nonvacuous scaling
  endpoint as well as failing its exact semantics.
- The resolvent-decay model separately retains five selected indices and eight
  relation families, including the negative unqualified-localization
  predicate.
- Mutating any of those five indices or eight relation families directly
  destroys its direct nonvacuous localization endpoint as well as invalidating
  its exact selected-semantics certificate.
- Theory/model/world grounding is constructible from the finite Anderson-bar
  setup, sampled two-dimensional range, and explicit semantic bridges without
  any recursion, decay, localization, or numerical scaling result.
- Ordinary and source-sensitive one-parameter-scaling explanations are
  separate: the latter additionally retains the typed 1981 finite-size
  derivation.
- The source-sensitive resolvent-decay explanation is derived from raw
  stabilized-recursion and sampled-scaling inputs and cannot consume the
  established sampled-localization endpoint or ordinary shared explanation.
- A checked countermodel grounds the model and declares all theory/world
  claims while the technical scaling route is false.
- Countermodels preserve every logical caution above.
- The selected route retains the reconstructed equation-(1)-(9) readout,
  exposes the literal equation-(1) discrepancy without silently changing
  its sign, keeps the two approximation signs nonexact, and rejects a
  named-output substitute.
- The named-output countermodel retains positive disorder, finite-bar
  geometry, both localization lengths, an admissible dimension and recursion
  index, and positive resolvent norms while zero transmission falsifies the
  exponential transport relation. No constant proposition substitutes for
  that domain.
- Source, policy, build, formal-logic, and axiom audits pass.

## Actual Differential Reconstruction

The 2026-09-01 review read the complete archived article and visually checked
pp. 1546-1548. The functions underlying equation (9) are now calibrated as
whole functions, not only by one selected value. With x=xi/M and kappa equal
to the actual logarithmic derivative of the fitted scaling function, the
checked chain rule gives partial derivatives beta_1 and beta_1*(kappa-1)
with respect to logarithmic length and width. Varying both at fixed aspect
ratio gives beta_1*kappa. The separate width-only variation need not agree.
Here xi is the disorder-dependent scaling parameter; its identification as
an infinite-system localization length remains a localized-branch claim.

The actual positive conductance and reconstructed derivative instantiate
the shared `NonvacuousBetaAt` contract. Raw numerical data do not themselves
prove the derivative inputs. Two positive scaling functions agreeing at two
sampled points have opposite actual beta signs after the same one-channel
Landauer conversion. Another control keeps length fixed and has zero
width-only derivative while its fixed-aspect beta is negative. These controls
realize selected geometry, scaling, transmission, and differential relations,
not an Anderson spectrum or the conducting asymptotic formulas.

An independent source issue was identified during the beta-chain refinement:
printed equation (1) has no minus sign before the logarithmic resolvent
limit, whereas exponential decay with positive localization length calls
for the opposite sign. The literal transcription is retained. It must not
be silently identified with a positive physical decay rate. The separate
audit and correction are recorded below. The
new derivative calibration needs equation (5), not the equation-(1) limit
or the large-conductance approximation.

## Longitudinal Limit Diagnostics

The fidelity boundary must not encode the absence of an infinite-volume
proof as an independently assigned scalar residual. The replacement tests
actual fixed-width attenuation against fixed-aspect attenuation, retaining
the source's N/M aspect convention and its distinct N-1 rate denominator.
The selected control path has N/M = 100, not a square sample.

Two complex-amplitude families distinguish increasing localization length
from delayed onset at a common asymptotic rate. The latter retains norms in
(0,1] and rate -1 at every width while failing uniform tail control. A
single cutoff valid across all widths suffices for fixed-positive-integer-
aspect attenuation, but is not asserted necessary. These are logical
diagnostics anchored to the different limits in Eqs. (1) and (8)-(9), not
microscopic Anderson models, newly attributed author assumptions, or
refutations of the separately qualified numerical conclusions.

## Physical Rate And Literal Sign

The literal positive rate and a positive localization length imply growth
of the selected squared resolvent norm. The former finite-bar contract
therefore excluded the attenuation it was meant to represent. The corrected
calculation supplies calibrated positive data and exact recursion, not a
finished limiting-decay claim. `ResolventDecayInterpretationAt` separately
selects the negative defining rate at fixed disorder and width.

The resulting finite-bar theorem derives attenuation and its incompatibility
with literal equation (1). The source map has a distinct reconstruction
premise and a checked literal-rate audit, while the shared adapter consumes
the actual calibrated attenuation. The defining localization length is not
identified with an exact finite noisy estimate. No author-approved erratum,
unconditional infinite-volume result, or microscopic model construction is
asserted. Actual complex amplitudes and their inverses realize opposite
rates; a second length assigned to the same decaying kernel fails its
defining-rate condition.
