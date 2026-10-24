# Gamow Alpha-Decay Target

## Primary Source

G. Gamow, *Zur Quantentheorie des Atomkernes*, Zeitschrift fur Physik 51,
204-212 (1928), DOI `10.1007/BF01343196`.

The exact original article and OCR are stored in:

- `references/paradigm/nuclear-physics/gamow-1928/`

## Calibrated Rate Comparison

`Gamow1928/LogRateComparison.lean` sharpens the inference from the p. 211
approximate logarithmic law to actual rate ordering. The reference-model
intercept must be calibrated to the lower rate; the higher-rate model and
Taylor allowances are not substitutes for that missing endpoint input.
Lean bounds the actual log ratio by the sum of all three errors, then
derives faster decay if the predicted increase strictly exceeds that sum.
The main-paper theorem starts from `EquationSevenCalculationAt`, not from
an already established Geiger-Nuttall comparison or rate-order premise.

This is a sufficient conditional refinement, not a claim that Gamow supplies
certified numerical error budgets. The existing empirical comparison and
its physical interpretation remain separate. Three inhabited fidelity
boundaries test missing reference calibration, unresolved two-endpoint
errors, and equality at the margin. An independent client uses base exp(2)
and unequal error allowances to test actual log ratios and both rate orders.
These diagnostics are not fitted nuclei or solved nuclear resonances.

## Formal Scope

`PhysicsLogic/Papers/Gamow1928.lean` must capture:

1. short-range nuclear attraction, exterior Coulomb repulsion, an interior
   alpha state, a finite potential maximum, and the emitted energy below it;
2. the classically forbidden interval and rejection of the neutral-alpha
   escape proposal;
3. the rectangular-barrier Schrodinger calculation with oscillatory allowed
   regions, an exponential forbidden region, matching, reflection, and
   attenuated but nonzero transmission, retaining equation (1), equations
   (2a)-(2b), actual interface derivatives, equation (3)'s right standing
   coefficient, equation (4a)'s travelling current, and the leading
   post-equation-(4) tunneling factor;
4. the outgoing-wave conservation problem, complex energy, damping,
   probability-current balance, and decay-constant calculation, retaining
   `E = E_0 + i h lambda/(4 pi)`, amplitude `exp(-lambda t/2)`, its squared
   survival probability `exp(-lambda t)`, correctly conditioned future
   escape probabilities, and a conservation-based deduction of equation (5)
   from the actual finite interior normalization and outgoing currents;
5. transfer to the radial nuclear equation with a distinct nonzero
   higher-angular-momentum state acting as a raised potential and having
   smaller damping, the separately adopted prior-transition restriction,
   actual integer angular momentum and complex radial wave, and the literal
   equation-(6) integral formula, including its printed-exponent discrepancy;
6. positive spontaneous alpha decay for selected lower- and higher-energy
   family members;
7. the comparable-potential condition, higher-energy penetration, faster
   decay, the equation-(7) Coulomb-integral and `E^(-3/2)` log-slope
   approximation with change-of-base normalization, distinct model/Taylor
   error bounds, actual decreasing model slope, and empirical comparison;
8. the unknown exact nuclear potential and expected but unestablished claim
   that the required prior transition may cause the accompanying gamma
   radiation.

The comparison terms "higher alpha energy" and "faster decay" are strict
inequalities on the selected real-valued energy and decay-constant readouts,
not uninterpreted physical predicates. Both inequalities are retained by the
established Geiger-Nuttall comparison and the complete scoped result. An
inhabited countermodel with energies `1 < 2` but positive decay constants
`2 > 1` keeps the barrier-mechanism calculation logically necessary: ordered
energies and individually positive rates do not by themselves force faster
decay.

The source map now treats the five implication-valued calculation contracts
as independent theorem hypotheses. The lower- and higher-energy radial
barrier setups are separate source atoms and premise-free setup steps; the
two radial result steps must recover those selected setups, the damped result,
and the corresponding calculation contract from their exact checked
`ClaimsHold` maps. The rectangular, damped, Geiger-Nuttall, scope, and final
assembly steps follow the same premise-aware boundary. Route certificates
certify transitive availability only and never replay a physical conclusion.
The classical barrier setup and all four qualification inputs are also
audited as independent source hypotheses, while a separate transitive audit
checks that damped, radial, comparison, and complete results actually consume
their predecessor outputs.

## Shared Framework Boundary

Gurney and Condon 1928 supply the independent second use needed to extract
`Framework/FiniteBarrierMetastableDecay.lean`. The Gamow adapter maps only:

- an interior metastable state and exterior outgoing channel;
- a finite classically forbidden barrier;
- a selected matched radial wave retained as physical data;
- attenuation and nonzero radial coupling of that selected wave;
- positive escape probability and decay rate;
- the normalized exponential survival law obtained by squaring the selected
  damped amplitude, with correctly conditioned future escape probabilities;
- spontaneous metastable decay;
- the explicitly qualified comparable-barrier comparison of the selected
  lower- and higher-energy radial waves.

The rectangular model, pp. 206-209 simple-barrier formulas, complex energy,
flux formula, radial equation, angular-momentum preparation argument,
transition-to-gamma expectation, Coulomb integral, approximate logarithmic
law, slope comparison, and curvature prediction remain local.

A separate source-valued shared-framework witness records selected
distinctions from the independent Gurney-Condon route. Those older scalar and
source-flag readouts are reduced contract diagnostics, not actual solutions
of Gamow's wave equations or certification of every printed formula. The
paper-local functions and fidelity controls supply the actual wave/current,
normalization, centrifugal-potential, and integral distinctions.

The source-valued Coulomb/logarithmic comparison retains the equation-(7)
energy-dependent slope, a bounded nonzero curvature residual, and the
similar-potential condition; the log law must not become exact or universal.
The initial rectangular/radial calculation and the later Coulomb/logarithmic
comparison inhabit separate source branches with distinct typed derivations.
The later branch retains the complete prior radial calculation, so neither
derivation survives merely as an unused constructor.
Observed gamma accompaniment and the proposed transition-to-gamma cause
remain distinct from an established causal mechanism, and the exact nuclear
potential remains unknown. These source witnesses do not add any of those
Gamow-specific claims to the generic shared metastable-decay contract.

The local simple-barrier route uses an actual rectangular potential and
analytic branch functions. The stationary equation uses actual derivatives
away from the potential jumps; matching uses branch derivatives at the two
interfaces. The coefficient C belongs to the right standing wave, with
incidence from the right. Quadrature combination yields the left travelling
wave and a nonzero outgoing current when A is nonzero. The leading
exponential is not an exact transmission coefficient: a family of exactly
matched plane/hyperbolic waves has transmission `1/cosh(width)^2`, distinct
from `exp(-width)^2` for every positive width.

The outgoing state is a separate complex profile. Its actual time phase
derives amplitude damping and finite-interval probability decay. Outgoing
boundary derivatives determine the flux; conservation and an imported
leading interior normalization derive the positive rate and equation (5).
The raw calculation no longer supplies that rate formula or an arbitrary
damping function. Large opacity, small relative width, and order-one
normalization remain selected regime inputs, not certified error bars.

`source_formula_realizes_memoryless_exponential_survival` constructs the
shared survival readout from the modulus of the complex-energy time phase.
`source_formula_distinguishes_amplitude_damping_from_survival_probability`
separates the half-exponent amplitude from its full-exponent squared
probability. `damped_radial_decay_realizes_memoryless_finite_barrier_decay`
then combines the actual damped-source result with the selected radial
barrier route; it does not infer a survival law from a positive rate alone.
`selected_survival_is_actual_interior_probability_ratio` identifies that
readout with the probability in the finite nuclear interval divided by its
initial value. No global normalization of an outgoing resonance is assumed.

The local radial route separately retains equation (6) as selected real-valued
content: the energy, rate, alpha mass, Planck constant, turning radii,
potential integrand, model-dependent prefactor, actual interval integral,
integrability, turning-point equations, and nonzero complex radial-wave
binding occur in the formula. The radial differential equation contains the
actual `n(n+1)/r^2` term. A finite centrifugal control proves stronger
suppression with a positive rate: the source's prior-transition restriction
is an adopted selection, not a deduction of exactly zero escape.

The comparison route uses the actual Coulomb integral and a separate model
with the p. 211 probability exponent. Action derivatives yield the actual
log-rate derivative and its decreasing `E^(-3/2)` value. A chosen base divides
the printed natural-log-normalized slope by `log(base)`. The final finite
log-law error is the sum of independent model-transfer and Taylor errors;
the `sqrt(r'/r2)` Coulomb-replacement scale and small energy increment remain
explicit. These estimates and the action derivatives are calculation inputs,
not claimed proofs for the unknown nuclear potential.

Two literal-source issues are recorded: the p. 207 cosine derivative term,
and the 2 pi coefficient in equation (6) versus 4 pi in the later comparison.
Actual derivative matching and the two radial rate readings are separated
in Lean. No author-approved erratum or exact identification of conflicting
formulas is asserted.

`gamow_source_inputs_realize_both_mechanistic_decay_explanations` executes
the classical obstruction, rectangular matching, damped outgoing-state
calculation, and the lower and higher radial calculations before applying the
shared mechanistic route. It accepts no established Geiger-Nuttall comparison,
shared established decay endpoint, energy-rate calculation, or
objective-chance bridge. The terminal comparison adapters remain available
for compatibility.

`GamowFiniteBarrierDecayDerivation` names the lower and higher
damped-outgoing radial transfers separately.
`gamowFiniteBarrierDecayDerivationObtains` is proposition-valued and requires
the exact source-stage contracts for the selected constructor. The raw route
helper executes those contracts once, while
`damped_outgoing_radial_transfers_realize_both_source_mechanistic_decay_explanations`
combines each route with its corresponding derivation. It does not recover
source provenance from an already completed shared decay.

## Acceptance Criteria

- Every source-map atom has a proposition-valued interpretation.
- Every named route has a checked semantic realization theorem.
- Barrier, damping, radial, and comparison calculations remain explicit
  theorem hypotheses.
- `SimpleBarrierFormulaReadout` binds the pp. 206-209 formula package to the
  selected rectangular barrier, lower energy, lower wave, mass, Planck
  constant, and decay rate. Its wave-domain assumptions do not import the
  later positive-rate conclusion into rectangular matching.
- `rectangular_penetration_retains_simple_barrier_wave_formulas` projects
  equation (1), equations (2a)-(2b), interface matching, equation (3), and
  the post-equation-(4) tunneling factor from the established rectangular
  result.
- The source factor derives strictly positive and strictly subunit leading factors
  for both selected energies. The lower-energy factor is
  smaller only with equal mass, Planck scale, barrier width, and barrier
  height. A physical unequal-width countermodel reverses the leading-factor
  ordering despite strictly ordered sub-barrier energies.
- The raw rectangular calculation imports neither attenuation, nonzero
  transmission, nor energy ordering as opaque conclusions: it supplies the
  selected source formulas and the physically represented same-barrier
  comparison inputs, from which the value-level result is derived.
- `damped_decay_retains_simple_barrier_source_formulas` projects the full
  source package, including complex-energy damping and equation (5), from the
  established damped result.
- `source_formula_retains_amplitude_to_rate_exponent_doubling` checks the
  paper's distinction between transmitted-amplitude suppression and the
  doubled decay-rate exponent.
- `quasistationary_inputs_derive_equation_five` derives equation (5) from
  actual conservation, flux, and finite normalization. The subsequent
  squared-factor theorem relates that result to the leading exponential,
  not an exact scattering transmission coefficient.
- `source_formula_realizes_memoryless_exponential_survival` derives the
  normalized full-exponent survival curve and correctly conditioned future
  probabilities from the actual complex time phase, without assuming an
  independent amplitude damping or survival law.
- `damped_radial_decay_realizes_memoryless_finite_barrier_decay` requires
  both the established damped outgoing state and the selected radial route.
- A positive-decay-constant countermodel has no exponential survival law.
- `EstablishedRadialDecayAt` retains the selected setup and direct physical
  outputs, not the implication-valued radial calculation contract.
- The five calculation contracts are premise-free source-map hypotheses, and
  the lower/higher radial barrier setups are explicit premise-free claims.
- The classical barrier setup and qualification inputs remain premise-free,
  and transitive predecessor consumption is checked separately from route
  certification.
- Every dependent result step rebuilds its conclusion from the exact checked
  `ClaimsHold` map; route certificates only certify predecessor availability.
- `radial_decay_retains_s_wave_barrier_and_open_potential_scope` keeps the
  unknown exact potential, radial equation, distinct higher-angular-momentum
  state, raised-potential and smaller-damping claims, required transition to
  the selected s-wave, and barrier integral inside each established radial
  decay result.
- `radial_decay_retains_equation_six_formula` projects the selected
  real-valued exponential barrier-integral formula from either established
  radial decay; positivity, turning-radius order, the forbidden-interval
  inequality, and neglected prefactor-energy dependence remain explicit.
- `radial_decay_retains_prior_s_wave_preparation_logic` exposes that full
  p. 210 preparation branch directly from either established radial result.
- `qualified_scope_retains_gamma_accompaniment_and_open_causation` keeps
  reported gamma accompaniment, the proposed transition-to-gamma association,
  and its unestablished mechanism together but independent of the radial
  decay calculation.
- The selected radial wave occurs in attenuation, coupling, rate, and
  penetration-comparison propositions rather than serving as metadata.
- `finiteBarrierDecayModel` retains both eight-field selections and all
  sixteen shared relation families, and
  `potential_barrier_setups_realize_shared_selected_comparable_decay_setup`
  combines its exact-retention theorem with the two local barrier setups,
  comparable profiles, and energy ordering before the comparison route
  applies.
- `shared_decay_establishes_theory_model_grounding` uses that setup bridge,
  theory use, world representation, and conditional transfer; it contains no
  radial-decay result, attenuation, escape-rate, penetration, faster-rate,
  trend, spontaneous-decay output, or established shared decay.
- Observed gamma accompaniment, the proposed transition-to-gamma association,
  and the open mechanism remain distinct; accompaniment alone cannot establish
  causation.
- The shared adapter proves the established comparison, grounding, and
  exhaustive claim transfer.
- The source-facing mechanism adapter executes every barrier-to-radial stage
  and explains both selected decays without a terminal comparison or
  probability-role classification.
- The source-sensitive adapter retains distinct lower and higher radial
  derivations, and each resulting explanation exposes its derivation relation.
- The journal pp. 205-212 route derives the shared model-level nonvacuous
  decay-and-comparison proposition without making the approximate logarithmic
  relation exact.
- `geiger_nuttall_result_retains_equation_seven_formula` projects the
  Coulomb-integral approximation, explicit logarithm convention, and
  `E^(-3/2)` slope relation from the qualified comparison; the final
  log-linear relation retains explicit model and Taylor error bounds, never
  an opaque approximation predicate or an unqualified exact equality.
- The Coulomb derivative calculation supplies neither the desired log slope
  nor the final physical log law; both are deduced from the actual model and
  the separately supplied approximation obligations.
- Ten additional actual-wave and barrier boundaries test current direction,
  standing-wave current, the printed derivative, conservation, narrow width,
  finite versus global probability, exact transmission, radial exponent
  readings, log-base dependence, and positive centrifugal suppression.
- A value-level countermodel keeps a positive decay rate while falsifying the
  equation-(6) exponential formula, so a qualitative positive-rate predicate
  cannot stand in for the displayed calculation.
- A second finite countermodel keeps positive equation-(5) rate/prefactor
  data and a nonnegative probability exponent while falsifying the printed
  simple-barrier decay formula.
- A forbidden-barrier countermodel retains positive energy and width, the
  strict sub-barrier inequality, and positive Planck constant while
  falsifying `Im(E) = h lambda/(4 pi)` at positive decay rate.
- The gamma countermodel retains the nonzero angular-momentum preparation
  branch, raised effective potential, smaller higher-wave damping, and
  positive gamma/transition energies while withholding the transition rate
  and energy/rate transfer required by an established mechanism.
- The Geiger-Nuttall countermodel retains strictly ordered energies and rates
  and a valid logarithm base while falsifying an exact two-point log-linear
  law; the paper's qualified trend is never upgraded to exact equality.
- Every selected datum and relation family changes that completed proposition
  in the finite activity audit.
- Theory/model/world grounding remains independent of the completed
  tunneling and comparison route.
- Source, policy, build, formal-logic, and axiom audits pass.

## Lifetime Record Acceptance

The lifetime refinement must also distinguish the finite interior probability
ratio from a law of actual recorded decay times. The completed damped result
supplies a canonical positive-rate exponential measure representing that
ratio, with positive actual survival and escape events in every positive
window. Identifying an independently selected record law with the ratio
remains an explicit premise. A normalized coherent two-state solution with
actual revival rejects a general occupation-as-lifetime identification.
The source's complex-energy and approximation qualifications remain intact.

## Non-Goals

- constructing the unknown exact nuclear solution or proving every imported
  Coulomb-action, normalization, or finite-error calculation;
- replacing Gamow's potential model with a modern nuclear model;
- asserting an exact Geiger-Nuttall linear law;
- deriving a quantum first-exit or repeated-monitoring rule from one-time
  interior occupation, or globally normalizing the spatial resonance by
  normalizing a separate lifetime measure;
- treating the proposed transition-to-gamma association as established.
