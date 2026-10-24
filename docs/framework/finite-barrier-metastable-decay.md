# Finite-Barrier Metastable Decay

`PhysicsLogic/Framework/FiniteBarrierMetastableDecay.lean` is earned
independently by Gamow 1928 and Gurney-Condon 1928.

## Shared Single-System Route

For each selected system, the route requires:

1. an interior metastable state;
2. an exterior outgoing channel;
3. a finite barrier separating them;
4. selected energy below the barrier and classically excluded escape;
5. a paper-local wave calculation establishing barrier attenuation and
   nonzero interior-exterior coupling;
6. a separate rate calculation establishing positive escape probability, a
   rate obtained from the barrier coupling, and positive decay rate;
7. a paper-local interpretation of that result as spontaneous metastable
   decay.

The established result is output-led: it retains the selected metastable
setup and the realized attenuation, coupling, escape-probability, rate, and
spontaneous-decay outputs. It does not store the implication-valued
calculation contracts. `established_decay_exposes_complete_route` reconstructs
those contracts from the realized outputs when a downstream theorem needs
the route presentation.

## Radioactive Survival And Memorylessness

`ExponentialMetastableSurvivalReadout` distinguishes a positive decay rate,
the unconditional survival probability at a selected physical time, the
future survival probability conditioned on survival to a selected preparation
age, and the complementary future escape probability. Its scalar interface
requires two separate consistency premises:

```text
lambda > 0
S(t) = exp(-lambda * t)                         for t >= 0
S(age + elapsed) = S(age) * C(age, elapsed)
C(age, elapsed) + P_escape(age, elapsed) = 1
```

The checked memorylessness theorem derives, rather than assumes,

```text
C(age, elapsed) = exp(-lambda * elapsed)
P_escape(age, elapsed) = 1 - exp(-lambda * elapsed).
```

A zero-duration observation has zero escape probability. Every positive
duration has an escape probability strictly between zero and one. Comparing
two decay rates through their escape probabilities requires one common,
strictly positive observation duration; a dimensionful rate is not itself a
dimensionless probability.

`DecayTimeRecordLaw` realizes these values using a measure `mu` on records
and a measurable, real-valued lifetime readout `T`. It defines the actual
events and their conditional probabilities:

```text
A_t = {record | t < T(record)}
S(t) = mu(A_t)
C(age, elapsed) = mu(A_age intersect A_(age+elapsed)) / S(age)
P_escape(age, elapsed) = mu(A_age minus A_(age+elapsed)) / S(age)
```

The law is normalized, `S(0)=1`, and normalization of the conditional
outcomes requires `S(age)>0`. Nested events imply antitone survival. For
nonnegative elapsed time, the joint event is exactly the later survival
event. An observed positive-rate exponential tail consequently derives the
scalar interface's consistency and memorylessness, without separately
assigned conditional functions. For positive elapsed time, both actual
event sets have positive mass and are inhabited. The canonical realization
uses Mathlib's exponential probability measure, not a new physics axiom.

The two original papers reach this shared refinement differently. Gamow's
actual complex time phase derives amplitude `exp(-lambda * t / 2)` and
survival `exp(-lambda * t)`. The paper-local deduction identifies this shared
survival readout with the actual finite interior probability divided by its
initial value, and derives the rate from outgoing current and an imported
leading normalization. The canonical lifetime law represents that same
ratio, but it does not globally normalize the outgoing state. Identifying
particular measured records with the ratio is an explicit separate premise,
not a quantum monitoring or first-exit rule inferred from a one-time wave.
Gurney and Condon invoke the already observed exponential law and a separate
history/chance interpretation. Their two selected record laws, rates, and
physical representation relations are bound together. Conditional readouts
are computed from those laws; the observed exponential tail is the input,
not an already completed conditional-probability theorem. Their one-page
letter contains no printed numerical tunneling-rate formula.

`NonvacuousMemorylessFiniteBarrierDecayAt` combines the complete nonvacuous
barrier mechanism with this independently realized survival law. One concrete
countermodel has a positive rate without exponential survival; another has
the correct unconditional exponential curve but age-dependent, incorrectly
conditioned future probabilities. The latter is an inconsistent scalar
interface diagnostic, not a genuine joint probability law. An actual Dirac
lifetime law is normalized but not exponential; after its only decay time,
the zero-mass survivor event cannot define normalized future probabilities.
An independent equal mixture of rates 1 and 3 has memoryless components but
not a memoryless pool, and surviving records change the component weights.
Normalized coherent occupation can revive, unlike any lifetime tail. The
closed-state controls test an unqualified identification, not Gamow's open
nuclear resonance. Age independence concerns survival conditioning only.
The refinement neither supplies a philosophical objective-chance role nor
covers exact stable states with infinite lifetime.

## Mechanistic Explanation

The complete one-system route now projects to
`MechanisticExplanationContext`. A typed `FiniteBarrierDecayComponent`
contains the metastable interior state, exterior outgoing channel, and finite
barrier. A distinct `UnderBarrierEscapeActivity` contains the selected energy,
attenuated but nonzero wave configuration, and calculated rate. The physical
system is the organization, and
`SpontaneousMetastableDecayPhenomenon` retains the system, outgoing channel,
and rate whose decay is explained.

Mechanism realization consumes all eleven direct route relations. Component
membership requires the metastable interior, outgoing channel, and separating
barrier. Organization requires sub-barrier energy and classical exclusion.
Activity requires attenuation and nonzero interior-exterior coupling.
Production requires positive escape probability, extraction of the decay rate
from that coupling, and positivity of the rate. The separate prediction is the
spontaneous-decay interpretation. Gamow and Gurney-Condon independently expose
this endpoint for both of their selected systems.

`applicable_decay_route_realizes_mechanistic_explanation` is the direct
route-level projection. It executes the selected wave, rate, and
interpretation contracts and constructs the mechanistic explanation without
first packaging an `EstablishedFiniteBarrierMetastableDecayAt` result. Gamow's
source-facing theorem reaches it after rectangular matching, outgoing-state
damping, and each radial transfer. Gurney and Condon reach it after each
setup-and-overlap calculation. Neither source theorem uses the later
two-system comparison or objective-chance role; the completed-comparison
adapters remain compatibility paths.

The ordinary projection deliberately forgets how the route was derived.
`UnderBarrierEscapeDerivationSourceActivity` strengthens the activity with a
paper-local derivation value and a proposition-valued `derivationObtains`
relation. The relation is not a stored Lean proof. The source-sensitive
mechanism requires that relation together with the same attenuation,
nonzero-coupling, production, and prediction relations as the ordinary
mechanism. Its accessor theorem recovers the selected derivation. The checked
theorem
`source_mechanistic_finite_barrier_decay_explanation_entails_ordinary_explanation`
forgets only that derivation provenance and recovers
`DirectMechanisticFiniteBarrierDecayExplanationAt` from the same metastable
component, under-barrier activity, system organization, decay production, and
prediction.

`source_derivation_and_applicable_decay_route_realize_source_mechanistic_explanation`
constructs this stronger endpoint directly from a realized derivation and an
applicable decay route. A finite countermodel retains the completed route,
established decay, and ordinary mechanistic explanation while making every
candidate derivation false. Thus common finite-barrier physics does not
identify Gamow's damped outgoing radial calculation with Gurney and Condon's
wave-overlap calculation.

A finite countermodel retains the complete production and spontaneous-decay
prediction while deleting attenuation and nonzero coupling. It therefore has
the output labels but no realized mechanism. The endpoint does not classify
the rate as objective chance, explain why an individual decay occurs at one
particular time, or import either paper's detailed potential and wavefunction
calculation.

## Source-Valued Gamow And Gurney-Condon Witnesses

The older separate source-valued readouts are reduced scalar and source-flag
contract diagnostics. They are not wavefunction realizations or a certificate
that all original printed formulas are consistent. Actual wave derivatives,
currents, finite probability integrals, centrifugal potentials, and Coulomb
derivatives now live in the Gamow paper and its independent fidelity controls;
they are not added to this generic framework without a second source need.

The reduced Gamow record retains selected barrier, matching, outgoing-state,
and current data. Its exponential fields distinguish a leading amplitude
factor from simple-model rate suppression:

```text
leading amplitude factor = exp(-I)
decay rate = prefactor * exp(-2 I).
```

The doubled exponent is checked rather than inferred from a tunneling label.
Gamow's selected post-equation-(4) source factor also derives strictly
positive and strictly subunit leading factors. A second readout represents the
higher-energy particle on the same actual barrier, with equal mass, Planck
scale, barrier width, and barrier height; those source inputs prove that the
lower-energy leading factor is smaller. A physical unequal-width
countermodel reverses the leading-factor ordering despite strictly ordered
sub-barrier energies. The raw rectangular calculation therefore imports
neither attenuation, nonzero transmission, nor energy ordering as opaque
conclusions. Equation (5) is additionally checked as the prefactor times the
square of the selected leading factor. The actual equation-(4a) wave has a
separately derived nonzero current. Exact matched plane/hyperbolic waves
show why the leading factor is not a full transmission coefficient.
The outgoing quasistationary state separately retains

```text
E = E_0 + i h lambda / (4 pi)
amplitude damping = exp(-lambda t / 2).
```

The radial witness retains ordered turning radii, the positive barrier
integral, and the literal equation-(6) exponential rate. The actual paper
module separately represents the p. 211 comparison coefficient and proves
that these two readings cannot be identified at common positive action and
prefactor. Nonzero angular momentum raises the centrifugal barrier; stronger
suppression does not imply exactly zero escape. The prior-transition
restriction remains a source-adopted selection. Gamma radiation may
accompany the emission and that transition may explain it, but the causal
mechanism is not established. The exact nuclear potential remains unknown.

The reduced comparison record tests a selected slope and curvature residual.
The actual paper deduction instead computes the log-rate derivative from
the Coulomb-action derivative, retains the change-of-base factor, derives a
decreasing model slope, and combines separate model-transfer and Taylor
error bounds. Empirical agreement remains an independent interpretation.
No exact universal linear law follows from energy ordering alone.

The earlier rectangular/radial route and the later Coulomb/logarithmic
comparison are separately inhabited source branches with distinct typed
derivations. The later branch retains the complete prior radial calculation;
its derivation and branch are physically realized, not unused constructors.

Gurney and Condon's one-page Nature letter instead retains two exponentially
decreasing interior/exterior wave tails, an explicit strictly positive
overlap below a selected smallness scale, a positive decay rate and positive
observation duration, and the history-independent future escape chance for
that duration strictly between zero and one. Its comparison uses equal
observation durations when ordering rates by their escape probabilities. It
supplies no printed quantitative
tunneling exponent, radial-integral rate, or complex-energy calculation.
Its higher-energy, greater-overlap, faster-rate conclusion requires similar
potential profiles.

The independent incoming-scattering argument has an incident alpha energy
above the emitted energy but below the exterior Coulomb barrier, so the
incident particle turns back before reaching the nuclear interior and
inverse-square scattering remains consistent. Field emission is an analogy,
not the nuclear-decay derivation; explosive alpha ejection is not required.

Forty-three source-valued countermodels separately reject altered amplitude
and probability exponents, zero transmission, unmatched interfaces,
incorrect complex energy or damping, missing s-wave preparation, falsely
established gamma causation, exact Geiger-Nuttall claims, nonexistent Gurney
formulas, non-finite overlap or chance, unconditional energy-rate ordering,
nuclear penetration by the incident alpha, and analogy-as-causation.

## Objective-Chance Role

The technical route does not identify every calculated positive decay rate
with objective chance. It exposes a checked composition theorem that consumes
the complete one-decay result together with a paper-local
`ObjectiveChanceContext` bridge. That bridge must classify the selected
escape probability, calculated rate, positive rate, and spontaneous-decay
interpretation as an objective chance for the selected exterior channel.

Gamow's client supplies this role from his nonzero transition probability,
probability-current decay constant, and spontaneous alpha-emission result.
Gurney and Condon additionally retain their explicit premise that
disintegration is history-independent and governed by chance. Both clients
derive objective-chance assignments for their lower- and higher-energy
selections without identifying those assignments with predictive
probabilities, ensemble probabilities, or observed frequencies.

A finite countermodel completes the positive-rate and spontaneous-decay route
while its `ObjectiveChanceContext` is everywhere false. Thus technical decay
completion cannot manufacture the philosophical probability role.

`NonvacuousFiniteBarrierMetastableDecayAt` states these eleven physical
relation families directly on one proof-free selected decay. It therefore
cannot be satisfied merely because the implication-valued wave or rate
calculation has a false setup premise.

A finite false-setup countermodel now makes the wave, rate, and interpretation
contracts all true as implications while the direct one-decay proposition is
false. The lower-decay projection of the finite witness mutates each of its
eight selected data fields and each of its eleven route-used relation
families; every mutation destroys the direct one-decay proposition. This
audits the reusable single-system route independently of the later comparison.

## Qualified Comparison Route

The comparative result requires two complete single-system decay results,
plus:

1. an explicit comparable-barrier-profile premise;
2. a strict higher-energy relation;
3. a paper-local calculation of greater penetration;
4. a separate paper-local calculation of faster decay;
5. an interpretation as a qualitative energy-rate trend.

Higher energy alone never establishes faster decay in this component.

`NonvacuousFiniteBarrierMetastableDecayComparisonAt` combines two such
single-system routes with all five comparison relations. The finite audit
witness uses distinct lower and higher systems, energies, waves, and rates;
both decay routes and the conditional comparison are actually true.

The comparison established result is likewise output-led. It retains exact
selected semantics, both direct decay results, comparable profiles, energy
ordering, greater penetration, faster decay, and the qualitative trend.
`established_comparison_exposes_complete_route` reconstructs the original
single-system and comparison contracts.

Indexed activity theorems mutate each of the sixteen selected data fields and
each of the sixteen relation families. Every mutation destroys the completed
model-level proposition. The audit thus tests route-used physics rather than
only inequality of two records. This comparison audit remains separate from
the nineteen-component audit of one selected decay.

## Independent Realizations

Gamow realizes the route through a rectangular-barrier example, a damped
outgoing quasistationary state, probability-current conservation, transfer to
the radial nuclear equation, and a barrier-integral decay calculation. His
complex energy, angular momentum, gamma-transition expectation, approximate
Geiger-Nuttall formula, slope comparison, and curvature prediction remain
local. `gamow_source_inputs_realize_both_mechanistic_decay_explanations`
uses `gamow_source_inputs_make_both_shared_decay_routes_applicable` to execute
the classical setup, rectangular calculation, damped calculation, and both
radial calculations in source order, without accepting an
`EstablishedGeigerNuttallComparison`. The stronger
`damped_outgoing_radial_transfers_realize_both_source_mechanistic_decay_explanations`
records distinct lower and higher constructors of
`GamowFiniteBarrierDecayDerivation`.

Gurney and Condon realize the route through exponentially decaying interior
and exterior wavefunctions whose under-barrier overlap is small but finite.
Their history-independent chance language, lifetime-range discussion,
incoming-alpha scattering consistency check, field-emission analogy, and
"slips away" interpretation remain local.
`gurney_condon_source_inputs_realize_both_mechanistic_decay_explanations`
uses `gurney_condon_source_inputs_make_both_shared_decay_routes_applicable` to
execute the two selected setup-and-overlap calculations independently,
without accepting an `EstablishedOverlapRateComparison`. The stronger
`interior_exterior_wave_overlaps_realize_both_source_mechanistic_decay_explanations`
records the two constructors of
`GurneyCondonFiniteBarrierDecayDerivation` independently.

The paper-local logical cautions are value-backed rather than name-only.
Gamow's reduced witnesses retain a positive-width forbidden barrier while
falsifying `Im(E) = h lambda/(4 pi)`, retain the raised effective potential,
smaller higher-angular-momentum damping, and positive gamma/transition
energies while withholding a transition-to-gamma rate mechanism, retain a
strict higher-energy/faster-decay trend while falsifying the two-point exact
log-linear law, and retain positive equation-(5) rate/prefactor data and a
nonnegative exponent while falsifying its exponential equality. Gurney and
Condon's reduced witnesses retain the positive energy and smallness-scale
domain while deleting overlap/chance, retain two individually admissible wave
pairs and energy ordering while reversing overlap/rate ordering, retain a
positive-width classically forbidden barrier while deleting overlap, retain
completed sub-barrier decay while allowing the incoming particle to reach the
nuclear region, and retain applied-field reversal while deleting nuclear wave
overlap. None of these local distinctions is promoted to the shared route.

Each paper also proves a named setup bridge. Gamow maps its two
`PotentialBarrierSetupAt` premises, comparable nuclear-potential profiles,
and energy ordering to `SelectedComparableDecaySetupAt`. Gurney and Condon do
the same from two `PotentialAndRadioactivitySetupAt` premises. These bridges
contain no wave-overlap, penetration, rate, or trend output.

## Logical Cautions

- A finite classically forbidden barrier does not calculate nonzero wave
  coupling.
- A forbidden barrier does not supply Gamow's complex-energy damping step,
  and positive rate/prefactor data do not supply the equation-(5) formula.
- A positive decay rate does not supply exponential survival, and an
  exponential survival curve does not supply correctly conditioned,
  history-independent future probabilities.
- A finite escape chance requires a positive observation duration, and rates
  can be compared through chances only at the same observation duration.
- A qualitative higher-energy/faster-decay trend does not supply an exact
  Geiger-Nuttall log-linear law, and an expected gamma association does not
  establish a transition-to-gamma mechanism.
- Gurney-Condon's completed decay does not supply its separate incoming-alpha
  scattering check, and the applied-field analogy does not supply nuclear
  overlap.
- Nonzero coupling does not calculate a positive decay rate.
- A positive rate does not supply the spontaneous-decay interpretation.
- A completed route and ordinary mechanism do not supply a paper-local
  derivation or a source-sensitive explanation.
- A completed spontaneous-decay route does not select an objective-chance
  role without a paper-local bridge.
- Two established decay results do not supply a cross-system trend without
  comparable barriers and comparison calculations.
- A completed technical route does not supply theory/model/world grounding.
- Exact selected semantics without both decay setups, profile comparability,
  and energy ordering cannot supply grounding.
- The complete selected comparison setup can ground a model while every
  decay and comparison output remains false.
- Theory and world declarations do not reconstruct a missing wave
  calculation.
- Theory/model/world grounding uses the selected comparison setup but is
  independent of the completed nonvacuous decay route.
