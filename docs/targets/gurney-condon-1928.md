# Gurney-Condon Radioactive-Disintegration Target

## Primary Source

R. W. Gurney and E. U. Condon, *Wave Mechanics and Radioactive
Disintegration*, Nature 122, 439 (1928), DOI `10.1038/122439a0`.

The exact original letter and OCR are stored in:

- `references/paradigm/nuclear-physics/gurney-condon-1928/`

## Formal Scope

`PhysicsLogic/Papers/GurneyCondon1928.lean` must capture:

1. the explicitly recalled exponential radioactive survival law, correctly
   conditioned history-independent future decay probabilities, chance-governed
   disintegration, and the prior need for an arbitrary nuclear-instability
   postulate;
2. applicability of wave mechanics at nuclear length scales;
3. an attractive interior orbit, exterior Coulomb motion, a finite barrier,
   and classical confinement below the barrier;
4. exponentially decaying interior and exterior wavefunctions whose
   under-barrier overlap is small but finite, retained as a selected wave pair
   together with a positive real overlap below an explicit selected smallness
   scale;
5. positive escape probability, positive rate, a positive selected observation
   duration, and spontaneous chance-governed decay, with a real elapsed-time
   escape probability strictly between zero and one;
6. rate sensitivity to overlap and barrier height and the broad lifetime
   range;
7. the explicitly conditional similar-potential comparison yielding greater
   overlap and faster decay for higher-energy alpha particles, retaining the
   strict selected energy, overlap, and decay-rate inequalities and
   escape-probability ordering at one common observation duration;
8. the independent incoming-alpha scattering consistency check;
9. the field-emission analogy and the "slips away" interpretation, without
   making the analogy the nuclear derivation.

## Shared Framework Boundary

Gamow 1928 supplies the independent second use needed to extract
`Framework/FiniteBarrierMetastableDecay.lean`. The Gurney-Condon adapter maps
only the finite-barrier decay route and qualified energy-rate comparison. Its
shared wave configuration is the selected interior/exterior wave pair, which
is retained through attenuation, overlap, escape probability, rate, and the
comparison with the second selected pair.

The arbitrary-instability diagnosis, exact potential picture, overlap
representation, lifetime range, uranium scattering check, field-emission
analogy, and nonexplosive interpretation remain paper-local. The original
history-independence assertion and its provenance also remain paper-local,
but its exponential survival and correctly conditioned future-probability
content independently realizes a shared radioactive-decay refinement.

The original letter prints no tunneling integral or numerical rate equation.
Its paper-local value layer therefore retains only source-faithful strict
inequalities: positive energy, positive overlap below an explicit selected
smallness scale, a positive decay rate, a positive observation duration, and
the corresponding elapsed-time escape probability in `(0, 1)`. Its
conditional higher-energy/greater-overlap/faster-rate comparison compares
escape probabilities only at equal observation durations. These values and
the normalized, correctly conditioned exponential survival law are tied to
the selected systems, barriers, wave pairs, rates, and regimes; they do not
turn the qualitative Nature letter into a later WKB calculation.

A separate source-valued shared-framework witness must also retain both
distinct exponentially attenuated wave tails, the positive overlap and
history-independent escape chance, rejection of an arbitrary instability
postulate, and the explicitly similar nuclear potentials required by the
energy/overlap/rate comparison. The one-page letter must not be credited with
Gamow's printed tunneling exponent, radial integral, complex-energy damping,
or an exact Geiger-Nuttall law.

The source witness separately retains the incoming-scattering check: an
incident alpha with energy above the emitted alpha but below the exterior
Coulomb barrier turns before the nuclear interior, leaving inverse-square
scattering intact. The applied-field reversal in electron emission is an
analogy, not a derivation of nuclear escape, and explosive alpha ejection
is not required. None of these additional source facts broadens the generic
shared finite-barrier decay contract.

## Original Alpha Energy, Uranium Range, And Exterior Turning

The original Nature letter illustrates an emitted alpha with energy
**4 million volts** and quotes the uranium alpha range **2.7 cm**. The
inhabited `NatureAlphaIllustrationReadout` keeps these as independent physical
quantities: emitted energy `4`, uranium range `27/10`, faster incident energy
`5`, exterior Coulomb scale `10`, nuclear radius `1`, exterior turning radius
`2`, barrier height `10`, and inverse-square turning-point force `5/2`.
Thus the incident alpha has higher energy than the emitted alpha but remains
below the exterior nuclear barrier and turns outside the nuclear region.

`scattering_route_retains_original_alpha_energy_range_and_exterior_turning`
extracts this complete value package from the actual certified scattering
result. **Twenty-eight inhabited Gurney-Condon nuclear-decay boundaries**
separate the two independent attenuated wave tails, finite escape chance,
history independence, comparable nuclear potentials, exterior turning,
inverse-square scattering, and field-emission analogy. They also reject an
invented printed quantitative tunneling formula, Gamow's complex-energy
calculation, nuclear penetration, universal energy-rate ordering, and
explosive ejection.

`gurney_condon_source_inputs_realize_both_mechanistic_decay_explanations`
executes each selected potential-and-radioactivity setup and its wave-overlap
calculation independently before applying the shared mechanistic route. It
accepts no established overlap comparison, shared established decay endpoint,
conditional energy-rate calculation, or objective-chance bridge. The terminal
comparison adapters remain available for compatibility.

`GurneyCondonFiniteBarrierDecayDerivation` names the lower and higher
interior/exterior wave-overlap routes separately.
`gurneyCondonFiniteBarrierDecayDerivationObtains` requires the matching local
setup and overlap calculation as a proposition-valued relation. The raw route
helper executes both calculations, while
`interior_exterior_wave_overlaps_realize_both_source_mechanistic_decay_explanations`
attaches each distinct derivation to its corresponding shared mechanism. It
does not infer provenance from the common decay result.

## Acceptance Criteria

- Every source-map atom has a proposition-valued interpretation.
- Every named route has a checked semantic realization theorem.
- The overlap and rate statements remain explicit theorem hypotheses.
- `WaveOverlapChanceReadout` retains positive selected energy, a small finite
  overlap relative to an explicit selected scale, a positive decay rate and
  observation duration, and a strictly interior elapsed-time escape
  probability for each selected wave pair.
- `SelectedExponentialSurvivalLawAt` attaches the observed normalized
  exponential survival curve and correctly conditioned future outcomes to the
  selected nucleus, rate, and regime.
- `HistoryIndependentRadioactivityAt` retains the source's original
  history-independence assertion together with that selected survival law;
  the setup cannot use an uninterpreted history label alone.
- `established_overlap_decay_exhibits_history_independent_escape_probability`
  establishes age-independent future survival and escape probabilities, with
  escape chance strictly between zero and one for every positive duration.
- `overlap_decay_realizes_memoryless_finite_barrier_decay` combines the
  selected wave-overlap mechanism with its represented survival law.
- `ConditionalEnergyRateOrderingReadout` retains strict higher-energy,
  greater-overlap, and faster-rate inequalities only inside the
  similar-potential comparison route, with equal observation durations
  required before comparing the resulting escape probabilities.
- Concrete countermodels distinguish finite escape chance from a positive
  observation duration, a positive rate from exponential survival, and an
  exponential survival curve from correctly conditioned history-independent
  future outcomes.
- Reduced overlap and comparison countermodels retain, respectively, the
  positive-energy/smallness-scale domain and two individually admissible
  wave pairs with strict energy ordering while failing the source's
  small-finite overlap/chance or strict overlap/rate inequalities.
- A classical-barrier countermodel retains positive energy and barrier width
  with energy below the barrier while deleting wave overlap; classical
  confinement cannot establish the quantum route.
- A decay/scattering countermodel retains sub-barrier emitted energy and
  strictly interior escape chance while a separately selected faster incident
  alpha crosses the Coulomb barrier and reaches the nuclear region; the decay
  calculation cannot supply inverse-square scattering consistency.
- A field-emission countermodel retains a positive attractive slope, stronger
  applied-field slope, and positive reversal distance while deleting nuclear
  overlap; the atomic analogy cannot replace the nuclear derivation.
- In the source map, wave-overlap, comparison, and scattering calculations are
  independent implication-valued source contracts; only result steps apply
  them to selected setups or certified predecessor decay outputs.
- `EstablishedWaveOverlapDecayAt` retains the selected setup and direct
  attenuation, overlap, escape-rate, and chance outputs, but not the
  implication-valued overlap calculation that produced them.
- Every premise-bearing coverage step reconstructs its conclusion from the
  exact checked premise map, and the exhaustive theorem builds all six routes
  from raw setup, calculation, and scope inputs.
- The source map fixes both the exact direct predecessor graph and its exact
  transitive dependency closure.
- Each decay selection retains its interior/exterior wave pair as physical
  data used by the overlap and rate propositions.
- `finiteBarrierDecayModel` retains both eight-field selections and all
  sixteen shared relation families, and
  `potential_and_radioactivity_setups_realize_shared_selected_comparable_decay_setup`
  combines its exact-retention theorem with both local potential setups,
  comparable profiles, and energy ordering before applicability.
- `shared_decay_establishes_theory_model_grounding` contains no overlap-decay
  result, attenuation, overlap, escape-rate, penetration, faster-rate, trend,
  spontaneous-decay output, or established shared result; it consumes only
  the named selected-comparison setup bridge and the theory/world transfers.
- The similar-potential condition is required before the energy-rate trend.
- Scattering and analogy routes remain separate from the decay theorem.
- The shared adapter proves the established comparison, grounding, and
  exhaustive claim transfer.
- The source-facing mechanism adapter executes both setup-and-overlap routes
  and explains both selected decays without a terminal comparison or
  probability-role classification.
- The source-sensitive adapter retains the two wave-pair derivations
  independently, and each explanation exposes the corresponding derivation
  relation.
- The original p. 439 overlap route derives the shared model-level nonvacuous
  decay-and-comparison proposition with the similar-potential condition
  retained.
- Every selected datum and relation family changes that completed proposition
  in the finite activity audit.
- Theory/model/world grounding remains independent of the completed overlap,
  rate, and comparison route.
- Source, policy, build, formal-logic, and axiom audits pass.

## Lifetime Record Acceptance

The observed exponential law must be attached to actual lifetime records
and the selected overlap-calculation rate, not to freely assigned conditional
functions. The two record laws are normalized and have measurable lifetimes;
the conditional survival and escape readouts are computed from their events.
Lean derives residual-life age independence from the observed exponential
tail while retaining the author's broader history/chance assessment
separately. A fixed-time law rejects normalization as sufficient for
exponential decay; zero surviving mass rejects normalized future conditioning.
Independent mixed-population and coherent-state consumers are diagnostics,
not additional arguments attributed to the one-page letter.

## Non-Goals

- proving a wave equation or overlap integral;
- inventing a numerical tunneling-rate formula absent from the letter;
- replacing the one-dimensional potential picture by a later derivation;
- asserting the conditional trend for arbitrary nuclei;
- deriving arbitrary-history or intervention independence from an exponential
  tail, or treating objective chance as a consequence of normalization;
- deriving nuclear decay from the field-emission analogy.
