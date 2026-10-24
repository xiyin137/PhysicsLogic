# Philosophy and Paradigm Roadmap

## Objective

Build a formal Lean foundation for the philosophical commitments and
scientific paradigms used in physics. This foundation must be:

- semantically substantive rather than a taxonomy of labels;
- pluralistic about disputed philosophical positions;
- accurate across physics, not inferred from a small collection of papers;
- independent of classical mechanics, statistical mechanics, quantum
  mechanics, quantum field theory, general relativity, string theory, and
  cosmology;
- imported and instantiated by those technical domains;
- suitable for formalizing the logic of physics papers.

The foundation has two related but distinct parts:

```text
PhysicsLogic/Philosophy
        ↓
PhysicsLogic/Paradigm
        ↓
technical physics frameworks
        ↓
paper-local formalizations
```

`Philosophy` supplies neutral semantic roles and competing philosophical
commitments. `Paradigm` formalizes methodological structures used in physical
reasoning. Technical frameworks supply concrete physical realizations.

This is an import direction, not a claim that philosophical principles
deductively determine physical theories. Technical physics may expose defects
in a philosophical definition, requiring the foundation to be revised.

## Architectural Boundaries

### Philosophy

The philosophy layer addresses:

- how mathematics represents nature;
- physical systems, phenomena, states, processes, and events;
- theories, models, descriptions, representations, and interpretations;
- physical quantities, mathematical quantities, observables, measurements,
  and outcomes;
- ontology, realism, empirical adequacy, and underdetermination;
- evidence, prediction, explanation, and confirmation;
- objective and epistemic probability;
- observers, agents, apparatus, accessibility, and perspective;
- identity and equivalence of theories or physical possibilities.

It must not mention domain-specific objects such as Hamiltonians, Hilbert
spaces, Lorentzian manifolds, renormalization beta functions, or string
worldsheets.

### Paradigm

The paradigm layer addresses recurring forms of physical reasoning:

- deterministic, branching, stochastic, and reversible dynamics;
- classical and quantum descriptions and their relations;
- locality, separability, genuinely inhabited nonseparable quantum
  composition, causal propagation, microcausality, Bell locality, and
  no-signalling;
- symmetry, covariance, gauge redundancy, and physical invariance;
- idealization, approximation, limiting procedures, and regime validity;
- thermodynamic, continuum, infinite-volume, large-`N`, semiclassical, and
  other singular limits;
- reduction, emergence, universality, and effective autonomy;
- coarse-graining, effective theories, renormalization-group flow, and fixed
  points;
- equivalence principles, background dependence, and observer frames;
- physically selected description-relative particle content without
  identifying descriptions with conscious observers;
- cosmological observation, horizons, typicality, and selection effects.

Paradigm modules use neutral structures from `Philosophy`, but cannot import a
technical physics domain.

### Technical Frameworks

Classical mechanics, statistical mechanics, quantum mechanics, QFT, GR,
string theory, and cosmology:

- import only the philosophy and paradigm modules they need;
- define concrete physical systems, states, observables, regimes, and
  dynamics;
- state explicit bridge propositions connecting domain objects to abstract
  philosophical roles;
- prove realization theorems for applicable paradigm notions;
- do not assert one global philosophical profile for all physics.

### Papers

Paper formalizations:

- select concrete technical frameworks;
- state any additional philosophical or paradigmatic commitments explicitly;
- use those commitments as theorem parameters;
- preserve the author's epistemic qualifications;
- record provenance in orthogonal source maps.

## Import Rules

The intended dependency graph is:

```text
Mathlib
  ↓
PhysicsLogic.Philosophy.*
  ↓
PhysicsLogic.Paradigm.*
  ↓
PhysicsLogic.<technical domain>.*
  ↓
PhysicsLogic.Papers.*
```

Enforced rules:

1. `Philosophy` imports only Mathlib and lower philosophy modules.
2. `Paradigm` imports Mathlib, `Philosophy`, and lower paradigm modules.
3. Neither layer imports `Papers`, source maps, or technical physics.
4. Technical domains never become dependencies of generic paradigm modules.
5. Paper provenance remains outside semantic definitions.
6. There are no global instances declaring nature deterministic, quantum,
   local, realist, reductionist, or observer-dependent.

## Formalization Standard

Every concept is developed as a **concept dossier**, not an enum case.

A dossier contains:

1. a neutral Lean signature;
2. two or more precise variants when the literature disagrees;
3. named `Prop` definitions for substantive commitments;
4. implication theorems;
5. non-implication results demonstrated by finite countermodels where
   feasible;
6. explicit bridge principles to adjacent concepts;
7. scope parameters such as regime, observable sector, scale, and accuracy;
8. domain realization tests;
9. source notes distinguishing direct definitions from reconstructions;
10. open conceptual questions.

A concept is not accepted merely because its name appears in Lean.

## Source and Accuracy Protocol

The philosophy layer must not be extrapolated from the active benchmark
papers. Each dossier is developed from a broad corpus containing:

- original philosophical sources for the relevant positions;
- foundational physics sources in which the principle is used;
- contemporary specialist philosophy-of-physics treatments;
- mathematically precise physics formulations where applicable;
- case studies from at least two substantially different physical domains.

Sources play different roles:

- **historical origin**: what a position originally claimed;
- **modern reconstruction**: a precise contemporary formulation;
- **physical practice**: how physicists actually use the principle;
- **formal realization**: the mathematical structure realizing it;
- **criticism or counterexample**: why a stronger formulation fails.

No single source is treated as authoritative for a disputed philosophical
concept. Competing formulations are represented separately.

### Cross-Domain Portfolio Gate

The shared layers must not be inferred primarily from high-energy theory,
holography, or supersymmetry. Before a major generic module is admitted, its
design portfolio must include primary-source pressure from several of:

- statistical mechanics and thermodynamics;
- condensed-matter and many-body physics;
- nuclear physics and effective field theory;
- cosmology and gravitation;
- quantum foundations;
- particle physics and quantum field theory.

At least one validation case must come from outside high-energy theory, and
no concept is generalized merely because two papers in the same research
tradition use similar words. Cross-domain validation concerns the actual
relation and inference pattern: for example, finite-to-infinite singularity,
reduced-variable determination, scale matching, coarse-graining projection,
or model-relative explanatory success.

The current primary-source portfolio and the logical pressure contributed by
each paper are tracked in `docs/paradigm/cross-domain-benchmarks.md`. The
executable portfolio in `scripts/paper_source_portfolios.json` independently
classifies every source-certified paper into one of ten broad research
families. `scripts/check_foundation_clients.py` checks the complete inventory
and source-level foundation-to-framework-to-paper paths;
`scripts/CheckFoundationReuse.lean` then follows actual elaborated declaration
dependencies through framework definitions. Every domain-neutral foundation
must reach independently authored primary papers in at least three families,
including one outside high-energy theory. A physically specialized paradigm
may remain in one family only when its exact scope and reason appear in the
independently policy-checked portfolio. No philosophy module receives such
an exception.

Before each major workstream begins:

1. prepare a source list for approval;
2. archive original sources in `references/philosophy/` or
   `references/paradigm/`;
3. write a target dossier in `docs/paradigm/`;
4. identify disagreements and non-equivalences before writing shared Lean
   definitions.

## Proposed Layout

```text
PhysicsLogic/
  Philosophy.lean
  Philosophy/
    Representation.lean
    Observability.lean
    Measurement.lean
    MathematicsAndNature.lean
    TheoryModelDescription.lean
    TheoryIdentity.lean
    EpistemicStatus.lean
    Evidence.lean
    Explanation.lean
    Probability.lean
    Observer.lean
    Idealization.lean
    Countermodels/

  Paradigm.lean
  Paradigm/
    Dynamics.lean
    Determinism.lean
    Stochasticity.lean
    ClassicalQuantum.lean
    Locality.lean
    Causality.lean
    ResponseCausality.lean
    SymmetryAndGauge.lean
    ScaleAndRegime.lean
    ThermodynamicLimit.lean
    Reduction.lean
    Emergence.lean
    EffectiveTheory.lean
    RenormalizationGroup.lean
    Spacetime.lean
    EquivalencePrinciple.lean
    Cosmology.lean
    Countermodels/

docs/
  paradigm/
    representation-and-observability.md
    determinism-and-probability.md
    observer-and-measurement.md
    locality-and-causality.md
    limits-and-idealization.md
    reduction-emergence-and-rg.md
    classical-and-quantum.md
    spacetime-and-equivalence.md
    cosmological-paradigms.md
```

The former `Philosophy/Core.lean` vocabulary bundles are retained under
`deprecated/paradigm-prototypes/`. They contained only collections of type
names and had no proposition-valued semantics or client. Active modules keep
the same role distinctions directly in their context type parameters.

This is a target structure, not a mandate to create empty modules. A file is
added only when its semantic content and tests are ready.

## Role Separation in Semantic Contexts

Active modules do not bundle bare role types into a nominal vocabulary.
Instead, each semantic context takes physically distinct roles as separate
type parameters and immediately relates them through `Prop`-valued fields.
For example, representation contexts distinguish physical states from
mathematical representations through an explicit `represents` relation, and
measurement contexts distinguish apparatus, procedures, runs, records, and
values through preparation, indication, calibration, and availability
relations. This keeps role separation meaningful even when every domain name
is changed.

The core must distinguish:

- physical from mathematical state;
- physical quantity from mathematical representative;
- observable from measurement procedure;
- outcome from predicted value;
- physical system from theory;
- theory from model;
- model from description;
- description from interpretation;
- validity from truth;
- regime restriction from approximation.

## Workstream A: Mathematics and Nature

This is the first priority because every later concept presupposes a relation
between formal mathematics and physical content.

### Concepts

- a mathematical model represents a physical system in a regime;
- a mathematical state represents a physical state;
- a mathematical quantity represents a physical quantity;
- a model predicts an outcome under a represented procedure;
- exact, approximate, partial, and idealized representation;
- faithful representation of a selected relational structure;
- surplus mathematical structure;
- multiple realization and representational non-uniqueness;
- empirical adequacy versus literal truth;
- mathematical isomorphism versus physical equivalence;
- mathematical existence versus physical existence.

### Required distinctions

- an operator is not definitionally a physical observable;
- equality of mathematical values is not physical identity;
- model isomorphism does not automatically imply one physical possibility;
- successful prediction does not automatically imply complete
  representation;
- representation may be regime- and observable-sector-relative;
- inaccessible theoretical quantities may remain physically meaningful under
  some positions but not others.

### Initial theorem families

- exact representation implies approximate representation at zero error;
- faithful representation preserves only the relations named in its scope;
- empirical adequacy is invariant under outcome-preserving redescription;
- empirical adequacy does not imply unique representation;
- mathematical isomorphism plus an explicit interpretation-preservation
  principle implies physical equivalence;
- mathematical isomorphism alone does not imply physical equivalence,
  demonstrated by a countermodel.

## Workstream B: Observables, Measurement, and Observer

### Distinct observer roles

- physical measuring apparatus;
- epistemic agent receiving information;
- reference-frame observer;
- subsystem internal to the modeled universe;
- idealized external observer;
- intervention or preparation agent.

These roles must not be represented by one ambiguous predicate.

### Concepts

- operational accessibility;
- direct and indirect measurement;
- measurement procedure and outcome;
- calibration and representation of outcomes;
- observer-relative accessibility;
- observer-independent quantities;
- contextual observability;
- measurement disturbance and backreaction;
- idealized measurements;
- records, evidence, and intersubjective agreement.

### Required theorem and countermodel families

- measurability implies mathematical representability only under an explicit
  representation principle;
- observer-relative accessibility does not imply observer-dependent
  existence;
- an observer-independent quantity may have observer-dependent coordinate
  values;
- measurement disturbance does not by itself imply ontological creation of
  the measured property;
- universal indication and reference-response laws do not establish faithful
  measurement or calibration without concrete indicated and prepared runs;
- record agreement requires concrete configurations and distinct readers;
  calibrated Everett and Rovelli routes now realize this contract, without
  inferring public availability or the truth of the agreed reading;
- active unfaithfulness is a witnessed wrong indication, not merely the
  negation of a faithful-measurement proposition;
- a universal all-observers-physical law does not establish a physical
  observer unless the observer-role scope is inhabited;
- agreement of all accessible outcomes does not imply full theory identity.

Current maturity note: weak system-scoped observable availability,
observer/procedure/apparatus-grounded operational access, actual performance,
and physical existence are active and independently exercised. The weak
availability contract has an inhabited-sector guard and is realized directly
by Knox 1995 and by forgetful projections from the AMPS 2012 and Ramsey 1950
operational-access adapters; it does not itself introduce an observer,
procedure, measurement, prediction, or existence claim. The former generic
two-agent accessibility contrast, universal performance-support law, and
operational-existence commitment are archived until primary papers earn those
stronger shared propositions. The former broad measurement context is also
archived: value indication, prepared reference calibration, and state change
now have separate exact contracts. The independently earned
`RecordAccessContext` adds actual reader functions on admissible
configurations: a record determines a value only when its compatible
configuration set is inhabited and every member has that value. Agreement,
determination, record refinement, and a calibrated decoding law remain
separate propositions.

Actual finite complex-amplitude Everett and Rovelli clients derive record
agreement from calibrated linear interactions. Rovelli's P-conditioned
account remains distinct from a coherent comparison described by a further
reference observer. An independent common-bias thermometer model rejects
truth from agreement. This is scoped physical record access, not a general
law of information acquisition, public availability, consciousness, or
observer-independent existence. Preparation repeatability, measured-value
creation, and unrestricted intersubjective availability remain open targets.

## Workstream C: Dynamics, Determinism, and Probability

### Dynamics signature

Use histories or a transition relation, not a label:

```lean
structure Dynamics where
  State : Type
  Time : Type
  evolves : Time → State → State → Prop
```

Additional signatures cover histories, laws, interventions, and probability
kernels.

### Distinctions

- forward versus backward determinism;
- local versus global determinism;
- determinism relative to a state description;
- well-posedness versus determinism;
- determinism versus predictability;
- determinism versus computability;
- determinism versus causal explanation;
- deterministic microscopic dynamics with stochastic effective dynamics;
- stochastic representation versus ontic indeterminism;
- epistemic uncertainty versus objective chance;
- probabilities over states, histories, outcomes, or observer information.

### Formal commitments

- unique evolution from complete state data;
- genuine nomological branching from complete state data;
- deterministic refinement of a stochastic description;
- Markov and non-Markov stochastic evolution;
- objective-chance calibration;
- epistemic probability relative to an information state;
- typicality measures distinct from dynamical probabilities.

### Required results

- forward determinism excludes forward branching for the same complete state;
- deterministic dynamics does not imply practical predictability;
- stochastic predictions do not imply ontic indeterminism without a
  complete physical-state premise and a soundness bridge from positive
  support to physical possibility; coverage of all physical possibilities
  runs in the converse direction;
- coarse-graining can map deterministic microdynamics to stochastic
  macrodynamics, once independent primary papers fix the macro-map and the
  induced transition semantics;
- epistemic and objective probabilities can agree numerically while remaining
  semantically distinct.

The former generic existential-lift prototype for the coarse-graining item is
archived rather than counted as completion: its finite countermodel proved a
mathematical possibility but did not determine the physics semantics.

## Workstream D: Locality and Causality

### Separate notions

- local form of dynamical laws;
- finite-speed causal propagation;
- spacelike commutativity or microcausality;
- separability of spatial regions;
- Bell factorizability;
- Bell local causality;
- parameter independence;
- outcome independence;
- no-signalling;
- causal precedence;
- interventionist causal influence;
- physically available or predicted versus actually performed interventionist
  influence;
- common-cause support screening, distinct from probabilistic screening;
- past-supported response dependence and retarded kernels;
- local effective description.

### Required results

- Bell factorizability implies parameter independence and outcome
  independence under explicit probability assumptions;
- no-signalling does not imply Bell locality;
- microcausality and Bell locality are distinct predicates;
- nonseparability does not automatically imply superluminal signalling;
- finite propagation speed does not by itself establish Bell factorization;
- available controlled influence does not imply performed influence, and a
  performed controlled intervention without outcome change does not establish
  influence;
- past-supported response is nonvacuous only with an explicit
  stimulus-response witness;
- retarded response does not imply deterministic uniqueness,
  interventionist influence, or spacetime no-signalling;
- mutually nonlocal charge sectors can obstruct one common local field
  description without violating spacetime no-signalling.

Bell 1964, Aharonov-Bohm 1959, Prandtl 1904,
Garwin-Lederman-Weinrich 1957, Nakano 1956, Kubo 1957, AQFT, relativistic
field theory, and Seiberg-Witten theory become tests of different notions,
not sources for one generic word `locality` or `causality`. Aharonov-Bohm
tests predicted available influence; Prandtl and Garwin-Lederman-Weinrich
independently test performed controlled influence.

The active `Framework/LinearResponseTransport.lean` composition now checks
the Nakano-Kubo boundary directly. Completed transport reaches
`RetardedResponseAt` only through a paper-local response-causality context and
bridge; a finite model with an actual future-directed dependence keeps the
technical route complete while retardedness is false. The framework's kernel
argument therefore remains distinct from causal source and response times.
Ramsey 1950 supplies the independent atomic-physics realization: its first
field pulse, genuinely field-free intermediate phase, second pulse,
successive-evolution amplitude, and final transition probability give a
nonvacuous retarded dependence on the ordered beam regions without inventing
an integral response kernel. An ordered-pulse/readout countermodel keeps both
occurrences while withholding the evolution calculation and its dependence.

## Workstream E: Theory, Model, and Description Relations

### Relations

- same physical system;
- same physical possibility;
- definitional equivalence;
- mathematical equivalence;
- empirical equivalence in an observable sector;
- state-space equivalence;
- dynamical equivalence;
- exact physical duality;
- regime-limited correspondence;
- approximation;
- reduction;
- emergence;
- reinterpretation;
- change of variables;
- gauge equivalence.

Each relation is parameterized by scope, regime, state correspondence,
observable correspondence, and directionality.

### Required rules

- exact physical duality entails scoped empirical equivalence only when the
  observable dictionary is total in that scope;
- empirical equivalence does not entail physical identity;
- approximation is generally directional;
- exact equivalence is symmetric only when inverse state and observable
  correspondences are supplied;
- equality of spectra or symmetries is evidence, not sufficient proof of
  physical equivalence;
- local descriptions of one system need not share elementary ontology.

## Workstream F: Scale, Regime, Limits, and Idealization

### Generic concepts

- parameterized family of systems or descriptions;
- validity regime;
- controlled error estimate;
- limiting system;
- convergence of selected observables;
- uniform versus pointwise approximation;
- singular limit;
- noncommuting limits;
- extrapolation beyond controlled regime;
- idealization and de-idealization.

### Named paradigms

- thermodynamic limit;
- infinite-volume limit;
- continuum limit;
- classical and semiclassical limits;
- weak- and strong-coupling limits;
- large-`N` limit;
- decoupling limit;
- hydrodynamic and long-distance limits.

### Required distinctions and results

- the limiting theory is not definitionally identical to any finite member;
- convergence of selected observables does not imply total theory
  equivalence;
- nonanalytic phase transitions may occur only in an idealized limit while
  finite systems retain physically relevant precursors;
- order of limits is explicit data;
- a controlled approximation requires a regime, an actual target prediction
  in the selected sector, and an accuracy relation;
- existence of a formal limit does not by itself justify physical
  extrapolation.

## Workstream G: Reduction, Emergence, and Effective Autonomy

### Reduction variants

- definitional reduction;
- derivational reduction using bridge principles;
- approximate reduction;
- limiting reduction;
- sector reduction;
- coarse-grained reduction;
- explanatory reduction.

### Emergence variants

- novel effective behavior;
- robustness under microscopic variation;
- multiple realization;
- universality;
- singular-limit emergence;
- autonomous effective laws;
- ontological emergence as a stronger optional commitment.

### Required results

- derivability under bridge assumptions is distinct from definitional
  identity;
- universality can yield effective autonomy while remaining compatible with
  microscopic realization;
- multiple realization obstructs a unique inverse reduction map;
- singular limits can explain novelty without implying that finite systems
  literally possess limiting singularities;
- emergence and reduction are not formal negations of one another.

No single definition called `Emergent` should silently combine these claims.

## Workstream H: Effective Theory and Renormalization Group

### Abstract RG vocabulary

- scale-indexed descriptions;
- coarse-graining transformations;
- effective couplings and observables;
- composition of scale transformations;
- fixed points;
- relevant, irrelevant, and marginal directions;
- universality classes;
- matching between effective descriptions;
- scheme dependence and invariant content.

### Paradigm-level claims

- low-energy insensitivity to irrelevant microscopic details;
- effective validity in a scale regime;
- universality as shared long-distance behavior;
- RG flow as relation among descriptions, not necessarily literal temporal
  evolution;
- fixed-point descriptions and scale invariance;
- distinction between exact RG identities and truncation-dependent
  calculations.

### Required results

- coarse-graining composition induces a directed description relation;
- fixed points are invariant under the represented RG transformation;
- observable-sector universality follows only from a preservation theorem;
- scheme-dependent coordinates do not by themselves define physical
  observables;
- completion of a finite-order calculation does not establish control of its
  omitted remainder;
- empirical adequacy does not establish truncation control;
- strict convergence and asymptotic usefulness remain distinct propositions;
- truncation control yields controlled prediction only through an explicit
  regime-, observable-, and accuracy-indexed bridge;
- RG flow does not automatically prove ontological elimination of
  microscopic degrees of freedom.

Concrete beta functions and path integrals belong to QFT or statistical
mechanics adapters.

## Workstream I: Classical and Quantum Paradigms

`Classical` and `Quantum` must not be bare enum values. They are families of
features that need not coincide in every formalism.

### Classical features

- Boolean or jointly decidable event structure;
- commutative observable sector;
- noncontextual value assignment where applicable;
- deterministic or stochastic classical dynamics;
- observer-independent state attribution;
- phase-space or trajectory realization in technical adapters.

### Quantum features

- incompatible observables;
- noncommutative representation where applicable;
- superposition and interference;
- contextuality;
- entanglement and nonseparability;
- probabilistic measurement outcomes;
- unitary state evolution;
- operational state preparation and measurement.

### Relations

- classical limit;
- semiclassical approximation;
- decoherence-based effective classicality;
- restriction to a commutative observable sector;
- coarse-grained classical behavior;
- correspondence of predictions.

### Required cautions

- quantum theory is not definitionally indeterministic;
- unitary evolution and stochastic outcomes concern different relations;
- classical mechanics is not definitionally predictable;
- decoherence does not by itself solve every interpretation of measurement;
- a classical limit requires specified states, observables, regime, and
  convergence notion.

Interpretations of quantum mechanics are represented later as distinct sets
of commitments over this neutral core, not as constructors of one enum.

## Workstream J: Symmetry, Gauge, and Representation Redundancy

### Distinctions

- physical symmetry;
- descriptive symmetry;
- gauge redundancy;
- covariance;
- invariant observable;
- representational surplus;
- global and local symmetry;
- exact, anomalous, emergent, and spontaneously broken symmetry.

### Required results

- gauge-related mathematical states represent one physical state only under
  an explicit gauge-interpretation principle;
- covariance of equations is not automatically a substantive physical
  symmetry;
- invariant observables descend to equivalence classes;
- spontaneous symmetry breaking concerns states and phases, not simply
  failure of equations to be symmetric;
- a moved-state witness counts as phase-relative spontaneous breaking only
  when both the original and transformed endpoints remain admissible in the
  declared phase scope;
- anomaly claims distinguish classical symmetry from quantum obstruction.

## Workstream K: Spacetime and Equivalence Principles

### Spacetime commitments

- event and causal structure;
- coordinate representation;
- reference frames and observers;
- dynamical versus fixed background structures;
- local versus global spacetime properties;
- general covariance;
- background independence;
- relational and substantival interpretations.

### Equivalence principles

Formalize separately:

- universality of free fall or weak equivalence principle;
- local Lorentz invariance;
- local position invariance;
- Einstein equivalence principle;
- strong equivalence principle.

The active implementation assigns separate proof-free contexts to test-body
free fall, its self-gravitating extension, local nongravitational experiments,
and local gravitational experiments. Einstein and strong equivalence compose
those clauses without forcing their physical types to coincide. Each
definition states only the bodies, experiments, locality data, and
gravitational self-energy assumptions that its own clause uses.

### Required results

- a conditional weak-equivalence formula does not by itself establish that
  its scope contains a trial and two distinct test bodies;
- conditional local Lorentz and local position formulas do not by themselves
  establish an actual nongravitational experiment, a distinct-frame
  comparison, or a distinct-place comparison;
- nonvacuous Einstein equivalence requires all three witnessed comparison
  scopes, not merely the conjunction of their universal conditionals;
- weak equivalence does not by itself imply the Einstein equivalence
  principle;
- separate universality within the test-body and self-gravitating-body classes
  does not supply the cross-class free-fall agreement required by strong
  equivalence;
- the strong-equivalence conjunction does not become substantive until the
  combined free-fall class contains an actual test-body/self-gravitating-body
  comparison and the gravitational-experiment clause contains an actual
  distinct-place comparison;
- a witnessed unequal result for one local gravitational experiment at two
  distinct places refutes the gravitational-experiment clause, while not by
  itself refuting Einstein equivalence or supplying a free-fall violation;
- general covariance does not by itself imply background independence;
- coordinate dependence does not imply observer dependence of the represented
  physical quantity;
- local inertial behavior does not erase global curvature;
- strong equivalence is strictly stronger only under explicit scope
  assumptions.

GR and alternative-gravity modules supply concrete realizations.

## Workstream L: Statistical and Thermodynamic Paradigms

### Concepts

- microstate and macrostate;
- coarse-graining;
- ensemble and individual-system claims;
- equilibrium;
- typicality;
- ergodicity;
- entropy notions;
- irreversibility;
- thermodynamic limit;
- phase and phase transition;
- fluctuations and finite-size effects.

### Required distinctions

- ensemble probability versus objective single-system chance;
- typicality versus dynamical probability;
- microscopic reversibility versus macroscopic irreversibility;
- finite-system crossover versus limiting nonanalyticity;
- thermodynamic entropy versus information-theoretic entropy;
- equilibrium definition versus equilibration theorem.

Current realization: the active fluctuation core retains the directed
production-pairing and ensemble/pathwise distinction independently exercised
by Crooks 1999 and Evans-Cohen-Morriss 1993. Directed pairing is explicitly
weaker than involutive reversal. A separate pure-Lean
`WeightedReversalContext` now retains actual admissible observations, an
actual reversal, and their statistical weights. Closed reversal pairs and
unequal weights are distinct propositions; invariant weights exclude the
asymmetry. ECM 1993 and GC 1995 independently realize this context through
actual finite-event probabilities and their source-specific reversals.
The technical layer derives the probabilities from weights and derives
statistical preference only with a ratio bound. Unequal probability is not
microscopic irreversibility, a pathwise entropy law, or a universal temporal
orientation. Uniform long-time estimates require one set of bounds for the
whole observation family, not separately chosen bounds at each time.
The finite-resolution realization also uses `ScaleAndRegime`'s controlled
approximation semantics: the exact target is the computed event log ratio,
the approximation is a selected central exponent, and their agreement is
derived from an actual error bound. Validity alone supplies no agreement.
An inhabited finite bin need not give a possible exact-center observation.
ECM's actual contraction spread and GC's actual bin radius independently
realize the bound. A genuine long-time application distinguishes increasing
observation duration from a bare family index. Fixed resolution need not
vanish after normalization; sublinear log error can suffice even without a
uniform multiplicative correction. These technical realizations import the
existing paradigm rather than move probability calculations into it.
Jarzynski 1997 and Crooks 1999 independently
realize the separate exact identity-to-average-bound contract through an
explicit convexity bridge. A separate pointwise statistical second-law
contract requires process admissibility, a defined entropy-change account,
statistical scope, and nonnegative change; Bekenstein 1973 and Hawking 1975
independently realize it through generalized-entropy balance. It is not an
ensemble or pathwise law. Boundary-selected arrows, pathwise work bounds,
finite-sample reliability, and weak-coupling qualifications remain
paper-local; the former broad unions are executable only under `deprecated/`.

## Workstream M: Cosmological Paradigms

### Concepts

- internal observers;
- horizon-limited accessibility;
- global versus local observables;
- initial-condition explanation;
- typicality and cosmological measures;
- anthropic or observer-selection conditioning;
- cosmic variance;
- model underdetermination from one observable universe;
- background and perturbation splits;
- effective descriptions across cosmological epochs.

### Required cautions

- selection conditioning is not automatically causal explanation;
- probability over an ensemble of universes differs from uncertainty about
  one universe;
- inaccessible regions are not definitionally unphysical;
- global descriptions and observer-accessible descriptions may have different
  empirical content without logical contradiction.

Current status: cosmic variance, selection conditioning, and measure/clock
dependence are active and paper-tested. A narrower system-scoped observable-
availability relation is active and tested by Knox 1995, AMPS 2012, and Ramsey
1950; it deliberately says nothing about horizons, observers, procedures,
predictions, or global-world identification. The former generic horizon-access
prototype was archived because Guth 1981 and Knox 1995 do not realize one
common two-world observational-equivalence contract. Guth now has paper-local
radial causal reachability derived from the actual flat radiation geometry,
including the open particle-horizon interior and a fixed-emission
particle-horizon/event-horizon distinction. This does not yet realize a shared
observational-equivalence or operational measurement contract. A general
horizon-limited accessibility paradigm remains a future paper-first target.

## Workstream N: Evidence, Prediction, and Explanation

### Evidence

- direct measurement;
- indirect detection;
- robustness across models;
- novel prediction;
- accommodation;
- no-alternative reasoning;
- explanatory coherence;
- analogue and simulation evidence;
- model-scoped computational evidence;
- selected versus exhaustive validation;
- mathematical consistency.

### Explanation

- causal;
- mechanistic;
- unificatory;
- structural;
- symmetry-based;
- renormalization-group or universality explanation;
- limiting explanation;
- dual description.

The layer should formalize what premises each explanatory pattern requires,
not decide globally which account of explanation is correct.

Required distinctions:

- prediction from explanation;
- empirical success from truth;
- consistency from existence;
- evidence for a theory from evidence for a particular model;
- evidence for equivalence from proof of equivalence.
- computational support from mathematical proof;
- mathematical proof from physical establishment;
- validation in one regime from support transferred to another regime.

Current realization: accessible obtained support for a model is the common
core. Model-to-theory transfer, independent-route robustness, and explicit
model exclusion are separate exact contexts, and theory truth is not stored
in any of them. This prevents a model-only experiment from manufacturing
theory, exclusion, independence, or truth relations merely to satisfy an
adapter type.

Explanation now follows the same exact-context discipline. Naturalness-based
fine tuning, model/initial/mechanism scope, selected-target production, and
side-effect viability are separate proposition-valued contracts. Guth 1981
and Albrecht-Steinhardt 1982 independently realize all three argumentative
routes through separate adapters. The shared inflationary-patch framework
uses only target-production semantics, while bubble-transition completion
uses only viability semantics. The former broad union is archived, and finite
countermodels show in both directions that solution and viability do not
entail one another.

## Competing Philosophical Positions

Positions are defined as conjunctions or implications over neutral concepts,
never as proof-free labels.

Examples to develop only after the neutral modules are stable:

- scientific realism;
- entity realism;
- structural realism;
- constructive empiricism;
- instrumentalism;
- operationalism;
- reductionism;
- emergentism;
- relationalism;
- substantivalism;
- observer-relative interpretations;
- major quantum interpretations.

Current status: no generic agent-level acceptance module is active. The first
prototype was archived after it acquired no semantic clients and had no
primary-source basis for author-level commitments. Reintroduction requires
source-grounded, independently reused formal relations rather than a catalog
of position labels.

There is no globally selected position. A paper or domain may assume a
specific commitment through an explicit theorem parameter.

## Domain Adapter Strategy

Each technical domain receives a small adapter rather than inheriting an
all-purpose profile:

```text
PhysicsLogic/ClassicalMechanics/Paradigm.lean
PhysicsLogic/StatisticalMechanics/Paradigm.lean
PhysicsLogic/Quantum/Paradigm.lean
PhysicsLogic/QFT/Paradigm.lean
PhysicsLogic/GeneralRelativity/Paradigm.lean
PhysicsLogic/StringTheory/Paradigm.lean
PhysicsLogic/Cosmology/Paradigm.lean
```

An adapter:

1. maps domain types to neutral philosophical roles;
2. states bridge principles;
3. proves realization theorems;
4. records which notions remain interpretation-dependent;
5. contains no paper provenance.

Examples:

- Hamiltonian flow realizes forward determinism only when existence and
  uniqueness hypotheses are supplied;
- unitary quantum evolution realizes deterministic state evolution, while a
  separate measurement model realizes outcome probabilities;
- AQFT microcausality realizes one locality notion, not Bell locality;
- an RG transformation realizes scale-dependent description flow;
- a validated numerical prediction realizes scoped computational support but
  not proof, physical establishment, or regime transfer without separate
  bridges;
- a Lorentzian metric realizes causal structure;
- a diffeomorphism quotient realizes physical equivalence only under a
  gauge-interpretation principle.

## Paper Integration Strategy

Papers consume paradigm commitments through explicit bridges:

- Witten 1982: deformation invariance, finite/infinite-volume transport, and
  boundary-condition independence;
- Bell 1964: Bell locality, causal influence, determinism, and operational
  predictions;
- Maldacena 1997: exact duality, approximation, decoupling, and physical
  identity of descriptions;
- Seiberg-Witten 1994: local description, mutual nonlocality, dual variables,
  and reduction to an effective theory;
- Komargodski-Schwimmer 2011: effective descriptions, weak spectators,
  RG flow, and monotonicity;
- AMPS 2012: observer accessibility, effective locality, unitarity, and
  horizon descriptions;
- generalized symmetries: observability, defects, symmetry action, and
  anomaly;
- Witten 1998: mathematical/physical observable dictionary and conditional
  boundary/bulk equivalence.
- Fermi-Pasta-Ulam 1955, Zabusky-Kruskal 1965, Lorenz 1963, Metropolis et al.
  1953, and Creutz 1980: finite computational support, selected validation,
  explicit open checks, nonproof, and bounded regime transfer.

Papers test the foundation but do not define its general philosophy.

## Verification and Policy

Add dedicated checks:

```bash
python3 scripts/check_sources.py
python3 scripts/check_policy.py
lake build PhysicsLogic
lake env lean scripts/CheckFormalLogic.lean
```

Policy rules:

- no `sorry`, `admit`, or custom axioms;
- no proof-carrying structures supplying commitments;
- no enum-to-`Prop` registry of philosophical labels;
- no technical-domain imports in philosophy or paradigm;
- no universal default philosophical instances;
- every accepted position has a substantive definition;
- every overloaded term has separately named variants;
- every cross-layer inference uses an explicit bridge proposition;
- every major implication has an axiom audit;
- every claimed non-implication has a checked countermodel where feasible;
- all source claims are anchored and classified.

## Milestones

### Milestone 0: Constitution

Deliver:

- import-boundary policy;
- concept-dossier template;
- source protocol;
- naming conventions;
- distinction checklist;
- paradigm policy script skeleton.

Exit condition:

- empty labels and domain imports are mechanically rejected.

### Milestone 1: Representation and Observability

Deliver:

- neutral physical and theoretical vocabularies;
- representation, observable, measurement, and outcome relations;
- exact, approximate, and partial empirical adequacy;
- isomorphism-versus-physical-equivalence countermodel;
- adapters for one classical and one quantum example.

Exit condition:

- a mathematical operator can be connected to a physical observable only by
  an explicit bridge.

Current realization: `Philosophy/MathematicsAndNature.lean` makes the
faithfulness bridge proposition-valued and nonvacuous. `AssignmentSoundAt`
retains the universal law, and every application now consumes the complete
state-and-quantity representation setup rather than only a state relation.
`FaithfullyRepresentsAt` additionally requires one complete state, quantity,
assignment, and represented-value instance that contains no physical-value
conclusion. `UnfaithfullyRepresentsAt` requires a positive wrong-value witness.
Rabi 1939 and Penzias-Wilson 1965 supply
independent positive experimental adapters; Bohm 1952 Part II supplies active
quantum unfaithfulness. Assignment-free and wrong-assignment countermodels
block both vacuous and unsound upgrades. Former converse-coverage and value-
functionality prototypes are archived until independent papers determine
their physical scope.

`Philosophy/Observability.lean` now keeps weak system-scoped observable
availability, operational access, performed measurement, and
observer-independent physical existence in exact separate contexts. The
availability sector is nonvacuous only with an actual available quantity;
operational access projects to it for a fixed agent, but the converse is not
built in. Ramsey 1950 realizes access without dummy performance or existence
relations and projects its selected splitting to availability; AMPS 2012
realizes access, separately optional performance, and the same weak
projection; Knox 1995 realizes only sky-scoped multipole availability; Rabi
1939 and Fixsen et al. 1996 combine access and performance only through the
operational-value interface; and Penzias-Wilson 1965 independently earns the
physical-existence conclusion after calibrated interpretation. Finite
countermodels block empty-sector promotion, bare availability-to-access or
availability-to-existence promotion, both directions between access and
performance, and either from following from physical existence.

`Framework/ResonantTransitionSpectroscopy.lean` now exercises the access
boundary through both AMO clients. Completed technical extraction reaches
`OperationallyAccessible` only through an explicit paper-local procedure and
apparatus bridge. Rabi's extracted moment value and accessed physical quantity
remain differently typed, while Ramsey's extraction retains its access
witness directly. A finite model completes spectroscopy with an extracted
quantity but no measuring procedure, blocking any name-based promotion.

`Paradigm/ParticleContent.lean` now supplies a complementary representation
result for nonstationary quantum field theory. It holds the physical state and
system fixed, requires two distinct physically applicable particle
descriptions, and separates positive occupation from the additional nonvacuum
interpretation needed to refute vacuum-status invariance. Parker 1969 and
Hawking 1975 independently realize the core through expanding-universe
initial/observation-time and black-hole incoming/outgoing descriptions. A
finite countermodel blocks the inference from two descriptions and positive
occupation alone. `Framework/BogoliubovParticleProduction.lean` now exposes the
corresponding composition theorem: completed technical production reaches the
paradigm result only after a paper supplies its system, two distinct
applicable descriptions, and vacuum, occupation, positivity, and nonvacuum
bridges. Its own countermodel completes the technical route while both
description-relative vacuum predicates remain true, and the Parker client
demonstrates why a description cannot be identified with its selected mode.

### Milestone 2: Dynamics and Probability

Deliver:

- determinism, branching, predictability, stochasticity, objective chance,
  epistemic probability, and typicality;
- implication and non-implication theorems;
- classical, quantum, and statistical adapters.

Exit condition:

- the library cannot infer ontic indeterminism from a stochastic prediction
  alone.

### Milestone 3: Observer and Measurement

Deliver:

- distinct apparatus, agent, frame, and internal-observer roles;
- accessibility, records, disturbance, context, and backreaction;
- QM, GR, and cosmology adapters.

Exit condition:

- observer dependence, coordinate dependence, and measurement dependence are
  formally distinct.

Current realization: `Paradigm/ExperimentalInference.lean` now supplies the
missing bridge from calibrated records through witnessed control results and
scoped alternative exclusions to separately interpreted physical detection.
Wu 1957, Rabi 1939, Penzias-Wilson 1965, and Fixsen et al. 1996 exercise it
across three domains. Calibration, accuracy, selected exclusion, exhaustive
exclusion, detection, unique identification, model discrimination, and truth
remain distinct unless explicit bridges are supplied.

`Philosophy/Measurement.lean` separately retains three measurement-run contracts:
indication plus premeasurement value possession, prepared reference
calibration, and performed state change. Empty-run countermodels separate
universal indication correctness from faithful measurement and universal
reference response from calibration. Wu 1957 realizes prepared gamma
calibration, Bohm 1952 realizes an actively unfaithful contextual momentum
run, and Heisenberg 1927 realizes intervention-induced state disturbance.
Its fourth, independently earned record-access contract uses actual readout
functions, inhabited record fibers, and value determination over compatible
configurations. Everett and Rovelli supply independent calibrated quantum
clients, and classical common-bias readings test the same public interface.
This does not reactivate the former union's zero-client preparation
repeatability, measured-value creation, or public-availability extensions.

`Paradigm/UncertaintyAssessment.lean` now supplies the complementary scope
logic for reported uncertainties. Rabi 1939, Fixsen et al. 1996, Riess et al.
1998, and Perlmutter et al. 1999 distinguish selected source assessment,
stability, relevance-complete assessment, remaining unquantified sources, and
statistical coverage. In particular, stability under named checks is neither
exhaustive source closure nor a coverage theorem.

### Milestone 4: Locality and Causality

Deliver:

- separate locality notions;
- separate available or predicted interventionist influence from performed
  interventionist influence;
- nonvacuous retarded-response semantics with kernel-support calculations;
- Bell implication results and no-signalling countermodels;
- QFT, Bell, Nakano, Kubo, and Seiberg-Witten adapters.

Exit condition:

- no technical module can use an unqualified generic `Locality` proposition.

### Milestone 5: Limits and Idealization

Deliver:

- regime, approximation, error, limit, singularity, and order-of-limits
  framework;
- thermodynamic, continuum, infinite-volume, semiclassical, and large-`N`
  interfaces;
- statistical mechanics, QFT, and string adapters.

Exit condition:

- finite-system claims and limiting-system claims cannot be silently
  identified.

Current realization: `Paradigm/LargeParameterLimit.lean` now separates the
neutral logic of a genuinely varying parameter-indexed family, a nonempty
observable sector, and nonvacuous asymptotic organization from the
fixed-rescaled-coupling and topological-suppression structure of
`Paradigm/LargeRankLimit.lean`. Stanley 1968 supplies the independent
statistical-mechanics realization and keeps its assembly calculation and
noncritical free-energy convergence paper-local; that result neither becomes
exact at finite spin dimensionality nor settles the critical-index order of
limits. The former generic observable-sector limit prototype was demoted after
the client audit showed that its eventual exact-equivalence semantics did not
represent Stanley's value-level convergence and had no second established
paper client.

Strominger-Vafa 1996 adds the independent string-theory realization of the
neutral large-parameter contract. Its electric-charge family actually varies,
its elliptic-genus-growth sector is inhabited, and the symmetric-product copy
number retains the real nonleading `+1` correction. The suppression result is
only leading large-charge agreement; an explicit countermodel blocks exact
finite-charge entropy equality. Witten 1982 separately realizes the neutral
finite-volume transfer contract with a nonempty supersymmetric periodic
regulator family, actual ground-energy convergence, and an independent
zero-energy preservation bridge. His Appendix A pattern is retained as a
countermodel: supersymmetry can be broken in every finite volume and restored
in the infinite-volume limit.

The idealization client audit then narrowed the active shared contract to
translated de-idealization with distinct source and target regimes. BCS 1957
and BGK 1957 require a genuine cross-regime relation; Prandtl 1904 and
Oppenheimer-Volkoff 1939 realize the same contract with equal regimes. The
one-client same-property and generic limiting-explanation prototypes remain
archived. The old generic iterated-limit prototype was replaced only after
three original sources independently earned the typed
`Paradigm/OrderedLimits.lean` contract: Stanley 1968 names critical versus
infinite-component candidate orders without establishing their commutation,
Mermin-Wagner 1966 establishes the infinite-volume then zero-field magnetic
limit, and Witten 1995 establishes circle decompactification before strong
coupling with an explicit scaled-K3 applicability assumption. Wetterich 1993
adds a fourth original family through the literal exponential regulator
profile and inverse average propagator: the preferred `beta = 1` shape has
commuting masslike limits, while `beta = 2` has independently established
divergent and finite outcomes in the two orders. The contract separates
candidate values from established ordered outcomes, requires an actual
reversed outcome before nonvacuous commutation, and rules out simultaneously
certifying commutation and noncommutation. BCS's distinct source-specific
finite-temperature formal limit remains paper-local.

The thermodynamic accumulation contract additionally requires an actual
finite-stage exceptional point in every selected containing neighborhood.
An inhabited countermodel with an improper always-true eventuality, an
empty selected zero set, and a genuine control-region zero blocks fabricated
partition-zero accumulation despite superficially satisfied eventuality.

The scale-and-regime client audit then exposed a vacuity in the shared
controlled-approximation proposition: directional agreement was automatically
true for an empty observable sector or a target description with no
predictions. The active contract now requires one actual target prediction in
the selected sector. Maldacena 1997, GKP 1998, and Blatt-Jackson 1949 construct
source-backed witnesses; Blasius 1908 carries one in its explicitly scoped
separation-time assessment; Smoluchowski 1906 directly supplies the exact
collision-angle cosine-loss prediction, the distinct quadratic surrogate,
valid small-particle regime, and explicit error tolerance while refuting
zero-tolerance exactness; and Wetterich 1993 retains the witness and
quantitative agreement as missing premises rather than paper outputs.

The representation client audit applies the same discipline without
conflating exact equivalence with approximation. `SamePredictionsAt` records
the possibly vacuous extensional relation. `EmpiricallyEquivalent` additionally
requires a common selected prediction, while `EmpiricallyAdequate` requires an
active prediction and checked agreement with physical outcomes. Finite
countermodels reject empty-sector and predictionless upgrades. The stronger
contract is realized by independent papers in statistical mechanics, quantum
foundations, holography, and nuclear EFT.

### Milestone 6: Reduction, Emergence, Effective Theory, and RG

Deliver:

- distinct reduction and emergence variants;
- coarse-graining and abstract RG;
- universality and effective-autonomy theorems;
- stat-mech and QFT adapters.

Exit condition:

- universality, reduction, and ontological emergence remain independent
  commitments unless explicit bridges are supplied.

Current realization: Forster-Nelson-Stephen 1977 and Blatt-Jackson 1949 now
independently realize derivational reduction together with autonomous
multiple realization in dynamic critical phenomena and nuclear scattering.
Both adapters retain explicit derivation bridges, distinct realizers, and
robust selected behavior. Neither promotes a two-realizer comparison into an
unrestricted law, while Hohenberg-Kohn 1964 separately realizes strict unique
microreduction on its nondegenerate fixed-particle-number domain.

The RG part is connected to the technical framework at one precise boundary.
Wegner-Houghton 1973 and Wetterich 1993 independently turn an established
exact regulated full-flow output into `ExactInfinitesimalGeneratorAt` through
paper-local interpretation bridges. Exact technical flow alone is
insufficient, as witnessed by a framework countermodel. The composition stops
before finite integration: Wegner-Houghton explicitly leave that step
prospective, while Wetterich reaches it only through separate endpoint,
initial-value, and complete-solution premises.

### Milestone 7: Classical and Quantum

Deliver:

- feature-based classical and quantum paradigms;
- measurement/evolution separation;
- classical-limit and effective-classicality interfaces;
- interpretation profiles built from substantive commitments.

Exit condition:

- neither `Classical` nor `Quantum` is represented as an unexplained label.

Current realization: `Paradigm/ClassicalQuantum.lean` now separates
controlled classical recovery from exact replacement of the quantum
description. Feynman 1948 realizes effective-but-not-exact recovery through
finite-small-Planck stationary phase, with exact stationarity reserved for the
zero-Planck limit. GRW 1986 independently realizes it through a phase-space
equation retaining small stochastic diffusion in addition to classical
Liouville drift. Kubo 1957 adds a third realization in statistical mechanics:
its quantum oscillator factor, selected zero-Planck limit, kernel-limit
calculation, and explicit bridge recover only the classical equilibrium
correlation relation. It does not assert failed exact replacement.
Maldacena 1997 adds the independent string-gravity realization: the selected
quantum bulk description recovers one classical supergravity observable only
after admissible boundary data, controlled large rank, a calculated local
process, the source's proper-energy window, and a separate correctness bridge
are supplied. Neither exact full duality nor global classical replacement is
inferred. A finite countermodel retains large-rank reliability while the
proper-energy window, and therefore the classical recovery, fails.
The module now also separates controlled predictive approximation from its
classical interpretation. Maldacena's singleton local-observable sector and
Gubser-Klebanov-Polyakov's inhabited variation sector independently realize
the prediction-grounded route: distinct quantum and supergravity
descriptions, nonvacuous target prediction, controlled agreement, and a
separate classical-supergravity behavior bridge are all required before
recovery is established. A value-bearing countermodel keeps a genuine
prediction match while denying classical behavior, so approximation is not
silently promoted into a classical ontology or global correspondence.
Countermodels show that controlled recovery does not itself
refute exact replacement, failed exact replacement does not establish
recovery, a kernel-limit calculation does not supply its classical conclusion
without the bridge, and selected effective classicality does not imply a
global result.
Broader feature families remain immature until further independent papers
require them.

The independently sourced dimensional-analysis realization now spans fluid
turbulence, gravitational entropy, and nuclear effective field theory.
Epelbaum-Gloeckle-Meissner 1998 retains both original ratios
`Q / Lambda_chi` and `mu / Lambda_chi`, the independent low-energy
constants, the positive chiral vertex bound, and a genuine derivative-contact
correction. Dimensional admissibility, an open contact coefficient, physical
coefficient determination, a normalized potential, and nonperturbative
few-nucleon iteration remain separate propositions.

### Milestone 8: Spacetime and Equivalence Principles

Deliver:

- observer frames, covariance, background structure, and causal spacetime;
- WEP, local Lorentz invariance, local position invariance, EEP, and SEP;
- GR and alternative-gravity adapters.

Exit condition:

- general covariance, background independence, and equivalence principles
  cannot be conflated.

Current realization: the active equivalence layer now uses separate exact
contexts for test-body free fall, extended self-gravitating free fall, local
nongravitational experiments, and local gravitational experiments. Einstein
1911 and 1916 realize only witnessed weak-equivalence scope; Nordtvedt 1968
and Eardley 1975 realize independent strong-equivalence failure modes. Hughes,
Robinson, and Beltran-Lopez 1960 and Pound-Rebka 1960 add the complementary
experimental boundary: a finite selected-model anisotropy bound and a
controlled finite-uncertainty redshift agreement support their models without
being promoted to exact local invariance principles. Covariance now likewise
uses separate exact law-form and physical-redescription contexts. Einstein
1905 realizes both through distinct adapters; Minkowski 1908, Einstein 1916,
and the shared inertial-frame framework consume only the law-form contract.
The former law/representation/observable union is archived.
Background semantics are split in the same way: physical/dynamical/fixed/
governed structure forms the base contract, while source response is a
separate extension and law covariance remains independent. VacuumMetricDynamics
uses only the base, Einstein 1916 uses the source extension, and Rosen 1940
composes the base with a separate law-covariance result. The former combined
background/covariance/source context is archived.

### Milestone 9: Statistical and Cosmological Paradigms

Deliver:

- micro/macro, ensemble, typicality, irreversibility, and thermodynamic limit;
- horizon accessibility, cosmic variance, measure, initial conditions, and
  selection effects;
- statistical mechanics and cosmology adapters.

Exit condition:

- ensemble probabilities, typicality, and observer-selection probabilities
  remain formally distinct.

Current realization: the statistical lane now distinguishes scoped
entropy-as-information, pointwise statistically qualified entropy
nondecrease, exact versus neighborhood recurrence, ensemble versus pathwise
production laws, directed production pairing versus involutive reversal, and
exact exponential-work identities versus average bounds.
Crooks 1999 and Evans-Cohen-Morriss 1993 independently realize the production
context, while Jarzynski 1997 and Crooks 1999 independently realize the exact
two-relation work context. Bekenstein 1973 and Hawking 1975 independently
realize the pointwise statistical law without promoting it to either
production-law category. Evans-Cohen-Morriss 1993 and Gallavotti-Cohen 1995
now independently realize a narrow temporal-asymmetry contract: reversible
dynamics, an actual selected nonequilibrium preparation, paired observations,
separately represented probability weights, and a source-qualified directional
preference. Finite countermodels separate the pair from the preference, the
preference from the preparation, the actual reversal pair from an unpaired
candidate, the represented weights from bare labels, and selected bias from
reversible dynamics. A realized statistical direction need not violate
reversal symmetry, and unequal numerical weights require a separately
supplied asymmetric-preference bridge. Neither paper thereby proves universal
entropy increase, an exact finite-time identity, or a pathwise second law.
Pathwise work bounds,
finite-sampling reliability, coupling scope, time-symmetric driving, and the
former zero-client initial/final-boundary union remain paper-local or archived.

The cosmological lane separates ensemble targets, possible realizations,
instrumental noise, sampling variation, weak sky-scoped observable
availability, and independent replication. Knox 1995 and
Scott-Srednicki-White 1993 independently realize the one-sky sampling
distinction. Knox additionally realizes only the weak inhabited multipole
availability sector; it is not a horizon, observer, or global-world
equivalence theorem. Observer conditioning and measure/clock dependence remain
paper-local in Weinberg 1987 and Linde-Linde-Mezhlumian 1993 because their
former generic wrappers had no independent second client.

### Milestone 10: Paper Integration

Deliver:

- migrate only demonstrated paper-local bridges to shared modules;
- update source maps and coverage proofs;
- add cross-paper tests showing genuine reuse;
- retain paper-specific commitments locally.

Exit condition:

- at least one paper in each major technical domain uses the foundation
  without losing its original epistemic qualifications.

## Definition of Completion

The philosophy and paradigm foundation is mature when:

- all planned concept families have substantive Lean semantics;
- central implications and non-implications are checked;
- disputed positions coexist without a hidden preferred doctrine;
- mathematical representation and physical observability are formally
  separated and explicitly bridged;
- technical domains import the foundation without reverse dependencies;
- domain adapters demonstrate usefulness across classical, quantum,
  relativistic, statistical, field-theoretic, string-theoretic, and
  cosmological contexts;
- paper formalizations use the shared concepts where justified;
- source, policy, build, and axiom audits pass;
- no major physical argument depends on an ambiguous label such as
  `deterministic`, `local`, `observable`, `classical`, `reduction`, or
  `equivalent` without a precise definition and scope.

This completion criterion is intentionally stronger than having a directory
of philosophical terminology. The layer is successful only when it improves
the precision and auditability of actual physics formalizations.
