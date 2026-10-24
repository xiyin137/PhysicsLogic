# Philosophical Positions as Formal Commitments

The position modules do not introduce an enum of philosophical schools. Each
position is a conjunction of neutral semantic relations whose content remains
unchanged when the conventional label is renamed.

## Archived agent-level commitments

The former `Philosophy/EpistemicPositions.lean` prototype combined
agent-level theory acceptance, truth commitment, adequacy-only commitment,
instrumental use, structural realism, entity realism, and operational
existence. A repository-wide client audit found that no active paper,
framework, or non-aggregate foundation module used those predicates. The
prototype also had no archived primary-source basis for attributing such
commitments to an author. It is therefore preserved only under
`deprecated/paradigm-prototypes/PhysicsLogic/Philosophy/`.

The active library does not infer an author's realism, instrumentalism, or
truth commitment from successful calculation, tentative language, or
paper-local interpretation. A future active commitment module must begin from
primary philosophical sources and demonstrate independent semantic use before
reintroducing shared vocabulary.

## Procedure-grounded physical meaning

`Philosophy/Observability.lean` separately represents whether a concept has
physical meaning and whether a procedure is specified for it. A necessity
bridge runs from meaning to a procedure; a grounding bridge runs in the other
direction. Neither implication follows from the two bare relations.

Heisenberg 1927 realizes this distinction for electron position and the
selected gamma-microscope procedure. Einstein 1905 independently realizes it
for distant frame time and the selected light-clock synchronization
arrangement. These are paper-scoped operational-definition claims, not an
inference that all physical existence is operationally accessible. The former
generic operational-existence commitment had no paper or framework client and
is archived under `deprecated/paradigm-prototypes/` pending source-grounded
reuse.

The same module keeps operational access, actual measurement performance, and
observer-independent physical existence in separate exact contexts. These are
not three fields of one philosophical position: Ramsey 1950 needs only access,
AMPS 2012 needs access plus optional performance, and Penzias-Wilson 1965
reaches a physical-existence conclusion only after calibrated interpretation.

The module also keeps a weaker system-scoped availability relation separate
from operational access. It says only that a selected quantity is available on
a selected system in a selected regime, and its substantive sector form
requires an actual available quantity. AMPS 2012 and Ramsey 1950 project their
observer/procedure-grounded access claims down to this weaker relation; Knox
1995 realizes it directly for a possible sky and accessible multipole without
inventing an observer, apparatus, performed measurement, prediction, or
physical-existence claim.

## Epistemic status

`Philosophy/EpistemicStatus.lean` keeps three source-facing questions separate
from any stronger agent-level philosophical acceptance stance:

- is a claim or interpretation presented as possible rather than established;
- is it supported by the selected evidence relation;
- are distinct interpretive alternatives proposed without a unique choice.

These relations are compositional. A paper need not be assigned a truth
commitment merely because it calls an explanation possible, and lack of
support from one route does not encode falsity. Hubble 1929 realizes
possibility without establishment for the de Sitter reading. Penzias-Wilson
1965 retains a possible companion explanation while leaving its support
assessment independent of the observational route. A missing derivation is
not a negation of support. Aharonov-Bohm 1959 realizes distinct proposed nonlocal
field and local-potential directions without a uniquely selected alternative.
No stronger world-directed or adequacy-only commitment is inferred from these
paper-local qualifiers.

The former `UnsupportedPossibilityAt` conjunction and its toy examples are
archived under `deprecated/paradigm-prototypes/PhysicsLogic/Philosophy/`.
It is logically consistent but, after correcting the Penzias-Wilson source
interpretation, no independent primary-paper clients justify an active shared
helper for this stronger status. The three separate status relations remain.

## Mathematics and physical quantities

`Philosophy/MathematicsAndNature.lean` keeps mathematical states, quantities,
and assigned values distinct from physical states, quantities, and possessed
values. Admissibility plus named state, quantity, and value representation is
only a representational setup. A mathematical assignment establishes a
physical value only through an explicit faithfulness proposition.

Faithfulness is directional: it excludes a represented mathematical value
from being treated as a possessed physical value unless the selected
quantity, state, and value bridges are sound in the stated regime. A checked
finite countermodel shows that admissibility, assignment, and named
representation alone do not supply that conclusion. The universal soundness
law is separately nameable but can hold vacuously when no value is assigned;
substantive faithfulness additionally requires one complete represented state,
quantity, assignment, and value instance. Active unfaithfulness likewise
requires a represented assignment whose physical value is absent, rather than
mere failure to prove faithfulness. Converse coverage of all physical values
and uniqueness of represented values remain possible future contracts, but
they have no independently source-tested active clients and are retained only
as deprecated prototypes.

Rabi 1939 and Penzias-Wilson 1965 independently realize the positive
direction. Rabi's calibrated resonance formula represents the selected
lithium-7 magnetic moment only under its experimental assignment, while the
calibrated residual temperature in Penzias-Wilson becomes a value of the
physical background only after foreground separation, interpretation, and
detection. Bohm 1952 Part II realizes the negative direction: the standard
momentum observable has a complete represented assignment for the recorded
value while that value is positively absent from the particle's
premeasurement momentum.

`Philosophy/OperationalValue.lean` connects representation to measurement
only when a paper supplies the missing record relation. Its low-level
proposition requires an accessible implemented procedure, actual performance,
the mathematical state produced by that procedure, and a complete represented
assignment; it deliberately contains no physical-value conclusion. A separate
theorem combines that record with faithfulness. Rabi realizes this for the
Li-7 detector-minimum record and Penzias-Wilson for the raw radiometer record.
Fixsen et al. 1996 provide the stronger cosmological test: the recorded object
is a calibrated, component-separated spectral data product, and the physical
temperature conclusion additionally consumes the detected monopole, Planck
fit, three partially dependent temperature methods, and their explicitly
nonstatistical systematic qualifications.
Countermodels show that faithful but unperformed assignments, performed
measurements without a record link, and recorded but unfaithful assignments
are each insufficient. This scoped bridge does not assert that every
measurement reveals a pre-existing value.

## Reduction and emergence

`Paradigm/ReductionAndOntologyPositions.lean` distinguishes:

- derivation of macro behavior from every realizing microdescription;
- unique recovery of a microdescription;
- multiple realization;
- nonvacuous robust macro behavior across its realizing microdescriptions;
- agreement between two selected realizers;
- a conditional agreement law throughout a declared class;
- nonvacuous universal agreement with two distinct in-scope realizers.

Derivational reduction and robust emergent autonomy are compatible. Strict
unique-microdescription reduction is what conflicts with multiple
realization, not derivation itself. Forster-Nelson-Stephen 1977 directly
realizes the compatible pair for the calculated Model A/Model C infrared
case. Blatt-Jackson 1949 independently realizes the compatible pair in
nuclear scattering: distinct square and Yukawa wells support the same
selected two-parameter low-energy behavior while retaining different shapes,
higher-order coefficients, and intrinsic ranges. This result is restricted
to the paper's selected low-energy realization context and is not a claim
about every nuclear potential. Hohenberg-Kohn 1964 directly realizes strict
microreduction only on its nondegenerate, fixed-particle-number,
ground-state-density domain.

KSW 1998 and Bedaque-Hammer-van Kolck 1998 independently add a narrower
nuclear-EFT derivational case. Their common source description is a selected
large-scattering-length two-body sector requiring and obtaining an all-orders
resummation; the reduced description is its recovered low-energy amplitude.
The bridge is nonvacuous only with an actual source realization, obtained
resummed object, and exhibited target. It does not identify PDS bubble sums
with dressed dibaryons, infer multiple-realizer universality, or reconstruct a
unique microscopic theory.

Bethe 1949 and Blatt-Jackson 1949 independently add a complementary
low-energy nuclear reduction. Its source description retains the selected
short-range S-wave channel and energies; its reduced description retains the
two-parameter effective-range law. Source support requires the calculated
zero-energy reference and scattering-length definition, while controlled
macro behavior additionally requires the effective-range definition, phase
law, calculated small correction, and unresolved detailed shape. Finite
countermodels separate a bare order-`k^2` law and output-only declarations
from the complete reduction. This shared route neither reconstructs a unique
potential nor inherits Blatt-Jackson's separate selected two-well universality
and autonomous-emergence result.

## Reduced-variable determination

`Philosophy/Determination.lean` retains literal condition-scoped determination
and a narrower equivalence-qualified form. Both require an inhabited
admissible domain. The latter additionally requires equivalence laws and keeps
the two directions of classification separate: equal reductions may imply
equivalence without every equivalent pair necessarily having equal reduction.

Hohenberg-Kohn 1964 realizes the equality special case on its nondegenerate,
fixed-particle-number ground-state domain. Runge-Gross 1984 realizes the
genuine quotient case: for a fixed initial state and interaction, admissible
time-analytic potentials are classified by density history only up to an
additive function of time. Countermodels block empty-domain, literal-identity,
and one-way-classification overstatements. Generic globalization and property
recovery remain archived.

Kohn-Sham 1965 is not counted as a second realization of literal
full-description determination. Its p. A1133 input is the exact variational
minimum, and its footnote states that kinetic energy is a functional of
density. Neither statement is a second proof that equal densities identify
arbitrary admissible full ground states.

Selected agreement does not establish a conditional class-wide agreement law.
Choptuik 1993 realizes the selected form with distinct initial-data families
and retains the author's conjectural status; when macro exhibition is defined
as mathematically established universality, the same formalization proves that
this evidence is not autonomous emergence. Forster-Nelson-Stephen 1977
realizes a selected exact infrared agreement between distinct forcing models,
then establishes a separate universality explanation from two realized models,
a shared controlling infrared feature, and a derivation bridge. Kolmogorov
1941 instead states a conditional agreement law without manufacturing flow
witnesses. The former generic nonvacuous universal-agreement and
selected-to-universal wrappers had no paper clients and are archived.

## Spacetime ontology

The same module distinguishes a fixed dynamically relevant physical
background from a source-responsive dynamical structure under background
independence. Covariant law form selects neither position by itself. The
formal relations are grounded in the archived Einstein, Rosen, and Nordtvedt
sources and do not identify coordinate covariance with background
independence.

## Quantum commitments

`Paradigm/QuantumInterpretiveCommitments.lean` and
`Paradigm/QuantumCompletenessDispute.lean` formalize supplemented
deterministic completion, universal linear relative states, objective
stochastic localization, relational state assignment, the EPR completeness
route, and arrangement-contextual completeness. Their source basis and
checked distinctions are recorded in `quantum-interpretive-commitments.md`.
EPR's empirical correctness criterion remains paper-local and is not equated
with completeness or with a generic represented-element soundness condition.
The Bohm 1952 completion route separately realizes the neutral descriptive
transition: one admissible configuration element is absent from the wave-only
description, while the supplemented description is substantively complete in
the selected atomic regime. Determinism and empirical equivalence remain
additional commitments rather than meanings of descriptive completeness.
The Bohm, Everett/Zeh, GRW, and Rovelli universal law packages are separately
nameable, but each substantive commitment now requires the relevant states,
systems, branches, or records to exist; empty-domain countermodels enforce
those boundaries.
