# Quantum Interpretive Commitments

This note records the primary-source basis and scope of
`Paradigm/QuantumInterpretiveCommitments.lean`. The Lean module defines
commitment packages from neutral relations. It does not treat interpretation
names as formal atoms.

## Primary-source anchors

### Supplemented deterministic completion

Bohm 1952 explicitly treats the wave function as incomplete for an individual
system, adds particle configurations, assigns them deterministic continuous
dynamics, and recovers the standard statistical predictions through an
ensemble distribution. The formal commitment therefore requires:

- an incomplete base description;
- an added supplement and a complete extended description;
- deterministic dynamics applying to physical systems;
- scoped empirical equivalence between the base and completed descriptions.

The universal clauses remain available as
`SupplementedDeterministicCompletionLawAt`, but the substantive commitment
also requires an actual physical system. Bohm's selected electron supplies
that witness, so the shared theorem derives a physical system governed by the
deterministic completion. Part I p. 166 and Part II p. 188 describe the theory
as an objective account of actual individual systems. An empty-system
countermodel satisfies the law package but not the substantive commitment.

### Universal linear relative states

Everett 1957 treats the universal wave function and linear evolution as
complete, removes a fundamental collapse process, retains all outcome
components, and makes definite observer records relative to branches. The
formal commitment keeps universal dynamics, branch retention, and
branch-relative definiteness as separate premises. Their universal clauses
remain nameable as `UniversalLinearRelativeStateLawAt`, but the substantive
commitment additionally requires an actual physical system and an actual
branch component. Universal dynamics then governs the witnessed system, while
retention and branch-relative definiteness produce a witnessed retained branch
with a definite physical observer record. Everett p. 455 supplies the physical
system semantics; Zeh pp. 73-74 supplies an explicit correlated pointer branch
and observer record. An empty-system, empty-branch countermodel satisfies the
universal law but not the substantive commitment.

### Objective stochastic localization

Ghirardi, Rimini, and Weber 1986 modify the dynamical law with spontaneous
stochastic localization. The same law applies microscopically and
macroscopically, approximately recovers microscopic quantum predictions, and
produces macroscopic definiteness. This package is inconsistent with a
no-collapse commitment only when both concern the same dynamics and regime.
Its universal clauses remain nameable as
`ObjectiveStochasticLocalizationLawAt`; the substantive commitment further
requires an actual physical system and an actual macroscopic record. GRW's
measuring apparatus and selected pointer record provide these witnesses, so
the shared projections derive both governed apparatus dynamics and a definite
macroscopic record. The source basis is pp. 470 and 482. A context with no
physical systems or records satisfies the universal law but not the realized
commitment.

### Relational state assignment

Rovelli 1996 treats observers as ordinary physical systems, assigns states
relative to interactions between systems, denies an observer-independent
state assignment, and retains quantum-mechanical completeness. The formal
commitment explicitly includes a nonconscious observer witness so relational
observation cannot be silently read as consciousness dependence. The active
`Papers/Rovelli1996` adapter realizes this commitment from paper-local
completeness, universal-dynamics, observer, relative-assignment, and
no-absolute-assignment premises.

The universal clauses remain available as
`RelationalStateAssignmentLawAt`, but the substantive commitment also retains
a complete represented state domain and an actual nonconscious physical
observer. Its checked projection exhibits an admissible represented state, a
governed physical observer as target, a physical reference observer, a state
assignment relative to that reference, and the absence of the corresponding
absolute assignment. Rovelli pp. 10, 16, 22, and 38 provide the source basis.
An empty-state, empty-observer countermodel satisfies every universal law but
not the substantive commitment.

The physical, observer-role, and consciousness predicates now come from the
neutral `Philosophy/Observer.lean` interface. Everett 1957 independently
realizes physical observer status for an observer contained in a closed
system. Reference frames and measurement apparatus use different interfaces;
the quantum commitment package imports neither identification.

### Completeness dispute

Einstein, Podolsky, and Rosen 1935 first distinguish empirical correctness
from completeness. Correctness is paper-locally defined through agreement
between theoretical conclusions and experience; satisfactory concepts
require both correctness and completeness; and the paper explicitly selects
completeness for study. This is not identified with the former generic
represented-element `SoundAt` prototype, which had no source-tested client and
is archived.

EPR then use certainty without disturbance as a sufficient reality criterion
and require a complete description to represent every resulting element of
reality. Active `CompleteAt` is substantive: the selected regime must contain
an admissible reality element as well as satisfy the universal representation
law. The latter remains separately available as
`CoversEveryAdmissibleElementAt`, and an explicit empty-domain countermodel
shows why it cannot alone establish completeness. EPR's p. 780 position and
momentum elements supply the nonempty source instance. The active semantics
first records each result as a procedure-relative reality attribution. EPR's
assertion that the alternative conditional descriptions concern the same
remote reality is an additional `CommonRealityAcrossAt` bridge; only that
bridge turns both attributions into elements of one physical situation before
completeness is applied. A finite countermodel proves that certainty,
non-disturbance, and a procedure-relative reality criterion do not supply this
bridge.

Bohr 1935 disputes the inference by making the experimental arrangement part
of the conditions under which a physical quantity is unambiguously
meaningful. The neutral `Philosophy/DescriptiveCompleteness.lean` module keeps
physical admissibility and representation by a description separate, while
`Paradigm/QuantumCompletenessDispute.lean` distinguishes procedure-relative
attribution, common-reality transfer, and arrangement-relative prediction
conditions. Its arrangement-relative completeness is also nonvacuous: one
quantity-arrangement pair must actually be meaningful before universal
representation counts as completeness. Bohr's time-energy and classical
apparatus route supplies this witness; an empty-meaning countermodel blocks a
merely vacuous completeness judgment.

The active `Papers/Bohr1935` formalization now realizes the other side of the
dispute directly. It distinguishes absence of remote mechanical disturbance
from a change in the conditions defining possible predictions, derives that
distinction from separate fixed-diaphragm, recoil, and EPR-pair routes, and
proves that mechanical non-disturbance is insufficient for preservation of
prediction conditions. It does not overstate Bohr's reply as a proof that
common remote reality is false, and it defends only arrangement-relative
completeness. The source's “within its scope” qualification remains an
explicit author assessment.

## Checked distinctions

- sound representation need not be complete;
- universal representation over an empty reality domain is not completeness;
- certainty and non-disturbance do not define physical reality without a
  criterion bridge;
- two procedure-relative reality attributions do not establish one common
  procedure-independent reality without a separate transfer bridge;
- remote mechanical non-disturbance does not preserve prediction conditions
  across alternative arrangements;
- completion by additional variables distinguishes the incomplete base from
  the completed description;
- a universal supplemented-completion law over no physical systems is not a
  realized deterministic completion;
- a universal relative-state law over no physical systems or branch
  components is not a realized relative-state commitment;
- universal localization and macroscopic-definiteness laws over no physical
  systems or records are not a realized objective-localization commitment;
- universal relational-assignment laws over no represented states or physical
  observers are not a realized relational-state commitment;
- universal no-collapse dynamics and objective collapse cannot both describe
  the same dynamics in the same regime;
- empirical agreement does not identify the underlying dynamical commitment;
- definite records can occur in both branch-relative and collapse accounts;
- a relational observer can be physical without being conscious.
