# Measurement and Evidence Foundation

This note records the cross-domain pressure behind the neutral Lean modules
`Philosophy/Measurement.lean`, `Philosophy/Observer.lean`, and
`Philosophy/Observability.lean`, and `Philosophy/Evidence.lean`. It is an
audit aid, not the formalization itself.

## Primary-source pressures

- Bell 1964 requires physical systems, independently chosen apparatus
  settings, outcomes, and operational accessibility to remain distinct from
  the locality and deterministic-completion assumptions used downstream.
- Jarzynski 1997 requires repeated canonical preparation, a controlled
  intervention protocol, trajectory-level work records, ensemble averaging,
  and an exact identity to remain distinct. Exact inferential validity does
  not by itself imply practical estimability from a finite sample.
- Laughlin 1983 combines variational, numerical, plasma-screening, and
  gauge-invariance routes. Agreement among heterogeneous routes can support a
  proposed state without logically entailing that the containing theory is
  true.
- Fermi-Pasta-Ulam 1955, Zabusky-Kruskal 1965, Lorenz 1963, Metropolis et
  al. 1953, and Creutz 1980 require computational support to retain its
  selected model, finite run, result, validation family, claim, and regime.
  Their original papers block upgrades from finite checked output to
  exhaustive validation or mathematical proof. Lorenz and Metropolis make
  the proof comparison explicit enough to earn a separate certification
  context. Physical establishment and transfer to long-time, thermodynamic,
  continuum, or atmospheric regimes remain in evidence or domain-specific
  limit interfaces rather than a generic computational-evidence contract.
- Guth 1981 distinguishes the observational problems a mechanism is intended
  to explain from the mechanism's model-relative viability. Success on one
  evidential or explanatory target does not transfer automatically to the
  whole model.
- Penzias and Wilson 1965 identify a concrete horn, switching radiometer,
  helium reference, zenith observation, and recorded signal before calibrated
  contaminant accounting licenses an excess-background detection. An
  available and performed procedure is therefore not itself the physical-
  existence conclusion. The resulting evidence supports the residual model
  and, through an explicit bridge, the calibrated observational theory; the
  companion cosmological account remains possible. Its evidential assessment
  is independent: absence of a support derivation does not imply absence of
  support. Lean checks that changing that assessment leaves the entire
  observational result unchanged.
- Wu et al. 1957 require gamma calibration, a distinct beta record, field
  reversal, two unpolarized specimens, three scoped artifact exclusions, and
  a separate parity interpretation. No one of these steps substitutes for the
  others.
- Heisenberg 1927 uses the gamma-ray microscope intervention to change the
  electron state while treating optical resolution and recoil as separate
  calculations. This earns a state-change measurement contract, not a claim
  about record access, pre-existing values, or value creation.
- Bohm 1952 supplies a concrete contextual momentum run whose indicated
  standard-theory value is absent from the particle's selected premeasurement
  state. This earns active value-indication unfaithfulness without requiring
  preparation, agent-access, or state-equivalence clauses.
- Rabi et al. 1939 require frequency and field calibration, baseline
  refocusing, suppression of uncontrolled transitions, a detector minimum,
  and a separate transition interpretation. Relative precision and a detected
  resonance do not establish absolute calibration or a complete line shape.
  Its uncertainty logic separately retains absolute calibration, relative
  reproducibility, the symmetric-broadening assumption, and deferred detailed
  line-shape interactions.
- Fixsen et al. 1996 require differential calibration, component separation,
  alternate analysis suites, systematic uncertainty, residual stability, and
  retained Galactic contamination qualifications before the background and
  spectral conclusions are licensed. The temperature assessment combines
  covariance, the cloud of alternate analyses, and three-method agreement,
  while explicitly remaining systematics dominated, not a true statistical
  uncertainty, and open to additional systematic errors.
- Riess et al. 1998 and Perlmutter et al. 1999 distinguish strong statistical
  support within a selected standard-candle model family from the assessment
  of named systematics and from unquantified evolution, grey-dust, or other
  alternatives. Robustness under the named checks does not close those
  alternatives.
- Lemaître 1927 and Hubble 1929 independently combine a selected nebular
  sample, assigned distances and radial velocities, a calibrated proportional
  relation, uncertainty and range qualifications, explicit nonuniversality,
  and a roughly linear conclusion. This supports the selected qualified
  relation model; the observations alone do not perform the fit, and model
  support does not become cosmological-theory support or truth automatically.
- AMPS 2012 uses the counterfactual availability of an early-radiation
  measurement while explicitly denying that the measurement must actually be
  performed. The relevant access is to a selected mode of a selected black
  hole in a selected age regime, not to an unscoped quantity label.
- Everett 1957 models an observer inside a closed quantum system as a physical
  subsystem whose interaction with an object produces correlated memory
  records. Rovelli 1996 strengthens the point: observer status is a relational
  role occupied through physical interaction and information, not an intrinsic
  class of conscious or macroscopic systems.
- Einstein 1905 assigns two frame-indexed coordinate tuples to one event.
  Minkowski 1908 independently treats one worldpoint and one four-dimensional
  world as admitting coordinate descriptions in distinct reference systems.
  Both supply reference-frame semantics without turning a frame into an agent
  or apparatus.

## Archived originals

- `references/bell-1964/bell-1964.pdf`
- `references/paradigm/statistical-mechanics/jarzynski-1997/jarzynski-1997-v1.pdf`
- `references/paradigm/statistical-mechanics/jarzynski-1997/source-v1/iden1.tex`
- `references/paradigm/condensed-matter/laughlin-1983/laughlin-1983.pdf`
- `references/paradigm/statistical-mechanics/fermi-pasta-ulam-1955/fermi-pasta-ulam-1955.pdf`
- `references/paradigm/classical-mechanics/zabusky-kruskal-1965/zabusky-kruskal-1965.pdf`
- `references/paradigm/classical-mechanics/lorenz-1963/lorenz-1963.pdf`
- `references/paradigm/statistical-mechanics/metropolis-1953/metropolis-1953.pdf`
- `references/paradigm/qft/creutz-1980/creutz-1980.pdf`
- `references/paradigm/cosmology/guth-1981/guth-1981-slac-pub-2576.pdf`
- `references/paradigm/cosmology/penzias-wilson-1965/penzias-wilson-1965-original.pdf`
- `references/paradigm/nuclear-particle-physics/wu-et-al-1957/wu-et-al-1957-original.pdf`
- `references/paradigm/quantum-mechanics/heisenberg-uncertainty-1927/heisenberg-uncertainty-1927-original.pdf`
- `references/paradigm/quantum-foundations/bohm-1952/bohm-1952-part-i.pdf`
- `references/paradigm/quantum-foundations/bohm-1952/bohm-1952-part-ii.pdf`
- `references/paradigm/atomic-molecular-optical/rabi-1939/rabi-1939-original.pdf`
- `references/paradigm/cosmology/fixsen-et-al-1996/astro-ph_9605054v1.pdf`
- `references/paradigm/cosmology/fixsen-et-al-1996/source-v1/fir96.tex`
- `references/amps-2012/amps-2012-v1.pdf`
- `references/amps-2012/source-v1/Joe11.tex`
- `references/paradigm/quantum-foundations/everett-1957/everett-1957.pdf`
- `references/paradigm/quantum-foundations/rovelli-1996/rovelli-1996-v1.pdf`
- `references/paradigm/spacetime/einstein-special-relativity-1905/einstein-1905-original.pdf`
- `references/paradigm/spacetime/minkowski-raum-zeit-1908/minkowski-1908-original-compressed.pdf`

## Formal distinctions now enforced

- operational access, performed measurement, and observer-independent
  physical existence inhabit three exact contexts rather than one union;
  each context contains only the relations used by its proposition;
- operational access requires a directed procedure, an implementing
  apparatus, and agent access to that apparatus, but neither performance nor
  existence;
- performed measurement requires a directed procedure and an actual run, but
  neither apparatus access nor an existence conclusion;
- observer-independent existence is a separate quantity-system-regime
  relation and supplies neither access nor performance;
- operationally established values consume both the access and performance
  contexts, the same selected procedure's targeting premises in each, a
  record-to-mathematical-state relation, and a faithful value representation;
- Penzias-Wilson 1965 and FIRAS 1996 instantiate the recorded-estimate side,
  with actual temperature possession independent of calculation. Their
  complete source results do not establish exact equality to the center;
  that strengthening requires a separate premise. FIRAS still requires its
  Planck-fit interpretation and retains every systematic-error qualification;
- value indication, prepared reference calibration, and measurement-induced
  state change inhabit three exact proof-free contexts; none imports the
  relations needed only by the other two;
- faithful measurement requires an actual indicated run as well as a
  universal premeasurement-value correctness clause; the clause alone may be
  vacuous;
- active unfaithfulness requires a witnessed run that indicates a value absent
  from the premeasurement state; absence of a run is neither faithful nor
  actively unfaithful measurement;
- calibration requires an actual prepared run indicating the reference value
  as well as the exact reference-response law, and is not global accuracy;
- disturbance is a witnessed performed run between inequivalent states and
  does not silently acquire indication, calibration, value-possession, or
  agent-access semantics;
- finite empty-run countermodels separate universal indication correctness
  from faithful measurement and universal reference response from
  calibration;
- a control result excludes an alternative only through an explicit
  paper-local exclusion relation;
- a nonempty selected alternative family is not every considered
  alternative without a coverage premise;
- controlled detection does not entail unique identification;
- assigning an uncertainty does not by itself assess any uncertainty source;
- assessment of a nonempty selected source family is not assessment of every
  relevant source without an explicit coverage premise;
- stability under assessed sources is compatible with a witnessed relevant
  unquantified source and therefore is not exhaustive assessment;
- a scoped uncertainty assessment does not supply statistical coverage, and
  statistical coverage does not close an unquantified physical source;
- a nonempty selected family of passing computational checks is not every
  relevant check without a coverage premise;
- an executed model-scoped run with a checked supporting result is not by
  itself a mathematical proof;
- exhaustive computational validation is still not mathematical proof;
- computational support in one regime supplies no generic transfer to
  another; any such inference belongs to a source-earned domain-specific
  limit or approximation interface;
- experimental model discrimination requires explicit support and rival-
  exclusion bridges and does not entail theory truth;
- epistemic access, apparatus, and reference frame are different roles;
- a theory's declared observer classification is weaker than an operational
  observer role;
- the universal classification that every observer is physical can hold when
  no system occupies the observer role; its nonvacuous form requires an
  actual observer and therefore exhibits a physical observer;
- an operational observer role is indexed by target, interaction, information,
  and regime, and requires physical realization, interaction, production of
  information by that interaction, and availability of that information to
  the system about the target;
- physical interaction alone, or stored information not produced by the
  selected interaction, does not establish observation;
- a physical system need not currently occupy an observer role;
- the operational observer contract does not encode consciousness, while
  Rovelli's separate classification-level route supplies a nonconscious
  physical observer and uses that witness to make its universal
  all-observers-physical commitment nonvacuous;
- operational access is indexed by the physical system whose quantity is at
  issue;
- possible access, actual procedure performance, and physical existence are
  pairwise distinct unless explicit bridges are supplied;
- Ramsey 1950 realizes access only; AMPS 2012 realizes access and a separately
  nameable but explicitly optional performance claim; Rabi 1939 and Fixsen et
  al. 1996 use access plus performance in their operational-value routes;
  Penzias-Wilson 1965 alone additionally derives the selected physical-
  existence result after calibrated foreground accounting;
  no active generic law converts every performed procedure into operational
  accessibility;
- frame-dependent coordinates can represent one frame-independent physical
  value, while frame representation alone supplies no observer agency;
- model support transfers to theory support only through an explicit bridge;
- qualified nebular calibration supplies model support only after the fit,
  uncertainty, range, nonuniversality, and rough-relation steps; accessible
  obtained distance and velocity data without the fit do not suffice;
- model evidence does not assign truth, theory support, exclusion, or route
  independence when a source is silent;
- model-to-theory transfer, independent-route robustness, and explicit model
  exclusion are three separate extensions of model evidence rather than one
  full evidence record;
- a possible external explanation is not thereby a theory supported by the
  observational paper that cites it;
- robust independent support does not entail truth;
- underdetermination is indexed by accessible evidence and can be broken by
  later discriminating evidence.

The former generic novelty/accommodation extension is archived. Active papers
retain their paper-local outcome and prediction-history relations, but no two
independent paper routes yet consume one shared novelty/accommodation contract.

The former broad evidence context is also archived. Standard-candle inference
now uses only model evidence; Laughlin 1983 adds route independence; Wu 1957,
Garwin-Lederman-Weinrich 1957, and Prandtl 1904 add explicit model exclusion;
Penzias-Wilson 1965, Hughes-Robinson-Beltran-Lopez 1960, and Pound-Rebka 1960
use the distinct model-to-theory support extension. None of these adapters
supplies unused truth or evidence-role relations.

The former broad measurement context is also archived. Preparation
repeatability, measured-value creation, record agreement, record access, and
intersubjective availability remain legitimate candidate notions, but their
previous shared definitions had no theorem-level paper clients. GRW 1986 and
Zeh 1970 no longer construct generic measurement adapters that their arguments
do not consume; Ozawa 2003 passes its actual preparation and performance
relations directly to the operational error-disturbance framework; and Garwin,
Lederman, and Weinrich 1957 retain performed runs and indications paper-locally.
Those archived notions should return only when independent primary-paper routes
fix their physical scope.

The former combined observability measurement context is archived separately
at
`deprecated/philosophy-prototypes/PhysicsLogic/Philosophy/CombinedObservabilityMeasurementContext.lean`.
Its five relations were not one common contract: access-only papers had to
invent performance and existence predicates, and AMPS carried an unused mode-
existence interpretation. The active exact contexts are regression-guarded
against restoration of those payloads.

## Realized Record Constraints

The historical deprecation above does not apply to the subsequently justified,
narrow `Measurement.RecordAccessContext`. That active interface keeps
admissible configurations, observer-indexed records, and physical values
separate. Exact value determination requires an inhabited record fiber and
agreement of every compatible configuration, as used by the existing
calibrated-reference and quantum-record applications.

`RecordConstrainsValueAt` now generalizes exact determination to a property
of that same physical value. It retains the inhabited fiber; an impossible
record cannot establish even a tautological constraint. Equality constraints
are exactly the old value-determination contract. Checked theorems transfer
constraints to compatible configurations, weaken and combine properties,
and preserve them under finer record access. None selects the actual world
or introduces a probability or confidence level.

Penzias-Wilson 1965, p. 420, motivates positivity without exact temperature:
its `3.5 +/- 1.0 K` record admits diagnostic residual/error pairs `(3, 0.5)`
and `(4, -0.5)`. The established accounting now exports the positive
record constraint without identifying an exact residual. Einstein 1911,
p. 905, independently motivates the conditional calibrated version: a
contamination bound smaller than the recorded shift fixes its positive
gravitational sign while allowing distinct positive magnitudes. That
hypothetical calibration is not asserted to have been achieved in 1911.
These are admissible-record consequences, not historical data refits or
guarantees that nature lies inside a reported error interval.

The Penzias-Wilson component audit separately keeps reported central estimates
and candidate actual temperatures with additive offsets. Its central-value
subtraction interval is not a physical error interval. Under explicit
simultaneous component bounds, actual-minus-central subtraction is bounded;
the independent reported aggregate interval does not follow merely from
allowing every component error to vary freely within its bound. Concrete
nonzero offsets expose both distinctions. This conditional bookkeeping
does not infer statistical independence or replace the source's reported
uncertainty by a reconstructed historical prescription.

An independent thermometer consumer retains actual temperature and common
bias. A reading of 300 with bias magnitude at most one constrains
temperature to `[299, 301]` but does not identify it. Calibration-reference
access preserves that interval and can additionally determine the value.
An admissible 1000-degree case with a different record cannot inherit the
300-degree record's constraint. Six public deductions are exercised without
importing either paper or production countermodel witnesses.

## Rate Curves And Phase Information

The independent nuclear-scattering consumer now composes the same record
logic with actual on-shell amplitudes. Bethe 1949, p. 39, and Blatt-Jackson
1949, pp. 18-19, distinguish cross sections, phase shifts, and low-energy
parameters. In the consumer's explicitly restricted single-channel,
zero-effective-range family, `f(k)=1/(-alpha-i*k)` and
`sigma(k)=4*pi/(alpha^2+k^2)`. Every observed momentum in `0 < k <= 1`
satisfies the shared nonvacuous elastic-scattering contract.

The whole ideal rate curve fixes alpha squared but not its sign. The
record fiber for alpha two is inhabited, constrains `|alpha|=2`, and
cannot determine a unique signed value. Supplying a complex amplitude at
unit momentum permits the independent decoder `alpha=-Re(i+1/f(1))`.
The public measurement API proves exact determination under that richer
access and preserves the magnitude constraint. Rate-only access does not
refine complex-amplitude access. Thus underdetermination of a value does
not mean absence of information, and additional information is an explicit
change of readout, not a stronger conclusion from unchanged data.

This is a dimensionless inverse-problem diagnostic, not a historical nuclear
fit. Neither an experimentally available continuum of exact readouts nor a
phase-measurement protocol is supplied. Spin mixtures, nonzero effective
range, higher partial waves, off-shell potentials, and bound states are
outside this example. The complex readout is separately assumed available;
it is not recovered from intensity measurements alone.
