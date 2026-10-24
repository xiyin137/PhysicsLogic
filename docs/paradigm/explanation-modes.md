# Modes of Physical Explanation

This source map records why `Paradigm/ExplanationModes.lean` defines several
premise patterns rather than an enum of explanatory labels. The formal layer
does not choose one universal account of scientific explanation.

## Scoped solution and viability

`Philosophy/Explanation.lean` uses four exact contracts. `FineTuningContext`
owns only admissibility, naturalness, and target realization.
`MechanismScopeContext` owns admissibility and mechanism applicability;
`MechanismSolutionContext` extends that scope only with target production,
whereas `MechanismViabilityContext` extends it only with side effects and
acceptability. Thus a solution-only route has no consequence type and a
viability-only route has no target type.

The solution contract distinguishes a universal claim from success at one
declared initial condition. The scoped proposition is nonvacuous: the initial
condition must be admissible, the mechanism must apply there, at least one
target must be selected, and every selected target must be produced there.
Pointwise viability requires the same kind of scope and excludes every
unacceptable side effect. Pointwise failure instead exhibits a particular
side effect that the selected model classifies as unacceptable.

The shared `InflationaryPatch` route establishes scoped target success, not a
global solution. The shared `BubbleTransitionCompletion` route establishes a
side effect, but reaches failed viability only through separate admissibility,
applicability, and unacceptability premises. Countermodels show that one
successful patch need not work at another initial condition and that a
completed bubble obstruction with an acceptable consequence is not a
viability failure.

Guth 1981 realizes both propositions for the same selected false-vacuum
mechanism and initial condition: the local patch produces the horizon and
flatness targets, while incomplete transition is an unacceptable side effect.
Albrecht-Steinhardt 1982 retains different roles: its fluctuation-expansion
mechanism realizes the scoped solution, while its standard bubble mechanism
realizes the old-inflation viability failure. No theorem identifies those two
mechanisms or promotes either pointwise result to a global claim.

The former seven-relation `ExplanationContext` is archived at
`deprecated/philosophy-prototypes/PhysicsLogic/Philosophy/BroadExplanationContext.lean`.
It made `InflationaryPatch` carry unused naturalness, consequence, and
side-effect payloads and made `BubbleTransitionCompletion` carry unused target
and naturalness payloads. The active frameworks now consume only their exact
contracts.

## Fine tuning and naturalness

`RequiresFineTunedInitialConditions` is not merely a target witness plus a
vacuous statement about all naturally judged initials. It requires an
admissible target-realizing initial condition, an admissible natural baseline,
and exclusion of the target for every admissible initial condition in that
natural class. The target witness is then derivably non-natural relative to
the supplied judgment. A finite countermodel shows why the baseline matters:
when the natural class is empty, target attainment and universal exclusion
both hold, but fine tuning does not.

The semantics deliberately remain judgment-relative. Guth 1981 realizes them
by combining the standard-model flatness calculation and target
identification on preprint pp. 2-4 with the separately stated plausibility and
naturalness comparison in the appendix on pp. 24-25. Albrecht-Steinhardt 1982
realizes them from the hot-big-bang diagnosis on journal p. 1220 only through
an explicit bridge interpreting the paper's `special` initial conditions.
Neither theorem turns a numerical calculation or a word choice into an
objective, context-free naturalness predicate.

## Primary-source anchors

### Causal and mechanistic routes

Guth 1981 separates inflation's proposed dynamical mechanism from the
problems it is intended to solve and from the graceful-exit failure of the
original model. Anderson 1963 gives a concrete organized physical mechanism
in which coupling to collective modes changes the excitation spectrum. These
papers motivate separate premises for causal influence, mediation,
organization, production, prediction, and viability.

The active BCS 1957 adapter now realizes the mechanistic pattern without
using a gap label as its own explanation. It combines the phonon-versus-
Coulomb calculation selecting net attraction, the organized coherent paired
state, the nontrivial self-consistent gap calculation, and the separate
spectral interpretation. Removing any of component, activity, organization,
production, or prediction leaves the neutral mechanistic proposition
unproved.

Nambu 1960 and Anderson 1963 now independently realize the same typed pattern
through collective-mode conversion. The original gapless mode in its
uncoupled spectrum is the component, the selected Coulomb or electromagnetic
coupling is the activity, the before/after spectra provide the organization,
and finite-frequency replacement is the phenomenon. The shared projection
uses no spontaneous-breaking or Goldstone-origin premise; those belong to a
separate stronger technical route. A coupling-deleted model can retain all
terminal spectrum outputs while failing `MechanisticallyExplains`, so the
mechanism is not reconstructed from the result label.

Halperin-Nelson 1978 and Young 1979 add an independent condensed-matter
mechanism test. Their bound defect pair is the component, the calculated
fugacity-growth and stiffness-loss flow is the activity, the selected
ordered-to-unbound phase data provide the organization, and defect unbinding
with lost long-distance rigidity is the phenomenon. Both complete paper
routes realize that same typed mechanism while retaining their quadratic-
fugacity and vector-Coulomb-gas calculations locally. A finite model keeps
the flow, unbinding, high-temperature phase, and rigidity loss but removes
the ordered bound-defect organization, so terminal success is not itself a
mechanistic explanation. The projection supplies neither a generic RG
mechanism nor the later disclination transition.

Englert-Brout 1964 and Higgs 1964 add an independent QFT mechanism test. The
selected broken-direction gauge field is the component; the broken-vacuum
longitudinal response is the activity; the locally gauge-invariant nonzero-
order vacuum with distinct broken and residual directions is the organization;
and the selective massive-broken/massless-residual pattern is the phenomenon.
The separate mass calculation supplies prediction. Englert-Brout's lowest-
order polarization calculation and
Higgs's linearized classical equations remain paper-local and retain their
different quantum-status qualifications. A finite model keeps every mass,
residual, longitudinal, and scope output while invalidating the selected
broken-vacuum organization, so terminal success does not manufacture the
mechanism. The explanation is conditional on the selected vacuum and does not
explain why symmetry breaking occurred.

The active Aharonov-Bohm 1959 adapter is now a negative integration test for
this distinction. It realizes predicted controlled interventional dependence
only after consuming the paper's feasible within-exposure comparison and its
control of the transient induced electric field. The vector-potential
circulation, flux-coupled relative phase, gauge-invariant closed-loop phase,
and phase-sensitive recombination remain a calculational mediation route.
They do not realize `CausalExplanationContext`: pages 490-491 leave the
nonlocal-field and local-potential physical explanations open. Calling the
phase itself the selected causal mechanism would erase that interpretive
fork. The intervention context still sets `observedTogether` to false,
matching the paper's statement that no direct test had yet been performed.

### Structural and symmetry-based routes

Noether 1918 derives conservation statements from variational structure
through explicit hypotheses. Bell 1964 derives a restriction on possible
theories from locality and correlation structure. The shared structural
pattern is a satisfied constraint that necessitates a phenomenon or
exclusion; observing the phenomenon alone does not reconstruct that
constraint.

The active Noether 1918 adapter realizes the structural pattern for one
finite symmetry route. Variational invariance first yields independent
divergence relations. In multidimensional on-shell scope, the reduction and
interpretation bridges show that every history satisfying that selected
constraint obeys the corresponding conservation law. Conservation observed
without the calculated constraint does not certify the explanation.

Dirac 1950 and Anderson-Bergmann 1951 add an independent constrained-
Hamiltonian realization. Their shared typed constraint retains the selected
canonical system, admissible-generator family, and relational bracket result.
Only the exact selected setup plus the paper-local pairwise calculation
satisfies it and necessitates an inhabited bracket-closed family. A finite
model retains nonempty pairwise closure while rejecting canonical-system
selection, so algebraic occurrence alone is not structural explanation. The
projection adds no generic gauge, symmetry, Hamiltonian-closure, or
integrability interpretation.

Berry 1984 and Arovas-Schrieffer-Wilczek 1984 provide an independent
closed-cycle quantum realization. Their typed constraint retains the selected
parameter-dependent family, parameter space, slow closed cycle, transported
sector, and phase. Only the exact complete route satisfies it and necessitates
the distinct additional, nondynamical, duration-independent phase phenomenon.
A finite model retains all three terminal phase predicates while deleting
parameter dependence, so phase occurrence does not reconstruct the
explanation. Curvature, gauge, interference, charge, and statistics remain in
stronger or paper-local routes.

Wilczek 1982 and Arovas-Schrieffer-Wilczek 1984 provide a second independent
quantum realization through planar exchange statistics. Their shared typed
constraint retains one selected system, identical planar pair, full-winding
and exchange paths, both calculated phases, and regime. Exact setup, both
phase calculations, phase composition, and a separate fractional-statistics
classification are required before it necessitates the distinct
pair/phase/regime phenomenon. A finite model may declare that phenomenon
fractional while withholding the exchange-phase calculation, so occurrence
does not reconstruct the explanation. Charge-flux, Hall, gauge, braid,
Chern-Simons, and topological-order interpretations remain outside the
projection.

Laughlin 1983, Haldane 1983, and Arovas-Schrieffer-Wilczek 1984 provide a
separate fractional-Hall charge realization. Its typed constraint retains the
selected Hall fluid, localized quasihole, filling, electron-charge magnitude,
actual quasihole charge, and regime. Only the complete Hall setup, functional
assignment, and exact `q = nu e` identification route satisfies it and
necessitates the distinct localized, occupied, strict subelectron charge
phenomenon. Laughlin's screening and state-counting calculations, Haldane's
fixed-field count, and Arovas-Schrieffer-Wilczek's phase matching remain
different mechanisms. A finite model with localization, assignment, exact
charge, sector occupancy, and both strict bounds but no selected Hall fluid
blocks the converse. Statistics, Hall conductance, and topological order are
not consequences of this projection.

Coffman-Kundu-Wootters 2000 and AMPS 2012 provide an independent structural
exclusion test across quantum information and black-hole physics. Their typed
constraint retains the selected description, ordered tripartite subsystem
roles, both demand values, joint capacity, and regime. It is satisfied only
by the exact tripartite setup, sharing bound, and a first demand reaching or
exceeding the capacity; it necessitates the distinct exclusion of a strictly
positive competing demand. CKW realizes this through saturated tangle
monogamy, while AMPS uses strong subadditivity, old-hole entropy decrease,
pair purity, and separation. A finite model retains a valid distinct triple
and the exclusion output but removes the sharing bound, so the output does
not explain itself. Tangle, entropy, thermality, qubits, and black-hole
interpretations remain outside the shared explanation.

Wootters-Zurek 1982 and Dieks 1982 add an independent quantum structural
obstruction. Their typed constraint retains the selected two copied states,
nontrivial superposition, device, ready state, actual linear output, required
clone output, deterministic uniqueness, and mismatch. It necessitates the
distinct exclusion of arbitrary replication by that device. The proof
reconstructs the required-clone evolution from a hypothetical replicator,
uses uniqueness to identify it with the actual linear output, and contradicts
the mismatch; it does not assume the exclusion conclusion. A finite model
retains the terminal output, mismatch, and exclusion while invalidating the
selected description, so the phenomenon does not explain itself. Photon
polarization, spin, EPR protocols, signalling, and Dieks's causal
interpretation remain paper-local.

Evans-Cohen-Morriss 1993 and Gallavotti-Cohen 1995 add an independent
statistical-mechanics structural test. Their typed constraint retains the
selected dissipative dynamics, source-specific reversing pair, opposite
production values, qualified probability construction, represented window
probabilities, an implication-valued probability-weight calculation, and
scope qualification. It contains no calculated ratio. Applying that contract
necessitates the distinct leading positive/negative probability-ratio
phenomenon. Reversal pairing plus represented probabilities still does not
calculate the ratio. A finite model declares a ratio output in an invalid
setup and therefore blocks the converse. Each paper adapter consumes its
original ratio calculation directly rather than a conclusion-bearing
established fluctuation bundle; ECM's conjectural measure and GC's unproved
chaotic/SRB hypothesis retain their different epistemic status.

Hamilton 1834 and Jacobi 1837 add an independent classical-mechanics
structural test. Their typed constraint retains the selected complete-integral
data and is satisfied only by the inhabited first-order/complete-family setup
plus separate momentum-readout, parameter-selection, dynamics-recovery, and
completeness calculations. It contains no solved-motion or complete-integrals
output. Applying those contracts necessitates the distinct complete-motion
reconstruction phenomenon. A finite model declares both outputs while
invalidating the setup and therefore blocks the converse. Another finite model
realizes the route and explanation while admitting two forward continuations,
so structural explanation does not imply determinism or uniqueness. Hamilton
and Jacobi adapters consume granular source-local calculations rather than
their established recovery bundles.

Ryu-Takayanagi 2006 and Lewkowycz-Maldacena 2013 add an independent
string/gravity structural test. Their typed constraint retains the selected
boundary/bulk descriptions, region, anchored surface, values, native
observables, and regime; satisfaction requires physical duality, the
observable dictionary, surface-selection and area-entropy bridges, area
calculation, and normalization. It contains no final entropy agreement.
Applying those stages necessitates the selected region-entropy equality and
matching native boundary/bulk predictions. RT delegates from its original
proposal, while LM delegates from granular replica, Einstein, cone, and
AdS/CFT calculations rather than packaged intermediate outputs. A finite
model has every terminal entropy output at an unselected region but no route
or explanation. The projection remains value-local and does not imply full
prediction-relation equivalence or global AdS/CFT.

The exact-exterior-vacuum framework supplies an independent general-
relativistic pressure test through Schwarzschild 1916 and Kerr 1963. Its typed
constraint retains the selected metric, exterior situation, exceptional
boundary, paper-local construction, and complete applicable route; its
distinct phenomenon is the direct nonvacuous exact exterior solution.
Schwarzschild reaches it through exact point-mass integration, while Kerr uses
the stationary and asymptotic branches of his algebraically special
construction. A finite outputs-without-setup model blocks the explanation, so
terminal vacuum, expression, asymptotic, and regularity labels cannot stand in
for the physical construction. The projection asserts no uniqueness,
interior, horizon, or global causal structure.

Kibble 1976 and Guth 1981 add a scoped topological-defect pressure test.
Their typed constraint retains the selected transition, domain family, local
order-parameter assignment, collective assembly, and calculated obstruction.
It is satisfied only after the separate paper-local bridge identifies the
obstruction with production of the selected physical defect. Guth explicitly
reuses Kibble's argument, so this is repeated semantic realization rather
than an independent historical derivation. A calculated obstruction with no
physical interpretation or defect production fails `StructurallyExplains`;
no generic topology-to-physics principle is inferred. Conversely, declared
defect production without failed global extension and the obstruction route
does not reconstruct the structural explanation.

Feynman 1954 and Girvin-MacDonald-Platzman 1986 provide an independent
cross-system quantum-many-body realization. Their shared typed constraint
retains the selected density-mode trial, norm weight, energy numerator,
quotient value, sector minimum, and fixed momentum. Only the complete selected
variational route satisfies it and necessitates the upper-bound phenomenon.
The projection explains why that inequality follows; it does not identify an
exact eigenvalue, assert single-mode saturation, establish accuracy, or claim
observation. A finite declared-bound model with no quotient identification
shows that the inequality does not explain itself.

Kennard 1927 and Robertson 1929 add an independent quantum-mechanical
realization. Their typed constraint retains the selected description, system,
prepared state, observables, dispersion values, lower-bound value, and regime,
but no proposition identifying or ordering those values. Satisfaction
requires the exact prepared-state setup plus paper-local dispersion-readout,
bound, and product calculations. Those stages necessitate the distinct
represented-dispersion lower-bound phenomenon. A false-validity model has all
terminal outputs without an explanation, while a route-complete zero-bound
model realizes the explanation without strict positivity. Kennard's
doubled-variance positivity route and Robertson's rms commutator-Schwarz route
remain paper-local. This is not an operational measurement-error or
disturbance explanation.

Bardeen-Cooper-Schrieffer 1957 and Nambu 1960 add a condensed-matter/QFT
realization. Their typed constraint retains the selected description, gap,
excitation, spectrum, and regime but no validity, solution, membership, or
gap proposition. Satisfaction requires the exact valid self-consistency
setup, nontrivial-solution calculation, and separate spectral interpretation;
those stages necessitate the distinct finite selected-spectrum gap
phenomenon. BCS realizes the route through a weak-coupling paired state,
whereas Nambu uses anomalous self-energy, and neither mechanism is promoted
to the shared layer. A false-setup model retains every terminal output but no
explanation. A second route-complete model gaps only its selected
quasiparticle spectrum while leaving a collective spectrum ungapped, so
structural explanation is not complete-spectrum classification or a generic
explanation of superconductivity.

Głazek-Wilson 1993 and Bogner-Furnstahl-Perry 2007 add an independent
Hamiltonian-renormalization realization. Their proof-free typed constraint
retains the selected system, initial and transformed Hamiltonians, actual
unitary transformation, off-diagonal sector, invariant content, and regime,
but no setup or decoupling output. Satisfaction requires the complete
unitary-similarity route; applying its separate suppression,
band-interpretation, content-preservation, and scope stages necessitates the
distinct qualified band-decoupling phenomenon. One finite model declares all
terminal outputs while invalidating the unitary setup, so the phenomenon does
not explain itself. Another realizes the explanation only for one selected
sector and content while leaving omitted alternatives false. Głazek-Wilson's
finite perturbative construction and Bogner-Furnstahl-Perry's continuous
two-body flow remain distinct, and neither convergence nor omitted many-body
preservation is inferred.

Onsager 1931 and Casimir 1945 add a statistical-transport realization. Their
typed constraint retains the selected process, source/reversed field pair,
distinct variable pair, reversal map, time-reversal parities, and complete
coefficient family, but no reciprocal equality. Satisfaction requires the
reversible near-equilibrium setup, equilibrium fluctuations, admissible
field-paired reversal, explicit intermediate regression window, independent
ensemble-regression hypothesis, and correlation and coefficient
calculations. These stages necessitate both the universal Onsager-Casimir law
and its selected off-diagonal instance. Reciprocal coefficients in a finite
model with false physical setup and regression still fail
`StructurallyExplains`, so the output does not explain itself. Physical
microscopic reversal remains a premise rather than a synonym for the full
explanation, and field-reversed reciprocity is not promoted to arbitrary
same-field symmetry.

Friedmann 1922 and Lemaitre 1927 add an independent cosmological realization.
Their typed constraint contains the selected homogeneous relativistic
cosmology, endpoint times and radii, and regime, but no evolution or expansion
output. Satisfaction requires the exact setup, field-equation reduction,
increasing nonstationary branch, and a separate physical expansion
interpretation. Those stages necessitate the selected expanding-history
phenomenon. A false-setup model can declare every terminal output without
realizing the explanation, while a route-complete branching model realizes
the explanation without deterministic uniqueness. The result is structural,
not causal; Friedmann's reconstructed scale-change interpretation and
Lemaitre's explicit expansion interpretation remain distinct paper-local
bridges, and Lemaitre's radiation-pressure suggestion is not promoted.

Einstein 1905, Smoluchowski 1906, and Linde-Linde-Mezhlumian 1993 add a
cross-domain random-displacement realization. Its typed constraint retains
the selected stochastic description, system, step model, time, and regime,
but no spread or transport output. Satisfaction requires a valid controlled
step description, directional-bias and dependence control, and separate
spread and transport calculations. Those stages necessitate linear mean-
square growth, root-time rms spread, and diffusive transport. An all-outputs
model with missing bias control blocks the converse, while a spread-only
model shows that spread does not amount to diffusion. Einstein's transition
law, Smoluchowski's collision flights and gas analogy, and the stochastic-
inflation random-phase and Fokker-Planck constructions remain distinct. The
projection asserts neither Gaussianity, objective chance, ontic randomness,
stationarity, nor a common microscopic mechanism.

### Unificatory routes

Einstein 1916 applies one geometrical framework to inertial motion,
gravitation, clocks, and light, while keeping empirical and field-equation
premises explicit. Unification in Lean therefore requires one scheme to
apply and derive content in at least two distinct domains. Success in one
domain is not yet unification, and merely declaring a scheme applicable in
two domains without deriving either result is also insufficient.

The active Einstein 1916 adapter uses the selected metric as one scheme in
two domains. The metric-identification calculation establishes its
line-element, rod-clock, gravitational, and geometrical roles; the separate
local-motion calculation establishes the metric geodesic law, gravitational
connection, and composition-independent free motion. The theorem stops at
this locally calculated result. It does not consume Einstein's subsequent
author-qualified extension to gravitational fields lacking a finite local
inertial chart.

The active GRW 1986 adapter supplies an independent kind of unification. One
modified dynamics governs microscopic constituents and induces the
macroscopic center-of-mass dynamics; the same rate and localization-accuracy
choice then yields practically standard microscopic predictions, rapid
macroscopic coherence suppression, and classical motion only for the
calculated time scope. The Lean application relation retains the constituent
localization premise, the center-of-mass derivation, the master-equation
setup, and the common parameter calibration before either domain counts as a
use of the scheme. The theorem does not establish an exact identity with
standard quantum theory, an arbitrarily long classical limit, the physical
origin of localization, or an exhaustive measurement analysis.

### Universality routes

Kadanoff 1966 establishes a scale-transformation and prediction-matching
route for one blocked Ising description. It does not itself exhibit two
distinct microscopic realizers, so it is not promoted to a Lean universality
explanation. The universality interface instead requires at least two distinct
realizers, a feature shared by every selected realizer, a bridge from that
feature to the behavior, and robust macro realization. A singleton with a
robust behavior is therefore not a universality explanation. Robust
realization itself is nonvacuous, while the distinct-realizer premise supplies
the stronger multiplicity required by universality.

The active Forster-Nelson-Stephen adapter realizes this pattern only for the
paper's calculated Model A/Model C example. Model A supplies the established
homogeneity behavior; finite shell elimination sends the distinct finite-band
Model C into Model A's infrared class; and the paper-local class bridge gives
their selected infrared prediction agreement. The source map separately
records, as an author expectation, the extension to arbitrary force
autocorrelations cut off above and below. That expectation is neither an input
to nor an output of the checked two-model explanation theorem.

Blatt and Jackson 1949 independently realize the same explanatory form in
nuclear scattering. Their square and Yukawa wells are distinct potentials
sharing the measured scattering length and effective range; those retained
parameters control the same selected low-energy phase behavior. The semantic
route simultaneously retains unresolved detailed shape and higher-order
shape sensitivity. It therefore explains only the selected low-energy
agreement, not an identity of potentials or an all-energy universality law.

Choptuik 1993 remains a deliberate negative integration test. It supplies
cross-family numerical evidence for conjectured critical behavior, but the
paper explicitly says that the universal quantities still lacked a
theoretical explanation. The formalization therefore does not promote that
agreement to `UniversalityExplains`.

### Paper-local limiting route

Lee-Yang 1952, Wilson 1974, 't Hooft 1974, and BCS 1957 use physically
different limits with different logical outputs. Only BCS had realized the
former generic `LimitingExplanation` wrapper, so that wrapper is no longer an
active shared explanation mode. Its executable prototype is archived under
`deprecated/paradigm-prototypes/PhysicsLogic/Paradigm/IdealizationExtensions.lean`.

BCS retains its exact logic paper-locally. Equations (3.27)-(3.30) and Fig. 1
supply the zero-temperature member of the temperature-dependent gap family;
the separate finite-temperature calculation supplies a positive,
free-energy-minimizing gap below `Tc`. The shared de-idealization layer now
records the zero-temperature source regime and finite-temperature target
regime separately. The result does not transfer the gap to or above `Tc`,
where the paper instead derives gap closure and recovery of the normal state.

### Dual-description routes

Seiberg 1994, Maldacena 1997, and Witten 1998 use a calculationally tractable
description to obtain information about a dual target. Their arguments need
an observable dictionary, scoped empirical agreement, validity of the
calculation, and a bridge saying why explanatory dependence transfers.
Prediction matching by itself supplies none of the last premise.

The active Rocek-Verlinde 1991 adapter realizes the bridge in an exact compact
abelian quotient construction. The vector and axial descriptions descend
from one chiral-current model. A left-coordinate sign reversal is a symmetry
of that model, interchanges the two gaugings, maps primary fields by reversing
their left charge, and preserves the selected correlation data because those
data are insensitive to that sign. The checked transfer theorem consumes this
common mechanism together with physical duality and the observable
dictionary. Mapped predictions plus a source-side explanation remain
insufficient without such a bridge.

### Gapped-band Hall structural route

TKNN 1982 and Haldane 1988 now independently realize the structural interface
for one narrower phenomenon: the integer-normalized Hall response of the
selected periodic noninteracting two-dimensional gapped-band model in its
declared linear-response regime. The constraint and phenomenon are distinct
typed records. A model satisfies the constraint only when exact selection,
the physical band setup, the integer-index calculation, and the transport
calculation are all present. Necessity is therefore source-route dependence,
not a restatement of the output.

TKNN supplies the route through magnetic Bloch reduction, the bulk Kubo
curvature calculation, and boundary-phase winding. Haldane supplies it through
opposite-sign masses, a weak probe field, zero-mode spectral flow, filled-level
density counting, and Streda. These mechanisms remain paper-local. Models
with a declared integer-normalized response but no gapped-band setup, or with
transport normalization but no integer predicate, fail the explanation.
Accordingly this integration does not claim a structural explanation of
disorder plateaus, interacting phases, arbitrary topological protection, or
the quantum Hall effect in every regime.

### Equilibrium-sampling structural route

Metropolis 1953 and Creutz 1980 independently realize the structural
interface for asymptotic algorithmic sampling of one selected equilibrium
ensemble. The proof-free constraint and phenomenon retain the description,
regime, update, and ensemble. Constraint satisfaction additionally requires
valid equilibrium targeting, detailed balance, target-space accessibility,
the paper-local convergence calculation, and a separate bridge interpreting
the limiting update ensemble as equilibrium. Necessity applies those last two
relations rather than restating an established output.

Metropolis supplies symmetric local proposals, the Boltzmann acceptance rule,
finite-probability reachability, pairwise population flow, and asymptotic
canonical convergence. Creutz supplies exact single-link Boltzmann replacement
from the entire group, detailed balance, eventual equilibration, and a later
equilibrium interpretation. Their algorithms remain distinct. Output without
valid setup and convergence without interpretation fail the explanation, while
a complete explanation can coexist with failure of the selected finite-run
predicate. This is therefore not a claim that Monte Carlo steps are physical
time evolution, nor a mixing-time or finite-run error bound.

### Self-gravitating equilibrium mass-limit structural route

Chandrasekhar 1931 and Oppenheimer-Volkoff 1939 independently realize the
structural interface for a model-scoped maximum equilibrium mass. The
constraint and phenomenon are distinct proof-free records, each retaining the
selected body, matter, gravity description, equation of state, equilibrium
construction, mass, and regime. Satisfaction additionally requires the
inhabited equilibrium setup, paper-local equation-of-state and mass
calculations, retained scope, and the separate bridge interpreting the finite
scale as a maximum equilibrium mass.

Chandrasekhar supplies an ultrarelativistic electron-degeneracy equation of
state, imported index-three polytropic relation, unique ideal-model mass, and
ideal upper-limit reading. Oppenheimer and Volkoff supply relativistic
hydrostatics, a numerically integrated cold-neutron family, its turning-point
mass curve, absence of static solutions above the selected limit, and explicit
high-density qualifications. Their constructions and numerical masses remain
distinct. A finite scoped scale without interpretation fails the phenomenon;
a declared maximum output with invalid equilibrium setup obtains without
explaining itself. The result is therefore not generic stellar stability,
finite-time collapse, horizon formation, or a model-independent mass bound.

### Trapped-surface incompleteness structural route

Penrose 1965 and Hawking 1965 realize the structural interface for directional
null geodesic incompleteness in future-collapse and past-cosmology settings.
The proof-free constraint retains the selected spacetime, noncompact Cauchy
hypersurface, trapped surface, causal boundary, direction, and regime. The
distinct phenomenon retains only spacetime, direction, and regime. Satisfaction
requires actual global and trapped-surface setup together with the complete
focusing, compact-boundary, and topology reductio. Necessity executes that
reductio directly and yields rejected directional completeness.

Penrose supplies a future-trapped surface in a regular collapse development
and derives the compact-boundary contradiction with noncompact Cauchy
topology. Hawking supplies a sufficiently large past-trapped sphere in an
expanding flat or open cosmology and applies Penrose's imported global route in
the opposite time direction. A route missing the topology obstruction does
not explain the phenomenon, while a model can be directionally incomplete
without any trapped surface or reductio and therefore without this structural
explanation. The projection does not assert curvature divergence, a singular
point, black-hole existence, cosmic censorship, or undirected singularity.

## Checked distinctions

- raw outcome-support change under a targeted but uncontrolled intervention
  is not interventionist causal influence;
- interventionist influence without a mediating mechanism is not yet causal
  explanation;
- mediation without an intervention-sensitive outcome is not yet causal
  explanation;
- successful prediction without organized production is not mechanistic
  explanation;
- a phenomenon can obtain without being necessitated by a declared
  structure;
- one scheme explaining one domain does not establish unification;
- application of one scheme in two domains without domain-specific
  derivations does not establish unification;
- robust behavior does not uniquely identify a shared controlling feature;
- one robust realizer with a shared controlling feature does not establish
  universality;
- mapped empirical agreement across dual descriptions does not by itself
  transfer explanation.
- mapped empirical agreement together with a source-side explanation still
  does not construct an explanation-transfer bridge.
- producing target outputs outside an admissible scope is not a scoped
  solution;
- an empty target selection is not explanatory success;
- target attainment plus exclusion over an empty natural class is not fine
  tuning;
- a quantitative extreme-value calculation does not determine its own
  naturalness standard;
- success at one initial condition does not establish a global solution;
- viability at one initial condition does not establish global viability;
- target production does not establish viability, and viability does not
  establish target production;
- a technical side effect is not a viability failure until the selected model
  classifies it as unacceptable.
