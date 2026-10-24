# Paper Fidelity Certificates

## Purpose

Lean kernel checking answers whether a theorem follows from its declared
hypotheses. A paper formalization also needs a separate question: does the
declared hypothesis and dependency graph still track the paper's argument?

`PhysicsLogic/Logic/Fidelity.lean` makes that second question partly
machine-checkable. It does not prove that a source-map description is a good
reading of the original paper. It makes the formalization expose the exact
places where that human judgment lives, and it prevents later Lean edits from
silently changing the reviewed logical outline.

## Checked Contract

A paper fidelity certificate combines three independent obligations:

1. `staticChecks` evaluates source-map data:
   - every paper, claim, and step source has a nonempty work and locator;
   - `PaperArgument.auditable` and `RoutedArgument.wellFormed` hold;
   - the declared main conclusion is exported by a route;
   - the nonempty hand-written dependency and epistemic ledgers review exactly
     the same actual claims, including every public main conclusion;
   - reviewed claims have exactly their hand-written dependency-step and
     epistemic-status ledgers;
   - every actual route has exactly one hand-written immediate-predecessor
     ledger.
2. `EveryDeclaredRouteSemanticallyCertified` requires a checked semantic
   certificate for every route actually declared in the source map.
3. `CountermodelMatrixRealized` requires every row of an inhabited typed
   boundary to prove a retained proposition together with failure of an
   actual stronger upgrade. Neither proposition may reduce to `True` or
   `False` after elaboration and unfolding.

The dependency and epistemic ledgers must be written independently of the
source-map computation they test. A ledger defined from `rawSteps` would only
repeat the graph and cannot detect drift. `scripts/CheckPaperFidelity.lean`
independently inspects the elaborated claims, source routes, constructors,
countermodel proposition shapes and weak-head normal forms, and actual
certificate proof dependencies; source spelling, hidden constant predicates,
or an empty boundary cannot satisfy that audit. Representative countermodels
retain zero-mode and regulated-trace values, periodic driving profiles,
configuration positions, detector counts, response and gap magnitudes,
fusion charges, localization distances, and selected theory/world residuals.

The Rabi and Ramsey matrices additionally retain actual complex unitary
transitions. Rabi's weak-field probability does not remove the laboratory
counter-rotating term or equate reciprocal historical frequency conventions.
Ramsey's balanced pulses distinguish coherent reinforcement from an
incoherent probability sum, and a drive-free phase can reverse the final
transition. These are physical amplitude countermodels, not naming tests.
Ramsey's free-region certificate also compares the actual time and space
energy means at unequal positive speeds, checks the declared spectrum and
transition of a misaligned static Hamiltonian, and separates an averaged
transverse fringe from the fringe evaluated at the average splitting. The
certified precision route retains the proved longitudinal response invariance
and rejects an unconditional transverse mean-field identity.
An independent common-energy-shift control preserves the complete fringe
while rejecting equality of the two individual mean energies.

## Review Workflow

The intended review order is:

1. compare source anchors and source-map claims with the original paper;
2. inspect the dependency and epistemic ledgers as a compact assumption
   ledger;
3. inspect route semantic certificates and their explicit physics or
   mathematical hypotheses;
4. inspect countermodel rows for the important forbidden upgrades;
5. run the axiom audit and the full Lean build;
6. use the HTML paper edition as the final human-readable reconstruction.

The HTML view remains useful, but it is no longer asked to do all the work.
The source map, ledgers, semantic coverage, and countermodels give reviewers
separate failure modes to inspect.

## Edition Inventories

`docs/papers/catalog.json` independently records source-derived per-paper
counts for primary, semantic-coverage, and source-map theorems; semantic
atoms; source claims, steps, routes, and route kinds; and inhabited fidelity
countermodel boundaries. Its aggregate inventory sums those same quantities
across every active paper. The HTML synchronizer repairs any existing
displayed theorem, architecture-route, claim, or certified fidelity-boundary count
from those Lean sources; a separate HTML audit rejects mismatched headings,
catalog entries, aggregate totals, and missing or empty fidelity boundary
types. Governance mutation regressions protect multiline theorem names,
nested comments, quoted lookalikes, missing physical boundaries, nonnumeric
or Boolean counts, unexpected catalog fields, same-line source-map
constructors, and idempotent synchronization.
`scripts/CheckPaperFidelity.lean` independently reads that catalog and
compares its claim, route, and inhabited-boundary counts against actual
elaborated Lean declarations for every paper and for the complete aggregate;
duplicate entries, missing papers, and any count disagreement fail the proof
audit rather than relying on agreement between two text parsers.

The certified boundary count is the number of cases in the paper's
`Fidelity.BoundaryId`, not the number of counterexample theorems or HTML table
rows. A table can select only some certified cases, or illustrate additional
paper-local or shared-framework witnesses without adding certified cases.
Summaries call the certified set `independent fidelity boundaries`; selected
illustrations are explicitly scoped separately. Neither removing examples
nor silently promoting them into the certified set is a synchronization step.
An ambiguous numeric `formal non-implications` summary requires scope review
even when its integer happens to match the certified count. Both the audit
and synchronizer reject it; `--write` stops before changing any edition or
the catalog when such an ambiguity is found.
An explicitly certified count is still checked when its field separator is
missing; punctuation cannot hide a stale certified total from the audit.

## Clients

`PhysicsLogic/Papers/RungeGross1984/Fidelity.lean` is the first pilot. It
checks that theorem one retains its seven source-order steps, that the
complete scoped result retains all twenty-nine source-map steps, that the
complete result keeps physical, paper-derivation, deferred-calculation, and
open-obligation statuses, and that all eight routes retain their immediate
predecessor graph.

Its first countermodel matrix covers four scope boundaries:
gauge-qualified determination is not literal potential equality, stationarity
is not minimization, exact functionals are not practical approximations, and
fixed-initial-state determination is not a global initial-state theorem. The
primary Runge-Gross module separately keeps the parametric false-source
countermodel for source-sensitive theorem-one explanation.

`PhysicsLogic/Papers/WittenIndex1982/Fidelity.lean` is the second independent
client. It tests a different argument shape: a foundational finite-volume
index route, ordinary-periodic and twisted-boundary calculations, a general
finite-boundary-condition warning, electric-flux refinements, and a
conditional chiral-vacuum interpretation. Its hand-written ledgers audit six
selected conclusions and preserve the open Weyl-sign obligation, the
boundary-condition author expectation, deferred calculations, the
gluino-condensate conjecture, and the final interpretive status.

The Witten countermodel matrix blocks five characteristic overclaims: zero
index is not a diagnosis of supersymmetry breaking, a zero-energy graded
count is not a beta-independent regulated trace, infinite-volume energy
agreement is not finite-volume index agreement, one parallel flux sector is
not every parallel sector, and the physical `N >= 2` scope is needed for a
nontrivial chiral orbit. Together with the Runge-Gross client, this checks
that the generic certificate layer is not specialized to one linear
determination theorem.

`PhysicsLogic/Papers/Bell1964/Fidelity.lean` supplies a third independently
reviewed argument shape. Its hand-written ledgers preserve the exact Bell
contradiction, the distinct robust nonapproximability route with its
discharged reductio supposition, the conditional distant-influence and
Lorentz conclusion, and the separate tentative limited-validity alternative.
All eight route predecessors are checked independently. Eight countermodels
separate tentative failure from actual failure, equation-(6) calibration from
the hemisphere-average calculation, perfect anticorrelation from operational
predictability, abstract predetermined values from realization by a selected
candidate, total response functions on an empty hidden-state domain from
physical predetermination, functions on empty or singleton setting spaces
from genuinely alternative measurement choices, and distant influence from
instantaneous propagation.

`PhysicsLogic/Papers/Bell1966/Fidelity.lean` independently checks the
explicit spin-one-half hidden-variable construction, the stronger premises
in von Neumann's and Jauch-Piron's no-go arguments, imported Gleason
noncontextuality, deterministic apparatus contextuality, the printed Bohm
guidance equations, and the explicitly qualified nonlocality conclusion.
Five typed countermodels distinguish compatible from unrestricted
additivity, contextuality from indeterminism, entanglement plus remote
settings from dynamically established remote influence, and named spin or
Bohm calculations from their printed equations.

`PhysicsLogic/Papers/EPR1935/Fidelity.lean` independently checks the
paper's sufficient reality criterion, completeness condition, noncommuting
single-system alternative, actual conditional-wavefunction formulas,
remote-correlation and non-disturbance bridges, same-remote-reality
assumption, incompleteness reductio, objection, and the unconstructed
alternative-theory expectation. Nine countermodels distinguish certainty
from non-disturbance or physical admissibility, representation of one
quantity from completeness, noncommutation from exclusion of simultaneous
reality, separation from entanglement, computed correlation from predictive
readout, and a completed technical prediction from theory/world grounding.

`PhysicsLogic/Papers/BardeenCooperSchrieffer1957/Fidelity.lean`
independently checks the selected paired channel, variational ground-state
improvement, qualified current persistence, zero-temperature gap,
finite-temperature closure, coherence factors, thermodynamic agreement,
long-wavelength electromagnetic response, and explicitly unfinished
extensions. Its zero-temperature claims now deductively retain strict gap
positivity, the selected quasiparticle lower bound, and the attained
two-quasiparticle threshold minimum at the Fermi surface. Sixteen
value-bearing countermodels distinguish the actual printed gap, dispersion,
pair-breaking, and response formulas from named
outputs, a lower variational energy from a spectral gap, net attraction
from an opposite-momentum/spin channel, a current barrier from persistence,
an opposing current from magnetic-field expulsion, an isolated transition
endpoint from the near-critical law, a named threshold from an actual
two-quasiparticle minimum, and phonon scaling from the extra
fixed-electronic-factor assumption required for the isotope law.

`PhysicsLogic/Papers/BornCollisions1926/Fidelity.lean` independently checks
the original discrete-to-continuum probability construction, directional and
elastic scattering, separately calculated inelastic channels, practical
indeterminism, limited empirical support, and the explicitly open radiation
program. Its thirteen value-bearing countermodels retain the printed
elastic, directional, and inelastic equations while separating amplitude
representation from weight calculation, calculated weights from probability
interpretation, conservation restrictions from individual path selection,
qualitative diffraction from an exact formula test, unfinished radiation
dynamics from a completed prediction, and predictive from ontic branching.

`PhysicsLogic/Papers/Chandrasekhar1931/Fidelity.lean` independently checks
the prior nonrelativistic comparison, extreme relativistic degeneracy,
composition-sensitive pressure and equation-of-state reductions, the
imported index-three polytrope, the gram and solar-unit mass reports, and
the extra interpretation of a unique ideal-model mass as an upper limit.
Eight value-bearing countermodels distinguish a relativistic density label
from the actual equation of state, pressure/composition formulas from their
numerical composition insertion, an equation of state from a calculated
polytropic mass, the unique mass from its upper-limit interpretation,
approximate agreement from validation of uniform density, and completed
technical routes from an independently grounded physical-world model.

`PhysicsLogic/Papers/OppenheimerVolkoff1939/Fidelity.lean` independently
checks the actual relativistic hydrostatic equations, the printed cold-neutron
equation of state, independently derived zero-Fermi-parameter vacuum surface,
numerical equilibrium mass curve, separate free-energy stability calculation,
imported Tolman comparison, high-density matter qualifications, and the
explicitly unresolved nonstatic-collapse claim. Eleven typed countermodels
distinguish the physically inhabited stellar surface from a regular
Fermi-interior point, a named hydrostatic system from its printed
equations, the mass equation from the pressure equation, spherical symmetry
from equilibrium dynamics, an equation of state from a calculated mass curve,
a turning point from stability classification, ideal-neutron limits from
limits for actual interacting matter, absence of static equilibrium from a
proved horizon or finite-time collapse, and technical completion from
independent theory/world grounding.

`PhysicsLogic/Papers/AMPS2012/Fidelity.lean` adds a fourth independent shape:
the Page-time entropy contradiction, the distinct typicality-dependent mode
argument, conditional high-partial-wave mining, the authors' separately
classified post-scrambling expectation, and the unresolved de Sitter case.
Its seven route predecessors remain explicit. Ten source-shaped physical
countermodels separate pair purity from early-radiation independence,
predictive records from projection and fixed late-number states, and packet
separation from both causal-horizon control and observer independence. They
also separate classical correlation from pair entanglement, positive
mixed-state marginal entropy from the pure-pair criterion, pure-state data
from the missing separability/entropy bridge, and nonseparable composition
from either controllable signalling or Bell violation.

`PhysicsLogic/Papers/Maldacena1997/Fidelity.lean` supplies a fifth independent
shape: a controlled D3-sector result, a full-quantum conjecture, an unresolved
AdS boundary-condition problem, a conditional observable dictionary, and a
nonperturbative-definition interpretation. The four argument routes retain
their independently reviewed predecessor graph. Six countermodels separate
fixed Higgs scales from the superconformal point, bulk radius from brane
separation, direct-frame scaling from full curvature control, a named metric
calculation from its printed equation, supergravity reliability from its
proper-energy scope, and matched symmetry/coupling evidence from duality
itself. The final evidence countermodel retains a strictly positive string
coupling.

`PhysicsLogic/Papers/SeibergWitten1994/Fidelity.lean` supplies a sixth
independent shape: actual infrared monopole existence and distinct magnetic
locality, the exact elliptic-period solution, conditional monopole
condensation, confinement with its separately supplied physical bridge, and
the wall-crossing qualification. Its six route predecessors and four
selected claim ledgers preserve imported results, author expectations,
deferred calculations, physical principles, and the mass-deformation
argument. Five countermodels distinguish monodromy labels from actual
massless particles, a vanishing magnetic period from electric isolation,
magnetic elementarity from nonlocality with the original electric photon,
and real-axis paths from the separate imaginary-period and nonreal-ratio
calculations.

`PhysicsLogic/Papers/Wilson1974/Fidelity.lean` independently checks
finite-spacing gauge invariance, conditional transfer-matrix quantization,
the printed lattice and strong-coupling formulas, area-law confinement with
its separate screened-loop and vacuum-loop premises, string resemblance,
uncertain transition order, and explicitly regulated-only conclusions.
Eleven physical countermodels distinguish named gauge/link/plaquette
relations from equations (3.4), (3.6), and (3.8), surface area from the
calculated coupling power, area laws from no-free-quark conclusions,
mean-field suggestions from established phase order, and finite-spacing
confinement from the unproved continuum transfer.

`PhysicsLogic/Papers/MerminWagner1966/Fidelity.lean` independently checks the
magnetic infrared argument and the separate source qualifications. Its
countermodels retain the thermodynamic-limit distinction, crystalline and
other nonmagnetic order, divergent susceptibility, the isotropy requirement,
and the separately scoped axial exception.

`PhysicsLogic/Papers/KosterlitzThouless1973/Fidelity.lean` independently
checks neutral microscopic vortices, the original dielectric-screening
transition, ordinary-order suppression, and the distinct logarithmic
metastability calculation. Its countermodels separate a neutral pair from an
isolated vortex, missing magnetic order from missing topological rigidity,
finite screening from the free-defect interpretation, spin-wave suppression
from full-correlation suppression, and a bounded barrier from thermodynamic
metastability.

`PhysicsLogic/Papers/TKNN1982/Fidelity.lean` independently checks the
magnetic Bloch family, the distinct Kubo-curvature and phase-patching
integrality steps, weak-potential and tight-binding calculations,
conditional gap-preserving deformation stability, the unresolved
gap-nonclosure expectation, and the original periodic noninteracting
linear-response scope. Eight countermodels prevent named Diophantine or
subband results from replacing the printed equations, distinguish curvature
from integrality, quantized total response from equal fractional subbands,
conditional stability from gap persistence, weak-field quantization from
strong-field tunneling suppression, and a periodic noninteracting system
from arbitrary interacting or disordered matter.

`PhysicsLogic/Papers/Friedmann1922/Fidelity.lean` independently checks the
nonstationary radius equation, the separately interpreted periodic-world
branch, the explicitly illustrative period estimate, and the complete
epistemic scope. Nine curvature countermodels distinguish named reductions
from printed equations, branch splits from classifications, turning points
from admissibility, finite world existence from genuine periodicity,
period calculations from temporal interpretations, and illustrative values
from empirical determination of the actual world.

`PhysicsLogic/Papers/Guth1981/Fidelity.lean` independently checks the
separate horizon and flatness diagnoses, the printed false-vacuum and entropy
formulas, displaced horizon, local-patch smoothing, baryon and monopole
qualifications, failed graceful exit through bubble percolation, and the
explicitly unresolved modified scenario. Thirteen typed countermodels
distinguish named inflation outputs from printed formulas, horizon from
flatness, stable neutral defects from magnetic monopoles, nearly complete
converted volume from connected percolation, expansion from phase-transition
completion, solving the initial cosmological problems from full viability,
entropy dilution from baryogenesis, and a conditional bubble repair from an
established viable modification.

`PhysicsLogic/Papers/LandauDamping1946/Fidelity.lean` independently checks
the initial-value and analytic-continuation argument, field damping,
initial-data regularity, and causal half-space penetration. Seven
countermodels separate collective-field damping from distribution damping,
short-wave growth from decrement dominance, smooth from nonsmooth initial
data, nonsmooth singularities from moving velocity poles, forward uniqueness
from retarded response, forward existence from determinism, and resonant
integrals from a selected contour prescription.

`PhysicsLogic/Papers/EpelbaumGloeckleMeissner1999/Fidelity.lean`
independently checks finite-order nuclear potentials, regulated iteration,
calibration, genuinely unfitted predictions, qualified deuteron results,
and the incomplete Delta extension. Its four countermodels distinguish
calibration from prediction, one successful prediction from cutoff
independence, a deep out-of-regime state from low-energy contamination,
and order-by-order improvement from an exact underlying theory.

`PhysicsLogic/Papers/Jaynes1957/Fidelity.lean` independently checks
maximum-entropy and canonical inference, the extra macroscopic-prediction
bridge, subjective information loss, and qualified semiclassical transition
rates. Its countermodels distinguish epistemic probability from objective
chance, maximum-entropy assignment from uniform or sharp macroscopic
predictions, equilibrium inference from actual dynamics, reduced means from
prediction reliability, and semiclassical calculations from the deferred
quantum-bath treatment.

`PhysicsLogic/Papers/Prandtl1904/Fidelity.lean` independently checks the
singular boundary-layer reduction, the explicitly derived flow-directed
pressure gradient and actual downstream pressure increase, qualified
separation, the separately controlled suction intervention, and the complete
scope.
Countermodels preserve nonnegligible wall friction, nonunique inviscid-limit
selection, boundary-generated vorticity, independent short-path hypotheses,
the independent tangential and normal wall-velocity conditions, recovery of
the outer tangential velocity, Prandtl's permission for a moving wall, the
distinction between a positive coordinate gradient and actual pressure rise
along reversed flow, the independent distinction between adverse pressure
and separation, finite global effects from vanishing layers, qualitative
versus quantitative observation, and available versus actually performed
interventions.

`PhysicsLogic/Papers/Rabi1939/Fidelity.lean` independently checks the actual
Larmor and weak-oscillating-field transition formulas, probability
normalization actually derived from the bounded resonance envelope and
squared sine, gradient-refocusing detector readout, calibrated isotope
observations, printed nuclear-moment formulas, qualified relative precision,
unresolved line shape, and the open hyperfine comparison. Ten typed
countermodels distinguish named resonance
or moment outputs from their printed formulas, a controlled drive from a
calculated transition, a calculated response from its transition
interpretation, a transition from physical detector readout, detector
readout from resonance location, and a located resonance from extraction of
the desired physical quantity; positive apparatus fields and a positive
detuning denominator do not themselves constrain an assigned probability,
and a bounded transition probability does not determine an arbitrary
complementary outcome or normalized two-state readout.

`PhysicsLogic/Papers/Einstein1916/Fidelity.lean` independently checks the
vacuum field equation, the separately selected trace-adjusted matter
equation, the approximate Newtonian limit, and light deflection. Nine
countermodels prevent universal coupling or covariance from selecting a
field equation, preserve the printed component formulas and chart-specific
conservation conditions, separate local inertial behavior from global
flatness, and distinguish Newtonian agreement from relativistic predictions.

`PhysicsLogic/Papers/EinsteinBrownian1905/Fidelity.lean` independently checks
the separate molecular-osmotic and mesoscopic random-step arguments, the
unnumbered diffusion-coefficient display actually derived from the original
equations (1)-(2) and a nonzero concentration gradient, the Gaussian point-source
solution, the derived two-time root-scaling law, its predictive frequency
interpretation, the section-5 molecular-count formula independently derived
from the coefficient and Gaussian spread, the experimental molecular-count
synthesis, and the conditional experimental conclusion. Thirteen value-bearing
countermodels distinguish printed diffusion formulas from named results,
uniform force-free equilibrium from actual diffusion-coefficient determination,
single-time diffusive agreement from two-time root scaling, zero-duration
coefficient/displacement agreement from molecular-count determination,
independent steps from a zero-drift law, square-root spread from a diffusion
equation, positive frequency density from predictive use, predictive from
ontic branching, and experimental testability from a unique microscopic
mechanism.

`PhysicsLogic/Papers/Nyquist1928/Fidelity.lean` independently checks
equilibrium frequency balance, the printed classical voltage-noise equation,
the impedance-network extension, limited microscopic-carrier interpretation,
the uncompleted gas-receiver kinetic-theory alternative, and the distinct
Planck-energy replacement. Six typed countermodels distinguish named thermal
noise from its printed equation, gas equilibrium from a completed kinetic
calculation, dissipative setup from noise calculation, separate noise and
dissipation calculations from their relation bridge, one-frequency equality
from a full-sector law, and numerical equality from physical noise readout.

`PhysicsLogic/Papers/CallenWelton1951/Fidelity.lean` independently checks
perturbative dissipation, equilibrium fluctuation, the actual generalized
quantum Nyquist formula, distinct Brownian, vacuum-radiation, and acoustic
applications, coherent-source interpretation, and the explicitly unfinished
irreversibility program. Seven typed countermodels distinguish named quantum
noise from its printed oscillator formula, a generalized-force label from
extensive conjugacy, setup from a completed noise calculation, separate
calculations from the fluctuation-dissipation bridge, a selected-frequency
identity from a full-sector relation, and a numerical identity from either
required physical readout.

`PhysicsLogic/Papers/EinsteinSpecialRelativity1905/Fidelity.lean`
independently checks distant-clock synchronization, relative simultaneity,
the separately supplied Lorentz and no-preferred-frame inputs, rod and clock
effects, velocity addition, transformed Maxwell equations, optical and energy
consequences, charge/current covariance, and the controlled slow-electron
route. Twelve value-bearing countermodels distinguish local clock readings
from distant synchronization, light-cone preservation from coordinate-scale
normalization, measured contraction from absolute deformation, kinematic
velocity composition from electron force dynamics, covariance from the
absence of preferred frames, nonvacuous two-frame setup from vacuous
implication-valued bridges, and established kinematics from its separate
theory/world interpretation.

`PhysicsLogic/Papers/HamiltonGeneralMethod1834/Fidelity.lean` independently
checks varying endpoint action, signed endpoint derivatives, complete motion
recovery, relative many-body reductions, and controlled first-order
perturbation. Its countermodels reject replacing varying action with
stationary action, recovering all motion from endpoint labels, promoting one
characteristic equation to a complete integral, treating a first-order
truncation as exact, or upgrading binary quadrature to a many-body solution.

`PhysicsLogic/Papers/Noether1918/Fidelity.lean` independently checks finite
symmetry/divergence relations, arbitrary-function identities, qualified
forward/converse reconstructions, sourceful field-equation balance,
multidimensional on-shell conservation, one-dimensional first integrals,
Hilbert's improper-energy criterion, and the explicit philosophy bridge.
Thirteen value-bearing countermodels distinguish the printed equations (13)
and (16) from mere labels, infinitely many parameters from arbitrary
functions, mixed consequences from independence, off-shell balance from
on-shell conservation, proper conserved currents from improper currents, and
finite symmetry from the separate infinite-extension requirement.

`PhysicsLogic/Papers/Onsager1931/Fidelity.lean` independently checks
thermodynamic insufficiency, chemical detailed balance, the actual
fluctuation-regression and source-formula chain, limited crystal evidence,
macroscopic approximation, isolated-boundary least dissipation, stationary
flow, magnetic and rotating-frame qualifications, and the explicitly deferred
general transport theorem. Fifteen value-bearing countermodels distinguish
entropy positivity from reciprocity, stationarity from detailed balance,
ensemble regression from pathwise dynamics, printed heat-fluctuation formulas
from reversal symmetry, reversed-field reciprocity from same-field symmetry,
ordinary inertial dissipation from rotating-frame dissipation, and anisotropic
heat conduction from an already established general theorem.

`PhysicsLogic/Papers/Casimir1945/Fidelity.lean` independently checks
fluctuation statistics, time-reversal parity correlations, the independent
regression hypothesis, field-reversed transport reciprocity, equal- and
opposite-parity consequences, the limited thermomolecular argument,
heat-current convention ambiguity, and electrical four-pole scope. Six
typed countermodels distinguish named reciprocity from its printed
coefficient equations, fixed current divergence from a unique current, one
reciprocal device from universal reciprocity, stationary virtual entropy
from a thermodynamic reciprocity proof, reversed-field reciprocity from
same-field symmetry, and opposite-parity reciprocity from ordinary
coefficient symmetry.

`PhysicsLogic/Papers/WuEtAl1957/Fidelity.lean` independently checks actual
beta-decay measurement, gamma calibration, artifact controls, physical
reflection, the physically negative signed alpha and derived negative beta,
their separately positive `0.4` and `0.7` rough magnitudes, actual
opposite-sign tensor couplings, and the separate conditional
charge-conjugation/open time-reversal assessment. Ten countermodels distinguish
nuclear-state parity from weak-law parity, directional asymmetry from
controlled reflection, gamma calibration from a performed beta measurement,
a named coefficient relation from its printed formula, positive magnitudes
from the observed directional signs, negative asymmetry coefficients from
the additional tensor-coupling sign inference, and a rough estimate from
exact determination.

`PhysicsLogic/Papers/PenziasWilson1965/Fidelity.lean` independently checks
radiometer calibration, foreground subtraction, the measured residual,
bounded distinct-direction and distinct-polarization observations, the
selected ten-month seasonal interval, proof-stage spectral exclusions, and
the merely tentative companion cosmological interpretation. Its six
countermodels preserve the actual measured residual and spectral formulas,
distinguish a positive central estimate from positivity across its entire
uncertainty interval, separate observed directional agreement from global
isotropy and ten-month stability from unrestricted future stability, and
ensure that a possible cosmological account is not incorrectly presented as
an observationally established explanation.

`PhysicsLogic/Papers/PoundRebka1960/Fidelity.lean` independently checks the
actual source/absorber apparatus, sensitivity calibration, independent
baseline control, two physically distinct reversal records, inexact offset
diagnosis, the additional inversion-stability premise, the original
orientation-average and 74-to-148-foot arithmetic, finite experimental
uncertainty, and explicit interpretation/evidence-support bridges. Fourteen
value-bearing countermodels prevent named relations from replacing actual
experimental geometry or formulas, distinguish raw reversal data from
calibrated temperature-controlled shifts, and separate redshift-model
support from support for a containing gravity theory.

`PhysicsLogic/Papers/WoottersZurek1982/Fidelity.lean` independently checks
the conditional EPR communication proposal, selected-state amplification,
linear superposition, unique evolution output, explicit mismatch with the
required cloned superposition, general-state scope, stimulated-emission
noise, predicted spontaneous companion, and deferred experiment. Nine
typed countermodels distinguish verbal state-distinction predicates from
actually distinct states, two-state copying from a superposition
calculation, linearity from the required output mismatch, mismatch from
the additional unique-output premise, and technical no-cloning from
separate theory/world grounding.

`PhysicsLogic/Papers/AharonovBohm1959/Fidelity.lean` independently checks
the scalar two-tube phase, covariant closed-loop formulation, actual
shielded-flux phase formula, field-free magnetic-interference bridge,
perfect shielding, diffraction grating, proposed but unperformed direct
test, exact fixed-flux scattering, and unresolved interpretive choice.
Nine typed countermodels distinguish named scalar or magnetic phases from
their printed formulas, field-free paths and gauge-independent circulation
from an observed interference readout, vacuously true calculation
implications from an inhabited technical route, and a completed
interference mechanism from separate theory/world grounding.

`PhysicsLogic/Papers/AndersonLocalization1958/Fidelity.lean` independently
checks the amplitude-evolution equation and one-site initial data, printed
first-order locator and heavy-tail formulas, typical first-order
nontransport, the separately qualified high-order path argument,
probability-one localization, actual late-time complex-amplitude tails on
an unbounded lattice, a nonzero retained origin amplitude, the zero
isolated-model transport rate, inverse-cube boundary transport, and the final
restricted scope. Eight typed
countermodels distinguish named locator or heavy-tail outputs from the
printed equations, actual unbounded spatial localization plus retained
initial-site amplitude from a zero transport rate without its separate
interpretation bridge, disorder setup from a kernel-decay calculation, kernel
decay from its localization interpretation, selected probability-qualified
localization from an unconditional all-state theorem, and completed
technical results from independent theory/world grounding in both
directions.

`PhysicsLogic/Papers/Berry1984/Fidelity.lean` independently checks the
adiabatic/interference premise, the actual curvature and phase formulas,
two-level degeneracy formulas, spin formulas and observation bridge, the
independent transported-box flux calculation, and the final scoped synthesis.
Seven typed countermodels distinguish named curvature, two-level, spin, and
transported-box results from their printed formula packages, slow local
continuation from a closed cycle, a connection invariant from a curvature
calculation, and completed holonomy calculation from its separate physical
significance bridge.

`PhysicsLogic/Papers/Hannay1985/Fidelity.lean` independently checks
approximate classical action invariance, the separate action-angle holonomy
calculation, quadratic-oscillator, rotating-hoop, driven-top, and
integrable-many-freedom applications, and the final qualification. Five
typed countermodels distinguish named classical holonomy from the printed
equations, a generic hoop-shape formula from circular specialization, slow
local continuation from a closed cycle, a connection invariant from a
curvature calculation, and completed holonomy from its physical
significance bridge. Its parallel certificate with Berry preserves shared
structure without identifying classical angle with quantum phase.

`PhysicsLogic/Papers/Crooks1999/Fidelity.lean` independently checks
protocol-indexed microscopic path reversal, the finite-time fluctuation
relation, reverse normalization and integrated entropy identity, Jensen's
separate mean-entropy inference, canonical endpoint/work reduction, the
nonequilibrium work identity and mean-work bound, self-reverse steady
preparation, and explicitly qualified long-time/Gaussian approximations.
Eight typed countermodels distinguish microscopic path reversibility from
state detailed balance or involutive reversal transport, exact fluctuation
symmetry from nonnegative entropy on every trajectory, a bare integrated
identity from the premises needed for Jensen's second law, an integrated
identity from the pointwise fluctuation relation, finite-time entropy from
its long-time heat approximation, and time-symmetric driving from steady-state
invariance.

`PhysicsLogic/Papers/KochenSpecker1967/Fidelity.lean` independently checks
the failure of merely statistical adequacy, the finite projector-coloring
obstruction, partial-algebra embedding, the additional spin-one measurement
bridge, unperformed direct experimental status, the failed observable-splitting
escape, the positive restricted spin-one-half model, sequential probability
propagation, von Neumann's stronger additivity premise, and the imported
quantum-logic separation. Four typed countermodels distinguish statistical
agreement from functional preservation, compatible relations from unrestricted
additivity, per-experiment probability matching from between-experiment
propagation, and finite coloring failure from an actual physical measurement
test.

`PhysicsLogic/Papers/Heisenberg1927/Fidelity.lean` independently checks the
complete original gamma-microscope argument, the proof-stage beam-divergence
correction, qualitative Planck-order accuracy relation, separate selected
Gaussian formula, operational kinematics, energy-time measurements,
experiment-relative value assignment, transition coherence, repeated
observation, packet evolution, high-excitation and macroscopic scope,
causality, resonance qualification, weak quantization, and coupled rotor.
Its twenty-one physically valued boundaries distinguish recoil from the
corrected microscope mechanism, positive quantities from a quantitative
order relation, microscope disturbance from the independent Gaussian result,
a selected packet from a universal state theorem, statistical prediction
from objective chance, ensemble behavior from a single trajectory, and
proposed or calculated experimental quantities from their stronger
interpretations.

`PhysicsLogic/Papers/Kennard1927/Fidelity.lean` independently checks
transformation-related probability amplitudes, the printed square-modulus
density, doubled-variance precision, selected Gaussian saturation, a
separately proved general positivity inequality, alternative exact
observations, limited joint-observation interpretation, and classical-form
packet motion. Eight physically valued boundaries reject promotion of one
Gaussian equality to a general theorem, separate alternative exact
measurements from a joint one, retain the square-modulus probability
formula, distinguish prepared-state spread from measurement disturbance,
and prevent classical packet-center motion from erasing initial quantum
spread.

`PhysicsLogic/Papers/Robertson1929/Fidelity.lean` independently checks the
original Hermitian mean and rms definitions, integration-by-parts and Schwarz
inputs, printed normalized-commutator formulas, canonical-pair specialization,
angular-momentum component identities, separately calculated magnetic-state
saturation, and tentative polynomial-operator extension. Nine physically
valued countermodels distinguish named uncertainty and angular bounds from
their printed formulas, a vacuous Schwarz implication from an applicable proof
or established bound, rms definitions from a commutator inequality, a
calculated vanishing commutator from a strictly positive bound, a valid
angular inequality from saturation, and an expandable operator from a proved
polynomial extension.

`PhysicsLogic/Papers/Ozawa2003/Fidelity.lean` independently checks the
three distinct uncertainty formulations, system-probe operational rms
definitions, printed universal and generalized relations, the extra
independent-intervention premise needed for a product-only bound, the
back-action-evading benchmark, dependent-transducer counterexample, and
unperformed optical implementation proposal. Twelve real-valued boundaries
distinguish named outputs from all three printed formulas, prepared-state
dispersion from device error and disturbance, noiseless follow-up from joint
unbiasedness, universal or generalized relations from the product-only law,
linearity from intervention independence, error-free measurement from
disturbance-free measurement, and an experimental proposal from confirmation.

`PhysicsLogic/Papers/Kadanoff1966/Fidelity.lean` independently checks
approximate cell-spin construction, the retained equations (4)-(11),
controlled scaling, singular-free-energy homogeneity, separately qualified
one- and two-sided logarithmic branches, long-distance correlation,
coherence-length scaling, the three fixed nonzero physical normalization
factors in equations (22)-(23), direct critical-exponent relations, and the
separately tentative effective-coupling regularity premise. Eight typed
countermodels distinguish a named two-valued cell spin from its actual
effective-field and spin-sum formulas, pointwise proportionality from one
fixed physical normalization, fixed nonzero normalization from literal
observable equality, the direct equations (14a)-(14b) from the tentative
equation (15), a one-sided logarithmic branch from the two-sided amplitude
equality, and the correlation exponent relation from the distinct
thermodynamic relation.

`PhysicsLogic/Papers/WegnerHoughton1973/Fidelity.lean` independently checks
the original sharp-cutoff shell elimination, the printed equation (2.20),
fixed-point and magnetic-exponent interpretation, exact n-vector reduction,
printed epsilon-expansion coefficients, separate large-N solution, and the
explicitly unfinished finite-cutoff integration. Eleven real-valued
countermodels distinguish named generator and epsilon results from their
printed formulas, an exact infinitesimal flow from a fixed point, perturbative
coefficients or a large-N solution, either infinitesimal or perturbative data
from a finite-step recursion, and completed technical results from independent
physical grounding.

`PhysicsLogic/Papers/Wetterich1993/Fidelity.lean` independently checks the
quadratic infrared regulator, generating functional, average field, modified
Legendre transform, printed effective-average-action flow, separately supplied
infrared and ultraviolet endpoint calculations, constant-field projection,
qualified truncation, unresolved quantitative error control, and physical
realization bridge. Eleven real-valued countermodels distinguish a named flow
from its printed equation, exact flow from endpoint conditions or interpolation,
endpoint conditions from the interpolation bridge, an approximate potential
equation from either exact functional flow or quantitative accuracy, and
technical completion from independent theory/world grounding. The certificate
does not identify the smooth regulator or Legendre construction with the
sharp Wilsonian shell transformation.

`PhysicsLogic/Papers/Lorenz1963/Fidelity.lean` independently checks the
central and noncentral nonperiodic-instability arguments, deterministic
finite-resolution forecast divergence, finite-memory numerical recurrence,
the severely truncated three-mode convection equations, explicitly
non-probative finite return-map evidence, and unresolved atmospheric
applicability and forecast-horizon scope. Seven proposition-valued
countermodels distinguish finite numerical evidence from a proof of
continuum nonperiodicity, correct truncated equations from fidelity to
strong convection, deterministic point-prediction failure from ontic
indeterminism or tested ensemble agreement, and finite-model instability
from both atmospheric validation and an exact forecast horizon.

`PhysicsLogic/Papers/LandauSuperfluidity1941/Fidelity.lean` independently
checks the assumed potential-vortex ordering, selected quantum-liquid
spectrum, printed phonon/roton dispersions, approximate excitation
thermodynamics, the roton minimum actually derived and attained from the
zero-temperature quadratic spectrum, the selected-wall critical-flow
argument, rotating-vessel two-motion statistics, two-velocity hydrodynamics,
and unresolved scope. Seven typed countermodels distinguish spectral ordering
from its derivation,
a named spectrum from its actual branch formulas, thermodynamics from
rotating statistics, spectra from hydrodynamics, selected-wall stability
from absence of every dissipation channel, a valid quadratic roton evaluated
at one momentum from attainment of its global critical-velocity minimum, and
a named critical velocity from the individual phonon/roton threshold formulas.

`PhysicsLogic/Papers/BogoliubovSuperfluidity1947/Fidelity.lean` independently
checks the microscopic weak-gas setup, interaction stability, printed
collective spectrum, linearization, canonical diagonalization, spectral
asymptotics, equilibrium threshold, selected-channel frictionless motion,
molecular depletion, binary-collision proposal, hard-core assessment, and
qualified real-liquid extension. Fifteen typed countermodels distinguish
each genuinely separate inference, including quasiparticle energy from
number conservation, a spectrum from equilibrium occupations, a threshold
from dissipation suppression, selected stability from absence of all
dissipation channels, and a proposed liquid extension from an exact
real-liquid derivation.

`PhysicsLogic/Papers/FermiPastaUlam1955/Fidelity.lean` independently checks
the validated nonlinear-chain run family, printed quadratic-chain equation,
reported one-percent first-mode near return, selected finite-time
nonequipartition, explicitly qualified scope, and conjectural quasi-state
interpretation. Four numerical countermodels separate the named run from
its actual equation, reported nonequipartition from exclusion of later
equipartition, a modal near return from exact full-state recurrence, and a
selected family of runs from universally absent thermalization.

`PhysicsLogic/Papers/KortewegDeVries1895/Fidelity.lean` independently checks
the physical long-wave approximation, printed deformation equations and
positive solitary profile, separately derived localized and periodic
families, stationary kinematics, nonstationary deformation, and qualified
higher-order stationary series. Six value-bearing countermodels distinguish
named outputs from the printed formulas, a physical regime from its
deformation calculation, a localized pulse from the cnoidal family,
finite-order stationary support from analytic convergence, and one
stationary profile from stationarity of every admissible wave.

`PhysicsLogic/Papers/Penrose1965/Fidelity.lean` independently checks the
nonspherical-collapse motivation, trapped surface, printed optical-scalar
equation, completeness reductio, finite-affine focusing, compact-boundary
bridge, separately supplied topological obstruction, conditional physical
alternatives, and qualified future null incompleteness. Four typed
countermodels separate partial optical data from the actual focusing
formula, exact spherical collapse from settled generic collapse, and future
null incompleteness from both curvature divergence and black-hole existence.

`PhysicsLogic/Papers/AlbrechtSteinhardt1982/Fidelity.lean` independently
checks thermal phase structure, standard bubble nucleation, failed
old-inflation exit, the separately assumed fluctuation-dominated slow-field
regime, observed-region containment, distinct cosmological targets,
approximation and tuning, and deferred postinflation physics. Eight typed
countermodels separate sufficient expansion from bubble completion, a
steepest-descent breakdown from slow field evolution, named inputs from the
printed potential and expansion formulas, many e-foldings from containment,
containment from flatness, and selected successes from either analyzed
thermalization or baryogenesis.

`PhysicsLogic/Papers/Kubo1957/Fidelity.lean` independently checks the printed
after-effect equations, exact ensemble response, qualified operational
interpretation, canonical relaxation, distinct static limits, equilibrium
correlations, magnetic and conduction applications, field-reversed
reciprocity, frequency-resolved quantum fluctuation-dissipation, full
frequency sum rules, and separate Einstein relations. Fourteen typed
countermodels retain the actual response and conductivity formulas while
distinguishing ensemble evaluation from observation, field reversal from
frequency parity, one frequency from a whole sector, ordered current traces
from their spectrum transforms, a full-spectrum rule from a projected band,
and simple from interacting conductivity-diffusion relations.

`PhysicsLogic/Papers/Feynman1948/Fidelity.lean` independently checks measured
versus unmeasured alternatives, additive action and path-composition
postulates, the printed short-time Schrodinger derivation, distinct
finite-small and strict-zero classical limits, action-variation identities,
nonlocal memory, Gaussian oscillator elimination, two-history density
matrices, inclusive final-state sums, formal spin and relativistic
extensions, and stated prediction limits. Nineteen typed countermodels
prevent a phase postulate from becoming a path measure, a stationary action
from reconstructing quantum interference, finite-small behavior from
becoming an exact zero-parameter limit, and formal equations or completed
technical calculations from replacing physical interpretation and
theory/world grounding.

`PhysicsLogic/Papers/Hawking1975/Fidelity.lean` independently checks
semiclassical validity, collapse-dependent mode mixing, observer-relative
particle content, the original horizon-ray and thermal occupation formulas,
spin and rotating/charged extensions, separately qualified pair imagery,
integrated flux versus local renormalized stress, quasi-stationary mass
loss, generalized entropy compensation, and the unresolved endpoint. Nine
typed countermodels distinguish named formulas from the original equations,
Bogoliubov expansion from actual particle production, heuristic pairs from
a thermal calculation, integrated flux from local stress, thermal emission
from the generalized second law, and controlled evaporation from a solved
Planck-scale endpoint.

`PhysicsLogic/Papers/HohenbergKohn1964/Fidelity.lean` independently checks
potential uniqueness and state determination only for the specified
nondegenerate sector, density-functional minimization, first-order versus
generic representability, polarizability kernels, Friedel nonanalyticity,
finite-gradient failure, printed local gradient and interpolation formulas,
asymptotic rather than convergent expansion, and untested atomic proposals.
Ten typed countermodels distinguish equal degenerate densities from state
identity, positivity and normalization from representability, first-order
realization from the stronger generic expectation, one gradient constraint
from all required scale conditions, exactness in two ideal limits from
accuracy for an actual system, minimization from physical-energy attainment,
and potential-dependent internal energy from a universal density functional.

`PhysicsLogic/Papers/Laughlin1983/Fidelity.lean` independently checks the
printed Jastrow wavefunction and plasma mapping, independent numerical and
plasma evidence, separate screened quasihole, orbital-counting, and
approximate quasielectron charge calculations, excitation algebra,
quantum-fluid interpretation, localization, Hall conductance, and open
scope. Nine typed countermodels distinguish named outputs from the printed
formulas, variational support from an exact ground state, a plasma analogy
from quantum incompressibility, incompressibility from localized fractional
charge and a Hall plateau, a numerical charge identity from a functional
assignment, unit-filling charge from genuinely fractional charge, and an
excitation gap from its physical fluid interpretation.

`PhysicsLogic/Papers/Hubble1929/Fidelity.lean` independently checks the
selected nebular observations, residual-aware equation of condition, the
separate 24-object and nine-group fits with their quoted uncertainties,
the derived overlap of their non-singleton probable-error bands, the
independently adopted rounded coefficient with its checked `465 < 500 < 513`
ordering and no assigned uncertainty, an inhabited four-object Virgo subset
with actual two-million-parsec assignments and universal parent-sample
distance maximality, additional consistency checks, the explicitly rough and
distance-restricted relation, the later NGC 7619 consistency test, open
Virgo-motion and distance-scale uncertainty, NGC 404's printed `-25 km/s`
velocity and derived dominant peculiar residual, and tentative de Sitter
interpretation. Fifteen
typed countermodels separate assigned observations from a fit, the two
reported solutions from the adopted coefficient, central values from
uncertainty, overlapping `475` and `500` candidates from a uniquely selected
coefficient, individual residuals from grouped peculiar motion,
correct two-megaparsec Virgo subset membership from maximal distance within
the parent sample, small unsigned velocity from a genuinely dominant
peculiar residual,
downstream consistency from the preceding relation, a rough local trend
from an exact universal law, and a possible cosmological explanation from
an established one.

`PhysicsLogic/Papers/Mayer1949/Fidelity.lean` independently checks the
odd-nucleus spin observations, qualified strong-spin-orbit level ordering,
the separately derived real-valued same-l higher-j binding-energy preference,
strictly increasing selected f/g/h/i partner binding-energy gaps, ordered
shell filling, the actual Table I high-j capacities, observed higher magic
numbers, isotope-assignment evidence, the explicitly bounded data set,
shell-end isomerism, and unresolved many-body scope. Ten value-bearing
countermodels distinguish correct higher-j assignments from the actual
binding-energy order, positive higher-j partner preference from genuinely
increasing spin-orbit splitting, named capacities from their twice-j formula,
observed
closures from an inferred level ordering, calculated closures from exact
within-shell order, good finite agreement from an exact nuclear model,
unreported exceptions from complete data, and a level break from the
additional adjacency premises needed to explain isomerism.

`PhysicsLogic/Papers/Higgs1964/Fidelity.lean` independently checks the
selected broken U(1) vacuum, the actual equations (3)-(4) and vector-mass
coefficient, the zero-coupling Goldstone/longitudinal bridge, semisimple
massive-versus-massless gauge components, deferred phenomenological
expectations, and the explicitly conjectural quantized interpretation in
the original paper. Eight typed countermodels distinguish a broken vacuum
from its field equations, a named mass claim from the printed coefficient,
finite-coupling mass from the zero-coupling bridge, the U(1) result from its
semisimple extension, a broken component from mass generation in unbroken
directions, and a classical calculation from a proved quantum propagator
pole; they also keep technical completion distinct from theory/world
grounding in both directions.

`PhysicsLogic/Papers/Metropolis1953/Fidelity.lean` independently checks the
finite periodic cell, canonical configuration reduction, the modified
importance-update acceptance rule, detailed balance, accessibility,
asymptotic equilibration, rigid-sphere specialization, imported virial
identities, finite equation-of-state evidence, and explicitly unresolved
mixing and thermodynamic-limit scope. Detailed balance is the actual
canonical population-flux equality on every admissible pair; accessibility
is finite reflexive-transitive reachability through strictly positive update
probabilities. Eighteen value-bearing countermodels
separate symmetric proposals from detailed balance, discarded rejected
attempts and non-Boltzmann population weights from the actual directional
population-flux equality, globally balanced disconnected Markov kernels from
finite positive-path connectivity, detailed balance from
accessibility, local proposals from their additional accessibility inputs,
asymptotic equilibration from finite-run convergence, canonical Monte Carlo
updates from physical dynamics, finite pressure evidence from the
thermodynamic limit, statistical error from finite-size control, and
periodic-cell definitions from both multiphase coverage and minimum-image
justification.

`PhysicsLogic/Papers/Steane1996/Fidelity.lean` independently checks global
parity interference, classical-coset quantum encoding, first-basis syndrome
recovery, complementary-basis recovery, exact restoration and environmental
decoupling, the separate proved equal-distance and conjectural general code
existence claims, model-conditional stochastic reliability, and unresolved
noisy-correction/channel-capacity scope. Fifteen proposition-valued and
value-bearing countermodel boundaries distinguish interference from code
construction, proved special
code existence from the general conjecture, noiseless exact recovery from a
noisy-recovery analysis, named complementary recovery from its printed
signed-syndrome formula, selected encoding from syndrome extraction,
first-basis recovery from complementary recovery, two named recovery stages
from arbitrary-error reduction, and theory-model grounding from an actual
technical recovery route. They additionally
reject Boolean parity certificates without Steane's printed matrix, privacy
flags without an actual syndrome record, the explicit two-error syndrome
alias and logical flip, and mixed logical supports despite an unchanged
eight-term codeword count.

`PhysicsLogic/Papers/CoffmanKunduWootters2000/Fidelity.lean` independently
checks the printed two-qubit spin flip and tangle formulas, pure-state
monogamy, the separate convex-roof mixed-state extension, saturating states,
alternative entanglement measures, the permutation-invariant residual,
the original eight complex amplitudes and all twelve diagonal, planar, and
tetrahedral monomials, the restricted two-dimensional spectral determinant,
residual permutation invariance derived from three actual selected-tangle
equalities rather than an asserted framework field,
exact normalized GHZ and full complex single-excitation examples, and the
conjectural n-qubit extension. Fifteen
value-bearing countermodels distinguish named formulas from actual source
equations, prepared three-qubit data from its monogamy calculation,
pairwise entanglement from a three-party residual, the proved three-qubit
result from the n-qubit conjecture, classical correlation from
nonseparability, positive uncalibrated values from entanglement witnesses,
mixed-state marginal entropy from pure-state entanglement, subsystem labels
from physical preparation, preparation from subsystem reduction, and purity
from the missing separability/entropy bridge. They additionally reject a
named residual missing its actual tetrahedral monomial, the zero determinant
of the full operator in place of the restricted eigenvalue product, a
spurious residual after the required planar cancellation, and a negative
signed tangle obtained by dropping the printed absolute value.

All 191 independent static certificates use kernel-checked reduction. Their
source maps contain 6,108 claims, including 1,615 public main conclusions;
both hand-written ledgers review all public conclusions and agree on 4,687
reviewed claims. The certificates independently cover all 1,497 source
routes and realize 1,906 inhabited retained-versus-rejected countermodel
boundaries.
`scripts/check_proof_trust.py` confines compiler-assisted finite decisions to
named theorems in exact auxiliary paper `SourceMap.lean` or `Coverage.lean`
modules. It strips nested Lean comments and quoted strings, recognizes
balanced inline or multiline declaration attributes, and rejects decisions
inside definitions, attribute arguments, anonymous commands, or
metaprogramming commands. Regression tests prevent an attributed definition
or later command from borrowing the preceding theorem's trust classification.
The audit reports source-map provenance decisions separately from semantic-
coverage decisions; a single tactic site may generate multiple elaborated
compiler axioms.

`scripts/CheckTrustedAxioms.lean` independently rejects nonfoundational proof
dependencies for the reviewed named declarations, including every paper-
fidelity certificate and representative cross-domain physics results.
`scripts/CheckAxiomInventory.lean` additionally enumerates every elaborated
declaration owned by a production module, including generated theorems,
proof-valued definitions, and unused axioms that no source-name scanner or
handwritten list would find. A second enumeration
checks that none escaped the inventory. Source-authored `theorem` and `lemma`
declarations are separately matched against Lean's environment, with inline
attributes, private declarations, and multiline names covered by regressions.
The command reports the complete current counts. A first shared traversal
proves that every non-auxiliary declaration depends only on `propext`,
`Classical.choice`, and `Quot.sound`; a second traversal adds the approved
auxiliaries and verifies that each of the resulting compiler-generated
axioms actually originates in a paper `SourceMap` or `Coverage` module with
an explicit compiler-assisted source site. It reports the source-map and
semantic-coverage axiom counts separately, reflecting tactics that produce
multiple obligations from one source site. The elaborated owner of every
compiler axiom must itself be a source-authored theorem in that same approved
module; a definition or anonymous generated owner cannot borrow the module's
permission.
Therefore no compiler-assisted auxiliary proof can leak transitively into
philosophy, paradigms, technical frameworks, main paper results, or independent
fidelity certificates. Both traversals share their visited dependency state,
so the standard audit remains practical without the slow legacy
declaration-by-declaration trace.

`scripts/CheckIndependentReuse.lean` separately checks that a downstream
consumer can reuse Bell's original inequality, AMPS's strong-subadditivity
conflict and actual resolution trilemma, Maldacena's positive-coupling
evidence-versus-conjecture countermodel, Seiberg-Witten's genuine
monopole-dyon nonlocality, a genuine neutral vortex-antivortex pair,
Mermin-Wagner's nonmagnetic-order qualification, and both independently
sourced temporal-asymmetry realizations, while also exercising Friedmann's
cosmological underdetermination, Landau's field/distribution distinction,
and the finite-cutoff boundary of nuclear EFT through the public interfaces.
The same downstream checks also preserve Jaynes's epistemic/objective
probability distinction, Prandtl's singular wall-friction distinction, and
Einstein's covariance-versus-field-equation distinction.
Additional independent clients exercise Hamilton's stationary/varying-action
distinction, Wu's performed beta-measurement requirement, and the
observational-versus-interpretive boundary in Penzias and Wilson. The
Runge-Gross client preserves time-gauge-qualified potential determination and
the difference between a stationary action and a minimum. Cross-source
clients also compare Everett's and Rovelli's independently grounded observer
roles, Wu's actual reference-calibration run against Bohm's actively
unfaithful momentum indication, and the separate Penzias-Wilson and FIRAS
routes to operationally established temperature values.

`PhysicsLogic/Papers/Kibble1976/Fidelity.lean` independently checks broken
symmetry, random protodomain formation, separate wall/string/monopole
obstructions, qualified initial production fractions, defect-network
evolution, and unresolved monopole abundance and string effects. Five
physical countermodels distinguish broken symmetry from independent domain
formation, nontrivial homotopy from a selected winding or four-domain vertex,
initial monopole abundance from present abundance, and possible early string
influence from a calculated mechanism.

`PhysicsLogic/Papers/FeynmanTwoFluid1954/Fidelity.lean` independently checks
the density-mode variational upper bound, phonon/roton interpretation,
dilute excitation statistics, the printed low-temperature formulas,
two-velocity moving-fluid formulas, the unresolved backflow obligation,
and the approximate impurity estimate. Thirteen concrete boundaries reject
promotion of an upper bound to an exact excitation energy, replacement of
printed formulas by named outputs, or substitution of vacuous conditional
calculations for the corresponding physical setups and results.

`PhysicsLogic/Papers/Kerr1963/Fidelity.lean` independently checks the
algebraically special ansatz, distinct nonzero-mass and degenerate branches,
the stationary exact exterior, both printed metric presentations,
ring-delimited analytic scope, and approximate physical identification.
Eleven countermodels separate symmetry labels from the vacuum equation,
named formulas from their printed contents, exterior from global
analyticity, approximate multipoles from exact invariants, a desired matter
interior from an actual construction, and completed mathematics from
theory/world grounding.

`PhysicsLogic/Papers/Gamow1928/Fidelity.lean` independently checks the
rectangular finite barrier, the source-derived strict same-barrier
transmission bounds and energy ordering, distinct complex-energy damping
step, separately
selected low- and high-energy radial escape calculations, printed equations
(5)-(7), the qualified Geiger-Nuttall comparison, the unknown nuclear
potential, the amplitude-squared exponential survival law, and the unproved
gamma-transition expectation. Seven concrete
boundaries separate unequal-width sub-barrier energy ordering from a valid
same-barrier transmission comparison, a classical barrier from
outgoing-state damping, an
expected gamma association from a mechanism, qualitative energy dependence
from an exact empirical law, a positive decay constant from an exponential
survival curve, and named positive decay calculations from the paper's
actual displayed formulas.

`PhysicsLogic/Papers/KolmogorovLocalStructure1941/Fidelity.lean`
independently checks local increment-law definitions, the tentative
high-Reynolds-number isotropy hypothesis, the distinct first and second
similarity hypotheses, incompressibility, dimensional normalization,
inertial-range restrictions, printed longitudinal/transverse ratios, and
qualified experimental testability. Seventeen typed countermodels reject
global isotropy, rigorously derived cascades, universal coefficient
determination, later five-thirds and four-fifths laws, experimental
confirmation, and independent theory/world grounding as consequences of
weaker statements in the original argument.

`PhysicsLogic/Papers/Ramsey1950/Fidelity.lean` independently checks
separated-field interference, spin specialization, actual drive-frequency
equality and all-positive-speed zero phase versus a detuned one-speed
integer-cycle false resonance, free-phase and beam-averaging stages,
explicitly uncalculated intermediate detuning,
printed transition-probability and line-width formulas, empirical offset
and discrepancy interpretations, experiment-specific precision, and
prospective no-drive spectroscopy. Fifteen physical countermodels retain the
distinction between selected-velocity interference and an averaged beam,
an off-resonant full-cycle coincidence and genuine all-speed resonance,
asymptotic approximations and interpolation, calculated and observed widths,
observed disagreement and an established explanation, one twentyfold
improvement and a universal gain, and a proposed application versus a
completed neutron experiment. Additional source-level boundaries reject a
printed equation-(12) expression without normalized two-state mixing,
bounded speed-resolved probabilities without a normalized molecular-beam
weight, and a named beam average without positive selected-velocity support.

`PhysicsLogic/Papers/HaxelJensenSuess1949/Fidelity.lean` independently checks
the printed oscillator table, actual real-energy placement of each marked
high-angular-momentum term between its completed predecessor and residual
parent group, spin-orbit reordering, assembled nuclear magic-number closures,
observed isotope agreement, and the explicitly schematic potential. Nine
concrete countermodels distinguish successive group labels from physical
energy placement, oscillator multiplicities from the selected reordering,
listed quantum numbers from their coordinate and spin-orbit rules, one
closed shell from the full displayed pattern or empirical agreement, and a
structural explanation from an exact many-body derivation.

`PhysicsLogic/Papers/Nakano1956/Fidelity.lean` independently checks the
arbitrary-time retarded current response, thermal correlation kernel,
printed equations (1)-(5), exact static conductivity, separately assumed
relaxation ansatz, and restricted applicability. Five physical
countermodels separate named current outputs from printed response and
conductivity formulas, causality from thermal equilibrium content, an exact
static formula from a late-time relaxation assumption, and subsystem
Hamiltonian decomposition from quantitative perturbative control.

`PhysicsLogic/Papers/PerlmutterEtAl1999/Fidelity.lean` independently checks
the observed supernova samples, stretch standardization, printed magnitude
relations, double nuisance-parameter marginalization, selected FRW fit,
explicit systematic errors, and qualified acceleration interpretation. Ten
typed boundaries reject a cosmological fit without a fit calculation,
unique dark-energy ontology from a positive fitted cosmological constant,
exhaustive exclusion of alternatives from a named error budget,
independence of analyses that share observations, and vacuous fit
contracts without inhabited observational input.

`PhysicsLogic/Papers/GurneyCondon1928/Fidelity.lean` independently checks
the original separate low- and high-energy nuclear wave-overlap routes,
their conditional energy-rate comparison, the distinct inverse-square
alpha-scattering consistency argument, and the qualified field-emission
analogy. Six physical countermodels distinguish classical confinement from
under-barrier wavefunction overlap, finite escape chance from a positive
observation duration, a positive decay rate from exponential survival, an
exponential survival curve from correctly conditioned history-independent
future probability, a completed decay calculation from the independent
scattering check, and an external-field analogy from the actual nuclear decay
derivation. This shares a technical framework with Gamow's paper without
identifying their original inference patterns.

`PhysicsLogic/Papers/GoldstoneSalamWeinberg1962/Fidelity.lean`
independently checks the perturbative singular inverse propagator, the
separate conserved-current spectral argument, the additional integrated-charge
and convergence hypotheses, vacuum-family interpretation, composite-field
approximations, and explicitly conjectural alternatives. Nine physical
countermodels prevent a broken vacuum from automatically supplying a
nonannihilating global charge or a controlled charge integral, distinguish
named inverse-propagator and spectral outputs from the original displayed
formulas, and keep the one-particle and two-boson poles independent.

`PhysicsLogic/Papers/LeeYang1952/Fidelity.lean` independently checks the
finite partition polynomial, its separately derived positive-real zero
exclusion, thermodynamic pressure limit, zero-free analyticity, conditional
transition localization, ferromagnetic circle theorem, one-dimensional
root-gap argument, and imported two-dimensional transition calculation.
The finite exclusion uses the printed positive coefficients and an actual
positive real activity value; it is not assumed by the setup. Ten
source-shaped countermodels separate a positive activity label from its
negative actual fugacity, keep finite unit-circle zeros separate from
accumulation at the positive physical point, keep localization separate from
transition existence, preserve the possibility of a singular thermodynamic
limit despite regular finite systems, and reject transition existence from
either a model dictionary or unbridged zero accumulation.

`PhysicsLogic/Papers/RiessEtAl1998/Fidelity.lean` independently checks the
original observed supernova sample, calibrated luminosity distances, printed
FRW distance and distance-modulus formulas, selected chi-square fit,
two-component acceleration interpretation, assessed systematics, and separate
cosmological consequences. Twelve physical countermodels distinguish named
outputs from the paper's displayed equations, calibrated data from a completed
fit, a preferred parameter region from inferred acceleration, assessed
systematics from exhaustive exclusion, and vacuous fit contracts from an
inhabited observational inference.

`PhysicsLogic/Papers/Schwarzschild1916/Fidelity.lean` independently checks
the original coordinate construction, exact exterior integration, printed
equation-(14) metric coefficients, continuity and uniqueness conditions,
finite-order nonuniqueness, equations (15)-(18), imported Mercury comparison,
circular-orbit frequency law, and speculative molecular analogy. Ten physical
countermodels prevent a named exact orbit from supplying any omitted first
integral or the printed reciprocal-radius equation, prevent a named line
element from supplying its exact coefficient, and show that finite-order
agreement does not determine either the exact metric or its continuity
constant.

`PhysicsLogic/Papers/SmoluchowskiBrownian1906/Fidelity.lean` independently
checks experimental controls, finite stochastic collision imbalance,
probabilistic branching, separate small-particle persistent-flight and
large-particle Stokes approximations, the strict nonzero small-angle
truncation gap, its independently source-mapped realization of the
foundational nonvacuous controlled-approximation paradigm, the distinct
preliminary and corrected large-particle predictions and their
source-specific correction factor, the diffusion
bridge, apparent suspension stability, and unresolved aggregation. Thirteen physical
countermodels distinguish named positive spread from the original flight and
drag formulas, bounded small-angle approximation from exact cosine
truncation, preliminary from corrected relaxation displacement, equal
collision probabilities from equal realized collision counts, square-root
displacement from the diffusion equation, approximate coefficient agreement
from identity, and slow settling from observed or explained aggregation.

`PhysicsLogic/Papers/Blasius1908/Fidelity.lean` independently checks the
inherited small-friction program, thin-layer equation reduction, adverse
pressure separation mechanism with actual flow-directed pressure rise,
opposite-sign near-wall and outer velocities, and zero one-sided wall-normal
velocity derivative, printed flat-plate similarity and drag formulas,
independently matched profile constant, steady and impulsive starts,
accelerated-start approximation, cylinder applications, and open
series-convergence and developed-wake obligations. Twenty-three physical
countermodels reject global viscous irrelevance, omitted pressure-boundary
obstructions, automatic reduction, conflation of tangential no-slip with
normal impermeability, recovery of the outer flow without an independent
matching condition, tangential slip hidden behind impermeability, a chart
pressure gradient mistaken for flow-directed pressure rise, zero wall shear
mistaken for actual reverse flow, automatic numerical matching, exact
truncated pressure, interchangeable start
protocols, unproved convergence, universal friction independence,
quantitative wake accuracy, and unsupported theory/world grounding.

`PhysicsLogic/Papers/Bethe1949/Fidelity.lean` independently checks the exact
neutral radial comparison, displayed cross-section and bound-state formulas,
controlled zero-energy range replacement, low-energy truncation, separate
triplet extraction and borrowed singlet range, Coulomb modification,
high-energy discrepancy, and qualified charge dependence. Twenty-two physical
countermodels also distinguish totalized division at zero wave number from a
physical positive scattering domain, distinguish a nonzero-phase exact cross
section from actual unitarity saturation, and independently refute the
sine-squared formula when either the physical wave square or same-energy
phase-shift readout is absent. They separate exact
identities from controlled approximation,
accurate effective-range laws from resolving an interaction's shape,
low-energy agreement from high-energy accuracy, proton information from the
missing singlet data, approximate charge independence from equality, and
detailed discrepancy diagnostics from an explanation.

`PhysicsLogic/Papers/Kitaev2001/Fidelity.lean` independently checks the
exact solvable point, boundary-root and bulk-spectrum formulas, finite-chain
Majorana tunneling, parity-changing phase cycle, loop invariant, endpoint
Pfaffians, weak-pairing gap criterion, and conditional Josephson proposal.
Eleven physical countermodels separate named outputs from the printed
equations, a finite gapped wire from exact ground-state degeneracy,
algebraic reindexing from physical boundary equivalence, odd normal-state
Fermi parity from superconducting gap opening and boundary modes, and a
proposed four-pi signature from an established material realization.

`PhysicsLogic/Papers/Parker1969/Fidelity.lean` independently checks
canonical quantization, spin-statistics assumptions, original Bogoliubov
operator and occupation formulas, infinite-volume inequivalence, adiabatic
invariance, a separately postulated physical particle definition, species-
and regime-dependent no-creation results, conformal extensions, and heuristic
cosmological feedback. Fifteen physical countermodels prevent mode expansion
from implying creation, adiabatic control from implying exact conservation,
canonical quantization or created particles from selecting the physical
operator, one species from determining all species, bounded conformal results
from proving arbitrary-expansion or minimally coupled scalar claims, and
feedback heuristics from deriving the Einstein-Friedmann equation.

`PhysicsLogic/Papers/CHSH1969/Fidelity.lean` independently checks all 41
source claims and eight dependent routes, including imperfect reference
correlation, generalized Bell inequalities, counting-rate translation,
detector and sample caveats, the limitations of earlier experiments, the
displayed coincidence and single-rate formulas, polarizer-efficiency
requirements, and the conditional proposed discrimination experiment. Eight
physical countermodels distinguish normalized distributions from
setting-independent distributions, imperfect from perfect anticorrelation,
named rates from equation (3), hidden-variable inequalities from detector
counting bounds, quantum-compatible historical data from an adequate
local-hidden-variable test, measured orientations from a decisive apparatus,
and detector-dependent violations from failed local response.

`PhysicsLogic/Papers/KohnSham1965/Fidelity.lean` independently checks all
63 source claims and eight dependent routes, retaining the imported
Hohenberg-Kohn variational foundation, the exact universal functional, its
controlled local exchange-correlation approximation, distinct
slowly-varying and high-density accuracy regimes, acknowledged surface and
large-gap limitations, nonlocal and finite-temperature alternatives,
spin-response and rapid-oscillation corrections, and the missing explicit
exact potential. Nine physical countermodels separate local from exact
minimization, the independent accuracy limits from one another and from
global accuracy, reconstructed density from orbital dynamics, existence of
an exact functional from knowing its potential, and a named kernel
correction from the displayed formula and its controlled small-density
expansion.

`PhysicsLogic/Papers/Lemaitre1927/Fidelity.lean` independently checks all
21 source claims and seven dependent routes, retaining homogeneous curved
geometry, the qualified astronomical pressure approximation, constant-mass
expansion, the exact period/radius redshift in equation (22), the separate
nearby-source recession approximation in equation (23), the original
43-velocity catalog and 42-nebula common sample, explicit NGC 5194/5195
exclusion, absolute magnitude `-15.2`, logarithmic magnitude-distance
formula, decreasing `1/sqrt(1+r^2)` distance weight, directed `300 km/s`
solar-motion correction, asymmetric `0.4`-to-`2.5` distance uncertainty,
distinct weighted `625` and unweighted `575 km/s/Mpc` fits, their nonzero
`6.25` and `3 km/s` rounded-mean residuals, and three distinct cosmic-radius
scales. The original scan says 43 catalog objects; the archived OCR's false
48-object reading is rejected. The separately rounded ratio `0.0465` is
proved unequal to the ratio of the separately rounded published radii.
The constant-mass result requires strictly increasing numerical radius
values, and the exact equation then proves positive period shift and positive
apparent recession velocity. Twenty scalar physical countermodels
distinguish positive redshift from the displayed radius relation, contraction
from redshift, exact redshift from its nearby approximation, finite samples
from universal laws, selected-sample size from original catalog size, catalog
counts from the associated-object exclusion, apparent data from assumed
absolute magnitude, normalized weights from their distance law, solar speed
from solar direction, weighted from unweighted estimates, original residuals
from false exact fits, magnitude scatter from asymmetric distance scope, each
cosmic-radius scale from the others, rounded radii from an exact ratio, local
expansion from the entire history, scoped pressure from global zero, and
radiation work from an established cause.

`PhysicsLogic/Papers/Jarzynski1997/Fidelity.lean` independently checks all
85 source claims and nine dependent routes. Its ledgers preserve the actual
trajectory-work integral, canonical preparation, Hamiltonian phase-space
transport, isolated and full-reservoir partition identities, the distinct
weak-coupling and quasistatic comparison bridges, sudden switching,
Jensen's mean-work inequality, Gaussian consequences, thermostat
alternatives, and the rare-event sampling caveat. Thirteen physical
countermodels separate the work formula from its name, fixed system
endpoints from full Hamiltonian endpoints, full partition identities from
free-energy identification and protocol independence, exact ensemble
equalities from pathwise reversibility, weak coupling from a large canonical
reservoir, and a Jensen calculation from an unrelated mean-work label.

`PhysicsLogic/Papers/Nordtvedt1968/Fidelity.lean` independently checks all
33 source claims and seven routes, retaining weak-field operational scope,
the Brans-Dicke coefficient combination in equation (40), the distinct
vector free-fall law in equation (3), stationary massive-body response,
equilibrium-sphere comparison, Einstein calibration, and an unresolved
nonstationary coordinate interpretation. Three value-level countermodels
reject replacing either printed equation by a named conclusion or inferring
unequal acceleration without the actual response-to-free-fall bridge.

`PhysicsLogic/Papers/AndersonBergmann1951/Fidelity.lean` independently
checks all 20 source claims and seven routes. The certificate keeps
generalized Bianchi identities, a singular Legendre map, explicit canonical
Hamiltonian construction, generator and bracket closure, iterative
constraint preservation, separate electromagnetic and coordinate formula
packages, the qualified canonical initial-value result, and the unresolved
singular-region quantization assessment. Its source-order-aware shared
composition separately executes equation-(5.6) invariant-generator closure,
Hamiltonian-bracket compatibility, and then constraint completion; it does
not substitute Dirac's opposite ordering. Eight source-shaped countermodels
show that identities do not construct a Hamiltonian, closure does not imply
preservation, a constraint bound does not determine its exact count, named
applications do not supply the displayed canonical formulas, and completed
classical evolution does not resolve quantization.

`PhysicsLogic/Papers/BedaqueHammerVanKolck1998/Fidelity.lean` independently
checks all 23 source claims and five routes, retaining
large-scattering-length resummation, the intermediate momentum window,
cutoff-sensitive pairwise dynamics, the exact `3 sqrt(3)/(4 pi)` channel
threshold, bosonic and protected quartet channels, the separately calculated
characteristic root, and the printed nonconstant log-periodic sine-ratio
counterterm with its excluded poles. The actual one-datum route fits
`a3 = 1.56 a2` and independently predicts `r3 = 0.57 a2`; the shallow-state
route retains `B3 = 1.5/(M a2^2)` without controlling deeper states. The
helium application preserves both nonzero rounding residuals, while the
triton remains only a qualified analogy to two coupled fermionic equations.
Twenty inhabited physical countermodels separate momentum scales from
asymptotic applicability, approximate numbers from exact formulas, protected
and unprotected channels, distinct calibration and prediction outputs,
periodicity from constant running, totalized pole values from admissible
couplings, rounded helium values from exact equalities, and the triton
interpretation from a directly derived nuclear prediction.

`PhysicsLogic/Papers/FixsenEtAl1996/Fidelity.lean` independently checks all
23 source claims and nine public routes. It preserves FIRAS full-mission
reduction, component separation, the original linear blackbody fit,
systematics-qualified temperature and dipole results, the displayed
Bose-Einstein and Compton distortion formulas, 95-percent distortion
bounds, the separately imported energy-release interpretation, Galactic
foreground residuals, and the unresolved external-calibrator comparison.
Five value-level countermodels distinguish a named fit from its equation,
bounded nonzero residuals from an exact blackbody, the actual foreground
from its removal, and distortion bounds from an energy-release model.

`PhysicsLogic/Papers/CalderbankShor1996/Fidelity.lean` independently checks
all 18 source claims and eight routes. It retains nested classical codes,
computational-basis bit recovery, complementary-basis phase recovery, exact
correction only for declared supported errors, the separate asymptotic
existence calculation, memoryless-channel fidelity, and explicitly open
fault-tolerance scope. Three physical code witnesses separate construction
from actual decoding, exact supported recovery from an asymptotic code
family, and noiseless recovery from noisy fault tolerance. Its ten
independent boundaries also retain the printed entropy formulas and reject
Boolean code certificates without actual parity rows, privacy claims without
the selected syndrome record, collapsed complementary syndrome records,
the explicit two-error syndrome alias and logical flip, and erasure of the
odd-sector relative phase despite unchanged sixteen-word support.

`PhysicsLogic/Papers/Haldane1988/Fidelity.lean` independently checks all 42
source claims and five routes. The certificate retains zero net flux with
locally time-reversal-breaking hopping, printed honeycomb corner masses,
trivial and anomalous gapped phases, weak-field spectral flow, the full
Streda response formula, lattice completion of the parity anomaly,
gap-preserving deformation, and Zeeman-qualified spin scope. Eight
countermodels separate zero flux from time-reversal symmetry, a gap from
nontrivial topology, a continuum cone from absolute lattice response,
opposite masses from transport, continuity from preserved gap, and spin
degeneracy from Zeeman gap protection.

`PhysicsLogic/Papers/Choptuik1993/Fidelity.lean` independently checks all
17 source claims and five routes. It preserves scalar-collapse threshold
search, the printed numerical mass-scaling formula, horizon normalization,
finite numerical echo evidence, cross-family checks, explicitly
conjectural critical scaling, and the limited vanishing-mass
interpretation. Seven source-sized countermodels prevent numerical fits or
echoes from becoming mathematical theorems, one family from establishing
universality, named scaling from supplying its displayed equation, and
vanishing threshold mass from proving a visible naked singularity.

`PhysicsLogic/Papers/GRW1986/Fidelity.lean` independently checks all 40
source claims and 11 routes, retaining the printed stochastic-localization
and master-equation formulas, proper ensemble mixtures, individual
actualization, constituent amplification, rigid-body approximation,
parameter calibration, scoped pointer reduction, small energy increase,
and effective classical recovery. Seven physical countermodels distinguish
a named evolution from its formula, stochastic dynamics from localization,
mixture production from a definite outcome, amplification from selected
branch decorrelation, center-of-mass localization from internal protection,
and effective classicality from exact energy conservation.

`PhysicsLogic/Papers/GarwinLedermanWeinrich1957/Fidelity.lean`
independently checks all 45 source claims and 13 routes, retaining the
performed stopped-muon precession experiment, stopped-pion null control,
polarization interpretation, actual parity falsification, separately
imported charge-conjugation result, printed angular formula, finite
magnetic-moment accuracy, detector rotation, approximate neutrino-model
comparison, and restricted material scope. Fifteen source-shaped
countermodels separate proposed experiments from performed observations,
parity violation from charge-conjugation or time-reversal conclusions,
finite accuracy from exact equality, one control from universal artifact
exclusion, and selected materials or models from universal confirmation.

`PhysicsLogic/Papers/Mori1965/Fidelity.lean` independently checks all 72
source claims and 17 routes. It preserves projection geometry, orthogonal
propagation, the exact equation-(3.10) force-memory formula, the distinction
between ordinary and projected correlations, the qualified short-memory
approximation, canonical scalar products, time-reversal consequences,
hydrodynamic slow variables, thermal aftereffects, aged fluctuations,
regression assumptions, ordered response limits, transport coefficients,
and unresolved typicality. Nine concrete countermodels reject vacuous
projection calculations, identify the plateau kernel correctly, separate
exact equations from local hydrodynamics, distinguish ordered limits from
finite-wavevector agreement, and prevent projected orthogonality or
proposed typicality from becoming stronger unsupported claims.

`PhysicsLogic/Papers/Minkowski1908/Fidelity.lean` independently checks all
30 source claims and nine routes. It retains the actual finite-speed
quadratic-form package, Michelson's imported null evidence, the separately
postulated world principle, proper-time and causal geometry, distinct
four-force and point-charge calculations, and the restricted gravitational
analogy. Six source-shaped witnesses prevent a named invariant from replacing
its printed formula, a null experiment from deriving the world postulate,
covariance from identifying physical situations, kinematics from supplying a
force law, an observer-relative field split from removing the field, and a
Keplerian approximation from establishing universal gravitation.

`PhysicsLogic/Papers/Raychaudhuri1955/Fidelity.lean` independently checks all
31 source claims and eight routes. It preserves the original expansion
equation, the distinct equations-(13)-(16) time-scale package, nonspinning
and contraction assumptions, cosmological-constant freedom, finite-past
volume collapse, separate singularity interpretation, local static balance,
spatial-isotropy bridge, and qualified cosmological scope. Nine concrete
countermodels separate focusing from curvature divergence, nonnegative
sources from contraction, rotating matter from nonpositive expansion,
fixed comparisons from the no-zero hypothesis, local from global staticity,
and named time-scale conclusions from the actual printed formulas.

`PhysicsLogic/Papers/Stanley1968/Fidelity.lean` independently checks all 38
source claims and seven routes. It retains spin-dimensionality variation,
normalized partition and constraint calculations, the stationary-point and
vanishing-remainder chain, exact one-dimensional support, ten-term
high-temperature evidence, imported spherical-model input, proposed finite
dimensional uses, and explicitly open critical-limit interchange. Seven
source-shaped countermodels prevent one-dimensional evidence from proving
higher dimensions, ten matching terms from proving the eleventh coefficient,
noncritical convergence from establishing critical convergence or commuting
limits, and named free-energy convergence from replacing equation-(24)
accounting.

`PhysicsLogic/Papers/Bohm1952/Fidelity.lean` independently checks all 42
source claims and ten routes, preserving the printed polar decomposition,
independently postulated actual configuration, deterministic guidance,
many-body nonlocality, effective measurement packets, equilibrium
equivariance, merely expected relaxation, contextual momentum, no-signalling
in quantum equilibrium, and restricted empirical scope. Five concrete
countermodels distinguish continuity from actual configuration, preserved
equilibrium from nonequilibrium relaxation, effective branch selection from
fundamental collapse, instantaneous influence from controllable signalling,
and a named decomposition from its displayed equations.

`PhysicsLogic/Papers/Everett1957/Fidelity.lean` independently checks all 32
source claims and nine routes. It retains the observer-inside-system
limitation, universal unitary dynamics, relative subsystem states, two
calibrated unselected branches, explicit square-amplitude measure premises,
the distinction between finite products and asymptotic typicality, an
independent individual-frequency bridge, observer agreement, and qualified
interpretive closure. Seven physical countermodels prevent branch
coexistence from selecting one outcome, positivity from fixing Born weights,
named measure agreement from replacing the printed formulas, aggregate
typicality from determining individual frequencies, and formal linear
evolution from guaranteeing a continuous state history.

`PhysicsLogic/Papers/Zeh1970/Fidelity.lean` independently checks all 23 source
claims and eight routes. It preserves the original linear measurement
equations, inequivalent preparations of a diagonal reduced density matrix,
environmental branch correlation, dynamical decoupling, branch-relative
records, EPR correlations, environment-induced superselection, and the
explicit absence of a selected global outcome. Six value-level
countermodels separate reduced diagonality from outcome selection, branch
decoupling from branch deletion, operational coherence suppression from both
physical statistical-mixture production and actualization, and relative
definiteness from fundamental collapse.

`PhysicsLogic/Papers/Nambu1960/Fidelity.lean` independently checks all 54
source claims and nine routes. It retains the original Nambu matrix,
equation-(2.15) quasiparticle gap, gauge-phase family, matrix Ward identity,
longitudinal cancellation, zero- and finite-momentum collective branches,
Coulomb plasma shift, and controlled approximation scope. Nine physical
countermodels distinguish named formulas from printed equations, an assumed
self-consistency setup from an actual solution, a solution from its spectral
interpretation, a finite gap from its self-consistent origin, an established
gap from admissible transverse response, calculated current from its
screening sign, and opposing current from bulk magnetic-field exclusion.

`PhysicsLogic/Papers/LiebRobinson1972/Fidelity.lean` independently checks all
44 source claims and nine routes, retaining finite-range quasi-local
dynamics, the original exterior-cone asymptotic bound, Green-function and
contour calculations, interaction-dependent velocity, controlled exponential
and slower-tail extensions, quasi-local approximation, invariant-state
decomposition, and unresolved sharp-velocity scope. Eleven countermodels
separate finite range from an actual commutator bound, exponential
suppression from exact zero, an interaction-dependent velocity from
universal light speed, state correlations from operator-norm control, tail
behavior from the required refinement class, and asymptotic abelianness from
the additional invariant-mean lemma.

`PhysicsLogic/Papers/BernsteinGreeneKruskal1957/Fidelity.lean` independently
checks all 32 source claims and eight routes. It preserves the printed
collisionless Boltzmann-Poisson equations, direct potential and inverse
population formulas, trapped-orbit nonnegativity and profile qualifications,
freely chosen nonlinear wave parameters, half-integral small-amplitude
structure, singular moment-matched surrogates, analytic-data damping scope,
and unresolved physical realization. Seventeen concrete countermodels
distinguish named outputs from each source formula package, inversion from
legitimate positive population, direct from inverse construction, moment
agreement from pointwise equality, a traveling front from a dissipative
shock, a free wave family from a dispersion law, and exact idealized
solutions from actual plasma existence or theory-world grounding.

`PhysicsLogic/Papers/PressSchechter1974/Fidelity.lean` independently checks
all 34 source claims and eight routes, including cold-gas scope, spherical
condensation, Gaussian-tail threshold counting, the separate factor-of-two
mass-accounting hypothesis, the displayed mass-spectrum and moment
formulas, numerical self-similarity, the note-added-in-proof correction,
and observational nonuniqueness. Twelve value-level countermodels prevent
implication-valued calculations from establishing missing setups, raw tail
probability from becoming the doubled mass fraction, named spectrum or
moment results from replacing their equations, analytic self-similarity from
proving nonlinear dynamics, and observational agreement from identifying a
unique formation mechanism.

`PhysicsLogic/Papers/Einstein1911/Fidelity.lean` independently checks all 22
source claims and five routes, preserving the homogeneous-field mechanical
equivalence setup, first-order spectral shift, fractional redshift derived
from the printed frequency equation, position-dependent coordinate light
speed, separate Huygens ray-deflection calculation, pressure and temperature
confounds, and the restricted 1911 deflection value. Seven
countermodels distinguish named optical or ray calculations from their
printed formulas, universal free fall from full process equivalence or
arbitrary-field removal, a valid positive-potential blueshift from a solar
redshift, predicted redshift from decisive observation, and coordinate light
speed from the ray-bending calculation.

`PhysicsLogic/Papers/ZabuskyKruskal1965/Fidelity.lean` independently checks
all 24 source claims and five routes. It retains the original isolated KdV
pulse equations, controlled numerical pulse-train formation, qualified
close interactions, exact momentum conservation, five-significant-figure
energy control, approximate phase-focusing recurrence, and merely expected
nonthermalization. Six physical countermodels distinguish an isolated
profile from interacting-pulse identification, a pulse train from resolved
close encounters, exact momentum from exact numerical energy, near profile
reconstruction from exact full-state recurrence, and a finite numerical run
from an asymptotic exclusion of thermalization.

`PhysicsLogic/Papers/Haldane1983/Fidelity.lean` independently checks all 32
source claims and seven routes. It retains the spherical-monopole and
lowest-Landau-level formulas, the parent filling and flux relations, fixed-field
fractional quasiparticle charge, the hierarchy construction, and the unresolved
interaction-dependent existence question. Six physical countermodels separate
named results from their displayed formulas, a formal hierarchy construction
from an actual child fluid, homogeneous finite-sphere states from a positive
thermodynamic gap, and fractional charge from a Hall plateau.

`PhysicsLogic/Papers/NiuThoulessWu1985/Fidelity.lean` independently checks all
27 source claims and eight routes. It retains interacting and disordered
many-body twisted-boundary setup, finite-gap and thermodynamic qualifications,
the many-body Kubo and curvature formulas, twist averaging, first-Chern
integrality, the conditional fractional and deformation routes, and the
separate parent-state and bulk-only scope assessments. Eight concrete
countermodels distinguish a finite gap from twist independence, integer twist
averaging from pointwise finite-volume quantization, degeneracy from a
topological Chern sum, interactions from an established gap, and bulk
conductance from an edge-current conclusion.

`PhysicsLogic/Papers/Thomas1935/Fidelity.lean` independently checks all 19
source claims and four routes. It preserves the calibrated deuteron input,
equation-(36) finite-range variational family, singular three-body collapse,
the observed triton constraint, alternative physical remedies, and the
qualified Majorana-exchange note. Six physical countermodels distinguish
two-body calibration from three-body control, named collapse from its printed
formula, candidate remedies from a unique selected remedy, and Majorana
exchange type from the additional support symmetry needed by the argument.

`PhysicsLogic/Papers/DurrGoldsteinZanghi1992/Fidelity.lean` independently
checks all 40 source claims and nine routes. It retains deterministic guided
configurations, the printed complex guiding velocity, positive squared wave
density, both original probability-current formulas, separate ensemble and
wave-current continuity, current-flux substitution, density equivariance,
the occupied disjoint effective branch, actual-environment conditional wave,
normalized conditional Born probabilities, separate equal-time and multitime
typicality, and absolute uncertainty about an actual configuration.
Sixteen concrete countermodels distinguish equivariance from nonequilibrium
relaxation, a conditional wave identity from autonomous evolution, an
ensemble of universes from frequencies within one world, quantum outcome
statistics from ontic chance, and absolute uncertainty from absence of the
actual configuration. They additionally reject a zero-amplitude guidance
node, real-gradient velocity, wrong mass coefficient, reversed current,
linear rather than squared density, missing current-divergence substitution,
the wrong actual environment, normalized linear-amplitude weights, overlapping
effective branches, source-level autonomous conditional evolution, and
multiple actual configurations despite two strictly positive conditional
probabilities.

`PhysicsLogic/Papers/Rovelli1996/Fidelity.lean` independently checks all 20
source claims and six routes. It preserves observer-relative measurement,
third-person linear system-observer correlation, separate communication and
comparison conditions, the information postulates, and the incomplete
reconstruction claim. Six countermodels distinguish relative correlation
from an absolute outcome, knowledge that a measurement occurred from
knowledge of either outcome, the information postulates from superposition
or full formalism reconstruction, and a physical recording observer from a
conscious observer.

`PhysicsLogic/Papers/BondColeEfstathiouKaiser1991/Fidelity.lean` independently
checks all 23 source claims and seven routes. It retains continuous smoothing
histories, the sharp-`k` Markov assumption, absorbing-barrier first crossing,
cloud-in-cloud mass accounting, equation-(3.9) differential abundance,
qualified general-filter approximations, simulation comparisons, merger
histories, and unresolved halo calibration. Seven countermodels distinguish
one-point Gaussian tails or one smoothed scale from first-crossing histories,
mean mass-function agreement from individual halo identification, cloud
accounting from a calibrated halo map, and sharp-`k` Markov exactness from
general-filter Markovianity.

`PhysicsLogic/Papers/Dirac1933/Fidelity.lean` independently checks all 26
source claims and eight routes. It preserves ordered contact-transformation
derivatives, finite and infinitesimal action phases, integration over
intermediate configurations, finite-small versus zero-parameter
stationary-phase conclusions, field-region scope, and distinct probability
readings. Nine numerical or model-valued counterexamples prevent an action
phase from supplying ordered derivatives or composition, a finite-small
approximation from becoming an exact zero-limit principle, and a general
relative-probability reading from becoming a conditional time-ordered one.

`PhysicsLogic/Papers/Bekenstein1973/Fidelity.lean` independently checks all
44 source claims and eleven routes. It preserves the printed Kerr equations,
area-entropy and particle-capture formulas, the explicitly nonexact one-bit
coefficient, generalized entropy balance, oscillator and radiation tests,
single-quantum accounting, and the finite-box engine comparison. Twelve
value-bearing countermodels separate named results from equations (1)-(19),
classical area growth from entropy identification, inaccessible histories
from a unique coefficient, characteristic temperature from physical
radiation, low-occupation continuum failure from an actual violation, and
subunit efficiency from a reversible-engine comparison. The five older
arbitrary-proposition witnesses have been replaced by source-shaped numerical
black-hole and thermodynamic readouts.

`PhysicsLogic/Papers/ArovasSchriefferWilczek1984/Fidelity.lean` independently
checks all 33 source claims and eight routes. It retains the selected
Laughlin excitations, adiabatic transport, density-phase charge matching,
distinct quasihole and quasiparticle charge, two-quasihole fractional
exchange, third-particle path qualification, statistical-potential equations
(13)-(14), arbitrary flux-tube charge, and variational-state scope. Nine
countermodels distinguish named vector potentials from both printed
equations, transport setup from its calculated phase, winding from exchange,
calculated exchange from its fractional interpretation, and unit-filling
charge assignment from fractional statistics.

`PhysicsLogic/Papers/ForsterNelsonStephen1977/Fidelity.lean` independently
checks all 19 source claims and seven routes. It preserves momentum-shell
velocity reexpression and equation (3.9), the distinct model-A/B/C infrared
regimes, hydrodynamic slow modes, the Galilean Ward identity, and finite-band
and ultraviolet qualifications. Six countermodels distinguish a named
velocity-scaling output from the printed equation, uncontrolled prediction
agreement from a valid RG route, controlled shell transformations from
velocity prediction matching, and selected observable or scale control from
universal control.

`PhysicsLogic/Papers/Zwanzig1973/Fidelity.lean` independently checks all 36
source claims and seven routes. It retains conservative generalized
dynamics, the specially shifted harmonic bath, exact nonlinear memory
elimination, conditionally canonical Gaussian noise, the distinct Debye
frequency spectrum, continuum recurrence suppression, and the separately
qualified slow-motion Markov limit. Eight countermodels separate harmonic
from generic anharmonic baths, initial bath statistics from a frequency
distribution, continuum memory from Markov localization, exact memory
equations from local equations, implication-valued contracts from actual
setup and calculation, and energy conservation from canonical noise.

`PhysicsLogic/Papers/Weinberg1987/Fidelity.lean` independently checks all 26
source claims and seven routes. It preserves observer-conditioned selection,
the nonlinear spherical-collapse equations, perturbation and intrinsic-vacuum
distributions, the maximum-strength anthropic cap, the high-redshift quasar
bound, near-bound expectations, and the conditional explanatory-failure
test. Nine countermodels distinguish an allowed range from unique parameter
selection, empty conditioning from actual selection, a cap from a smooth
intrinsic distribution or a near-bound explanation, perturbation statistics
from collapse, and named or vacuous collapse calculations from the printed
nonlinear criterion.

`PhysicsLogic/Papers/ReggeWheeler1957/Fidelity.lean` independently checks all
23 source claims and eight routes. It preserves the first-order Schwarzschild
field problem, tensor harmonics and parity decomposition, printed odd-sector
master equations, independent odd and even boundary arguments, static
deformations, and the restricted linear-stability conclusion. Six
countermodels separate a selected perturbation from its field equation, the
master equation from growing-mode exclusion, odd from even stability, and
complete linear packet control from nonlinear stability.

`PhysicsLogic/Papers/BlattJackson1949/Fidelity.lean` independently checks all
30 source claims and eleven routes. It preserves Schwinger stationary
variational scattering, the qualified two-parameter effective-range law,
distinct potential shapes, approximate deuteron pole relations, triplet
parameter extraction, undetermined singlet range, higher-order shape terms,
and uncomputed tensor-force effects. Eight countermodels distinguish a named
bound-state relation from printed pole formulas, stationarity from either
variational bound direction, controlled low-energy truncation from all-order
exactness, matching effective-range data from potential identity, and
triplet evidence from singlet or tensor-force determination.

`PhysicsLogic/Papers/Anderson1963/Fidelity.lean` independently checks all 37
source claims and nine routes. It retains the printed plasma-response
equations (4), (7), and (8), the distinction between an uncoupled Goldstone
mode and the Coulomb-shifted physical plasmon, gauge-invariant observable
response, superconducting mode conversion, and the qualified non-Abelian
analogy. Seven countermodels distinguish a named finite-frequency output from
the printed pole equations, an interaction setup from its actual conversion
calculation, and a surviving converted mode from the original massless mode.

`PhysicsLogic/Papers/ThoulessTransport1983/Fidelity.lean` independently checks
all 32 source claims and seven routes. It retains the printed current and
transport formulas, adiabatic filled-band following, integrated transport,
Chern-index identification, competing-potential gap closure, and the
separately qualified soliton discussion. Nine countermodels include explicit
half-unit finite-torus transport, gap values zero and one with distinct phase
indices, and alternating solitons with half-unit charge; none merely assumes
the physical distinction it claims to exhibit.

`PhysicsLogic/Papers/Knox1995/Fidelity.lean` independently checks all 38
source claims and seven routes. It retains the printed estimator-variance
package, ensemble-versus-single-sky distinction, noise-free cosmic variance,
beam and foreground limitations, pivot decorrelation, parameter confusion,
and the separately required inflationary consistency resolution. Five
countermodels distinguish a named variance from its actual formula, an
unbiased noise-free ensemble from exact recovery on either individual sky,
conditional statistical precision from nuisance control, and consistency
relations from experimental resolving power.

`PhysicsLogic/Papers/RyuTakayanagi2006/Fidelity.lean` independently checks
all 21 source claims and eight routes. It retains the conjectured static
area-over-four-`G` prescription, selected region-to-surface dictionary,
printed vacuum and thermal geodesic formulas, massive and higher-dimensional
checks, strong-versus-free coupling comparison, and time-dependent validity
boundary. Seven countermodels separate a named area proposal from its exact
normalization, anchoring from minimality, a minimal surface from its entropy
dictionary, a controlled bulk regime from unrestricted validity, and matching
entropy values from a complete region-boundary observable map.

`PhysicsLogic/Papers/EvansCohenMorriss1993/Fidelity.lean` independently checks
all 21 source claims and seven routes. It retains the proposed finite-segment
natural measure, printed probability-ratio law, fixed-shear stress-reversal
construction, thermostat-to-entropy interpretation, simulation evidence, and
qualified second-law and long-time claims. Eight countermodels distinguish
ordinary time reversal from the same-shear combined reversal, negative
individual trajectories from an ensemble second law, opposite stresses from
the thermostat entropy bridge, and an observed fitted slope from direct
evidence for the proposed natural measure.

`PhysicsLogic/Papers/FuKane2009/Fidelity.lean` independently checks all 20
source claims and six routes. It retains the printed combined magnetic and
superconducting gap, the separately imported SSH interface argument, BdG
self-conjugacy, magnetic-barrier transparency, the exact half-phase Andreev
level, both shifted occupation energies, the factor-one-half Josephson
current, fermion-parity protection, two independent thermal-activation
mechanisms, detailed-balanced switching rates, two-pi thermal equilibrium,
and the full Lorentzian noise spectrum with its derived zero-frequency limit.
Nineteen inhabited countermodels separate a full-phase spectrum from the
printed half-phase level, an unshifted occupation Hamiltonian from the exact
vacuum offset, a doubled current from its printed normalization, an avoided
crossing from parity protection, a nonzero barrier from perfect transmission,
zero temperature from finite-temperature switching, asymmetric weights from
the symmetric-bath branch, a retained parity current from thermal
equilibrium, flat noise from a Lorentzian, a Lorentzian from an incorrect
zero-frequency readout, an unsuppressed bath from thermal activation, and a
proposed noise signature from an actual experimental observation.

`PhysicsLogic/Papers/HastingsKoma2006/Fidelity.lean` independently checks all
45 source claims and nine routes. It retains admissible interaction tails,
distinct power-law and exponential propagation branches, the spectral gap,
Gaussian frequency filtering, thermodynamic transfer, corrected bosonic
correlation subtraction, fermionic decay, self-similarity strengthening, and
controlled degeneracy growth. Eight countermodels distinguish a gap from an
interaction-tail estimate, propagation from frequency filtering, corrected
clustering from raw correlation decay, stretched from exponential decay,
finite degeneracy from distant self-similarity, and exponential clustering
from a converse spectral-gap theorem.

`PhysicsLogic/Papers/GeneralizedGlobalSymmetries2014/Fidelity.lean`
independently checks all 40 source claims and six routes. It retains
higher-form topological-defect kinematics, linking actions, compact charged
loop Ward identities, electric and magnetic Maxwell one-form currents, their
mixed anomaly, the photon Goldstone interpretation, and the qualified
infrared no-order argument. Six countermodels distinguish commuting products
from an actual defect-exchange deformation, a charged compact loop from its
Ward identity or vanishing expectation, low dimension from infrared
divergence, divergence from expectation suppression, and suppression of the
selected charged order from the absence of all other order.

`PhysicsLogic/Papers/Dirac1950/Fidelity.lean` independently checks all 51
source claims and eight routes. It retains the printed generalized
Hamiltonian formulas, weak versus strong identities, homogeneous velocities,
iterated consistency, first-class and second-class classification,
supplementary conditions, modified brackets, relativistic forms, and
qualified quantization. Its source-order-aware shared composition first
executes completed weak-constraint consistency and then the independent
equation-(43) first-class Poisson-identity calculation, without inferring
gauge identification or quantization. Eight countermodels distinguish a
named Hamiltonian
from equations (5)-(11), initial constraint satisfaction from preservation,
a first-class orbit from physical identification, a singular matrix from an
invertible reduction, classical products from operator-ordering choices, and
equal freedom counts from a unique relativistic form.

`PhysicsLogic/Papers/KaplanSavageWise1998/Fidelity.lean` independently checks
all 63 source claims and seven routes. It retains PDS subtraction,
bubble-chain resummation, equations (5), (6), and (11), effective-range
matching, exact beta functions, ordinary minimal-subtraction limitations,
large-scattering-length power counting, explicit pions, scale cancellation,
fitted singlet data, and mixed-order coupled-channel predictions. Fourteen
countermodels distinguish loop integration from resummation, running from
its actual differential equation, scale-independent physical amplitudes
from constant couplings, good fits from truncation control,
combination-dependent couplings from separate identification, and
parameter-free selected predictions from complete subleading accuracy.

`PhysicsLogic/Papers/THooft1974/Fidelity.lean` independently checks all 28
source claims and seven routes. It retains gauge-invariant source counting,
the printed topological-weight equations, fixed `g^2 N`, handle and quark
boundary counting, genuine rank variation, planar selection, the conditional
string analogy, light-cone Hamiltonian reconstruction, and unresolved
binding questions. Six countermodels distinguish partial printed equations
from the missing vertex-dot identity, a fixed coupling trajectory from
topological dominance, a planar two-boundary graph from leading hadronic
order, a mesh analogy from a continuum string bridge, a Hamiltonian from a
discrete spectrum, and large-rank leading order from finite-rank exactness.

`PhysicsLogic/Papers/LaughlinHall1981/Fidelity.lean` independently checks
all 25 source claims and six routes. It retains the Landau-gauge
state-center and energy formulas, ideal and dirty flux-insertion routes,
mobility-gap following, independently computed integer transfer, protected
Hall response, edge equilibration, and unresolved tunneling. Four
countermodels include the exact printed-formula distinction and three
repaired physical witnesses: half-unit transported charge despite a positive
gap and adiabatic following, exactly quantized bulk conductance despite
nonzero unresolved tunneling, and a zero-current localized sector with
unquantized total Hall response.

`PhysicsLogic/Papers/Creutz1980/Fidelity.lean` independently checks all 23
source claims and seven routes. It retains regulated SU(2) gauge
construction, heat-bath sampling, selected perturbative scaling, numerical
reliability checks, finite Wilson-loop fits, potential and confinement
interpretation bridges, and qualified coexistence evidence. Eight
countermodels distinguish named area and fit laws from their printed
equations, detailed-balance updates from finite-run convergence, asymptotic
sampling from equilibrium interpretation, fitted finite loops from an
asymptotic area law, finite-cutoff scaling from continuum confinement, and
an unresolved transition search from proof that no transition exists.

`PhysicsLogic/Papers/NachtergaeleSims2006/Fidelity.lean` independently checks
all 43 source claims and ten routes. It retains interaction-tail control,
infinite-volume dynamics, explicit commutator-cone bounds, the unresolved
complex-time extension, spectral-gap contour estimates, connected
correlations, uniform finite-volume transfer, direct infinite-system
analysis, and qualified quasi-degenerate and fermionic extensions. Nine
countermodels distinguish a general cone from the stronger separated-support
formula, a clustering domain from its printed decay coefficient, exponential
clustering from a spectral gap, nonzero suppressed commutators from exact
locality, and one finite-volume gap from uniform thermodynamic control.

`PhysicsLogic/Papers/ScottSrednickiWhite1993/Fidelity.lean` independently
checks all 20 source claims and six routes. It retains the distinction
between a sky realization and its ensemble, Gaussian fourth-moment
calculations, equations (3)-(6), finite-area inverse variance, idealized
independent patches, experiment-specific linear scans, and qualified
interpretation. Four countermodels distinguish unbiased noise-free ensemble
targets from individual sky recovery, named Gaussian moments from their
printed formulas, positive patch variance from the inverse-area coefficient,
and a selected scan model from model-independent uncertainty.


`PhysicsLogic/Papers/Bohr1935/Fidelity.lean` independently checks all 26
source claims and eight routes. It retains fixed and recoil-controlled
diaphragm arrangements, complementary position and momentum prediction
conditions, the original p. 699 double-slit pair preparation with measured
diaphragm momentum balance and undetermined conjugate combinations,
source-valued alternative position/momentum predictions from mutually
exclusive procedures, local state-changing measurement, contextual influence
without remote mechanical disturbance, time-energy limitations,
classical-description requirements, and qualified completeness. Eleven
physical countermodels distinguish a fixed diaphragm with
no recoil measurement from an actual recoil-controlled arrangement, changed
prediction conditions from remote mechanical impulse, the original valid
particle-diaphragm recoil from an incorrect momentum-exchange value, and the
printed qualitative `Delta p Delta q ~ h` from an invented exact coefficient;
they additionally distinguish fixed correlation values from measured diaphragm
momentum balance, valid pair preparation from falsely determined conjugate
combinations, and genuine local slit-induced state change from remote
mechanical disturbance; four further witnesses reject an incorrect remote
position value, distinguish a correct position prediction from an incorrect
momentum prediction, and separate the two valid counterfactual predictions
from both jointly performed procedures and arrangement-independent common
reality.

`PhysicsLogic/Papers/Dieks1982/Fidelity.lean` independently checks all 30
source claims and six routes. It retains the repeated-experiment proposal,
selected basis-state replication, uniqueness and linearity, the missing
superposition cross term, the exact `(1/2, 1/2, 0)` probabilities actually
derived from the signed amplitudes, orthogonality, and Born rule, identical
operational statistics, single-run signal exclusion, and the conditional
causal assessment. Five value-bearing countermodels distinguish normalized
all-plus/all-minus statistics from the naive half-split, selected-basis
copying from arbitrary superposition copying, coherent orthogonal branches
with an independently normalized `(1,0,0)` assignment from Born-rule
probabilities, named bursts from the printed
amplitudes, and classical outcome probabilities from coherent branch states.

`PhysicsLogic/Papers/GallavottiCohen1995/Fidelity.lean` independently checks
all 21 source claims and seven routes. It retains dissipative reversibility,
the unproved chaotic hypothesis, imported Markov-partition and SRB results,
the stable/unstable Jacobian calculation, positive and negative fluctuation
weights, leading long-time ratio symmetry, bounded finite-time corrections,
and proposed fluid extension. Eleven countermodels distinguish reversal
from uniform hyperbolicity, names from source formulas, leading ratios from
exact finite-time identities, and selected extensions from established
universal results.

`PhysicsLogic/Papers/GirvinMacDonaldPlatzman1986/Fidelity.lean` independently
checks all 22 source claims and eight routes. It retains the failed
unprojected single-mode approximation, lowest-Landau-level projection,
the printed projected-density algebra, calculated nonzero trial norm,
the exact projected-energy ratio, the actual variational inequality,
magneto-roton interpretation, and qualified experimental scope. Seven
countermodels separate named calculation contracts from printed equations
(4.13) and (4.19), projection from admissibility, and selected bounds from
unrestricted spectral claims.

`PhysicsLogic/Papers/EvansColeman1994/Fidelity.lean` independently checks all
15 source claims and six routes. It retains the radiation-fluid setup,
controlled numerical evolution, collapse/dispersal threshold, self-similar
critical solution, fitted mass-scaling exponent, vanishing-mass limit, and
qualified comparison with scalar-field collapse. Five countermodels keep
numerical exponent agreement separate from a proven universal exponent,
finite near-critical evidence separate from an exact limit, and a critical
solution separate from a proved physical naked singularity.

`PhysicsLogic/Papers/JacobiPDEReduction1837/Fidelity.lean` independently
checks all 38 source claims and eleven routes. It retains endpoint
variation, the time-dependent Hamilton-Jacobi equation, arbitrary complete
integrals, parameter and momentum recovery, autonomous reduction, homogeneous
coordinates, Kepler specialization, general first-order PDEs, Pfaff-system
reduction, and stability qualifications. Nine physical countermodels track
missing independent parameters and Jacobian rank, endpoint boundary counts,
incomplete trajectory families, nonzero energy drift, alternative recovery,
one PDE versus two required Pfaff systems, and negative second variation.

`PhysicsLogic/Papers/PortegiesZwartBoekholt2014/Fidelity.lean` independently
checks all 18 source claims and four routes. It retains arbitrary-precision
reference convergence, finite-resolution trajectory disagreement,
deterministic three-body evolution, selected point-prediction failure,
tested ensemble distributions, statistical agreement, and open extrapolation
obligations. Four countermodels distinguish individual unpredictability
from ontic indeterminism and tested ensemble reliability from exact
trajectory recovery or unrestricted distributional validity.

`PhysicsLogic/Papers/Zamolodchikov1986/Fidelity.lean` independently checks
all 16 source claims and four routes. It retains the correlator-defined
running function, independent stress-tensor gradient calculation,
positive coupling metric, integrated RG monotonicity, fixed-point central
charge identification, and strict ultraviolet-to-infrared ordering. Three
countermodels distinguish correlator construction from the missing gradient
identity, nonincrease from strict decrease, and endpoint ordering from a
full running calculation.


`PhysicsLogic/Papers/EpelbaumGloeckleMeissner1998/Fidelity.lean`
independently checks all 55 source claims and seven routes. It retains chiral
power counting, energy-dependent Bloch-Horowitz reduction, the printed
projected resolvent, Okubo unitary decoupling, projected-sector recursion,
the leading two-nucleon potential, leading three-body cancellation, and the
open regularization and numerical program. Seven countermodels distinguish
named formulas from their printed equations, perturbative potentials from
full nonperturbative dynamics, vanishing recoil from iteration irrelevance,
leading three-body cancellation from all-order absence, and projection data
from a completed effective Hamiltonian.

`PhysicsLogic/Papers/BognerFurnstahlPerry2007/Fidelity.lean` independently
checks all 20 source claims and seven routes. It retains continuous unitary
nuclear similarity flow, the actual off-diagonal suppression calculation,
selected two-body observable preservation, numerical convergence evidence,
and omitted induced three-body contributions. Three new value-bearing
countermodels separate preserved two-body observables from changing
three-body content, finite off-diagonal suppression from exact
diagonalization, and convergence in a four-dimensional tested basis from
convergence in the full eight-dimensional space.

`PhysicsLogic/Papers/GlazekWilson1993/Fidelity.lean` independently checks
all 17 source claims and six routes. It retains the ultraviolet and
small-denominator diagnosis, unitary similarity construction, selected
spectrum preservation, perturbative counterterm recursion, the printed
running-counterterm formulas, the solvable model, and the unresolved
nonperturbative regime. Three countermodels distinguish named running from
the printed equations, exactly preserved selected spectral values from
nonzero nonperturbative residuals, and one controlled perturbative order
from a nonzero higher-order cutoff residual.

`PhysicsLogic/Papers/OregRefaelVonOppen2010/Fidelity.lean` independently
checks all 30 source claims and eight routes. It retains the homogeneous BdG
spectrum and central-gap formulas, helical-wire conditions, distinct Zeeman,
pairing, chemical-potential, and pairing-sign interfaces, localized
self-conjugate boundary solutions, and qualified experimental proposals.
Four physical countermodels distinguish a gapped bulk from a solved
interface, a zero mode from Majorana self-conjugacy, a calculated Majorana
mode from a completed braid, and a proposed signature from realized material
physics.

`PhysicsLogic/Papers/Zerilli1970/Fidelity.lean` independently checks all 17
source claims and six routes. It retains inherited Schwarzschild parity data,
corrected even equations, the independent consistency identity, actual
master-variable transformation, printed potential, homogeneous master
equation, and limited radiation applications. Eight countermodels distinguish
corrected equations from consistency, coupled systems from solved
transformations, named potentials from source formulas, a master potential
from growing-mode boundary exclusion, homogeneous solutions from sourced
radiation, and technical completion from theory-world grounding.

`PhysicsLogic/Papers/KomargodskiSchwimmer2011/Fidelity.lean` independently
checks all 66 source claims and five routes. It retains the dilaton
low-energy theorem, Euler-anomaly matching, moduli and compensator routes,
optical-theorem conversion, positive dispersive integrals, running anomaly
monotonicity, the independent free-scalar check, and explicitly open Cardy
questions. Four value-bearing countermodels distinguish a positive
cross-section integral from both the optical identity and anomaly sum rule,
ordered anomaly endpoints from a monotone running function, and endpoint
agreement from intermediate-scale identification.

`PhysicsLogic/Papers/Miller1964/Fidelity.lean` independently checks all 18
source claims and four routes. It retains deterministic reversible stellar
dynamics, the printed phase-space separation and encounter-amplification
formulas, measured finite-resolution divergence, inverse-square collective
scaling, qualified macroscopic irreversibility, and open ensemble validity.
Six countermodels distinguish named calculations from their printed formulas,
conserved integrals from trajectory coincidence, point-prediction failure
from ensemble failure, and deterministic numerical divergence from both
ontic indeterminism and established ensemble agreement.

`PhysicsLogic/Papers/HughesRobinsonBeltranLopez1960/Fidelity.lean`
independently checks all 23 source claims and six routes. It retains the
selected galactic P2 anisotropy model, distinct sidereal orientations,
chlorine atomic and lithium nuclear resonance readouts, finite
structure-dependent bounds, strict nuclear sensitivity improvement, and the
separate theory-evidence transfer. Eleven countermodels distinguish named
orientation data from actual scans, equal bounds from sensitivity
improvement, null signals from inferred anisotropy bounds, finite nuclear
limits from exact isotropy, and model support from theory support without a
transfer bridge.


`PhysicsLogic/Papers/FeynmanCohen1956/Fidelity.lean` independently checks all
36 source claims and eighteen routes. It retains Landau's phonon benchmark,
the continuity-equation failure, current-conserving backflow, the
symmetrized trial state, imported Kirkwood correlations, independently
computed norm and numerator, the momentum-resolved upper bound, roton-gap
optimization, finite error interval, high-momentum limitations, and the
qualified vortex interpretation. Twelve physical countermodels retain
distinct exact phonon and nonexact roton energies, controlled endpoint
correlations with an incorrect intermediate three-body identity, nonzero
ontology and nonlinear residuals, a higher computed branch, the printed
10.9-12.1 Kelvin interval, uncontrolled observables, and unsaturated
single-mode response.

`PhysicsLogic/Papers/HalperinNelson1978/Fidelity.lean` independently checks
all 19 source claims and six routes. It retains the source's separate elastic
flow equations, exact critical relation, bound and unbound dislocations,
orientational stiffness, disclination transition, substrate effects, and
alternative melting mechanisms. Five value-bearing countermodels distinguish
named flow data from the printed shear and critical equations, an actual
one-eighth stiffness exponent from the independently expected one-quarter
transition exponent, and controlled unbound dislocations from both free
disclinations and exclusion of first-order melting.

`PhysicsLogic/Papers/LindeLindeMezhlumian1993/Fidelity.lean` independently
checks all 39 source claims and eight routes. It retains the Langevin and
comoving Fokker-Planck equations, physical-volume branching, local and global
stationarity, selected time coordinates, clock-dependent distributions,
boundary control, and open trans-Planckian extrapolation. Six countermodels
retain a positive omitted branching contribution, locally stationary
probability with globally growing physical volume, unequal proper-time and
scale-factor stationary densities, and a nonzero field-dependent drift.

`PhysicsLogic/Papers/WilczekFractionalSpin1982/Fidelity.lean` independently
checks all 29 source claims and seven routes. It retains planar charge-flux
composites, singular-gauge boundary conditions, Bose and Fermi endpoints,
selected fractional exchange, full winding versus exchange, harmonic
two-anyon spectra, and the unresolved many-anyon program. Three physical
countermodels use phases zero, one-half, and one together with a missing
one-quarter interpolation sample, a nonzero winding phase without its
exchange boundary relation, and a solved two-particle problem with three
particles required for the unresolved many-body problem.

`PhysicsLogic/Papers/BiskupBorgsChayesKotecky2004/Fidelity.lean`
independently checks all 28 source claims and eight routes. It retains
finite-range lattice models, distinguishable ground states, Peierls contour
suppression, metastable analyticity, torus phase sums, finite-volume zero
location, physical controls, limiting zero density, and low-temperature
scope. Six numerical countermodels distinguish each genuinely separate
contour, cancellation, physical-interpretation, thermodynamic-limit, and
temperature-control obligation.

`PhysicsLogic/Papers/OrdonezRayVanKolck1995/Fidelity.lean` independently
checks all 31 source claims and seven routes. It retains the printed chiral
index formulas, nonnegative vertex condition, one-pion and contact
potentials, finite-order naturalness, nonperturbative iteration, phase-shift
fits, and regulator limitations. Nine physical countermodels distinguish
partial index formulas from the missing nonnegative vertex condition, named
potentials from equations (15)-(16), irreducible interactions from complete
amplitudes, low-energy fits from higher-energy control, and partial cutoff
compensation from regulator independence.

`PhysicsLogic/Papers/Eardley1975/Fidelity.lean` independently checks all 21
source claims and five routes. It retains field-dependent compact-body mass,
the two printed sensitivity equations, all seven original neutron-star table
rows, the sensitivity-dependent pair-force cross term, actual scalar mass,
center-of-mass dipole, reduced mass, full eccentric equation-(10) orbital
decay, the separately rounded equation-(11) PSR estimate, distinct observed
mass function, and original local-gravity/inertia/pulse equations (12)-(14).
Eleven value-bearing countermodels distinguish one printed sensitivity
relation from the independent stellar structure formula, distinct body
sensitivities from a completed radiation calculation, predicted dipole power
from observed excess radiation, actual local clock variation from a purely
external time-dilation account, wrong scalar charge, omission of the force
cross term, an invented identical-body dipole, an omitted eccentricity
enhancement, observed mass function mistaken for reduced mass, an invented
black-hole companion clock signal, and a wrong-signed pulse response.

`PhysicsLogic/Papers/AdamsEtAl2006/Fidelity.lean` independently checks all 29
source claims and four routes. It retains the controlled scalar EFT, the
background fluctuation equation, infrared-regulated forward scattering,
analyticity and crossing, contour closure, nonzero optical cross sections,
strict coefficient positivity, and the massless-gravity limitation. Seven
countermodels distinguish crossing at one point from global crossing,
negative interaction sign from its missing background calculation,
analyticity from infrared regularization and contour closure, nonnegative
but zero cross sections from strict positivity, and nongravitational
positivity from a massless-gravity extension.


`PhysicsLogic/Papers/AbrahamsAndersonLicciardelloRamakrishnan1979/Fidelity.lean`
independently checks all 28 source claims and nine routes. It retains finite
Thouless conductance, the separate block-composition hypothesis, printed
scaling and crossover equations, imported beta asymptotics, explicitly
assumed continuity and monotonicity, dimensional sectors, and unresolved
mean-free-path scope. Thirteen value-bearing countermodels distinguish a
2-to-1 conductance proportionality from exact equality, two microscopic
parameters from a one-parameter block law, discontinuous beta joins,
continuous nonmonotone samples, finite crossover width, a missing
conductivity jump, an active mean-free-path correction, an inexact critical
exponent, and missing theory-world grounding.

`PhysicsLogic/Papers/MacKinnonKramer1981/Fidelity.lean` independently checks
all 21 source claims and eight routes. It retains exact recursive resolvent
identities, stabilized finite-bar data, finite-size collapse, sampled
two-dimensional localization, three-dimensional fitted criticality, separate
Landauer reconstruction, and qualified numerical scope. Eleven countermodels
distinguish exact recursion from an extrapolation residual of one, three
tested widths from microscopic one-parameter derivation, sampled disorder
one from an untested weaker disorder one-tenth, a fitted exponent one from
exact exponent two, missing Landauer conversion, finite sample count four
from an infinite-volume proof, and channel counts one versus two at fixed
aspect ratio, sampled widths three versus five, sampled disorder strengths
two versus four, and missing theory-world grounding.

`PhysicsLogic/Papers/Young1979/Fidelity.lean` independently checks all 22
source claims and seven routes. It retains the printed vector-gas recursion,
separate periodic-substrate derivation, partial Appendix B agreement,
dislocation unbinding, critical elastic response, and unresolved melting
alternatives. Six countermodels distinguish named recursion outputs from
the actual printed flow equations, an agreed first coefficient two from
disagreed second coefficients one and zero, zero completed transition and
critical calculations, and a positive competing first-order latent heat.

`PhysicsLogic/Papers/HawkingOpenUniverses1965/Fidelity.lean` independently
checks all 34 source claims and six routes. It retains the original
large-sphere convergence calculation, past trapping, imported Penrose
focusing and noncompact-boundary contracts, perturbed finite-margin
trapping, and directional cosmological scope. Temporary completeness
assumptions remain visible inside the reductio branch and are correctly
discharged from final incompleteness dependencies. Four numerical
countermodels distinguish incomplete printed convergence data, a zero
trapping margin, failed perturbative robustness, and past incompleteness
with unbounded future affine reach.

`PhysicsLogic/Papers/Vishveshwara1970/Fidelity.lean` independently checks
all 26 source claims and nine routes. It retains Kruskal boundary
regularity, odd and even mode calculations, dipole gauge removal, printed
odd master equations, stationary rotation, complex-frequency
interpretation, and qualified linear stability. Five countermodels
distinguish a regular background from an irregular perturbation, a positive
odd potential from even-mode exclusion, named equations from printed
relations, one analyzed mode from two total modes, and controlled linear
packets from nonlinear stability.

`PhysicsLogic/Papers/EnglertBrout1964/Fidelity.lean` independently checks
all 25 source claims and seven routes. It retains the selected broken
vacuum, printed polarization and mass formulas, Abelian pole shift,
compact-generator selection, chiral Ward cancellation, rotated-vacuum
interpretation, and finite perturbative scope. Seven numerical
countermodels distinguish vacuum selection from a polarization calculation,
transversality from a shifted pole, a massive rotating generator from a
massless stabilizer, a canceled vector contribution from a spurious mass,
and lowest-order generation from arbitrary-order control.

`PhysicsLogic/Papers/LiuSinclairSrivastava2018/Fidelity.lean` independently
checks all 21 source claims and seven routes. It retains tree uniqueness,
real correlation decay, the separately controlled complex extension,
self-avoiding-walk recurrence, pinned induction, Fisher-zero exclusion,
and an external approximation bridge. Five explicit finite readouts
distinguish real contraction from complex control, nonzero opposite pinned
contributions from their zero parent sum, internal invariance from final
root exclusion, and zero freedom from both a correlation-decay converse and
a deterministic algorithm.

`PhysicsLogic/Papers/PetersRegts2017/Fidelity.lean` independently checks
all 37 source claims and eight routes. It retains the hard-core threshold,
printed occupation-ratio recurrence, real coordinate contraction, complex
invariant tubes, finite-graph induction, univariate zero freedom, the
separate interpolation bridge, and the paper's actual multivariate
limitation. Five finite countermodels distinguish real contraction from
complex tube control, internal recurrence from final-root exclusion, a
strict univariate zero-free domain from a literal multivariate product
claim, the strict threshold interval from its endpoint, and zero freedom
from an algorithm without the external bridge.



`PhysicsLogic/Papers/Adler1969/Fidelity.lean` independently checks all 31
source claims and six routes. It retains the actual triangle Ward
calculation, anomaly coefficient, regulator prescription, neutrino
cancellation, massless current obstruction, modified PCAC formulas, and
qualified all-orders statement. Three value-bearing countermodels
distinguish a named loop calculation from printed equations, anomaly
coefficient two from an actual divergence of one, and a nonzero pion mass
and field from an incorrectly vanishing axial divergence.

`PhysicsLogic/Papers/Rosen1940/Fidelity.lean` independently checks all 25
source claims and nine routes. It retains the formal two-metric rewrite,
printed connection-difference equations, separate physical flat-background
reinterpretation, selected empirical agreement, discriminating predictions,
and open independent foundations. Three physical countermodels distinguish
the selected tensor domain from the printed tensor equations, identical
perihelion, light-deflection, and redshift values from identity of physical
interpretations, and zero auxiliary curvature from a physical background
assignment.

`PhysicsLogic/Papers/CallanMaldacena1996/Fidelity.lean` independently
checks all 20 source claims and eight routes. It retains extremal horizon
and D-brane counting formulas, near-extremal sector control, independent
entropy addition, Hawking temperature, radiation normalization, and the
limited horizon-state interpretation. Six physical countermodels keep the
printed formulas, extremal and near-extremal comparisons, independent
addition, normalization, and universal information claims separate.

`PhysicsLogic/Papers/DeLaOssaQuevedo1992/Fidelity.lean` independently
checks all 29 source claims and seven routes. It retains Abelian review,
non-Abelian parent construction, measure and dilaton, selected SO(N)
examples, black-hole applications, and explicitly unresolved global CFT
equivalence. Four countermodels use three original Killing generators and
zero dual generators, one controlled global sector out of two, a nonzero
higher-order string beta residual, and an unresolved twisted sector.

`PhysicsLogic/Papers/RocekVerlinde1991/Fidelity.lean` independently checks
all 29 source claims and seven routes. It retains common-parent dual
reductions, the distinct one-loop logarithmic dilaton shift, compact
holonomy, quotient and sign-reversal mechanisms, charge correlations, and
the N=2 construction. Seven countermodels retain an unconstructed parent
action, an unresolved holonomy, a higher-loop beta residual, unmatched
global winding, reversed left charge, and unequal mapped correlations.

`PhysicsLogic/Papers/SeibergDuality1994/Fidelity.lean` independently
checks all 38 source claims and six routes. It retains the conjectural
electric-magnetic dictionary, independently computed anomaly matching,
conditional conformal window, rank involution, generic one-flavor mass
flow, exceptional instanton contribution, and theory-model grounding. Seven
countermodels distinguish consistency tests from proof, involution from the
operator dictionary, unitarity compatibility from fixed-point existence,
generic deformation from the exceptional boundary, and completed assessment
from physical grounding.

`PhysicsLogic/Papers/WittenBaryons1979/Fidelity.lean` independently checks
all 31 source claims and ten routes. It retains reviewed planar counting,
the independent confinement premise, baryon pair combinatorics, printed
mass balance, heavy-quark Hartree equations, scattering kinematics,
exponentially suppressed pair production, the monopole analogy, and finite
rank limitations. Eleven value-bearing countermodels distinguish a weak
pair force from strong total interaction, named formulas from actual mass
and Hartree equations, different fixed-momentum and fixed-velocity limits,
and qualitative large-rank agreement from quantitative finite-rank control.

`PhysicsLogic/Papers/WittenDynamicalBreaking1981/Fidelity.lean`
independently checks all 42 source claims and eight routes. It retains the
exact global vacuum criterion, Goldstino current coupling, perturbative
protection, lower-dimensional instantons, four-dimensional zero-mode
obstructions, gravitational conditions, technicolor proposal, and open
realistic mechanism. Four physical countermodels distinguish derivative
coupling one from nonderivative coupling zero, four zero modes from an
unresolved three-fermion coupling, a two-zero-mode candidate from an
unfinished breaking calculation, and scalar condensate one from fermion
condensate and vacuum energy zero.


The policy checker requires this certificate set to retain explicit coverage
of classical mechanics, quantum foundations, quantum scattering and
probability interpretation, laboratory weak interactions, variational
symmetry and conservation, statistical inference, condensed matter,
electronic structure, fluid mechanics, plasma physics, nuclear physics,
gravitation, theoretical and observational cosmology, supersymmetric gauge
theory, holography, and black-hole quantum information.
`scripts/check_foundation_clients.py`
separately verifies that every active philosophy or paradigm module has at
least two direct primary-paper or technical-framework clients and that each
of the 126 active technical frameworks has at least two direct primary-paper
clients.
`scripts/CheckFoundationReuse.lean` strengthens that source-level inventory
by inspecting elaborated declaration types and values: each counted client
must actually depend on a semantic declaration from the foundation it
directly imports, and every technical framework must have two independently
authored primary papers that actually reference its own elaborated semantic
declarations. The complete framework audit currently verifies 278 actual
paper-to-framework dependencies and 23 semantically active
framework-to-framework composition edges. In particular, Stanley's
large-spin analysis and 't
Hooft's large-rank analysis independently use the neutral large-parameter
paradigm without claiming convergence of the large-rank series.

`PhysicsLogic/Papers/GubserKlebanovPolyakov1998/Fidelity.lean` independently checks all 35 source claims and 8 routes. The original boundary generating-functional conjecture, regular bulk extension, printed massless flux and massive string formulas, quadratic scope, protected operators, excitation regime, and independent absorption evidence remain distinct. Its 8 value-bearing countermodels preserve the corresponding independent physical obligations.

`PhysicsLogic/Papers/HorowitzStrominger1996/Fidelity.lean` independently checks all 23 source claims and 6 routes. Near-extremal D1-D5 black-string entropy, printed chiral momentum definitions, weak/strong comparison control, phase-transition qualifications, selected charge scope, perturbative unitarity, and decay-rate evidence remain distinct. Its 6 value-bearing countermodels preserve the corresponding independent physical obligations.

`PhysicsLogic/Papers/ItzhakiMaldacenaSonnenscheinYankielowicz1998/Fidelity.lean` independently checks all 28 source claims and 8 routes. Energy-dependent D-brane validity windows, independent bulk-description identification, supergravity curvature control, D2 decoupling, and the separate massive-escape and Hawking-radiation inputs to D6 nondecoupling remain distinct. Its 3 value-bearing countermodels preserve the corresponding independent physical obligations.

`PhysicsLogic/Papers/KutasovSchwimmer1995/Fidelity.lean` independently checks all 28 source claims and 8 routes. Adjoint-SQCD magnetic rank and operator dictionary, exact anomaly values, one-flavor Higgsing, polynomial-vacuum matching, conjectural marginality, and theory-model grounding remain independently qualified. Its 6 value-bearing countermodels preserve the corresponding independent physical obligations.

`PhysicsLogic/Papers/LewkowyczMaldacena2013/Fidelity.lean` independently checks all 26 source claims and 9 routes. Integer replica traces, controlled analytic continuation, near-defect Einstein equations, trace-only minimality, scalar example, classical cone area formula, boundary entanglement bridge, and unresolved Lorentzian/higher-derivative extensions remain independent. Its 8 value-bearing countermodels preserve the corresponding independent physical obligations.

`PhysicsLogic/Papers/Polchinski1995/Fidelity.lean` independently checks all 41 source claims and 10 routes. Mixed D-brane boundaries, independent BPS and direct Ramond source routes, printed Dirac-flux, D9 tadpole, and IIA top-form formulas, NSNS/RR cancellation, charge normalization, intrinsic identity, and unresolved quantization remain distinct. Its 12 value-bearing countermodels preserve the corresponding independent physical obligations.

`PhysicsLogic/Papers/StromingerVafa1996/Fidelity.lean` independently checks all 29 source claims and 5 routes. Selected D-brane charge sectors, printed Cardy degeneracy, protected indices versus actual degeneracy, weak/strong validity, macroscopic entropy, leading large-charge agreement, microscopic origin, and universal black-hole scope remain distinct. Its 9 value-bearing countermodels preserve the corresponding independent physical obligations.

`PhysicsLogic/Papers/TownsendSupermembrane1995/Fidelity.lean` independently checks all 23 source claims and 8 routes. Massless IIA reduction, quantized nonperturbative towers, half-BPS quantum multiplicity, black-hole/Kaluza-Klein state identification, explicit origin bridges, printed regular sixbrane equations, and Type-IIA-only scope remain distinct. Its 7 value-bearing countermodels preserve the corresponding independent physical obligations.

`PhysicsLogic/Papers/WittenHolography1998/Fidelity.lean` independently checks all 33 source claims and 6 routes. The generating-functional conjecture, admissible classical saddle, printed scalar mass/dimension relations, protected spectrum, Hawking-Page action formulas, spin-selected saddles, and Hamiltonian/Hilbert-space dictionary remain separately justified. Its 5 value-bearing countermodels preserve the corresponding independent physical obligations.

`PhysicsLogic/Papers/WittenStringDynamics1995/Fidelity.lean` independently checks all 75 source claims and 23 routes. The printed RR kinetic-prefactor and BPS mass formulas, seed charged-state assumption, Kaluza-Klein identity and decompactification, conjectural dualities, BPS versus non-BPS dynamics, degeneration classes, charge sectors, ordered limits, and missing spinor states remain independent. Its 17 value-bearing countermodels preserve the corresponding independent physical obligations.

All 191 active paper roots now have independently registered source-fidelity
certificates. Policy requires exact equality between the active-paper and
certificate inventories, so introducing a paper without its own independent
certificate is a verification failure.

## Limits

A certificate does not automate reading physics. In particular, it cannot
decide whether an English source locator accurately identifies the relevant
passage, whether an imported calculation states the right physics, or whether
an omitted paper claim should have entered the source map. Those remain
adversarial review tasks. The certificate makes them local and visible rather
than letting them hide behind a successful Lean build.
