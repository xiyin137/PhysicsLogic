# Limit and Protected-Transfer Adapters Across Physics

This source map explains why the shared limit vocabulary remains split into
several theorem-bearing adapters. The formal content is in
`Paradigm/Idealization.lean`,
`Paradigm/ThermodynamicLimit.lean`,
`Paradigm/ContinuumAndHydrodynamicLimits.lean`,
`Paradigm/OrderedLimits.lean`,
`Paradigm/ProtectedPredictionTransfer.lean`, and
`Paradigm/LargeParameterLimit.lean`, with the specialization
`Paradigm/LargeRankLimit.lean`.

There is no active one-size-fits-all prediction-convergence context. The
former generic adapter had only Stanley as an established client and encoded
convergence as eventual exact prediction equivalence. The source instead
requires value-level free-energy convergence, so that relation is now
paper-local. The old executable prototype is retained under
`deprecated/paradigm-prototypes/PhysicsLogic/Paradigm/ObservableSectorLimitPrototype.lean`.

## Primary-source anchors

### Translated de-idealization

Bardeen-Cooper-Schrieffer 1957, Prandtl 1904, Oppenheimer-Volkoff 1939, and
Bernstein-Greene-Kruskal 1957 independently anchor the active translated
de-idealization contract. It records an ideal property in a source regime, an
admissible ideal-to-concrete relation, a possibly nonidentity property
translation, and the concrete property in a target regime. Uniform robustness
over every admissible concrete description remains distinct from one selected
transfer.

BCS moves from the zero-temperature member of its gap family to a selected
finite-temperature state below `Tc`; its finite-temperature gap and
free-energy calculation supplies the transfer rather than the limiting
relation alone. Prandtl's zero-viscosity composite description and full
viscous flow are both interpreted in the selected separation regime.
Oppenheimer and Volkoff compare the cold ideal-neutron-gas mass bound with a
distinct finite bound under an extreme repulsive-force model, both in their
high-density extrapolation regime. BGK supplies the complementary negative
case: exact collisionless construction in the arbitrary-profile regime does
not establish existence in an actual plasma while collision and stability
remain unresolved.

The earlier same-property formal-limit wrapper, one-regime translated
context, generic limiting-explanation wrapper, and original generic
iterated-limit context did not have two independent semantic clients. Their
executable definitions are retained under
`deprecated/paradigm-prototypes/PhysicsLogic/Paradigm/IdealizationExtensions.lean`.
A new typed ordered-limit interface was extracted independently only after
original papers supplied distinct source-grounded clients across four
physics families.

### Lee and Yang 1952

Part I, p. 406 states that a transition can occur only at a positive-real
activity onto which finite-volume zeros close in as volume tends to infinity;
Part II, p. 414 again contrasts roots that do and do not close in on the
positive real axis. The shared accumulation proposition therefore requires an
actual region containing the selected activity, eventual zeros in every
containing region, and an independently witnessed actual finite-volume zero
inside each such region. The universal neighborhood law remains separately
nameable because it is vacuous when there are no containing regions. An
empty-region countermodel blocks that law from being promoted to
accumulation, while an inhabited control model blocks an improper
always-true eventuality from inventing nonexistent partition zeros.

The finite-volume partition function remains regular while singular
thermodynamic behavior is obtained only after this nonvacuous accumulation in
the infinite-volume limit. A separate bridge still interprets accumulation as
a singular limiting description and a phase boundary.

### Nachtergaele and Sims 2006; Hastings and Koma 2006

These independent lattice-system papers anchor a second thermodynamic-limit
pattern that does not concern singularity formation. Both first obtain a
property for an admissible finite-volume family with control uniform in
volume, identify a selected infinite-volume ground state as a limit of that
family, and require a separate preservation argument before assigning the
property to the limit. Nachtergaele and Sims also keep a direct
infinite-system proof as a logically separate route. Hastings and Koma use
uniform finite-volume Lieb-Robinson bounds and dominated convergence in the
weak-star ground-state limit before concluding corrected clustering.

`FiniteVolumeLimitContext` therefore requires an inhabited admissible family,
paper-specific family admissibility, pointwise finite-volume possession of the
property, uniformity, and an explicit thermodynamic-limit relation. Its
`UniformPropertyTransferBridge` remains a distinct premise. The paper-local
ground states, gaps, correlation bounds, and analytical calculations are not
generalized into the paradigm module.

### Liu, Sinclair, and Srivastava 2018; Peters and Regts 2017

These independent papers anchor the shared finite-partition induction, not a
thermodynamic conclusion. `Framework/FinitePartitionNonvanishing.lean`
imports the thermodynamic-limit paradigm so that moving from uniform
finite-system nonvanishing to finite-description regularity requires a
separate size-family scope proposition and regularity interpretation bridge.
Even the bridged finite-stage result does not imply regularity of the limit.
The shared calculation is also grounded only as a finite-system model: its
theory/world transfer vocabulary includes the base, induction step, route,
and uniform finite nonvanishing, but excludes regularity and all limiting
claims.

### Forster, Nelson, and Stephen 1977

The infrared fluid claim is jointly long-distance and long-time. Conserved
slow variables, cutoff treatment, and forcing behavior determine the
hydrodynamic description. The paper's universality claims concern broad
infrared classes, not identity of microscopic dynamics. Its Model C flow into
the Model A infrared class now directly realizes a nonvacuous hydrodynamic
reduction: the selected transverse-momentum mode is conserved, slow, and
retained in the reduced description.

### Mori 1965

Small-wave-vector Fourier components of extensive conserved variables have
relaxation times that become long. Mori retains those variables in the local
collective equation only after the separately stated finite-memory and
time-scale-separation approximation. This realizes the same nonvacuous
slow-mode core as Forster-Nelson-Stephen, but it does not assert infrared
prediction equivalence between two forcing models.

### Wilson 1974

Exact lattice gauge invariance and strong-coupling confinement are obtained
at nonzero lattice spacing. Lorentz or Euclidean invariance is absent there,
and the continuum limit is a distinct problem. The Lean adapter therefore
requires an explicit regulated-to-continuum transfer and does not infer
continuum symmetry from a regulated calculation.

### Witten 1982

The supersymmetric index is calculated at convenient small volume and weak
coupling, then transported to other finite volumes only under supersymmetry,
large-field, and no-state-entry conditions. This anchors protected
coupling-regime transfer as an explicit bridge rather than an automatic
extrapolation.

### Strominger and Vafa 1996

The weak D-brane and strong black-hole descriptions are explicitly reliable
in nonoverlapping regimes. The indexed growth is transported only after the
paper supplies a weak-to-strong connection, topological protection of the
elliptic genus, equality of the selected indexed value, and a transfer
calculation. Together with Witten 1982, this independently grounds the neutral
`ProtectedPredictionContext`; neither paper licenses transport of an
arbitrary observable.

### Laughlin 1981

The ideal one-particle flux calculation gives equation (11) with an integer
Hall response. In the dirty interacting system, exact gauge return and the
many-body mobility gap preserve only the proposition that equation (11) holds
for some integer. Laughlin explicitly allows that integer to differ from the
ideal value or to vanish. The Lean adapter therefore instantiates
`ProtectedPredictionContext` with a unit value whose prediction is the
existential integer-quantization property; the integer witness remains
paper-local and is not transported by the shared bridge.

### 't Hooft 1974

The large-rank limit holds the rescaled coupling fixed. Gauge-invariant
amplitudes are ordered by topology, with planar diagrams leading and
nonplanar or extra-quark-loop contributions suppressed by powers of inverse
rank. Figure 4 supplies an actual higher-order diagram, making the correction
sector nonempty rather than merely universally quantified. This establishes
`FixedCouplingAsymptoticallyOrganizedAt` in the selected hadronic sector: the
conclusion retains both the fixed trajectory and the neutral suppression
result. The paper now reaches that result both through its detailed local
topological context and through the shared
`Framework/PlanarDiagramExpansion` projection. The latter consumes the
complete cross-paper diagram-selection result plus the varying-family and
planarity-classification premises. A finite countermodel satisfies generic
asymptotic organization along an unfixed coupling trajectory but cannot
satisfy this large-rank result. No assembly bridge for the summed diagram
series follows. The leading limit organizes finite-rank physics but is not
definitionally exact at finite rank.

### Witten 1979

Witten's review independently supplies the same fixed-coupling topological
organization. On pp. 6-7 the rank-indexed `SU(N)` family is taken with
`g/sqrt(N)` and fixed `g`; pp. 10-11 define the planar/nonplanar distinction,
give an actual nonplanar diagram, and state inverse-rank suppression; pp.
11-13 then separate topological suppression from the additional minimum-
quark-boundary condition for leading hadronic diagrams. The Lean adapter
therefore requires a varying family, an available selected observable,
explicit planarity classification, and a witnessed contributing nonplanar
diagram before deriving `FixedCouplingAsymptoticallyOrganizedAt`.

This second realization does not fold the full diagram-selection result into
the paradigm. Instead, the shared framework projects only its nonplanar
topological organization after Witten supplies the varying-family and
planarity-classification premises. Minimum-boundary leading order and exact
theory/model/world grounding remain in
`Framework/PlanarDiagramExpansion`, while convergence of the summed planar
series and finite-rank exactness remain unasserted.

### Stanley 1968

Spin dimensionality selects a family of isotropically interacting classical
vector-spin models. The normalized-partition and saddle-point calculation
establishes convergence to the spherical-model free energy only in the
declared noncritical-temperature sector. The first ten high-temperature
terms for free energy and susceptibility provide finite-order support, the
linear chain gives a separate exact check, and the `m`-spherical continuation
remains an author expectation.
The appendix explicitly withholds commutation of the spin-dimensional and
critical-temperature limits and therefore withholds critical-index equality.

This paper earns the neutral `LargeParameterContext`: a genuinely varying
family and a nonempty observable sector. Its limiting spherical description,
finite-spin free-energy values, and value-sequence convergence relation remain
paper-local.
Together with 't Hooft 1974 it also earns the neutral
`AsymptoticContributionContext` through equation (24)'s aggregate fluctuation
remainder. Suppression of that remainder is distinct from the normalized
partition and limit-identification calculations that supply Stanley's
paper-local assembly bridge and free-energy convergence. Stanley does not use
a rescaled coupling, diagram contributions, or topological suppression. Those
fields remain in the `LargeRankContext` specialization used by large-color
gauge theory.

### Ordered physical limits across four original sources

Stanley 1968 names critical-temperature and infinite-spin-dimensionality
operations, together with their two candidate critical indices, but its
appendix establishes neither commutation nor physical noncommutation.
Noncritical free-energy convergence does not settle the unresolved critical
orders.

Mermin and Wagner 1966 take the thermodynamic limit at nonzero external
field before sending that field to zero. Their certified route retains an
actual one-sided zero-field limit for the selected infinite-volume
magnetization; it does not certify the reversed order or claim those limits
fail to commute.

Witten 1995 explicitly takes the heterotic circle radius large before
strong coupling in its seven-dimensional heterotic/K3 argument. The shared
ordered route retains the selected system, both distinct operations, the
eleven-dimensional K3 target, and the independent applicability of the
flat-space strong-coupling formula to the scaled K3 setting. It provides no
reversed-order result.

Wetterich 1993 supplies its literal source profile
`f_k(q) = exp[-a(q^2/k^2)^beta]` and
`P(q) = q^2 / (1 - f_k(q)^2)` on a positive momentum/scale domain. At
`beta = 1, a = 1/2`, its masslike asymptotic is `k^2 + q^2/2` and both
ordered infrared limits have finite value zero. At `beta = 2`, the leading
behavior is `k^4/q^2`; taking momentum to zero first diverges, whereas
taking the infrared scale to zero first gives finite outcome zero. An
inhabited source readout verifies the distinct sample values `5/4`, `9/8`,
`2`, and `4`, and independent fidelity boundaries forbid transferring either
shape's ordered result to the other. The `beta < 1` ultraviolet qualification
remains separate.

### Nonvacuous controlled approximation

Maldacena 1997 and Gubser-Klebanov-Polyakov 1998 realize the shared
`ApproximationContext` only after regime-specific supergravity reliability,
an actual target observable or variation, and the corresponding calculation
are supplied. Blatt-Jackson 1949 independently realizes it for one selected
low-energy phase-function prediction. Blasius 1908 uses the same contract for
its explicitly scoped separation-time appraisal, while Wetterich 1993 states
the missing target-sector and quantitative-agreement premises without
claiming that the paper establishes them. Classical bulk or supergravity
calculations remain restricted to their large-rank, strong-coupling sector,
and finite-rank or quantum corrections remain separate.

## Checked distinctions

- an ideal result and a property translation do not establish the concrete
  property without a transfer premise;
- a selected de-idealization transfer does not imply uniform robustness over
  every admissible concrete description;
- source and target regimes may differ, and reversing a directed transfer is
  not licensed;
- validity plus directional agreement over an empty observable sector is not
  a controlled approximation;
- validity plus vacuous agreement with a predictionless target is not a
  controlled approximation;
- convergence of a selected observable sector is not convergence of every
  observable;
- universal finite-volume control over an empty admissible family is vacuous;
- pointwise finite-volume possession, uniformity, and a limit relation do not
  establish preservation of the property without a transfer bridge;
- a direct infinite-system proof does not reconstruct a finite-volume route;
- a regulated strong-coupling result need not survive the continuum limit or
  establish continuum spacetime symmetry;
- long wavelength without long time is not the hydrodynamic regime;
- universal closure over an empty mode type is not nonvacuous hydrodynamic
  closure;
- a joint regime and retained slow mode do not supply the missing
  coarse-graining relation;
- a source-regime prediction reaches a target regime only through a complete
  route containing the source calculation, target observable scope,
  admissible connection, observable protection, and an explicit transfer
  bridge;
- connection and protection labels do not manufacture the transfer bridge;
- a protected route for one selected observable does not transport arbitrary
  predictions;
- transfer of an existentially witnessed property does not identify a common
  witness in the source and target regimes;
- a universal suppression statement without an actual nonleading
  contribution is vacuous as asymptotic organization;
- suppression of a named nonplanar predicate does not cover every failure of
  a separately named planar predicate without an explicit classification;
- a complete fixed-coupling planar-selection route does not establish a
  nonvacuous large-rank limit when its rank-indexed theory family is constant;
- a varying rank family does not repair an overlap between the planar and
  nonplanar predicates, because the correction then need not be nonleading;
- generic asymptotic organization along an unfixed coupling trajectory is not
  fixed-coupling large-rank organization;
- convergence in a noncritical sector need not include the critical boundary;
- a large-rank trajectory must state what rescaled coupling is fixed.

The former hydrodynamic prediction-matching extension also distinguished
retained slow modes from constitutive matching and total microscopic
agreement. Because no active paper or framework realizes that combined
contract, those otherwise useful distinctions are archived under
`deprecated/paradigm-prototypes/` rather than advertised as mature shared
logic.
