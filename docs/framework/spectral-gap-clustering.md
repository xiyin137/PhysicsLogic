# Spectral-Gap Clustering

`PhysicsLogic/Framework/SpectralGapClustering.lean` is earned independently by
Nachtergaele-Sims 2006 and Hastings-Koma 2006.

## Operator Realization

`QuantumGroundSector` supplies actual complex Hilbert-space vector states,
possibly unbounded self-adjoint Hamiltonians, bounded resolvents, kernel
projections, real and imaginary time evolution, and projected matrix
elements. The bounded resolvent definition agrees with Mathlib's spectrum.
The bosonic correction uses the half-sum of the two projected terms; the
fermionic correction uses their half-difference.

The bounded-Hamiltonian constructor now proves its real-time generator. For
a positive Hamiltonian it also proves nonnegativity, imaginary-time
contractivity, and the right derivative at zero. Finite spectral sectors
produce the same actual operator dynamics. For a diagonal energy list, Lean
identifies the operator spectrum, constructs the kernel projection when the
selected band is exactly the zero-energy sector, proves an attained exact
gap, and derives spectral damping from the excited-energy lower bound.

For Nachtergaele-Sims, both `P B Omega = 0` and `P B* Omega = 0` are retained.
An actual rank-one ground projection identifies these conditions with zero
expectation. Centering an observable supplies the condition, and the paper's
connected equal-time inequality follows from its zero-time clustering bound.
The spectral damping estimate remains an explicit mathematical hypothesis.
An independently checked one-site spin model with energies `0, 1` inhabits
the complete paper-facing ground-representation interface. Its
raising/lowering correlation is `exp(-b)`, not an assigned value or a
vacuous zero. A separate boundary proves that `1/2` is a valid gap lower
bound but is not this system's exact spectral gap. This one-site control
does not claim spatial clustering for disjoint supports.

For Hastings-Koma, `FiniteSpectralSector` contains actual finite Hamiltonian
and projection matrices. Ground-band splitting is the diameter of the
selected eigenvalue set; the uniform gap is a lower bound above that band.
The paper keeps a normalized-vector limit separate from the normalized
ground-sector trace. Their projected bilinear functionals have their own
weak-star limits. Lean proves positivity and normalization, transfers bounds
with vanishing finite-volume errors, and derives the fermionic trace-average
corollary from the corrected bound for that same average.
The paper's finite-volume dynamics now yield the generated unitary
representation of the same restricted Hamiltonian. Contractive imaginary
time requires a separate nonnegative-energy premise, since an arbitrary
finite Hamiltonian need not already have its energy origin shifted. The
quasi-degenerate family with energies `0, 1/(n+1), 2` has actual generated
dynamics and a uniform band gap, but its two-dimensional band projection is
not the exact kernel projection at any finite `n`.

Inhabited controls include a three-level degenerate sector, a uniformly
gapped family with nonzero finite-volume splitting tending to zero, and
nearest-neighbor Ising chains of arbitrary length. The Ising endpoint
correlation remains one while the corrected correlation is zero, ruling out
any volume-uniform positive-rate exponential bound on the raw correlation.

## Shared Route

A selected description validly represents a local quantum system in a
declared regime. Its interaction and dynamics are defined, a representation
has a ground sector separated by a nonzero gap, and two observables have
metric-separated supports under a controlled interaction-decay condition.

The route then requires three paper-local calculations:

- a finite-propagation estimate for the selected observables;
- a frequency filter separating excited and ground-sector contributions;
- a corrected-correlation calculation that explicitly states the
  ground-sector correction and proves its decay with separation.

Only their conjunction establishes spectral-gap clustering.

The established endpoint does not retain the three implication-valued
calculation functions. It retains exact selected semantics, the inhabited
gapped-local setup, and the five realized outputs. A checked theorem
reconstructs the complete calculation route from those outputs when a
canonical route claim explicitly asks for it.

An established `FiniteVelocityCommutatorCone` may supply the first input only
after the paper adapter proves
`ConeBoundAdmissibleAsClusteringPropagationAt`. That proposition maps the
calculated cone bound, its state independence, and its exterior-cone
suppression to the exact propagation predicate of one exact named clustering
model. Both the clustering model's semantic-retention certificate and the
cone's established result are explicit premises. The shared theorem does not
infer a gap, filtering, a ground-sector correction, or decay from the cone.

## Exact Model Fidelity

The proof-free `SpectralGapClusteringModel` retains 31 components:

- fifteen physical indices: description, system, interaction,
  representation, state, ground sector, projection, source and target
  observables, source and target regions, gap, propagation bound, correlation
  bound, and regime;
- sixteen relation families: validity, description-to-system modeling,
  interaction governance, defined dynamics, representation of dynamics,
  ground-sector membership and projection, nonzero gap, localization, metric
  separation, interaction-decay control, finite propagation, frequency-gap
  filtering, ground-sector correction, corrected-bound calculation, and
  corrected decay.

The context owns all fifteen selected indices, and `selectedModel` combines
them with the sixteen context-owned relation families.
`SelectedSpectralGapClusteringSemanticsAt` requires equality with that exact
model. A candidate cannot select its own representation, ground sector,
projection, observables, supports, gap, bounds, or regime. Route applicability
therefore requires both exact semantic retention and the paper-local setup
and calculations.

The shared claim family has thirteen members. It includes selected semantics,
setup, all three implication-valued calculations, their five physical
outputs, route applicability, the established result, and the direct
model-native completed route.

`EstablishedSpectralGapClusteringAt` is checked to be exactly selected
semantics together with `NonvacuousSpectralGapClusteringAt`. The latter drops
equality with the context-selected record while retaining the actual
gapped-local setup, finite propagation, frequency-gap filtering, the
ground-sector correction, the calculated corrected bound, and its separation
decay at one model. Neither direct endpoint stores the three calculation
contracts.

The generic direct endpoint deliberately does not name where finite
propagation came from. For the source order used by Nachtergaele-Sims and by
the exponential Hastings-Koma branch, the framework additionally exposes
`NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt`. It retains the
direct nonvacuous finite-velocity-cone child, the exact established cone, the
paper-local admissibility bridge, the selected gapped setup, and the direct
clustering endpoint together. A finite witness realizes the composition, and
a countermodel keeps generic clustering true while the cone setup is false,
so clustering cannot retroactively manufacture its upstream cone.

## Structural Explanation

The complete route now projects to the mature
`Paradigm/ExplanationModes.StructuralExplanationContext`. The typed
`GappedLocalClusteringConstraint` retains the selected description, system,
interaction, representation, state, ground sector, projection, observable
pair, separated supports, nonzero gap, propagation bound, and regime. The
calculated correlation bound is kept out of that constraint and instead
appears in `CorrectedCorrelationDecayPhenomenon` together with the exact
ground-sector correction and observable/support data whose decay was
calculated.

A candidate satisfies this constraint only when the exact selected
gapped-local setup and all three paper-local calculation contracts form an
applicable route. The resulting structural explanation therefore uses
locality, finite propagation, spectral filtering, the specified ground-sector
correction, the calculated bound, and its decay. It does not say that a
spectral gap by itself explains clustering. A finite countermodel has a real
gapped-local setup and declared correction, calculated bound, and decay, but
rejects finite propagation; the phenomenon occurs there without the shared
structural explanation.

The source-sensitive refinement additionally requires a typed paper-local
derivation. `GappedLocalClusteringDerivationConstraint` pairs the same
proof-free selected clustering problem with a derivation token and a
proposition-valued realization relation; satisfaction still independently
requires the complete applicable route. The generic source theorem consumes
neither `EstablishedSpectralGapClusteringAt` nor the ordinary explanation. A
source explanation exposes its derivation and entails the ordinary one, while
a finite countermodel retains the complete route, established endpoint, and
ordinary explanation with an identically false source relation.

Nachtergaele-Sims's token retains the pp. 4-5 and 7-10 gapped representation,
entire-analytic approximation, Cauchy contour, spectral estimate, Gaussian
split, commutator integral, and optimization. Hastings-Koma's distinct token
retains the pp. 10-14 Gaussian filtering and real-time integral together with
the pp. 17-22 finite-volume transfer. Thus a common corrected-decay endpoint
cannot identify an analytic-contour derivation with a finite-volume
negative-frequency-filter derivation.

## Source-Sensitive Propagation Composition

`SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt` strengthens
the finite-velocity-supported endpoint by retaining exact selected cone and
clustering models, agreement of all shared system/interaction/observable/
support/bound indices, the actual inhabited composed result, a sourced
finite-propagation explanation, a separately sourced clustering explanation,
and a third paper-local joining derivation. Independent projections recover
all three source relations. The physical projection preserves the nonzero
ground-sector gap, finite propagation, frequency filtering, specified
ground-sector correction, calculated corrected correlation, and its decay.

Hastings-Koma's adapter explicitly requires its exponential support-chain
source as well as the Gaussian-filter/finite-volume clustering source. Its
joining proof retains the selected exponential propagation, Gaussian lemma,
ground-sector separation and bosonic correction, uniform finite-volume
transfer, and the literal corrected-correlation bound. The paper's distinct
power-law branch is not silently accepted as exponential propagation, and
corrected bosonic decay is not identified with unsubtracted correlation
decay.

Nachtergaele-Sims independently requires the weighted-metric commutator
identity, matrix-unit and positive-iteration source plus the gapped
analytic-contour clustering source. Its joining proof retains both printed
strict/separated commutator formulas, the target ground-projection condition,
Cauchy contour, Gaussian commutator integral, optimized rate, and the printed
imaginary-time estimate only on `0 <= gamma b <= 2 mu d(x,Y)`.

The physical countermodel
`completed_finite_velocity_clustering_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition`
keeps lattice versus arbitrary-metric geometry, different derivations,
Hastings-Koma's correction four versus Nachtergaele-Sims's correction zero,
nonzero selected imaginary time, completed cone-supported clustering, and
both child source explanations. It nevertheless rejects composition when the
paper-specific joining relation is false.

## Independent Realizations

Nachtergaele and Sims use entire analytic approximants, a Cauchy contour, the
spectral theorem, a Gaussian split, and an optimized commutator integral.
Their adapter now proves that the already established shared commutator cone
is admissible as the exact selected clustering model's propagation input, and
`exponential_clustering_exhibits_nonvacuous_finite_velocity_supported_shared_spectral_gap_clustering`
retains that cone as direct content of the completed route.

Hastings and Koma use a Gaussian negative-frequency filter on a finite-volume
spectral decomposition, a real-time Lieb-Robinson estimate, thermodynamic
limit control, and parameter optimization. Their exponential-interaction
branch composes through the same admissibility theorem; their distinct
power-law propagation branch remains a direct paper-local realization. When
the exponential branch is supplied alongside bosonic clustering,
`exponential_propagation_and_bosonic_clustering_exhibit_nonvacuous_finite_velocity_supported_shared_spectral_gap_clustering`
exposes the stronger cone-supported endpoint without identifying it with the
power-law route.

Each paper binds all fifteen context selections to its exact paper-local
objects, names the resulting `selectedSpectralGapClusteringModel`, proves
`spectral_gap_clustering_model_retains_paper_semantics`, and uses that
certificate to establish shared route applicability. The framework does not
identify the two calculations. Each source adapter also derives the typed
structural explanation from its independently established complete route.

## Grounding

The calculation model, containing theory, and represented world remain
distinct. Generic model/theory and model/world relations now directly require
exact selected semantics and the inhabited gapped-local setup in addition to
the paper interpretation. Each paper proves transfer of every shared claim to
its own theory and physical system. The generic transfer returns the full
`theoryEntails` and `trueIn` judgments, and both adapters expose named
exhaustive paper-level certificates for the exact model.

A countermodel proves that a model with no gapped-local setup cannot be
grounded even when its interpretation declares every theory and world claim
true. A second model has exact selected semantics and the complete setup, and
is grounded, while propagation and the clustering route remain false. Thus
grounding neither omits the physical setup nor reconstructs the missing
calculation route.

## Mutation Audit

A compile-checked audit proves the selected model satisfies exact semantics
and directly proves that changing any one of the fifteen selected indices or
sixteen relation families does not. A separate route-shaped finite model
exhibits the direct completed clustering proposition, with distinct selected
source/target support data; changing any one of the same fifteen indices or
sixteen relation families destroys that proposition itself. All 31 retained
components are therefore semantically active rather than decorative fields.

## Exclusions

The generic route does not prescribe a particular lattice, interaction norm,
Fourier or contour calculation, self-similarity condition, model family, or
numerical decay exponent. The shared operator realization defines the common
Hamiltonian, projection, correlation-sign, and weak-star operations; the
papers still supply their distinct analytic estimates and physical regimes.

Countermodels establish that a gap alone does not supply propagation, a
propagation bound does not supply a spectral filter, corrected clustering
does not imply decay of the unsubtracted correlation, clustering does not
imply a gap, and a completed technical route does not supply semantic
grounding. A false-setup model keeps all three implication-valued
calculations true while failing the direct completed clustering proposition.
The paper-local witnesses are value-level. Nachtergaele-Sims retains the
positive gap/rate/distance domain and printed imaginary-time window while its
decay inequality fails, retains the connected one-point subtraction while the
zero-time bound fails, and realizes a gapless exponentially clustered
sequence, nonzero target/adjoint projection residuals, one nonuniformly
gapped finite volume, and the independent odd-fermion anticommutator.
Hastings-Koma retains the full corrected-correlation domain and tilde-rate
relations while its selected bound fails; its other witnesses retain missing
filter residuals, the nondecaying ground-sector contribution, stretched
versus exponential decay, the required `q^2` distant copies, degeneracy
growth relative to volume, and gapless exponential clustering.
A typed countermodel additionally establishes a complete
finite-velocity cone and a valid gapped clustering setup while rejecting the
cone bound as a clustering input, showing that the admissibility bridge is a
real obligation. The theory/world reconstruction and 31-component mutation
countermodels separately enforce exact route and model fidelity.
