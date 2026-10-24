# Finite-Velocity Commutator Cone

`PhysicsLogic/Framework/FiniteVelocityCommutatorCone.lean` was earned
independently by Lieb-Robinson 1972 and Nachtergaele-Sims 2006 and is also
exercised by Hastings-Koma 2006.

## Operator Realization

`QuantumSpinOperatorModel` supplies an actual complex C*-algebra, finite
support sets, local star subalgebras, local interaction operators, and a
one-parameter star-algebra automorphism group. Locality, norm density,
self-adjointness, continuity, and convergence of finite-volume dynamics are
proposition-valued conditions on these objects. Finite-volume Hamiltonians
are sums over all interaction subsets; their Heisenberg evolutions are
`exp(i t H) A exp(-i t H)`. Self-adjointness derives the automorphism and norm
preservation properties. The commutator is `AB - BA`, and its operator norm
controls every contracting linear functional.

`DisjointTensorGeneration` states that two disjoint local algebras generate
the algebra of their union. It is separate from their commutation and isotony.
Both spin-paper setups require it, and the two-spin control proves it by
expanding an arbitrary joint matrix in products of matrix units.

Both Lieb-Robinson and Nachtergaele-Sims use this realization in their source
routes. Their analytic estimates remain explicit mathematical hypotheses.
Lieb-Robinson separately owns its integer cubic lattice, Euclidean lengths,
full finite-region matrix dimensions, faithful support-covariant translations,
and finite origin interaction neighborhood. Translation invariance derives
uniform finite neighborhoods and covariance of the actual Hamiltonian and
limiting dynamics. Its original exterior domain is nonvacuous because the
positive-dimensional lattice has unbounded displacement lengths.
Nachtergaele-Sims separately owns its arbitrary metric, actual full one-site
matrix dimensions, support distance, and extended weighted interaction norm.
The source's cardinality, `N^(2|X|)`, and exponential diameter factors are not
promoted to a universal convention for the shared framework.

`QuantumCommutator.TwoSpin` is an inhabited finite-system control. It embeds
both full two-dimensional matrix algebras by tensoring with identities and
uses the actual Hamiltonian `Z tensor Z`. Lean computes the unequal-time
commutator and its norm `2 |sin(2t)|`, proves the finite-volume construction,
and rejects every exact positive-separation cone. The Nachtergaele-Sims client
also computes its weighted norm and verifies the printed separated-support
inequality. This finite control is not used as a witness for Lieb-Robinson's
unbounded exterior asymptotic domain.

## Shared Route

A selected description is valid in a declared regime and represents a local
quantum system. A selected interaction governs that system, its dynamics is
defined, two observables have metric-separated supports, and the interaction
obeys the paper's controlled-decay condition.

A paper-local calculation must establish:

- a commutator-cone estimate for the selected observables and supports;
- state independence of the bound;
- exponential suppression outside the effective cone.

A separate paper-local interpretation must identify those calculated outputs
with finite information-propagation velocity. Only the conjunction of setup,
calculation, interpretation, and exact retention of the selected semantics is
route-applicable.

The established endpoint does not retain the implication-valued calculation
or interpretation functions. It retains exact selected semantics, the
inhabited local-dynamics setup, the calculated cone, state independence,
exterior-cone suppression, and finite information velocity. A checked theorem
reconstructs the complete derivation route from those realized outputs when a
route-valued claim explicitly requests it.

## Structural Explanation

The complete applicable route also realizes a typed structural explanation.
`LocalCommutatorConeStructuralConstraint` retains the selected description,
system, interaction, source and target observables, their two regions, the
calculated bound, and the regime. The distinct
`FiniteInformationPropagationPhenomenon` retains only the system,
interaction, bound, and regime. It therefore does not contain the observables,
regions, or commutator relation that do the explanatory work.

`toStructuralExplanationContext` counts the constraint as satisfied only for
the exact selected model, constraint, and regime with an applicable local
setup, commutator calculation, and finite-velocity interpretation. The
phenomenon obtains only when the selected finite-information-velocity relation
holds. The generic theorem
`applicable_route_realizes_structural_finite_information_propagation` replays
that route directly; it does not consume an established or nonvacuous terminal
bundle. Lieb-Robinson, Nachtergaele-Sims, and Hastings-Koma each expose a
paper-local adapter to this theorem from their own calculation and
interpretation inputs.

Two checked countermodels enforce both directions of the boundary. A declared
finite information velocity with no local-commutator route is a phenomenon
without this structural explanation. Conversely, a completed
state-independent exterior-cone calculation with no physical finite-velocity
interpretation establishes neither the phenomenon nor its explanation. Thus
neither an output label nor a calculation alone is promoted into explanatory
logic.

## Source-Sensitive Provenance

The ordinary structural explanation deliberately identifies the common
physical route, but it cannot say which paper-local calculation produced that
route. `FiniteVelocityCommutatorSourceConstraint` therefore adds a typed
derivation token and a paper-owned derivation relation to the exact selected
model. The token is not a citation label: its relation obtains only from the
source's own proposition-valued setup and intermediate calculations.

`source_derivation_and_applicable_route_realize_source_structural_finite_information_propagation`
requires both that raw derivation and the applicable shared route. Its
accessor recovers the paper-local derivation relation, while
`source_structural_finite_information_explanation_entails_ordinary_explanation`
forgets only that provenance and retains the ordinary route explanation. The
further projection
`source_structural_finite_information_explanation_entails_nonvacuous_cone`
recovers the complete direct cone output. A checked finite countermodel has the
completed cone and ordinary structural explanation but no source derivation,
and therefore no source-sensitive explanation. Terminal agreement cannot
reconstruct derivational provenance.

## Exact Model Fidelity

The proof-free `FiniteVelocityCommutatorModel` retains 20 components:

- nine physical indices: description, system, interaction, source and target
  observables, source and target regions, bound, and regime;
- eleven relation families: validity, localization, description-to-system
  representation, interaction governance, defined dynamics, metric
  separation, decay control, cone calculation, state independence, exterior
  suppression, and finite-information-velocity interpretation.

The context owns all nine selected indices, and `selectedModel` combines those
exact objects with the eleven context-owned relation families.
`SelectedFiniteVelocityCommutatorSemanticsAt` requires equality with that
model. A candidate therefore cannot choose its own description, system,
interaction, observables, regions, bound, or regime, nor silently replace one
of their semantic relations.

`NonvacuousFiniteVelocityCommutatorConeAt` states the full route directly on
the proof-free model. It requires both localization instances and every one
of the eleven relation families: validity, system representation, interaction
governance, defined dynamics, metric separation, decay control, cone
calculation, state independence, exterior suppression, and finite-information
velocity.

`EstablishedFiniteVelocityCommutatorConeAt` is checked to be exactly selected
semantics together with that nonvacuous proposition. Neither terminal result
stores `CommutatorConeCalculation` or `FiniteVelocityInterpretation`; those
contracts remain available through route reconstruction.

The shared claim family has ten members. It includes exact selected semantics,
setup, the implication-valued calculation and interpretation, each calculated
output, route applicability, and the established cone. A complete established
result therefore transfers more than its final velocity conclusion.

## Paper Realizations

Lieb and Robinson use finite-dimensional spins on a cubic lattice, a
finite-range translation-invariant interaction, a one-site matrix reduction,
an equations-of-motion inequality, a positive analytic Green function, and a
Fourier contour estimate.

Nachtergaele and Sims use finite-dimensional systems on an arbitrary metric
vertex set, a finite exponentially weighted interaction norm, a
fundamental-theorem-of-calculus commutator identity, matrix-unit expansion,
an iterative integral inequality, and positive-term resummation.

Hastings and Koma use their exponentially decaying interaction setup and
state-independent propagation estimate as the finite-velocity input to their
separate spectral-gap clustering route.

The source-sensitive adapters retain these differences with three distinct
tokens and relations: Lieb-Robinson's one-site differential/Green-function/
contour derivation, Nachtergaele-Sims's commutator-identity/matrix-unit/
positive-iteration derivation, and Hastings-Koma's exponential time-slicing/
support-chain derivation. Each adapter constructs shared applicability from
its raw source inputs and only then invokes the generic source-sensitive
theorem. None consumes an already established cone.

For Nachtergaele-Sims, the paper-local shared calculation now returns an
`ExplicitConeResult`: the general bound, strict support bound, state
independence, and exterior suppression. The physical finite-velocity reading
and scope remain separate. This prevents the calculation premise from
silently containing the interpretation it is supposed to precede.

Each paper binds the nine context selections to its exact local objects,
defines `finiteVelocityCommutatorModel` as the resulting `selectedModel`, and
proves
`finite_velocity_commutator_model_retains_paper_semantics` by definitional
equality. The framework does not identify the three paper-local calculations.

The cone result is not itself a clustering theorem. The separate
`SpectralGapClustering` component consumes its calculated bound only when a
paper-local adapter proves that the bound is admissible as the selected
real-time propagation input of an exact named clustering model. The
clustering model's semantic-retention certificate is a separate premise.
Nachtergaele-Sims and the exponential branch of Hastings-Koma now exercise
this checked composition; Hastings-Koma's power-law branch does not pass
through the exponential cone component.

## Grounding

The selected calculation model, containing theory, and represented physical
system remain distinct. All three papers supply separate interpretations and
prove theory/model/world transfer for every shared claim. Their theory and
world bridges name the exact paper-local model. The generic
`modelOf`/`represents` relations directly require exact selected semantics and
the inhabited local-dynamics setup, but not the commutator calculation or
finite-velocity interpretation. A no-setup model cannot be grounded even when
every theory and world claim is declared true. A separate setup-complete model
is grounded while its cone outputs remain false, so grounding still cannot
reconstruct the missing technical route.

## Mutation Audit

A compile-checked audit first proves the selected model satisfies the exact
semantics, then directly proves that changing any one of the nine indices or
eleven relation families does not. This establishes that all 20 retained
components are semantically active rather than decorative structure fields.

The finite audit model now realizes the complete route with distinct source
and target observables and distinct source and target regions. Indexed
activity theorems mutate every selected value and relation family and prove
that each mutation destroys the model-level nonvacuous proposition. Thus the
audit no longer rests only on whole-record inequality.

All three paper adapters expose source-anchored realization theorems. The
Lieb-Robinson theorem uses report pp. 5 and 8-9; Nachtergaele-Sims uses the
corrected v3 pp. 3-7; Hastings-Koma uses v3 pp. 18-22 together with its stated
velocity interpretation. Their grounding constructors remain independent of
the completed cone route.

Lieb-Robinson's paper-local countermodels retain physical values rather than
logical labels: an unbounded sequence of exterior-cone points with nondecaying
scaled commutator, finite-range interaction terms with a failed commutator
bound, a positive exponentially suppressed commutator, two distinct finite
interaction velocities, zero state expectation with nonzero operator norm,
and a strict-local bound with uniformly nonvanishing approximation error.
Its tail witnesses retain exponential or inverse-distance decay and nonzero
refinement-class residuals, the deferred route exposes a failed class/dynamics
setup, the asymptotically abelian route retains a nonzero invariant-mean
residual, and strictly improving hierarchy bounds retain a positive
asymptotic gap above the true velocity.

Nachtergaele-Sims's cone countermodel retains its positive decay parameter,
weighted interaction norm, separated supports, observable norms, and the
general printed bound at zero time; the stronger separated-support factor
vanishes while the commutator remains positive. Separate paper-local
countermodels keep metric separation with uncontrolled interaction decay and
a positive exponentially suppressed commutator without exact vanishing.

## Exclusions

The neutral shared route does not require a lattice, graph, Hamiltonian,
interaction norm, Green function, Fourier transform, matrix-unit formula,
spectral gap, correlation function, thermodynamic limit, fermionic parity
rule, or universal light speed. Separate governed source witnesses preserve
these distinctions when an original paper actually uses them.

In particular, exponential commutator suppression is not exact
microcausality. A checked countermodel establishes a finite-velocity
commutator route while the strict no-superluminal-signalling proposition from
`Paradigm.CausalLocality` fails. Another checked countermodel makes both
implication-valued route contracts vacuously true while setup and the direct
terminal cone are false.

## Source-Valued Propagation and Clustering Audit

The Lieb-Robinson witness retains finite interaction range and norm,
separated finite supports, state-independent dynamics, and a strictly
positive exterior commutator bounded by `4 exp(-(d-vt))`. The initial
commutator vanishes, but the finite-time exterior commutator need not; exact
microcausality and an interaction-independent universal velocity do not
follow.

Nachtergaele-Sims's metric witness distinguishes the printed bound
`2 |Y| ||A|| ||B|| exp(2 |t| ||Phi||_lambda - lambda d)` from its sharper
separated-support version with `(exp(2 |t| ||Phi||_lambda)-1)`. The latter
vanishes at `t = 0`. Clustering is a separate branch requiring a positive
gap and both ground-sector projections, with
`mu = gamma lambda/(4 ||Phi||_lambda + gamma)`.

Hastings-Koma's exponential and power-law branches retain their different
tails, respectively `exp(-mu d)` and `(1+d)^(-eta)`. The power-law witness
has `sharedConeModel = none`, so it cannot be passed through the exponential
framework or its clustering composition. Odd fermions require an
anticommutator, and a bounded connected correlation does not force the raw
correlation to vanish when its ground-sector correction is nonzero.

The downstream spectral-gap framework additionally composes a selected
inhabited cone with an independently sourced corrected-clustering result.
Its source-sensitive composition requires both exact selected models, the
actual common propagation indices, independent cone and clustering histories,
and a third paper-local joining proof. Hastings-Koma's join retains the
exponential support-chain branch, Gaussian ground-sector subtraction,
uniform finite-volume transfer, and its printed corrected bound; its
separate power-law branch cannot satisfy the exponential cone contract.
Nachtergaele-Sims's join retains the weighted arbitrary-metric commutator
formulas, ground-projection requirement, analytic contour, optimized
exponent, and restricted imaginary-time window. A physically discriminating
countermodel keeps both sourced stages complete while refuting an absent
joining argument. None of this promotes an approximate cone to exact
microcausality or proves that clustering conversely supplies a gap.
