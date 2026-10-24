# Resolvent-Decay Localization

## Independent Primary-Paper Realizations

- P. W. Anderson, *Absence of Diffusion in Certain Random Lattices*, Physical
  Review 109 (1958), 1492-1505.
- A. MacKinnon and B. Kramer, *One-Parameter Scaling of Localization Length
  and Conductance in Disordered Systems*, Physical Review Letters 47 (1981),
  1546-1549.

Both papers select a disordered system and a long-distance propagation kernel,
calculate a localization descriptor and spatial decay, and separately
interpret the result as localized behavior within a declared scope.

The original sources make the physical selections explicit. Anderson's
printed pages 1499 and 1504 introduce the Green-function matrix `W`, its
multiple-scattering expansion, the resolvent form in equation (88), finite
pole amplitudes in equation (92), and decreasing distant amplitudes.
MacKinnon and Kramer's printed page 1546 defines the finite-bar localization
length from the first-to-last-slice resolvent transmission in equation (1)
and gives its recursive calculation in equation (2). These source-level
objects, not the words "analytic" or "numerical", are therefore the shared
model indices.

## Exact Shared Semantics

The context owns the description, system, kernel, localization descriptor,
and regime. Its `selectedModel` combines those five fixed physical selections
with eight retained predicate families. Exact semantics is equality with that
context-owned model, so a candidate cannot choose another state class, kernel,
descriptor, or numerical range and certify itself.

Anderson's adapter fixes the random-lattice model, lattice Green function,
typical perturbed state, and finite-lattice spectral regime. Its paper-local
calculation retains analytic-probabilistic status. Its interpretation retains
probability-one typical-state localization while denying an unqualified
all-state conclusion. Its further paper-local no-diffusion endpoint now
contains genuinely unbounded site distances, actual complex amplitudes
smaller than every positive tolerance sufficiently far from the initial site
at late times, a strictly positive bounded initial-site amplitude, and a
numerically zero isolated transport rate. An inhabited infinite-site
countermodel preserves the spatial decay and nonzero origin amplitude while
assigning a nonzero transport rate, so Anderson's separate localization-to-
transport interpretation is essential. None of these model-internal
transport claims is imposed on the shared resolvent-decay framework.

MacKinnon--Kramer's adapter fixes the finite Anderson bar, bar resolvent,
finite-bar localization length, and sampled two-dimensional disorder regime.
Its paper-local calculation retains controlled-numerical status, and its scope
retains the unsampled weak-disorder region rather than promoting finite data to
unconditional localization.

`EstablishedResolventDecayLocalizationAt` is output-led: it is exact selected
semantics together with `NonvacuousResolventDecayLocalizationAt`. The latter
requires the actual disordered-propagation setup, calculated descriptor,
spatial kernel decay, selected localization, retained scope, and explicit
failure of the unqualified all-state conclusion. It stores neither the
implication-valued calculation nor the interpretation contract. Checked
theorems reconstruct both contracts and the complete route from these direct
outputs. Anderson and MacKinnon--Kramer each establish this same endpoint only
after supplying their own source-anchored calculation and interpretation.

The framework now also distinguishes an ordinary structural explanation from
a source-sensitive one. `ResolventDecayLocalizationConstraint` retains only
the repeated selected model, while
`ResolventDecayLocalizationDerivationConstraint` additionally carries a typed
paper-local derivation and a proposition-valued realization relation. A source
explanation therefore requires both that independent relation and the complete
shared route. It cannot be manufactured from an established localization
endpoint or from the ordinary explanation.

Anderson realizes the source constraint with coherent-return separation,
nonrepeating-path statistics, all-orders convergence, fixed-energy selection,
and finite-lattice Green-function interpretation. MacKinnon--Kramer realizes
it with a finite-bar setup, stabilized recursive resolvent calculation,
two- and three-dimensional sample ranges, finite-size collapse, and the
qualified lower-branch interpretation. These derivations are not fields of
the shared model and are not identified with each other.

Grounding is weaker than the result but not weaker than its physical setup.
It requires exact selected semantics and the selected disordered propagation
setup. Anderson supplies a random-lattice setup plus finite-lattice spectral
interpretation; MacKinnon--Kramer supplies a finite Anderson-bar setup plus the
sampled two-dimensional range. Neither grounding theorem consumes kernel
decay, localization, scope, or the established result.

## Retained Boundary

The component does not identify probabilistic convergence with finite-size
numerics. Its common inference does not import Anderson's no-diffusion and
bath discussion or MacKinnon--Kramer's scaling collapse, Landauer
reconstruction, beta function, critical disorder, and fitted exponents.
Separate proof-free source-valued audit readouts retain those source-specific
distinctions without adding them to the neutral route or its conclusion.

Anderson's source branch retains random on-site energy, a positive Laplace
parameter, the selected locator `X = |V|^2/(s^2 + E^2)`, and
`Im V_0(s) = -sX`. Its large-`X` witness retains the three-halves heavy-tail
power, the exact fixed `Gamma(1/2) = sqrt(pi)` coefficient, the resulting
`pi` suppression coefficient for the selected source-valued witness, the
correct `exp(-pi/4)/16` tail density, a finite typical value, increasing
cutoff means, positive rare-resonance weight, and a divergent mean. Its
high-order branch retains equation (19)'s positive disorder width, central
height `1/W`, an actual selected energy outside the half-width, and zero
probability density there. The full universal box formula remains in the
Anderson paper rather than being imposed on MacKinnon-Kramer. Independent
source-valued controls reject wrong Gamma normalization, altered exponential
suppression, incorrect box height, and nonzero off-band density.
Distinct coherent-return
and nonrepeating paths, a convergent high-order ratio, faster-than-inverse-cube
coupling, the separate inverse-cube boundary, and isolated-system versus bath
transport remain independently mutable.

MacKinnon--Kramer's branch retains the stabilized recursion
`A_2 = (E - H_2) A_1 - A_0`, periodic finite-bar geometry, nonzero numerical
error, and the actual two-dimensional sample `4 < W < 15` with six widths.
The separate three-dimensional sample is `10 < W < 28`, with the source's
`W_c = 16 +/- 0.5` and `nu = s = 1.2 +/- 0.3`. Exponential transmission,
scaling-variable and beta-flow relations, Landauer conversion, and
dominant-channel selection remain explicit conditions rather than microscopic
proofs or unqualified infinite-volume conclusions.

Countermodels separate setup from decay calculation, decay from localization
interpretation, scoped localization from universality, and technical
completion from theory/model/world grounding. A false-setup model satisfies
the implication-valued calculation and interpretation while failing the
direct proposition and cannot ground. A second model satisfies every direct
output at a non-selected description and still cannot ground. A separate
setup-complete grounded model supplies neither kernel decay nor the complete
route. A finite model realizes the output-led result; mutating any of the five
selected indices or eight predicate families destroys the direct endpoint
itself, in addition to failing the exact selected-semantics certificate.
A further Bool countermodel has the complete localization endpoint and its
ordinary structural explanation while the selected source relation is false;
the source-sensitive explanation is consequently impossible.

The paper-local formula countermodels retain the domains that make the
localization distinction physical. Anderson's first-order witness keeps
nonnegative squared couplings and a nonnegative positive-Laplace locator while
falsifying `Im V_0(s) = -s X(s)`; its heavy-tail witness keeps positive site
density, disorder width, coupling scale, cutoffs, and nonnegative density
while falsifying the printed large-`X` law. MacKinnon--Kramer keeps positive
disorder, width, length, both localization lengths, an admissible dimension
and recursion index, and positive resolvent norms while zero transmission
falsifies the exponential relation. Named localization outputs therefore do
not replace the displayed formulas.
