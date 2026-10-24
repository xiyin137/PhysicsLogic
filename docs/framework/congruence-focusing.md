# Finite-Parameter Congruence Focusing

`PhysicsLogic/Framework/CongruenceFocusing.lean` is the narrow shared
technical component independently earned by Raychaudhuri 1955 and Penrose
1965.

Its route requires:

1. a valid description containing a selected congruence, an initial
   transverse section, and a positive transverse-size profile;
2. initial contraction in a selected parameter direction;
3. a paper-local evolution calculation establishing nonpositive second
   variation of that profile;
4. a separate paper-local finite-parameter calculation establishing both
   finite parameter separation and vanishing of the profile;
5. an explicit interpretation from transverse-profile collapse to focusing
   of the selected congruence.

## Actual Scalar Focusing

`TransverseScale.PositiveRegionEvolutionOn` now realizes the calculus step
with an actual real function. It requires a continuous extension over the
stated finite interval and twice-differentiable nonpositive evolution only
where the scale remains positive. The shared theorem derives a zero no later
than `initial + scale(initial)/(-initialSlope)`. With actual convergence
transport `scale' = -scale*rho`, the bound is `initial + 1/rho(initial)`.
Neither a positive-profile continuation beyond the first caustic nor
geodesic completeness is silently assumed.

Penrose's first-order area/convergence relation is retained alongside the
printed second-order optical chain. His initial-contraction and nonpositive-
second-variation predicates are now definitions using actual affine
derivatives, and the optical route derives them without independent
implication-valued bridges. A constant positive area with assigned positive
convergence satisfies the second-order chain but fails the first-order
relation; this is a certified counterexample to the missing inference, not
an admissible optical congruence.

Both papers consume the actual finite-zero API. Penrose's continuation
contract retains nonnegative physical area and optical regularity before
collapse, yielding an actual area zero before the inverse-convergence bound.
Raychaudhuri uses `G(assignedTime - elapsed)`, an actual initial derivative,
the zero-Lambda nonspinning equation, nonnegative density and anisotropy, and
the actual second-derivative readout to derive a past `G^3 = 0`. The typed
caustic and initial-singularity interpretations remain separate.
The timelike conservation and differential equations are guarded by G > 0;
they do not assert a finite-density conservation equation at G = 0.

The independent GR consumer calculates neighboring-ray variations and their
transverse Gram area for a Minkowski null cone. The ingoing family focuses
while its null geodesics continue for all affine parameters; the outgoing
family expands. A separate short-interval control retains contraction and
the correct evolution law but contains no caustic, protecting the explicit
continuation requirement.

## Shared Logical Route

The established proposition is output-led: it retains exact selected
semantics and the direct nonvacuous focusing result, not the implication-
valued collapse and interpretation contracts. The complete route is
reconstructed from the inhabited setup and outputs when needed. The proof-free model
retains eight selected indices: description, congruence, initial section,
transverse profile, direction, initial parameter, focus parameter, and
regime. It also retains all ten relation families used by the route.
The context owns all eight selected values and uses `modelAt` only as the
general constructor behind its unique `selectedModel`.
`SelectedCongruenceFocusingSemanticsAt` states that the supplied model equals
that context-selected model. It therefore rejects a model that changes any
selected value, rather than reconstructing a model from its own indices.

`NonvacuousFiniteParameterCongruenceFocusingAt` is the model-native stopping
point. It requires the valid positive-profile setup, initial contraction,
nonpositive second variation, finite parameter separation, profile
vanishing, and focusing conclusion to hold together at one model. It cannot
be supplied merely by a collapse implication whose setup premise is false.
Every established result contains this direct proposition, and both
Raychaudhuri and Penrose construct it directly from their paper-local inputs.

The explanation layer keeps that output distinct from both ordinary route
logic and paper provenance. `CongruenceFocusingConstraint` is proof-free: it
retains the exact selected model but no derivation or focusing output. Its
applicable route realizes the ordinary
`DirectStructuralFiniteParameterCongruenceFocusingExplanationAt`.
`CongruenceFocusingSourceConstraint` wraps that ordinary constraint and adds a
typed paper-local derivation plus the proposition-valued relation saying when
it obtains. The stricter
`DirectSourceStructuralFiniteParameterCongruenceFocusingExplanationAt`
exposes that derivation and entails the ordinary explanation when provenance
is forgotten. `FiniteParameterCongruenceFocusingPhenomenon` retains only the
selected model; its occurrence requires exact selection, finite parameter
separation, transverse-profile vanishing, and physical focusing. Both generic
theorems execute the collapse calculation and interpretation directly instead
of consuming the established or nonvacuous endpoint.

That exact-semantics certificate is the first premise of applicability. The
established result retains it and realizes all thirteen shared claims.
Paper-local theory/model and model/world grounding requires the exact selected
pre-evolution setup, but no contraction, second-variation result, collapse,
focusing interpretation, or established result. Grounding and the direct
technical result are combined only in the grounded proposition.

The shared transfer theorem returns the full `theoryEntails` and `trueIn`
judgments, including the explicit theory-use and world-representation
premises, rather than only the inner interpreted propositions. Raychaudhuri
and Penrose each expose a named exhaustive paper-level certificate for every
retained focusing claim.

Raychaudhuri realizes the route with a timelike geodesic matter congruence,
local spatial volume, proper time directed toward the past, zero spin, zero
cosmological constant, nonnegative density and anisotropy, and the local
volume-expansion equation. Penrose realizes it with future-directed null
geodesics orthogonal to a trapped surface, cross-sectional area, affine
parameter, shear and Ricci focusing terms, temporary null completeness, and
the caustic interpretation.

Their typed derivations remain distinct. Raychaudhuri's requires established
local expansion dynamics, the zero-cosmological-constant nonspinning setup,
the nonpositive volume-evolution calculation, finite-past volume collapse,
and volume-collapse interpretation. Penrose's requires the global causal and
trapped-surface setups, orthogonal null-generator selection, null energy
condition through the optical-scalar calculation, temporary future null
completeness, finite-affine area collapse, and caustic interpretation. The
Penrose explanation therefore holds inside the completeness branch later
rejected by the global topology argument; it is not itself an incompleteness
proof.

Penrose's paper-local optical countermodel keeps positive square-root area,
nonnegative shear and Ricci focusing, positive initial convergence,
nonpositive second variation, and the first printed equality. It falsifies
only the remaining equality that ties the derivative to the focusing source.
The displayed optical chain therefore cannot be recovered from a calculation
label or an otherwise physically admissible local setup.

Raychaudhuri's paper-local countermodels now keep the complementary timelike
volume distinctions explicit. One selected geodesic congruence has a positive
local volume and normalized acceleration one while the equation-(11) source
combination is zero; zero Lambda, zero spin, and nonnegative density and
anisotropy still leave past-contraction magnitude zero. A finite positive
past interval can take volume from one to zero without any
curvature-divergence witness. The nonspinning comparison can fix density,
expansion, and `G_A = 2`, `G_B = 1` while its minimum intermediate volume is
zero. These are value-level failures of the missing evolution, contraction,
collapse-interpretation, and no-zero premises, not a `Unit`-carrier truth
table.

Each adapter assigns all eight context selections from its paper-local
objects, defines its named shared model as the context's `selectedModel`,
proves `focusing_model_retains_paper_semantics` by checked equality, and
passes that certificate into route applicability. Each established adapter
executes its paper-local collapse and interpretation inputs and constructs the
direct shared endpoint; route evidence is recovered afterward. Its grounding
theorem separately consumes the exact selected setup rather than accepting an
arbitrary label-matching model.

Those mechanisms remain outside the neutral shared focusing inference. The
framework additionally retains them in separate source-valued audit readouts;
these readouts do not identify timelike with null focusing or strengthen the
common result.

Raychaudhuri's branch retains `volume = G^3` and the signed source equation
`G''/G = (Lambda - 4 pi rho - anisotropy^2 + 2 rotation^2)/3`. Its
zero-Lambda, nonspinning past-collapse branch requires positive density and
an independently supplied initial contraction. Additional controls separate
rotation-driven repulsion, fixed-Lambda anisotropic time shortening, the extra
freedom obtained by increasing Lambda, and the merely local static balance
`Lambda = 4 pi rho`. A finite past volume collapse does not prove curvature
divergence or global staticity.

Penrose's branch retains both distinct future-directed null families,
positive square-root area, initial convergence, nonnegative shear and Ricci
terms, and the exact optical chain
`(A^(1/2))'' = -(A^(1/2) rho)' = -A^(1/2) (|sigma|^2 + Phi)` with
`Phi = -R_ab l^a l^b/2`. The finite-affine caustic uses a temporary
null-completeness assumption. The later global reductio separately requires
the compact trapped surface and future null boundary, an independent
noncompact Cauchy surface, Cauchy intersection, and a degree-one map. Its
conclusion is future null incompleteness, not timelike incompleteness,
curvature blowup, or an event horizon.

Hawking 1965 imports Penrose's global trapped-surface theorem and therefore
does not supply a third independent local realization of this component.

Countermodels separate setup from contraction, contraction and concavity
from a finite collapse calculation, profile collapse from physical focusing,
implication-valued calculations from route applicability, technical
completion from theory/model/world grounding, and declared theory/world
claims from reconstruction of the focusing route. False setup is also
insufficient for grounding. A separate eighteen-part
mutation audit shows that changing any one of the eight selected values or
any one of the ten retained relations destroys the original context's exact
selected semantics. A second finite direct witness realizes
`NonvacuousFiniteParameterCongruenceFocusingAt`, and exhaustive direct
mutations show that each of those eighteen changes destroys the substantive
focusing result itself.

A final converse countermodel retains the complete output-led focusing
result, its reconstructed technical route, and the ordinary structural
explanation while making the independent source-derivation relation false.
No source-sensitive explanation then exists. Thus neither a focusing output
nor reusable ordinary route logic supplies its own paper-specific derivation.
