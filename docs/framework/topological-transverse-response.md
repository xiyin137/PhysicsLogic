# Topological Transverse Response

`PhysicsLogic/Framework/TopologicalTransverseResponse.lean` is independently
earned by:

- TKNN 1982, using a magnetic Brillouin-zone family of occupied noninteracting
  subbands;
- Niu-Thouless-Wu 1985, using a twist torus for an interacting and disordered
  many-body ground sector after thermodynamic boundary averaging.

The shared topological inference contains:

1. a valid description of a selected system and response regime;
2. a closed two-parameter family;
3. a selected sector separated by a gap throughout that family;
4. an explicit paper-local response-curvature identity;
5. an explicit paper-local integrality calculation;
6. an explicit paper-local integer-unit normalization;
7. optional stability under a deformation for which gap preservation and the
   stability calculation are supplied explicitly.

Its proof-free model retains the nine selected indices and exactly eleven
relation families: validity, description/system interpretation, family
definition, closed-cycle structure, sector selection, gap separation,
response selection, linear-response scope, response-curvature calculation,
integrality calculation, and integer-unit normalization. The seven shared
claims distinguish exact semantic retention, setup, the three calculations,
route applicability, and the established quantized response.

The optional deformation stage uses three additional context relations:
connection of the selected descriptions, preservation of the selected gap,
and stability of the integer response. Its paper-local calculation is an
implication from the established response and the inhabited gap-preserving
deformation setup to the stable-response output. The implication cannot supply
its own open-gap premise.

The context owns all nine selected values and derives one exact
`selectedModel`. Exact semantics is equality to that model, and route
applicability consumes the equality before the setup and calculations. A
candidate therefore cannot select a different parameter space, sector,
response, invariant, or regime while retaining its own version of the eleven
relations. TKNN and Niu-Thouless-Wu each assign the nine values from their
paper-local vocabulary and use the resulting context-owned model.

The primary-source anchors are narrow. TKNN journal p. 406, Eqs. (4)-(5),
rewrites the bulk Kubo conductance as a magnetic-momentum curvature integral;
the paragraph following Eq. (5) applies Stokes's theorem and phase winding to
obtain an integer multiple. Niu-Thouless-Wu journal p. 3374, Eqs. (2.8)-(2.9),
first gives the fixed-boundary-phase curvature response and then, using
boundary-condition insensitivity, equates the physical bulk conductance to
its twist average. The following paragraph identifies the integral as a first
Chern class and obtains integer normalization for a nondegenerate gapped
ground state. These distinct constructions earn the neutral shared route and
the common spectral kernel below, without identifying their physical states.

The stability anchors are TKNN journal p. 407 and Niu-Thouless-Wu journal
pp. 3372 and 3375. TKNN states that a subband quantum number cannot change
unless gaps close, while separately saying that gap nonclosure is believed but
unproved. Its shared adapter therefore requires an independent actual-gap
premise and never promotes author belief to establishment. Niu-Thouless-Wu
states that the quantized value is unchanged under potential variation so long
as the Fermi gap is kept open; its selected deformation setup includes that
open-gap condition.

The generic grounding theorem consumes exact retention together with the
inhabited gapped closed-family and linear-response setup, theory use, world
representation, and conditional theory/world transfer. It does not use the
response-curvature calculation, integrality, normalization, route
applicability, or quantized-response conclusion. TKNN and Niu-Thouless-Wu
derive that generic setup from different paper-local propositions.

The framework does not construct a Bloch state, boundary condition, Chern
class, thermodynamic limit, or fractional state. It now also retains the
common Kubo spectral expression in `SpectralHallResponse`: a possibly
unbounded self-adjoint Hamiltonian, a complete orthonormal eigenbasis,
domain-aware Hermitian perturbations, occupations, energies, a positive
Fermi-gap radius, and a convergent occupied-to-empty transition sum.
The nonvacuity contract requires both sectors to be inhabited.

Hermiticity makes the response real; exchanging perturbation directions
reverses it while preserving the spectral nonvacuity conditions. Scaling
both velocity operators by hbar reconciles the velocity and Hamiltonian-
derivative normalizations. Unitary identification acts on eigenvectors and
operator actions together and preserves the sum. TKNN and NTW both consume
this concrete spectral contract through their certified Kubo routes.

`TwistCurvatureResponse` uses actual rectangular interval integrals and
normalized torus averaging. NTW Eq. (2.9) reverses the response bracket of
Eq. (2.8); the resulting normalization is derived with `hbar = h/(2 pi)`.
Integrability is explicitly retained by the paper's averaging result.
The perturbative state-derivative reduction, boundary insensitivity, and
Chern integrality remain distinct source inputs.

The independent condensed-matter consumer constructs `H = diag(0, 2)` with
Pauli-x and Pauli-y perturbations. It checks the eigenbasis, gap, operator
derivatives, spectral sum, real response, sign reversal, and invariance
under eigenvector rephasing. Its local response is not an integer multiple
of the conductance quantum. This is a local two-parameter probe, not a
periodic Bloch family or a realization of the global Chern hypotheses.

`EstablishedTopologicalTransverseResponseAt` is output-led: it is exactly the
selected semantics plus `NonvacuousTopologicalTransverseResponseAt` at the
selected model. The endpoint therefore contains the eight setup relations and
the three calculation outputs as actual facts. Its implication-valued route
view is reconstructed from those outputs. A finite Bool witness makes all nine
selected indices and all eleven retained relation families directly active:
mutating any one of them destroys the direct proposition. A separate vacuity
countermodel has all three implication-valued calculations but no selected
gapped family, and therefore can be neither grounded nor established.

`EstablishedGapPreservingResponseStabilityAt` is independently output-led. It
contains the established integer response together with the actual connecting
deformation, open-gap setup, and stable-response output. It does not store the
conditional stability calculation. A checked theorem reconstructs that
calculation and the complete stability route from the direct facts.

## Source-Sensitive Explanation

The common endpoint does not identify its derivation.
`TopologicalTransverseResponseSourceConstraint` stores the exact selected
model, a typed paper-local derivation token, and a proposition interpreting
that token. `SourceStructuralTopologicalTransverseResponseExplanationAt`
requires the realized token and the raw applicable response route. Its generic
constructor applies the three calculation contracts to the inhabited setup;
it does not accept an established response, nonvacuous endpoint, or ordinary
structural explanation as a premise. The source explanation exposes its
derivation relation and conservatively entails the ordinary selected-response
explanation after forgetting only that provenance.

TKNN interprets its token by the magnetic-Bloch setup and calculation,
occupied-subband Kubo setup and calculation, and boundary phase-return and
integer calculation. Niu-Thouless-Wu interprets a distinct token by the
many-body twisted-boundary setup, fixed-twist Kubo calculation,
short-range/thermodynamic averaging setup, boundary-insensitivity calculation,
ground-state phase return, and first-Chern/integer-normalization calculation.
The two tokens may explain extensionally matching quantized responses without
becoming the same derivation.

`SourceProtectedQuantizedResponseTransferAt` adds protected transfer of the
same exact response. Its constructor consumes the raw source response route,
raw gap-preserving setup, and raw stability calculation, then constructs the
ordinary endpoints internally. TKNN must still supply actual gap openness
independently; NTW supplies it in the selected deformation setup. A finite
converse model retains the complete response route, ordinary explanation,
established stability, and protected transfer while falsifying the source
relation, so none of those ordinary outputs manufactures provenance.

## Protected Transfer

The established stability endpoint also realizes
`Paradigm/ProtectedPredictionTransfer`. Typed source and target endpoints each
retain the selected deformation. The observable retains the system and
physical regime, while the transferred value keeps the response, integer
witness, and response unit distinct. The established topological response is
the source calculation; the selected deformation plus actual open gap is the
admissible connection; the stable-integer-response output is the protection;
and an explicit checked bridge supplies the target prediction.

This is stronger than Laughlin 1981's property-level protected transfer: here
the exact integer witness is retained. It is also narrower than arbitrary
phase stability. Neither a source response without an open gap nor an open-gap
stability label without the source response realizes the transfer. TKNN and
Niu-Thouless-Wu expose the projection only from their existing source-anchored
gap-preserving terminal results.

Its countermodels enforce that a gap does not supply the response identity,
the response identity does not supply integrality, integrality does not supply
normalization, quantization of one selected response does not quantize another,
and conditional stability does not prove actual gap preservation. A positive
countermodel has complete theory/model/world grounding while the
response-curvature calculation and technical route are false. A
twenty-component mutation audit proves directly that each of the nine index
mutations and each of the eleven relation-family mutations fails exact
selected semantics. The direct-activity audit is stronger: each mutation also
breaks the inhabited physical route itself.
Two stability-specific countermodels add the missing directions: an
established integer response plus a vacuously true conditional calculation
does not establish stability when the selected gap closes, and a connecting
open-gap setup plus a bare stability output does not replace the underlying
quantized-response result. The same models explicitly fail protected transfer
at the missing admissible-connection and missing-source-calculation clauses.

## Governed Original-Source Values

Separate framework-level source readouts now retain the original formulas
while the generic contract remains an integer-response inference. TKNN's
selected rational magnetic flux is `p/q = 3/2`, so one Landau level has three
magnetic subbands. Its source Diophantine coefficients are `r = 1`, `s = -1`,
and `t = 1`, satisfying `r = s q + t p` and `2 |s| < p`. For Landau level
`N = 1`, the Hall value is `(e^2/h)(t+N-1) = 1`, not the naive equal-subband
value `1/3`; the selected Berry integral is `2 pi` for Chern number one.
Gap protection remains conditional, and the claimed interpolation is not
recorded as an independently proved all-gap theorem.

NTW instead uses a many-body boundary-phase torus with both periods `2 pi`.
Its integrated complex curvature is `2 pi i`, and the source normalization
`1/(2 pi i)` gives integer Chern value one only after an independently retained
thermodynamic boundary-insensitivity bridge. At finite volume, fixed twist
`1/2` and alternate twist `3/2` need not equal torus average one even when
the spectral gap remains open.

The degree-three ground-space branch has three curvature contributions `1/3`,
total integer Chern number one, and Hall response `(e^2/h)/3 = 1/3`. This
genuinely fractional result is proved *not* to satisfy the generic
integer-normalized framework endpoint; interactions provide the required
degeneracy, and thermodynamic degeneracy in spherical geometry remains an
unproved possibility. Independent negative controls reject incorrect flux
splitting, Diophantine coefficients, Berry normalization, twist periods,
finite-volume averaging, ground-space degeneracy, its response denominator,
and invented spherical or interpolation proofs.
