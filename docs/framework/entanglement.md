# Bipartite Entanglement

`PhysicsLogic/Framework/Entanglement.lean` is the technical framework
independently realized by Coffman-Kundu-Wootters 2000 and AMPS 2012, with
Bell 1964 as a third finite-state client. It
formalizes entanglement as a property of one prepared reduced bipartite state,
not as a synonym for correlation, subsystem naming, measurement disturbance,
Bell violation, signalling, or a tripartite sharing inequality.

## Shared Route

`BipartiteEntanglementModel` retains a description, prepared parent state,
selected joint state, two ordered subsystem roles, and a regime. Its
proposition-valued relations separately retain validity, parent preparation,
the selected reduction, separability, classical correlation, joint purity,
witness calibration, a real witness value, and first-marginal entropy.

The direct setup proposition requires:

1. a valid selected description and regime;
2. an actually prepared parent state;
3. two literally distinct subsystem roles;
4. an actual reduction of that parent to the selected joint state and pair.

`PositiveEntanglementWitnessAt` is only a positive real value. It does not
establish entanglement by itself. `SeparableWitnessUpperBoundAt` now contains
two independent obligations: the selected witness is calibrated for the
selected state and pair, and separability of that selected state would force
the witness to be nonpositive. The checked deduction combines setup, a
positive calibrated witness, and the separable-state bound to derive
`Not SeparableAt`.

`NonvacuousBipartiteEntanglementAt` is the direct physical endpoint: one
prepared reduced pair has a positive witness and is nonseparable.
`EstablishedBipartiteEntanglementAt` remains output-led, but it retains the
independent witness calibration alongside exact selected semantics and that
endpoint. It does not store a route object. Consequently, a nonseparable
positive state cannot manufacture the missing calibration, while downstream
claim transfer can reconstruct the route only after calibration is present.

## Two Witness Mechanisms

CKW use the reduced `AB` density matrix of a selected pure three-qubit state.
Their positive witness is the selected two-qubit tangle, explicitly retained
as squared concurrence. The adapter separately supplies the paper's
zero-tangle/unentangled interpretation and the conditional separable-state
zero-tangle calculation. Spin flip, ordered roots, trace-determinant
identities, convex-roof minimization, residual three-tangle, GHZ, and
single-excitation calculations remain paper-local.

AMPS use the outgoing late mode and its interior partner for an old black
hole. Their positive witness is the outgoing-mode marginal entropy obtained
from semiclassical thermality. The separable-state bound requires both the
no-drama purity of that late/interior pair and the separate pure-separable
pair entropy bridge. Old-hole purification, strong subadditivity, the
early/late/interior subsystem assignment, and the conditional firewall
contradiction remain paper-local or in the composed sharing framework.

The shared framework therefore does not identify CKW's tangle with AMPS's
entropy. It shares only the logical form:

```text
prepared reduced pair
  + positive paper-local witness
  + independently calibrated separable-state bound
  => selected state is nonseparable
```

## Finite Matrix Realization

`FiniteQuantumState` gives the general interface concrete mathematical
content. An `Operator` is a finite complex matrix. `IsDensity` requires
positive semidefiniteness and unit trace; `IsPure` additionally requires
idempotence. Both partial traces are literal sums over the discarded index.
`Separable` means that the matrix is equal to an admissible finite convex
mixture of tensor products of density matrices, with nonnegative weights
summing to one. It is not a renamed Boolean or an independent label.

The partial-transpose witness is the negative real part of an actual
quadratic form. Lean proves its upper bound for every separable mixture using
Mathlib's positivity results, then proves that the singlet and Bell-pair
projectors are nonseparable. A diagonal classical mixture is separable and
mixed, despite having the same maximally mixed marginals as those pure pairs.
`vonNeumannEntropy` uses the characteristic-polynomial roots with
multiplicity and the function `-p log p`. Its agreement with the Hermitian
eigenvalue sum, nonnegativity for density matrices, and vanishing on pure
states are checked. `pptContext` connects a positive matrix witness and an
actual parent reduction to the existing established-entanglement interface.

The original-paper clients retain different physics:

- CKW's `FiniteThreeQubit` constructs coefficient density matrices, the
  printed sigma-y spin flip, and a characteristic-polynomial obligation for
  all four squared roots. The singlet has source tangle one; the actual GHZ
  reduction has roots `1/2,1/2,0,0`, tangle zero, and a product-mixture
  decomposition. The general source contract now requires the actual matrix
  domain, and its certified pure-monogamy route exposes that obligation for
  both AB and AC.
- AMPS's `FiniteEntropy` computes all five entropies from one tripartite
  density matrix. General strong subadditivity and pure-marginal entropy
  factorization remain explicitly stated mathematical theorem hypotheses.
  Two inhabited qubit controls distinguish a pure BC pair from Page decrease.
  They are controls of the logical argument, not complete black-hole models.
- Bell's `FiniteSpinPair` computes the singlet correlation and the original
  equation-(11) isotropic product mixture. Six opposite-spin product states
  give `-a dot b/3`; the singlet gives `-a dot b`. Their one-particle density
  matrices agree. The original three-setting Bell inequality is retained.

## Structural Explanation

The framework now exposes ordinary and source-sensitive structural
explanations for that calibrated-witness route. The ordinary constraint keeps
only the selected description, prepared parent, reduced pair, ordered
subsystems, regime, and complete shared route; its phenomenon is the prepared
nonseparable pair, with no tangle or entropy stored in it.

The source-sensitive refinement adds one typed paper-local derivation and its
independent realization relation. CKW use a selected-AB spin-flip/tangle
witness token; AMPS use an old-hole thermal pure-interior-pair token. The two
tokens are deliberately different, and neither is inferred from a completed
shared endpoint. A finite countermodel completes the calibrated witness route
and ordinary explanation while its source relation is false, so ordinary
explanatory success cannot manufacture provenance.

## Paradigm Projection

Every established technical entanglement result projects to
`Paradigm/QuantumNonseparability.lean`. The paradigm receives an admissible
inhabited composite state and `Not separableAt`; it does not receive the
tangle, entropy, density-matrix, partial-trace, horizon, or qubit machinery.
Its countermodels keep classical correlation, local-description holism,
Bell violation, and controllable signalling logically separate from quantum
nonseparability.

## Composition With Sharing

`Framework/TripartiteSharingConstraint.lean` imports this framework through
`EntangledPairTripartiteSharingHandoff`. The handoff requires exact subsystem
alignment, equality between the selected positive pair witness and the
selected sharing demand, and a separate paper-local pair-to-sharing
calculation.

CKW map a certified entangled `AB` pair to the dominant demand in their tangle
monogamy route. AMPS map the certified late/interior pair to the competing
demand in their entropy route. The composition preserves the fact that the
two papers use different quantities and different physical systems; it never
turns tangle into entropy or entanglement into a generic inequality label.

The source-sensitive handoff additionally keeps three independent
paper-local derivations: the bipartite entanglement witness, the tripartite
sharing exclusion, and their actual pair-to-demand identification. CKW's
dominant `AB` handoff yields an inhabited source-sensitive composition;
AMPS's competing `BC` handoff yields a source-sensitive contradiction. A
finite model has the complete ordinary composition and both sourced child
explanations but no handoff derivation, so it cannot satisfy the stronger
composed contract.

## Source-Sensitive Boundaries

The source-valued audit distinguishes CKW's pure three-qubit
squared-concurrence route, mixed-state convex-roof route, Bell-pair,
GHZ, and single-excitation examples from AMPS's old-hole
strong-subadditivity route. It retains values for pair tangles, concurrence
squares, residual tangle, convex-roof minimum, entanglement-of-formation
counterexample, early/late/interior entropies, Page-age comparison,
postulates, measurement possibility, mining scope, and proposed firewall
alternatives.

CKW's proved pure and mixed three-qubit bounds remain distinct from its open
arbitrary-qubit conjecture, higher-dimensional spin-flip extension, and
failed entanglement-of-formation additivity analogue. AMPS's old-hole
postulate incompatibility remains conditional; young-hole purification,
Rindler extension, universal firewalls, a unique failed postulate, and a
unique resolution remain unestablished.

## Countermodels

The finite countermodels separate:

- classical correlation from entanglement;
- distinct subsystem labels from a prepared parent state;
- preparation from an actual selected reduction;
- a positive number from a calibrated entanglement witness;
- a mixed state's positive marginal entropy from pure-state entanglement;
- purity plus positive marginal entropy from the missing
  pure-separable entropy bridge;
- a genuinely nonseparable positive state from a completed witness route when
  `witnessCalibrationAt` is false;
- a completed calibrated witness route and ordinary explanation from a
  source-sensitive explanation when the selected derivation does not obtain.

The last countermodel is the important anti-collapse check for this pass:
`NonvacuousBipartiteEntanglementAt` can hold while
`SeparableWitnessUpperBoundAt`, route applicability, and the established
result all fail. A source-specific audit then separately checks CKW's
tangle, convex-roof, residual, and extension boundaries and AMPS's old-hole,
smooth-horizon, strong-subadditivity, measurement, mining, and resolution
boundaries with value-bearing readouts.

## Recorded Branch Reduction

`FiniteQuantumState.TwoBranchRecordState` is the common finite subsystem
reduction required independently by Zeh 1970, p. 73 equation (9), and
Wootters-Zurek 1982, p. 802 equation (4). It stores two complex amplitudes
and record vectors over an arbitrary finite record basis. Normalization is
an explicit `Normalized` hypothesis, not a stored proof. The composite ket,
outer-product density, actual partial trace, branch weights, overlap, and
trace-square purity are computed; positivity and unit trace are proved
under the normalization hypothesis.

`NonvacuousRecordedBranchReductionAt` retains two positive branches, the
actual pure composite state, the actual reduced density, its populations,
coherence, and overlap-dependent purity. Both papers derive it without
assuming that result. Equal records leave the reduced state pure; squared
overlap below one and two positive weights make it mixed. Mixedness does
not imply exact diagonality or select an outcome.

Zeh retains his macroscopic interpretation and dynamical estimates.
Wootters-Zurek retains the symmetric `VV/HH` embedding into the full photon
pair and the distinction between that pair and a single-photon marginal.
Those embeddings and the clone-target comparison are not erased by sharing.

The independent source-only consumer uses a three-dimensional record basis,
all three record coordinates, unequal weights, and an imaginary amplitude.
It checks overlap `8/9`, nonzero imaginary coherence `-160/507`, and reduced
purity `243449/257049`. This is constructed API validation, not a new
held-out-paper test or a construction of macroscopic open-system dynamics.

## Exclusions

The finite realization does not supply a general infinite-dimensional state
theory, prove the full convex-roof tangle mathematics, identify tangle with
entropy, or define a black-hole model, signalling protocol, or objective
interpretation of probability. General source-specific calculations remain
explicit obligations. Partial-transpose positivity is used only as a
necessary condition for separability, not as a universal equivalence.
