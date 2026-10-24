# Source-Qualified Incompressible Velocity Correlations

`PhysicsLogic/Framework/IncompressibleVelocityCorrelation.lean` formalizes
the narrow physical overlap between Kolmogorov's original 1941 local
turbulence paper and Forster, Nelson, and Stephen's original 1977
infrared randomly stirred-fluid paper. Both sources constrain a nonzero
velocity-correlation tensor through incompressibility, but their
representations, derivations, and physical regimes remain different.

The proof-free context selects a fluid system, correlation, direction, regime,
and a representation-specific numerical realization. Radial realizations
contain a radius and longitudinal/transverse profiles; Fourier realizations
contain a finite-dimensional wave vector and matrix. The branch, squared
magnitude, tensor entries, and transverse residual are computed, not independently
assigned callbacks. Its nonvacuous result requires

```text
valid selected fluid regime,
actual incompressibility,
an admissible direction with squared magnitude > 0,
at least one nonzero velocity-correlation component,
positive semidefinite covariance,
actual radial differentiability when the radial branch is selected,
the source-specific representation branch,
zero transverse residual in every tensor component,
an independently supplied original source derivation.
```

No turbulence exponent, universality class, forcing spectrum, renormalization
flow, or claim about the full turbulent fluid is included in this common
contract.

## Kolmogorov 1941

The Russian original, p. 479, equation (12), and the authorized English
translation, p. 735, retain the literal local radial identity

```text
r B_LL'(r) = 2 (B_NN(r) - B_LL(r)).
```

Here `B_LL` and `B_NN` are the longitudinal and transverse local velocity
increment moments. The Lean paper route separately requires local isotropy,
an incompressible viscous turbulent fluid, a positive admissible local
separation, a nonzero selected longitudinal moment, and the actual radial
differential calculation. It proves the common vanishing residual directly
from that equation.

The radial operator is three-dimensional: its matrix along the first axis is
`diag(B_LL, B_NN, B_NN)`. The paper adapter proves that every entry equals the
actual retained ensemble's second-moment integral under the original isotropic
tensor calculation. It also supplies actual profile differentiability and
nonnegativity of the squared-increment integrals.

The computed-profile control uses `B_LL(r)=r^2`, `B_NN(r)=2r^2` at `r=2`:
the moments are 4 and 8, the actual derivative is 4, and both sides of (12)
equal 8. This is an operator-level control, not a constructed turbulent flow.
The separate scalar source-readout fixture with values 3, 4, and 1 remains an
algebraic formula/qualifier mutation test, not a supplied derivative API.
The original paper's regime stays local and high-Reynolds. Whole-flow isotropy, a proved cascade, and a
two-thirds inertial exponent inferred from incompressibility alone are all
explicitly rejected. The paper's separate similarity hypothesis and
dimensional calculation remain necessary for the two-thirds law.

The paper-local regime audit now computes `R=L U/nu`, bounds actual spatial
and temporal extents, and requires positive boundary and local-regularity
buffers. Its physical inertial asymptotics use an explicit family with
`R_n -> infinity`, `r_n/lambda_n -> infinity`, and `r_n/L_n -> 0`.
Equation (20) is local, and the positive-coefficient physical limit is derived
from its normalization and the dimensionless asymptotic. The `4/3` ratio also
requires an actual differentiated-asymptotic calculation; value convergence
is not silently differentiated. These extra similarity and limit premises
remain paper-local, not part of the shared incompressibility operator.

The subsequent similarity audit binds complete finite-point distributions to
actual rescaled random fields. Equality of normalized physical parameters now
derives joint-law agreement, and a supported universal-law construction proves
representative independence and marginal consistency. The second hypothesis
checks every offset and every distinct pairwise separation in both local
views. Six actual-field or geometric controls separate covariance, marginal,
unit-change, and domain claims. These are still K41-local semantics: the shared
radial/Fourier operator does not assume the similarity laws or their physical
asymptotic interpretation.

The conditional-version audit also remains paper-local. The actual joint
measure determines each finite-point kernel almost everywhere; a positive
velocity atom, or support plus weak continuity of both versions, upgrades
comparison at a selected value. Positive measurable finite velocity cells have
normalized version-independent laws computed from the actual joint measure.
Their physical admissibility keeps the actual moving points inside the local
region almost surely under the restricted velocity law. These results neither
replace the source's pointwise homogeneity definition nor supply a cell-to-point
error bound. Seven actual-field controls and a countable-probe theorem protect
the scope, including the failure of simultaneous uncountable agreement.
No such version-selection premise has been inserted into the shared radial or
Fourier correlation contract.

## Forster, Nelson, and Stephen 1977

Physical Review A p. 736, equation (3.5), retains the literal Fourier
solenoidal projector

```text
P_ij(k) = delta_ij - k_i k_j / |k|^2,
C_ij(k) = A P_ij(k),
k_i C_ij(k) = 0,
|k|^2 > 0,
A > 0.
```

Lean derives the transverse-correlation equation algebraically from the
printed projector instead of accepting a named transverse-momentum label.
It also proves that a positive-amplitude three-dimensional projector has a
nonzero correlation component by deriving `tr P = 2`.
It now also derives positive semidefiniteness: the probe quadratic form is a
positive factor times a sum of squared antisymmetric wave/probe components.
The shared Fourier operator sums over any finite natural dimension. The
existing original-paper adapter remains an explicitly three-dimensional
realization; this does not generalize its separate RG calculations by itself.

The source-valued witness has `k = (3, 4, 0)`, `|k|^2 = 25`,
`P_11 = 16/25`, `P_12 = -12/25`, `P_22 = 9/25`, amplitude `A = 25`, and
correlation components `C_11 = 16`, `C_12 = -12`, `C_22 = 9`. Its first
transverse contraction is exactly `3 * 16 + 4 * (-12) = 0`.

This source is expressly restricted to long-distance, long-time infrared
randomly forced hydrodynamics; it does not control fully developed
high-Reynolds ultraviolet turbulence. Its shell RG, model-A/B/C distinctions,
forcing classes, fixed points, and all-orders Ward-identity claims remain
paper-local or in the independent `CoarseGrainedScaling.lean` framework.

## Physically Distinguishing Countermodels

The shared and source-valued Lean countermodels separately reject a zero
direction, an identically zero correlation tensor, exchange of the radial
and Fourier representation branches, a missing independent source
calculation, an incorrect radial derivative, invented whole-flow isotropy,
a proved cascade, an inertial exponent inferred from incompressibility
alone, the wrong Fourier projector cross-term sign, an incorrect
wave-number denominator, a longitudinal velocity correlation, a false
high-Reynolds interpretation of the infrared calculation, ultraviolet
turbulence control, and universality across arbitrary forcing models.

Computed-operator controls additionally distinguish a positive but longitudinal
covariance, a transverse nonzero matrix with negative variance, smooth positive
profiles with the wrong radial relation, and a positive cusp profile whose
totalized derivative is zero despite nondifferentiability. In the last case,
vanishing numerical residual is explicitly proved and still does not satisfy
the contract.

The source-only external consumer independently constructs a normalized
two-point velocity ensemble in two dimensions, computes its covariance, and
uses the public contraction and covariance APIs. It also checks a separate
radial profile at radius 3. It imports no paper modules or production controls.

In particular, the two papers earn a shared incompressible velocity
correlation constraint; they do not earn a shared inertial cascade,
turbulence exponent, renormalization-group derivation, or Reynolds-number
regime.
