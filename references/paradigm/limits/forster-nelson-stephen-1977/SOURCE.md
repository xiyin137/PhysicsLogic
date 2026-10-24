# Forster-Nelson-Stephen 1977 Primary Source

Dieter Forster, David R. Nelson, and Michael J. Stephen,
*Large-Distance and Long-Time Properties of a Randomly Stirred Fluid*,
Physical Review A 16 (1977), 732-749.

## Archived File

- `forster-nelson-stephen-1977.pdf`: the original eighteen-page journal
  article.

## Download Location

- APS archival full text:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysRevA.16.732/fulltext`
- DOI: `10.1103/PhysRevA.16.732`

## Checksum

```text
2d733e032e9b3688b76ff4de1d4a2625834f0bfda21b8c1734340371262369ec  forster-nelson-stephen-1977.pdf
```

The abstract, introduction, and sections II-III anchor the shared
hydrodynamic logic: the claim concerns the joint large-distance,
long-time sector; conserved slow variables and the forcing model determine
the effective description; and universality is scoped to classes of models
with the same infrared behavior rather than to arbitrary microscopic
descriptions.

## Projection and Generated-Coupling Review

Original Section III A, pp. 736-737, distinguishes shell elimination and
force averaging from subsequent space, time, velocity, and force rescaling.
Higher velocity and gradient couplings are generated; their neglect has
explicit irrelevance and approximation qualifications, including Model A
above two dimensions and first order in `2-d` below two dimensions. The
homogeneity relation is infrared-scoped, while amplitudes can depend on
short-distance data. The new regulated probability-law projection client
does not identify point-mode readouts with the source's distribution-valued
spectrum or infer a closed stochastic equation from exact projection.

## Iteration and Time-Rescaling Review

Rechecked the original printed p. 738 visually. Equations (3.24), (3.26),
and (3.30) give `alpha'=z`, `lambdaBar'=epsilon*lambdaBar/2-A_d*lambdaBar^3`,
and the fixed-viscosity choice `z=2-A_d*lambdaBar^2`. At `d=2`, the
normalized coordinate `r=A_d*lambdaBar^2` has `r'=-2*r^2`.
The Lean refinement checks the explicit one-loop solution and its
state-dependent composition. Resetting the initial coupling in the second
time exponent is not a valid iteration.

Equation (3.9) retains prefactor `exp(alpha)`, not a guessed point-law
Jacobian. Its two-step use requires the same correlation family, the updated
coupling, and admissible transformed arguments. The Gaussian test uses the
linear propagator (3.3) and quadratic noise normalization (3.13). It is kept
separate from the nonzero one-loop flow; neither is advertised as a complete
interacting-fluid realization or a bound on generated couplings.

## Renormalized-Response Review

Rechecked original printed pp. 738-739 visually. Equation (3.37) uses the
real part of a complex response and a factor 2; (3.38) gives the viscosity
scaling relation. The new scalar coefficient retains both real and imaginary
viscosity components. Inverting equal real spectra is not the same as
inverting equal complex responses. The retarded/advanced control distinguishes
these, and explicitly locates the advanced denominator's upper-half-plane
pole. Literal k=0 substitution removes viscosity from the denominator, so
the source's use of nu_R(0,omega) requires information from nonzero k.

At d=2, p. 738 gives A_2=1/(16*pi) with Lambda=1. The new zero-frequency ansatz is motivated
by the d=2 limit of (3.42), retaining the constant term under the square root.
It is algebraically coupled to the previously checked one-loop running state.
The Lean comparison is restricted to omega=0 and 0<k<exp(-l); it does not
identify this ansatz with a complete interacting-fluid response or supply a
uniform remainder bound. The asymptotic formulas (3.43) and (3.44) refer to
different limits and are not equated.

The literal printed (3.33)-(3.34) have a different apparent factor-2
normalization from (3.37) under a common constant chi and viscosity. This
refinement follows the explicitly represented (3.37) and (3.13), does not
rewrite (3.33)-(3.34), and does not attribute a cause for that discrepancy.
Causal reconstruction from sufficiently broad frequency data and the
nonzero-k continuation remain explicit future work.

## Force-Derivative And Causal-Response Review

Visually rechecked original p. 738, equations (3.14)-(3.16) and (3.19),
p. 744, Section IV A and equation (4.3), and p. 747, Appendix B, (B2).
The field map has weight zeta, while the force map has weight
exp(-alpha)*zeta. Thus the derivative with respect to the original force
amplitude has weight exp(alpha), after the inverse force map is used.
The Lean Gaussian d=2 shell has exp(l)=2, exp(alpha)=4, and zeta=8.

The source defines response as the averaged variation of velocity with
respect to forcing. The new regular bare kernel yields the printed retarded
denominator by actual positive-time Fourier integration. For interacting
families the local force-derivative and shell-reexpression relations remain
explicit physical inputs. Model-A (B2) uses D0/nu0 and the sum of response
and its conjugate; it is not imported as a universal quantum FDT.
Different noise amplitudes can have the same bare causal response.

## Self-Consistent Viscosity Review

Visually rechecked p. 744, (4.11)-(4.12), including the cutoff boundary.
The differential formula prints a higher-order term O(1/nu_R^3). The
refinement retains a remainder function and does not silently set it to
zero, insert an extra wave-number factor into that order term, or infer a
uniform numerical estimate. The positive leading-log solution is proved
for the explicitly truncated boundary problem. A separate supplied uniform
bound on 2*nu*r gives a conditional accumulated squared-viscosity error.
Neither the bare causal calculation nor this zero-frequency truncation
constructs the full interacting response or its zero-wave-number limit.

## Elimination and Model-Closure Inspection

Reread and visually checked pp. 736-737 on 2026-09-06. Section III A separates
elimination and force averaging from subsequent rescaling. It explicitly
allows generated higher-velocity and higher-gradient couplings; neglect is
qualified by model, dimension, and approximation order. The infrared
homogeneity relation does not fix short-distance-dependent amplitudes.

The new coarse-graining inspection uses finite Ising models to test these
logical distinctions, not to realize the stochastic fluid. Exact pushforward
composition neither guarantees closure in a chosen energy family nor makes
coarse graining invertible. Reexpressed observables and admissible intermediate
domains remain explicit. The chain's algebraic bond identities are separated
from the bounds that make its transition weights nonnegative probabilities.
These diagnostics do not provide irrelevance estimates or fluid truncation
errors, and are not additional results attributed to the original authors.
