# Landau 1946 Primary Source

L. Landau, *On the Vibrations of the Electronic Plasma*, *Journal of
Physics (USSR)* **10** (1946), no. 1, 25-34. Received June 2, 1945.
English text translated by E. Lifshitz in the original journal issue.

## Archived File

- `landau-1946-original.pdf`: ten-page scan of the original *Journal of
  Physics* article, including journal header, abstract, equations, figures,
  references, and translator credit.

## Download Location

- University of Iowa plasma-physics course archive:
  `http://homepage.physics.uiowa.edu/~ghowes/teach/phys225/readings/Landau46.pdf`

The course archive links this file as Landau's 1946 paper. It is the primary
article, not a review or later textbook account. No author TeX exists.

## Operational-Transform Audit

The original scan, journal pp. 26-27, was read visually. Page 26 defines the
initial Fourier datum, the one-sided time transform (6), the positive vertical
inverse contour (7), the integration-by-parts identity, and the transformed
kinetic/Poisson equations giving (8)-(10). It also defines the reduced initial
datum by actual transverse integration. The raw time and real-axis velocity
formulas are initially used for `Re(p)>0`; analytic continuation into the left
half-plane and its deformed velocity contour are separate operations on p. 27.

The Lean reconstruction interprets the inverse improper contour through finite
symmetric truncations and a limit at positive times, with integrability and
initial data explicit. Its constant-signal endpoint and absolute-integrability
counterexamples are diagnostics of that interpretation, not results claimed
in Landau's article. Similarly, right-half-plane use is not a universal claim
that every damped signal's time transform diverges everywhere on the left.

## Selected-Mode Initial-Value Review

The unchanged original page 26 was rechecked visually on 2026-08-31. The
paragraph before equation (4) treats each spatial Fourier component
separately. Equations (6)-(9) reconstruct that component from its initial
distribution; the text after (9) states that the formulas determine the
distribution and electric field. Page 27's analytic continuation and
late-time contour deformation are separate steps.

The Lean implementation now derives uniqueness among admissible
reconstructions sharing the initial datum, equilibrium derivative, physical
constants, coordinates, and a common positive inverse contour with nonzero
dielectric denominator. Positive-time inverse limits and the separate
initial endpoint determine the distribution; integrable Poisson closure and
nonzero wave number determine the potential and field. This reconstructs
the stated source logic without assuming an independent global uniqueness
claim or proving arbitrary-data PDE well-posedness.

The added scalar signals, two-mode positive initial profiles, and zero-wave
constant-potential comparison are scope diagnostics. They are not new
solutions of Landau's full kinetic problem and are not statements printed
in the original paper. The two-mode comparison proves actual charge
integrals and spatial field/Poisson relations, rather than contrasting
unrepresented labels. No new reference artifact was added.

## Checksum

```text
cde972139304c948b7d8b85c8db7bbbce4390f65232215dfa6eb9050f7b976a0  landau-1946-original.pdf
```

## Phase Mixing and Recoverable Information (2026-09-07)

Original journal pp. 25-29 were re-read visually. Equations (2)-(5) keep the
collisionless kinetic equation and electrostatic Poisson equation distinct.
Page 27's contour argument supplies collective-field damping, while p. 29's
separate velocity-resolved argument retains the moving phase `exp(-iku t)`.
The Lean source route explicitly retains the actual marginal, asymptotic
remainder, and nonzero residue; a zero coefficient permits decay. The
neighboring nonsmooth-data assertion remains a separate unproved source input.

The independent plasma consumer is not Landau's fixed-ion solution. Its two
equal, dynamical populations of opposite charge have an actual positive
Gaussian-modulated distribution and zero field. After its number-density
contrast becomes arbitrarily small uniformly in position, an ideal imposed
velocity reversal and subsequent forward streaming recover the initial
modulation. The post-reversal distribution is `f(T, x-v*s, -v)`, and both
the kinetic equation and Poisson closure are checked. This is an external
reversal diagnostic, not a calculation attributed to Landau, autonomous
recurrence, collisional relaxation, entropy production, or the nonlinear
plasma-echo experiment. Human semantic review remains pending.
