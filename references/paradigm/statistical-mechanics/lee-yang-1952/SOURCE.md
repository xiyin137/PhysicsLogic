# Lee-Yang 1952 Primary Sources

C. N. Yang and T. D. Lee, *Statistical Theory of Equations of State and Phase
Transitions. I. Theory of Condensation*, Physical Review 87 (1952), 404-409,
and T. D. Lee and C. N. Yang, *Statistical Theory of Equations of State and
Phase Transitions. II. Lattice Gas and Ising Model*, Physical Review 87
(1952), 410-419.

## Archived Files

- `lee-yang-1952-part-i.pdf`
- `lee-yang-1952-part-ii.pdf`

## Download Locations

- Part I:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysRev.87.404/fulltext`
- Part II:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysRev.87.410/fulltext`

## Checksums

```text
98aca57a17402a6cc58dbad1efa73564788cb65af78b41996227f0b3b15a7777  lee-yang-1952-part-i.pdf
d78f63e80c8cc20f1c4b1eec38e061c13014c54c833025aacd8b8c7025e781f9  lee-yang-1952-part-ii.pdf
```

These are the original paired journal articles. No author TeX source is known
to be available.

## One-Dimensional Root Review

The square-lattice applicability review on 2026-09-04 reread original journal
pp. 412 and 414 and visually inspected p. 412. Section III selects a square
lattice and the interaction of equation (9); footnote 4 identifies the four
neighbors in the homogeneous fugacity scale. The formalization now retains
coordinate bijections, actual nearest-neighbor bond incidence, common
temperature and uniform interaction, and growth of both coordinate lengths.
Free and periodic finite representatives are a reconstruction of this
thermodynamic domain, not a finite boundary convention attributed to the
authors or a proof of boundary independence.

Footnote 10 on p. 414 separately uses density convergence away from the unit
circle from Part I. The spin-gas dictionary identifies this with convergence
of the selected microscopic magnetization at nonzero field. Geometry no
longer contains that calculation implicitly, and the exact square-lattice
input explicitly requires the geometric domain, matched convergence and
subcritical regime. It remains an imported calculation, not a local proof
of the exact solution.

The added diagonal, fixed-width strip and unmatched-readout examples are
synthetic logical diagnostics. The independent growing-cylinder client does
not assert thermodynamic convergence or an exact spontaneous amplitude.
The original p. 416 was also reread to correct four residual step anchors
for the one-dimensional specialization, root formula and no-transition
deduction; their claim anchors already cited that page.

The spin-reversal review on 2026-09-03 read pp. 411-415 and visually checked
the unchanged original p. 413. The text after equation (21) uses even free
energy and odd magnetization under field reversal; footnote 8 explains the
constant density diameter through occupied/vacant complementation. Equation
(21) is `y*y'=x^8` for the square lattice, or `sigma^2` in the common-scale
notation. The formalization now derives these finite ensemble symmetries,
transports them through the specified nontrivial thermodynamic limit, and
uses them to infer the negative-field limit from the positive-field input.
The full finite ensemble has zero magnetization at zero field; this does not
identify a spontaneous broken-symmetry phase or fix every individual state.
The mixed-bond client and bounded response counterprofiles are independent
diagnostics, not additional solutions attributed to the authors.

The coexistence review on 2026-09-03 reread pp. 415-417 and visually checked
the original p. 415 equations (29)-(38) and p. 417 equation (47). The angular
integral has denominator `z^2-2z*cos(theta)+1`, the half-circle density has
integral `1/2`, and equation (38) is `I=2*pi*g(0)`. Positive field approaches
unit activity from inside, not outside. The density jump is the spontaneous
amplitude, half the full magnetization jump. The reconstruction keeps the
thermodynamic limit before the one-sided field limits.
Equation (23) on p. 414 also fixes the actual normalized activity. The
designated unit point is calibrated to complex value one and the same
Boltzmann field readout; its zero field is derived at positive temperature.
Positivity or the point's name alone does not supply this calibration.

There is an internal normalization discrepancy: the prose following (49)
on p. 417 instead describes the magnetizations as `g(theta)/(2*pi)`. The
formalization follows equations (29), (37) and (38), explicitly retaining
the discrepancy in its source notes and a numerical countermodel. The
singular-integral boundary calculation and square-lattice exact result are
not proved locally. The diagnostic piecewise magnetization profiles are
not attributed to the original authors as exact finite-field solutions.

The coupling-domain review on 2026-09-03 reread Part II, journal pp. 417-419,
including the Appendix II real-factor theorem, together with the physical
condition (27) on p. 414. The physical unlike-spin cost is nonnegative, not
necessarily strictly positive. Its positive-temperature Boltzmann factor
is in `(0,1]`; the mathematical appendix allows the wider real domain
`[-1,1]`. The local Lean derivation identifies the microscopic weights with
the product over unlike-spin bonds before using that mathematical input.
The independent two-spin calculation and thermal/sign countermodels are
diagnostics of the formalization, not new results attributed to the paper.

The microscopic polynomial review on 2026-09-03 additionally reread Part I,
journal p. 405, and Part II, journal p. 414, from the original archived scans.
Part I equation (4) uses labelled integrals divided by `n!`; Part II
equations (23)-(26) use the normalized field activity and contributions from
zero-field spin configurations. Lean now derives their relation for constant
incident bond energy and keeps the general normalized construction separate
from that homogeneous raw-fugacity specialization. The repulsive two-site
gas with an off-circle root is an independent diagnostic of the theorem's
ferromagnetic scope, not an additional result attributed to the authors.

The microscopic dictionary review on 2026-09-03 reread original journal
p. 411, equations (1)-(12), using the unchanged archived PDF and the earlier
visual inspection. The spin-up/empty convention, unlike-bond energy,
attractive gas pair energy `-2epsilon`, partition factor `exp(-NH/kT)`,
pressure offset and density/magnetization relation are reconstructed in Lean.
Arbitrary bonds give site-dependent chemical energy unless the incident
coupling sum is constant. The four-site ring and open-chain checks are
independent diagnostics, not additional results attributed to the authors.
Existence of limits and the interpretation of nonanalyticity as a physical
transition remain explicit inputs to the paper route.

The subsequent coordinate review inspected original journal p. 411 visually
and rechecked p. 414: equation (11) has `y=exp((-2H-6epsilon)/(kT))` in the
simple cubic example, while (23)-(24) use normalized `z=exp(-2H/(kT))` and
`y=sigma*z`. The unit circle belongs to `z`; the possible physical transition
is at raw fugacity `sigma`, not generally one. The formalization now keeps
those quantities separate and its periodic-chain parameters use coordination
two rather than the cubic value six. The finite-polynomial tests are
independent diagnostics of this coordinate change, not additional exact
solutions attributed to the authors.

The unchanged original Part II scan, journal p. 416, was inspected visually
on 2026-09-03. Section V.E quotes the closed-chain root formula (43), with
`x = exp(-epsilon/kT)`, the finite index range, and the limiting conjugate
arc endpoints (44). The positive-`x` qualification is essential to exclusion
of root closure on the positive real axis. The matrix-method calculation is
quoted from Kramers and Wannier, not rederived in this article.

The Lean route now imports equation (43), derives its volume-uniform metric
gap, and uses actual complex neighborhoods before excluding accumulation.
Its fixed-interaction temperature-family counterexample and independently
computed three-spin root test the scope of that inference; they are not
additional statements attributed to the source. Earlier source-map anchors
placing this example on p. 417 have been corrected to p. 416.
