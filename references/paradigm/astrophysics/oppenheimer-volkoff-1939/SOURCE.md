# Oppenheimer And Volkoff 1939: Original Source

J. R. Oppenheimer and G. M. Volkoff, *On Massive Neutron Cores*, Physical
Review 55 (1939), 374-381. DOI: `10.1103/PhysRev.55.374`.
The retained original journal PDF and layout text predate this audit; they
have not been replaced by a modern treatment.

- PDF: `oppenheimer-volkoff-1939-original.pdf`, eight pages, 745,620 bytes.
- PDF SHA-256: `b4b3caae340bf2a347e162230cacb06456fdd655abd4fc495a3cad1fefb403c2`.
- Text: `oppenheimer-volkoff-1939-original.txt`.
- Text SHA-256: `55f0013fb5ee3ca2efc0a3ec519759397d76a5b9eb43d6d4c2799e3255ccca8d`.

## Radial-Field Audit, 2026-08-24

Original journal pp. 374-377 were visually inspected. The relevant
equations are (3)-(10) on pp. 375-376 and the units discussion on p. 377:

```text
8 pi p   = exp(-lambda) (nu'/r + 1/r^2) - 1/r^2
8 pi rho = exp(-lambda) (lambda'/r - 1/r^2) + 1/r^2
p' = -(p+rho) nu'/2
u(r) = r (1-exp(-lambda(r)))/2
u' = 4 pi rho(p) r^2
p' = -(p+rho(p)) (4 pi p r^3+u)/(r(r-2u))
```

The coordinate is areal radius. The units are `G=c=1`. The density is
macroscopic proper energy density, not proper particle or rest-mass density.
The coordinate-volume equation for gravitational mass must not be replaced
by a proper-volume rest-mass integral.

The zero-pressure boundary and continuous exterior matching identify the
surface metric mass with the distant mass. These are separate source
conditions. The discussion of finite and singular central metric behavior
is not replaced by evaluating a totalized function at `r=0`.

Page 377's equations (11)-(19) were also visually checked. Equation (19)
prints `+8 sinh(t/2)` where (12) and (17) use the minus sign. The radial
audit retained the discrepancy for the subsequent unit audit below. The selected
zero-parameter surface is separate from the regular Fermi interior, whose
derivative denominator must be nonzero.

The new smooth local diagnostic fields are independent logical tests, not
numerical solutions or matter distributions attributed to this paper.
Existence of global solutions, numerical mass curves, and the separate
stability and stellar-evolution assessments remain explicit obligations.

## Unit And Rescaling Audit, 2026-08-24

Page 377 was visually re-read, including the unnumbered length and mass
unit formulas. The original PDF and text hashes above are unchanged.
The publisher record is <https://journals.aps.org/pr/abstract/10.1103/PhysRev.55.374>.

The original constants use Planck `h`, not hbar. With the initial length
unit unchanged, mass, action, momentum, and proper energy density convert by
`G/c^2`, `G/c^3`, `G/c^3`, and `G/c^4`, respectively. Thus
`K_g=pi*G*m^4*c/(4*h^3)` and the new length and mass units satisfy
`a>0`, `a^2=h^3/(pi^2*m^4*c*G)`, and `b=c^2*a/G`.
The positive-squared length expression is equivalent to the printed
`a=(1/pi)*(h/(m*c))^(3/2)*c/sqrt(m*G)`.

The actual map is `R=a*s`, `v(s)=u(a*s)/a`, `T(s)=t(a*s)`.
It gives `v'=u'` and `T'=a*t'` at corresponding points and normalizes
the EOS by `a^2*K_g=1/(4*pi)`. The derived parameter equation therefore
retains the minus pressure sign of (12) and (17). At a positive-density
regular interior it differs strictly from the literal plus-sign (19).
The Lean main result now exposes this obstruction instead of assuming
both formulas about independently assigned dimensionless derivatives.

The paper's statement that the particle mass fixes only the scale is
represented by the inverse-square change of `a` and `b` when only `m`
changes. Identifying whole solution profiles still requires the same
dimensionless solution; it is not a theorem of global ODE uniqueness.
The rounded numerical unit values and Table I are not recalculated here,
and this audit does not determine which sign was used in the historical
numerical integration. Affine-germ controls are local diagnostics, not
stellar solutions attributed to the authors.
