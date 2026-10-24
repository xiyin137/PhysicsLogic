# Onsager 1931 Primary Source

Lars Onsager,
*Reciprocal Relations in Irreversible Processes. I.*,
Physical Review 37 (1931), 405-426.

## Archived Files

- `onsager-reciprocal-relations-i-1931.pdf`: the complete original
  Physical Review article supplied by the American Physical Society.
- `crossref-metadata.json`: publisher-deposited metadata for DOI
  `10.1103/PhysRev.37.405`.

## Download Locations

- APS article: `https://doi.org/10.1103/PhysRev.37.405`
- APS full text:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysRev.37.405/fulltext`
- Crossref metadata:
  `https://api.crossref.org/works/10.1103/PhysRev.37.405`

## Checksums

```text
976a9b1bf8d7b6ce4bd4bf36f15158b390598014a0bc173f1c8719dfe852612f  onsager-reciprocal-relations-i-1931.pdf
4a757f0c5e13fa5078670d57c2a4d07af5ce26a3ecf50564ee1dba3438c403b7  crossref-metadata.json
```

No author TeX source exists for this 1931 article. The APS-hosted PDF is the
primary source and fixes the original pagination.

## Dissipation And Variation Source Review

Re-read and visually checked journal pp. 420-425, sections 5-6, on 2026-08-27.
Equations (5.1)-(5.5) keep the inverse resistance tensor, its reciprocity,
and the temperature factor: `2*phi(J) = J^T R J / T`. Equations (5.7)-(5.9)
define boundary entropy exchange and system entropy change; their sum is
linear in the varied flow at fixed temperature. Equation (5.10) identifies
that sum with twice the dissipation at the constitutive physical flow.
The p. 422 warning explicitly excludes treating this as an identity in all
varied flows before applying (5.11).

The positive-definite dissipation input used for uniqueness is retained
separately from nonnegative entropy production. The latter alone does not
exclude undamped directions. The isolated specialization (5.12)-(5.13)
restricts all admissible trial normal fluxes, not just the selected solution.

For stationary flow, (6.3) is an additional power constraint on compared
trials. The obstacle comparison (6.4)-(6.5) freezes the same dissipation
functional, including its temperature dependence. The least-dissipation
comparison (6.6) prescribes the whole normal-flux profile (6.7). The integral
compatibility condition on p. 424 is unnumbered; it is not equation (6.7).

The Lean refinement derives actual functional extrema and inequalities.
Regularity, integrability, continuum integral representations, and Green's
identity remain explicit mathematical/physical inputs. Finite-matrix controls
test necessity of assumptions; they are not fitted crystals or a complete
continuum realization of the original model.

## Fixed-Temperature Semantic Review

Re-read original journal pp. 420-425 and visually checked pp. 420 and 422 on
2026-09-06. Equation (5.1) identifies `X = R J = -grad(T)/T`; the inverse
matrix `L` therefore multiplies this normalized force, not an unnormalized
temperature gradient. Equation (5.9) instead pairs heat flux with
`grad(1/T) = -grad(T)/T^2`. The existing readout's temperature weights agree
with these conventions. Two new Lean characterizations make their relation
explicit under positive temperature and actual differentiability; no
conductivity or resistance definition has been changed.

The sixteen-statement review links these physical conventions and the
inverse-matrix reciprocity step to the bilinear variation gap, the distinction
between nonnegative and strictly positive dissipation, the off-solution failure
of (5.10), and the different
trial restrictions in (5.12), (6.3), and (6.7). It exposes the existing
spatial integral and Green-identity inputs rather than treating abstract
linear and quadratic functionals as self-interpreting physical quantities.
It does not derive microscopic reversibility or promote the selected
variational result to a universal entropy-maximization principle.
