# Hastings-Koma 2006 Primary Source

Matthew B. Hastings and Tohru Koma,
*Spectral Gap and Exponential Decay of Correlations*,
arXiv:`math-ph/0507008v3`.

- Submitted: July 4, 2005
- Version used: v3, December 16, 2005
- Published: *Communications in Mathematical Physics* **265** (2006),
  781-804
- Journal DOI: `10.1007/s00220-006-0030-4`
- Official record: <https://arxiv.org/abs/math-ph/0507008>

## Archived Files

- `hastings-koma-2006-v3.pdf`
  - official arXiv PDF
  - SHA-256:
    `6c9f89f335e707bab8961014ee87cad129e6da50cd423b3485e4206db088224b`
- `hastings-koma-2006-v3.tex.gz`
  - official arXiv author-source payload
  - SHA-256:
    `460276f45ad0421553bc82c4b452c1d378111f056f55432557b8a5d3f2494ac6`
- `hastings-koma-2006-v3.tex`
  - exact decompression of the author-source payload
  - SHA-256:
    `3d6243c85756881484a397d5525a665ac18a88a8eda702f5e91a0edce2436f05`
- `hastings-koma-2006-v3.txt`
  - searchable layout-preserving extraction from the PDF
  - SHA-256:
    `9299f0f13eb268fe5f4fe8e96961bdaedc8c2d8acab6eeb11615bddd1c8fb298`

Version 3 is used because the authors substantially revised Appendix A,
changed the interaction assumptions, and incorporated minor corrections.
The PDF is retained for stable pagination and the TeX source for exact
equation and theorem tracing.

## Reality of Positive States (2026-09-07)

The original author TeX at `GSexpect` and `omega` defines finite expectations
as normalized ground-sector traces and normalized vector matrix elements,
then passes to selected weak-star limits. Expectations of `a* a` in these
constructions are real and nonnegative. Restricting only their real parts
does not faithfully capture this positivity.

The shared `ProjectedCorrelationFunctional.NormalizedPositiveAt` now retains
full complex positivity. The normalized-vector, finite-average, positive
restriction, and weak-limit proofs preserve the stronger condition. A readable
characterization spells out the zero imaginary part, and a checked deduction
places every yes/no projection expectation in the real interval `[0,1]`.

The independent `StatePositivity` consumer uses the commutative algebra
`Complex x Complex`. The normalized functional with weights `1/2+i` and
`1/2-i` passes the old real-part condition but fails reality on `(1,0)`;
the equal mixture supplies the positive control. This diagnostic is not a
construction or claim attributed to Hastings and Koma. Positivity alone does
not supply a ground-state realization, identify the additional bilinear ground
term, or prove existence or uniqueness of a thermodynamic limit. Human semantic
review remains pending.

## Unitary Preparation and Commutator Bounds (2026-09-07)

Appendix A of the original author TeX keeps the finite-volume evolution
`A(t) = exp(i t H) A exp(-i t H)` and unitary norm invariance explicit in
deriving the commutator bound. The library now derives an operational
consequence: preparing `U psi` instead of the same normalized `psi` changes
the expectation of the same `A(t)` by at most the commutator-norm bound with
`U`. This is a checked consequence, not a quoted formula from the paper.

The normalized vector construction retains full positivity, including reality,
after the operation. The independent two-qubit diagnostic links actual tensor
operators, Hamiltonian exponentials, prepared vectors, and expectation values.
It separates a small nonzero influence from exact exclusion and does not
replace the source-specific interaction, spectral-gap, or thermodynamic-limit
arguments. Human semantic review remains pending.
