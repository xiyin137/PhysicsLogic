# Oreg-Refael-von Oppen Quantum-Wire Primary Source

Yuval Oreg, Gil Refael, and Felix von Oppen, *Helical Liquids and Majorana
Bound States in Quantum Wires*, arXiv:1003.1145v1, submitted March 5, 2010;
published in *Physical Review Letters* 105, 177002 (2010).

## Archived Files

- `oreg-refael-von-oppen-2010-v1.pdf`: original five-page arXiv v1 manuscript.
- `oreg-refael-von-oppen-2010-v1-source.tar.gz`: original arXiv v1
  author-source archive.
- `source-v1/HLW6.tex`: extracted author TeX.
- `source-v1/HLW6.bbl`, `source-v1/docs.sty`, and the EPS files: original
  bibliography, style file, and figures.

## Source Location

- Abstract and version record:
  `https://arxiv.org/abs/1003.1145v1`
- PDF:
  `https://arxiv.org/pdf/1003.1145v1`
- Author source:
  `https://arxiv.org/e-print/1003.1145v1`

## Checksums

```text
0980736c9be9ecbfa99d9c0c5d973cc51d8bbec28caf7ecbf5d02adcd92b352d  oreg-refael-von-oppen-2010-v1.pdf
c32ff806931e6b838b37fd4fd5c5717dc261df965e1e00b9383bf912830a7c85  oreg-refael-von-oppen-2010-v1-source.tar.gz
7b1f128b9c2122c428311799d7dcdafe7dde90ed78a7c5c6436208f116cb9553  source-v1/HLW6.tex
```

The author TeX is the semantic parsing source. The PDF is retained for stable
rendering and page reference. Later reviews and later topological
classifications are not substituted for the original paper's argument.

## Operator Review, 2026-08-22

The original v1 author TeX was reread in full, and rendered PDF page 3 was
visually checked. Equation (6) gives conjugate electron/hole coefficients
`(1/2, -i/2)` for the first linear crossing. The actual finite operator is
self-adjoint and squares to `I/2` on canonical wavepacket orbitals.
This is not a normalization claim for an unsmeared point field or its
spatial envelope.

Immediately after equation (6), both archived source and PDF print
`-i (eta1 + eta2)/sqrt(2)` for the second crossing. The same eta
definitions give `L = -i Q_plus` with
`Q_plus = (a_up + i a_down - i a_down_dag + a_up_dag)/2`.
Literal adjunction gives `L_dag = -L`; multiplying by `i` supplies
the self-adjoint representative. Lean records this nonzero-operator
phase-convention discrepancy instead of silently changing the source.
It does not deny existence of the zero sector or rederive interface
localization. All archived primary artifacts are unchanged.
