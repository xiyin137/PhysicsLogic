# Nachtergaele-Sims 2006 Primary Source

## Work

Bruno Nachtergaele and Robert Sims,
*Lieb-Robinson Bounds and the Exponential Clustering Theorem*.

- arXiv: <https://arxiv.org/abs/math-ph/0506030>
- version 3 submitted September 2, 2005
- *Communications in Mathematical Physics* **265** (2006), 119-130
- DOI: <https://doi.org/10.1007/s00220-006-1556-1>

Version 2 corrected the proof of Theorem 2. Version 3 is the authors'
corrected final arXiv paper and includes an improved bound and proof.

## Archived Files

- `nachtergaele-sims-2006-v3.pdf`
- `nachtergaele-sims-2006-v3.tex.gz`
- `nachtergaele-sims-2006-v3.tex`
- `nachtergaele-sims-2006-v3.txt`

The PDF and compressed TeX were downloaded from the official arXiv record.
The arXiv source endpoint contains a single gzip-compressed author TeX file,
not a tar archive. The `.tex` file is its local decompression. The text file
was produced locally from the PDF and is retained only as a search aid.
Source anchors use the stable PDF pages and author-TeX line numbers.

## Integrity

SHA-256:

- PDF:
  `c6af8d70ba5081a5d5bf000881d47fca6bfd19eb9a9bc74ff40939e48079c498`
- compressed author TeX:
  `d931dabf0c92b896c74905916a1e6bd7c08d5c9300c62564839bed31a92edbf0`
- decompressed author TeX:
  `51a538b9f75ffa8c448642ba4c573a86cfd1012f5efef77dad59633f7cb2e6cb`
- extracted text:
  `e4010b00732240e8e74b0c1a5a81ced58d806405db39b9c289ef64ae5c30843f`

Validation:

- PDF version 1.4
- 12 pages
- 175,375 bytes
- unencrypted

## Operational Readout Consequence (2026-09-07)

The original author TeX at `CAB`, `CB`, `explicit_lr`, and `beast` gives
operator-norm commutator estimates, including the time-zero local-commutativity
input. The shared operational consequence is now checked explicitly:
`U* A(t) U - A(t) = U* [A(t),U]`. Unitary multiplication preserves its norm,
and a contracting linear readout controls the expectation difference. A
normalized vector supplies the contraction bound, and unitary preparation
preserves normalization and full positive expectations.

The independent `UnitaryInfluence` consumer uses `H = |11><11|`, initial
`|0,+>`, a first-site bit flip, and a second-site Y readout. Its two expectations
are zero and `-sin(t)` under the same Hamiltonian. Continuity of the actual
commutator norm produces arbitrarily small but nonzero early-time effects.
This is a finite operational diagnostic, not an example in the source, a
derivation of its infinite-volume interaction estimates, or relativistic
spacelike signalling. The site separation is one and time uses inverse
interaction-energy units. Human semantic review remains pending.
