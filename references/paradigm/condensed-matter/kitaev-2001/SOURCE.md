# Kitaev Majorana-Wire Primary Source

Alexei Kitaev, *Unpaired Majorana Fermions in Quantum Wires*,
arXiv:cond-mat/0010440v1, submitted October 27, 2000; published in
*Physics-Uspekhi* 44 (2001).

## Archived Files

- `kitaev-2001-v1.pdf`: original 16-page arXiv v1 manuscript.
- `kitaev-2001-v1-source.tar.gz`: original arXiv v1 author-source archive.
- `source-v1/majorana.tex`: extracted author TeX.
- `source-v1/junction.eps` and `source-v1/spectrum.eps`: original figures.

## Source Location

- Abstract and version record:
  `https://arxiv.org/abs/cond-mat/0010440`
- PDF:
  `https://arxiv.org/pdf/cond-mat/0010440v1`
- Author source:
  `https://arxiv.org/e-print/cond-mat/0010440v1`

## Checksums

```text
a3faa52b61d7dc83ca2a34a4c04b4be2d7fc64f04afebffcf2a345e8f8bb05c8  kitaev-2001-v1.pdf
02cbcd3451edd1bf885881b7577500018fd90aee03daa838c4d5ecbe6d118781  kitaev-2001-v1-source.tar.gz
a697a00b0e6dc80b2437a9e275d6cd504d5c0e60b16edf01ee21d9583975f1d6  source-v1/majorana.tex
e0e084ab5912a46f816e4bb976789054aef077b3244ab6f6ba44d37a95f623c4  source-v1/junction.eps
7e5f960afa0d314799acd3bf51133c88f749822af0f14af86db845f87b684968  source-v1/spectrum.eps
```

The author TeX is the semantic parsing source. The PDF is retained for a
stable rendering and page reference. Later reviews and modern topological
classifications are not substituted for the original paper's argument.

## Operator Review, 2026-08-22

The original v1 author TeX was reread in full for the finite operator
refinement. Equations (1)-(3) fix the canonical Majorana normalization and
fermion parity. The solvable chain's onsite and inter-site couplings and the
finite-end Hamiltonian keep exact uncoupled zero modes separate from
exponentially small finite-size coupling. The effective occupation parity
is not silently substituted for the full wire parity with its bulk factor.

The Lean refinement derives actual pair adjoints, anticommutators, parity
blocks, and the number-operator Hamiltonian. Boundary localization, the
bulk criterion, the exponential law, and validity of the effective sector
retain separate physical inputs. A two-site independent consumer tests these
operator distinctions without claiming the long-chain limit.
The archived TeX, PDF, source archive, and figures are unchanged.
