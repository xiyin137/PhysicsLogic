# Calderbank-Shor 1995/1996 Primary Source

- A. R. Calderbank and Peter W. Shor, *Good Quantum Error-Correcting
  Codes Exist*, Physical Review A 54 (1996), 1098-1105.
- DOI: `10.1103/PhysRevA.54.1098`
- arXiv: `quant-ph/9512032v2`
- Original submission date in the author TeX: September 12, 1995.
- Revised author version posted: April 16, 1996.

The archive was downloaded directly from arXiv. It contains the complete
author TeX bundle and the stable arXiv PDF:

- `https://arxiv.org/abs/quant-ph/9512032v2`
- `https://arxiv.org/pdf/quant-ph/9512032v2`
- `https://arxiv.org/e-print/quant-ph/9512032v2`

Files:

- `calderbank-shor-1995.pdf`: complete 24-page arXiv PDF.
- `calderbank-shor-1995-source.tar.gz`: original author source bundle.
- `source/cs-ecc.tex`: primary author TeX.
- `source/cs-plot.ps`: source figure.
- `calderbank-shor-1995.txt`: local layout-preserving PDF extraction used
  for search and source-map preparation.

SHA-256:

```text
9b7572a561522b9937ce281e64da960af3d83a35f1053318744dcfc4ef4fa7f4  calderbank-shor-1995.pdf
4efba3aa37c4f6ca304108c7c7e600bdd2b223f2199496ecf7379c5990f3254b  calderbank-shor-1995-source.tar.gz
a9bf9d1ab65802bc6fa616e3a9dd6c2d4373b7437cf8be2e7decf9278b06bfa4  source/cs-ecc.tex
2ee45b9eb7e282d931d0bec39bc7bc184e948bf53568eb6fd18d32f049661e9b  calderbank-shor-1995.txt
```

## Reference-System Corollary

The author TeX, section IV, lines 579-703, was reread for the common residual
ancilla/environment factor. The last displayed decoding expression retains
the same factor for every logical codeword. Extending the coefficients to
an untouched reference is therefore a Lean-derived corollary of the exact
source calculation. Section VI separately discusses transmission fidelity
and entanglement-capacity bounds; those approximate channel claims are not
inferred from the exact supported-noise corollary.

The local marginal and partial-transpose diagnostics are formalization tests,
not calculations attributed to the original paper. Auxiliary environment
factorization does not erase entanglement within the retained reference and
encoded system.
