# Kosterlitz-Thouless 1973 Primary Source

J. M. Kosterlitz and D. J. Thouless, *Ordering, metastability and phase
transitions in two-dimensional systems*, *Journal of Physics C: Solid State
Physics* **6** (1973), 1181-1203.

- DOI: `10.1088/0022-3719/6/7/010`
- Archival full text used for this formalization:
  `https://www.physics.uci.edu/~taborek/publications/other/jcv6i7p1181.pdf`
- Local archival copy: `kosterlitz-thouless-1973-original.pdf`
- SHA-256:
  `2f3af7b6f717f4bd278e6fe1494e874015a89569638bc4eefd4181715f0f1770`
- Size: 1,287,938 bytes; 23 pages.

The local file is the original journal article with stable pagination. No
author TeX source is known. Source anchors in the Lean source map refer to
the original journal pages and equations, in particular the finite-core,
dilute-pair, iterated-dielectric calculation and its equation (19).

## Screening Recheck

Original scanned pp. 1186-1187 and 1200-1202 were visually rechecked on
2026-09-03; p. 1189's explanation of failure was also read. Equation (19)
uses physical radius `r0 exp(x)` and is distinct from equation (21), obtained
by freezing the coefficient and reciprocal coordinate/value rescaling.
The negative runaway is the approximate continuation interpreted as failure,
not an exact positive-dielectric response. The formalization retains an
explicit continuation domain rather than adding an unsupported global
solution requirement. The original PDF and its hash are unchanged.
