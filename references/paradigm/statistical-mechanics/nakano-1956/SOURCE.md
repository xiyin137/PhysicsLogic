# Nakano 1956 Primary Source

Huzio Nakano, *A Method of Calculation of Electrical Conductivity*,
Progress of Theoretical Physics 15 (1956), 77-79.

- DOI: `10.1143/PTP.15.77`
- Publisher landing page:
  `https://academic.oup.com/ptp/article/15/1/77/1847245`
- Original journal-volume scan:
  `https://archive.org/details/progress-of-theoretical-physics_january-june-1956_15`

## Archived Files

- `nakano-1956.pdf`: the complete three-page original article, extracted
  without recompression from pages 77-79 of the scanned 1956 journal volume.
  The first and last scan pages also contain portions of adjacent journal
  letters because the volume used a two-column continuous layout.
- `nakano-1956-ocr.txt`: local OCR retained only for source search. The scan,
  not the OCR, fixes the authoritative wording, equations, and pagination.

## Checksums

```text
7e485192835d6cb42166ff5d5074d40cb7d2b1d03294406a188d45c7ec37966f  nakano-1956.pdf
e612aa529397209100580e83daf503f5c939a33255599789f008a8a49c444efb  nakano-1956-ocr.txt
```

No author TeX source is known to exist for this 1956 article.

## Causal Integral And Static Readout Review

Visually rechecked the original printed pp. 77-78. Equation (1) integrates
the three force components against phi_mu_nu(t-t0) from minus infinity to
t; the adjoining text introduces the pulse-field response. Equation (5)
uses the diagonal kernel integral over positive time before giving the
Boltzmann-weighted spectral expression. The new shared adapters retain
these actual integrals and their integrability requirements; no
fluctuation-dissipation coefficient from the fluid paper is imported.

For a regular kernel, an ideal pulse is a measure-valued probe rather than
a finite function value at one instant. Its linearized current has an
actual amplitude derivative. The unequal-time witness avoids attributing
an equal-time Dirac contact convention to the source. The decaying-kernel
counterexample is only a regular-channel diagnostic, not a microscopic
Hamiltonian construction or a derivation of the long-time ansatz (8).

## Common Operator Correlation Review

Reinspected all three original pages, especially the left column of p. 78.
Equation (2) uses the full imaginary-time current product, (3) normalizes
with the trace of the same Gibbs weight, and (4) is its energy representation.
The shared operator core now derives (4) from those operations and explicit
trace/interchange domains. The equal-energy coefficient is beta times the
Boltzmann weight, as a deduction from (2); it is not attributed to a separately
printed equal-energy formula. Kubo's invariant subtraction is not inserted
into Nakano's full kernel.

Equation (5) still requires its long-time and energy-delta interpretation;
the one-time decay in (8) is explicitly assumed in the adjoining text.
The new finite control has a current computed as the Heisenberg derivative
of polarization and an oscillatory canonical kernel with no ordinary DC
integral or late-time limit. A second, degenerate observable has nonzero
canonical correlation but is proved not to be such a finite polarization
current. These are diagnostic constructions, not examples in the letter or
proofs of a thermodynamic conductor. Original PDF and OCR bytes are unchanged.
