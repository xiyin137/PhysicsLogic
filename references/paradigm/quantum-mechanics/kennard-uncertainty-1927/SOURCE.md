# Kennard 1927 Primary Source

E. H. Kennard, *Zur Quantenmechanik einfacher Bewegungstypen*,
*Zeitschrift für Physik* **44** (1927), 326-352.

- DOI: `10.1007/BF01391200`
- Internet Archive scan of the original journal volume:
  `https://archive.org/details/zeitschrift-fuer-physik-a-atoms-and-nuclei_1927_44`
- Local original article: `kennard-uncertainty-1927-original.pdf`
- Original article SHA-256:
  `5d7bc1b025125317a94c388b6fd4395c6c05a992514c8a2f7ef3333d5f6351b8`

The local file is the complete original German article extracted from journal
pages 326-352 of the archived volume. It retains stable journal pagination.
No author TeX source is available.

`kennard-uncertainty-1927-ocr.txt` is local OCR used as a reading aid and
checked against the page images for equations and source anchors. Its
SHA-256 is
`192461dd6d86841979181fb1761b4f474329086ac4e1441a8f4d3b5d67a97b38`.

## Checked Uncertainty Argument

Journal pp. 337-339 (PDF pages 12-14) were inspected as page images, not
inferred from the OCR equations. Equation (25) defines `q_i^2`, not `q_i`,
as twice the centered second moment. Equation (26) has normalization
`1/sqrt(h)` and exponent `+p*q/epsilon`, with `epsilon=h/(2*pi*i)` defined
on journal p. 331. The Gaussian discussion and Fourier moment identities
are on p. 338, not p. 337. The general factorization is on p. 339 and uses
the same selected `q_m`, `q_i`, and `p_m` in the reference Gaussian.

The p. 338 scan visibly prints quadratic phase `b^2*(q-q_m)^2`, while the
displayed squared precision product has a correction proportional to
`b^2*q_i^4`. A literal identification of the actual quadratic-phase
coefficient with `b^2` would instead give a `b^4` correction, as the Lean
continuum derivative-moment control demonstrates. No author-approved
correction has been verified here. This discrepancy is recorded as a source
reading boundary: the formalization does not assume both printed formulas,
does not silently change `b^2` to `b`, and uses only the unambiguous zero-phase
Gaussian minimum and the separate general factorization argument. The
transformed nonzero-phase parameter formula is not certified.

The derived equation (27) is a prepared-state dispersion statement. The
subsequent discussion of joint observations is a distinct interpretive route.
The mathematical input obligations remain explicit: finite moments,
differentiability, integrability, boundary decay, Fourier moment identities,
and integration by parts. That historical review left the then-current PDF and OCR bytes unchanged.
The current PDF replacement is documented below; the OCR is retained.

## Replacement provenance, 2026-10-25

The user-approved replacement of `kennard-uncertainty-1927-original.pdf` is a
newly reproducible derivative of the original scan, installed in the configured
reference cache. It contains 27 pages (1,238,569 bytes).

- Source download: <https://archive.org/download/zeitschrift-fuer-physik-a-atoms-and-nuclei_1927_44/zeitschrift-fuer-physik-a-atoms-and-nuclei_1927_44.pdf>
- Download SHA-256: `09e23b532b1063bb7633e678b4afe8a1b92f77f54605d11622b0c5263f864ce5`
- Selected source PDF pages (one-based, inclusive): 342-368.
- Retained printed pagination: 326–352.
- Current PDF SHA-256: `5d7bc1b025125317a94c388b6fd4395c6c05a992514c8a2f7ef3333d5f6351b8`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --warning-exit-0 --empty --deterministic-id --pages source-download.pdf 342-368 -- kennard-uncertainty-1927-original.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

Printed pages 326 and 352 establish the title and closing
discussion/acknowledgement boundaries. The previously documented
equation-reading discrepancy remains unresolved; this recovery does not correct
the source text.

### Historical recovery note

The former PDF checksum
`a2b7e1d4338645d84f1fbeb6801845d2f1836483eab7b58cc14aaf83e4f8ad4d` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
