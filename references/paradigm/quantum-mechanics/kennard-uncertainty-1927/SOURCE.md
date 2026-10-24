# Kennard 1927 Primary Source

E. H. Kennard, *Zur Quantenmechanik einfacher Bewegungstypen*,
*Zeitschrift für Physik* **44** (1927), 326-352.

- DOI: `10.1007/BF01391200`
- Internet Archive scan of the original journal volume:
  `https://archive.org/details/zeitschrift-fuer-physik-a-atoms-and-nuclei_1927_44`
- Local original article: `kennard-uncertainty-1927-original.pdf`
- Original article SHA-256:
  `a2b7e1d4338645d84f1fbeb6801845d2f1836483eab7b58cc14aaf83e4f8ad4d`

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
and integration by parts. Original PDF and OCR bytes are unchanged.
