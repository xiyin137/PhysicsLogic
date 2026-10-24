# Original Source and Local Review

D. J. Evans, E. G. D. Cohen, and G. P. Morriss, *Probability of Second Law
Violations in Shearing Steady States*, Physical Review Letters 71 (1993),
2401-2404. DOI: <https://doi.org/10.1103/PhysRevLett.71.2401>.

The existing local archive contains the original journal PDF and extracted
reading text. This review did not download a replacement. No author TeX is
present in this archive; that observation is not a claim that none exists.
The PDF, not the OCR text, controls equation transcription and pagination.

SHA-256:

- `evans-cohen-morriss-1993.pdf`:
  `ba249592e2aa5f3be8cac6e878f25e100434d0fc6b5414550e2493e139779e6a`
- `evans-cohen-morriss-1993.txt`:
  `ab4890ece5de151c39dd60b7c236f0fee17cb71ab948d0477d54325dcd12a330`

Reviewed on 2026-08-24 for the weighted-reversal refinement:

- p. 2401, equations (1), (4), and (5): proposed inverse-stability weights,
  the positive local Lyapunov sum, and the paired full-contraction ratio.
- p. 2402, equations (6)-(8): ordinary versus fixed-shear combined reversal,
  fixed internal total energy, and the literal starred mean-exponential.
- pp. 2402-2403: indirect simulation evidence and the finite/long-time
  interpretation, distinct from proof of the proposed measure.

The Lean refinement derives actual finite-event aggregation. The equality
between its reverse-weighted average of exponentials and the printed
exponential of an unweighted starred mean remains a separate paper claim.
The four-segment diagnostic tests the weight-level implication only; it is
not a constructed fluid or complete Lyapunov spectrum.

The finite-resolution review on the same date rechecked p. 2402 directly
against the original PDF. The library now derives a maximum-contraction-
spread log-error bound without the extra printed aggregation equality.
This conditional error estimate is not attributed to the original article.
Fixed internal total energy does not itself make the kinetic denominator in
equation (7) constant. The new family result separately requires unbounded
actual durations and sublinear computed spread; neither is inferred from a
single stress class.
