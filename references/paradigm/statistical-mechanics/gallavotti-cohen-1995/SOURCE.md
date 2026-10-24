# Original Source and Local Review

G. Gallavotti and E. G. D. Cohen, *Dynamical Ensembles in Nonequilibrium
Statistical Mechanics*, Physical Review Letters 74 (1995), 2694-2697.
DOI: <https://doi.org/10.1103/PhysRevLett.74.2694>.

The existing local archive contains the original journal PDF and extracted
reading text. This review did not download a replacement. No author TeX is
present in this archive; that observation is not a claim that none exists.
The PDF, not the OCR text, controls equation transcription and pagination.

SHA-256:

- `gallavotti-cohen-1995.pdf`:
  `68a45f36993f844f9863303fc450eb2c2239a908cad944ff4bdd4854488cf043`
- `gallavotti-cohen-1995.txt`:
  `f70ce487ab9f140d7d36faaa201f7ca1199e9e519c82a1c330ae1d148f1c62df`

Reviewed on 2026-08-24 for the weighted-reversal refinement:

- pp. 2694-2695: dissipative reversible dynamics, assumed chaotic
  hypothesis, and imported SRB/Markov-partition construction.
- p. 2695, equations (2)-(3): inverse unstable-expansion products and the
  normalized finite weighted expectation.
- p. 2696, remark (ii) and equations (4)-(5): the separate true-SRB/finite-
  weight comparison, exact-value representative class, reversal of stable
  and unstable weights, and the transverse-angle/volume correction.
- pp. 2696-2697: uniform correction scope, leading-long-time qualification,
  and the fixed-collision-time approximation in footnote [23].

The Lean refinement computes event probabilities and correction factors.
Uniform-family bounds remain stronger inputs than selected-time bounds;
finite-bin resolution control is not supplied by an exact-value class.
Finite weight countermodels do not assert realizations of Anosov fluids.

The finite-resolution review on the same date rechecked p. 2696 directly
against the original PDF. It prints `[p,p+dp]` and `[-p,-p+dp]` before the
exact-value sums. For nonzero width the actual reflection is `[-p-dp,-p]`.
The literal notation is retained; a density or boundary comparison is a
separate argument. The library's finite-bin error estimate is a conditional
corollary, not an error formula supplied by the Letter. Shrinking bins need
nonempty support at every time as well as uniform comparison constants.
The original bounded-correction condition is sufficient for the leading
rate, not logically necessary for every possible probability family.
