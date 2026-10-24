# Knox 1995 Primary Source

Lloyd Knox, *Determination of Inflationary Observables by Cosmic Microwave
Background Anisotropy Experiments*, Physical Review D 52 (1995), 4307-4318.
Original arXiv submission `astro-ph/9504054v1`, April 18, 1995.

## Archived Files

- `knox-1995-v1.pdf`: the original arXiv v1 PDF.
- `knox-1995-v1.ps.gz`: the original arXiv v1 source payload. The submission
  was archived as compressed PostScript rather than author TeX.

## Download Locations

- PDF: `https://arxiv.org/pdf/astro-ph/9504054v1`
- Source payload: `https://arxiv.org/e-print/astro-ph/9504054v1`
- DOI: `10.1103/PhysRevD.52.4307`

## Checksums

```text
31d2d21826872b88d24f30366f42305233ae29581b4b34a26e2e8d24a79da0fa  knox-1995-v1.pdf
754898f6b31fbf289a452890e71c35fc5658ee14a3bc2444fb90ef749bbd017b  knox-1995-v1.ps.gz
```

Sections I-II distinguish ensemble quantities from the actual multipoles on
one sky. Author-manuscript page 6 states the Gaussian-perturbation condition
under which the angular-power spectrum determines the statistical
predictions. Equation (4) and its discussion then show that the estimator
variance does not vanish when instrumental noise vanishes: finite sampling
of a single realization leaves cosmic variance.

## Harmonic-Estimator Readback

The original appendix, printed pp. 25-26, gives the decisive sequence:
`2*l+1` real Gaussian degrees of freedom, beam-smoothed signal plus detector
noise, total mode power `C_l exp(-l^2 sigma_b^2) + w^-1`, noise-mean
subtraction, and beam deconvolution. The actual sky and detector realization
are kept separate in the formal data. The harmonic projection, real-mode
identification, and Gaussian moment evaluation remain explicit mathematical
inputs; the estimator means and variances are checked consequences.

Equations (30)-(32) make the estimator an affine transform of a chi-square
variable, not a bare nonnegative chi-square variable. Its lower endpoint is
`-w^-1 exp(l^2 sigma_b^2)`, and the density includes the Jacobian
`(2*l+1)/(C_l + w^-1 exp(l^2 sigma_b^2))`. The general route is not restricted
to the quadrupole or to nonnegative debiased estimates. The printed `l^2`
beam convention is retained; it is not silently replaced by `l*(l+1)`.
Equation (4) neglects finite-pixelization corrections and presumes a known
beam. The fourth-moment identity alone does not determine the full
estimator distribution.

Printed p. 6, equation (3), fixes the separate temperature-variance
normalization `(2*l+1) C_l W_l/(4*pi)`. It is not the per-mode power `C_l`
or the estimator variance. The formal harmonic readout now uses that factor
and a multipole-dependent covariance index; five modes are a quadrupole
example, not a condition on all full-sky inference.

## Estimator and Decoder Quantifiers

The discussion on printed p. 8 follows the variance of the specific estimator
in equation (4). Its nonzero noise-free variance does not, by itself, quantify
over every alternative estimator. The shared paradigm now states that scope
explicitly. Its separate overlap obstruction concerns one decoder that must
work for two models on every accessible possible realization, not almost-sure
recovery from a probability law.

The review's disjoint finite-reading examples and scalar Gaussian comparison
are library diagnostics, not examples claimed in this paper. The probability
counterexample has unbiased raw readings with variance one and an exactly
decoding threshold rule. The Gaussian comparison excludes a common
almost-surely exact decoder of two distinct positive variance parameters by
absolute continuity. It does not establish the finite-multipole optimality
bound, uniqueness of the paper's estimator, or an infinite-observation limit.
The contrasting zero-power point mass admits almost-sure exact decoding with
a positive-power Gaussian; this tests the positivity condition and is likewise
a diagnostic, not an example asserted by the original paper.
