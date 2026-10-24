# Robertson 1929 Primary Source

H. P. Robertson, *The Uncertainty Principle*, *Physical Review* **34**
(1929), 163-164.

- DOI: `10.1103/PhysRev.34.163`
- Internet Archive scan of the original journal issue:
  `https://archive.org/details/sim_physical-review_1929-07-01_34_1`
- Local original article: `robertson-uncertainty-1929-original.pdf`
- Original article SHA-256:
  `d400b0906157f2dd5f79fc201440efe7cf414eb6de4a7f0839e6a944f600b816`

The local file is the complete two-page original article extracted from
pages 163-164 of the archived issue. It retains stable journal pagination.
No author TeX source is available.

`robertson-uncertainty-1929-ocr.txt` is local OCR used as a reading aid and
checked against the page images for equations and source anchors. Its
SHA-256 is
`059df0b16b135a038cfad9d75d020ea91795729803381e914b12388ff5b23bda`.

## Source-Proof Review

The original page images were reviewed again for the doubled Schwarz
construction. The p. 163 text preceding Robertson's title belongs to
Harnwell's letter; the p. 164 text following Robertson's signature belongs
to Wahlin's positive-ion letter. Neither adjacent article is included in
Robertson's formal scope.

On p. 164, put `u=(A-A0)psi`, `v=(B-B0)psi`. The displayed substitution
has `conj(f1)=u=f2`, `g1=v=-conj(g2)`. Its bilinear pairing is
`conj(u)*v-u*conj(v)`. Lean uses a conjugate-first inner-product convention
with doubled vectors `(u,conj(u))` and `(v,-conj(v))`; a checked pointwise
identity preserves exactly the printed integrand. Each norm is twice the
selected centered variance. The factor four in squared Schwarz and the
nonnegative rms convention then give the half-absolute-commutator bound.

The displayed proof remains scoped to one-particle, momentum-linear
operators, with coefficient conditions, surface-term deletion, quantitative
Schwarz, and the integration-by-parts reduction supplied explicitly. The
final uncertainty inequality is now deduced from those inputs, not included
in the remaining commutator calibration. The polynomial-operator extension
retains its separate stated scope, rather than a new operator-domain proof.

The finite Pauli-state controls are modern diagnostic realizations of the
algebraic distinctions, not examples claimed to appear in this letter or
models of its differential-operator domain. Comparing single-vector and
doubled-vector Schwarz saturation does not attribute a later covariance
formulation to Robertson's 1929 text.
