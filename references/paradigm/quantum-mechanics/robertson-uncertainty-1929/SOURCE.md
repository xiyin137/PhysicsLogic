# Robertson 1929 Primary Source

H. P. Robertson, The Uncertainty Principle, Phys. Rev.34 (1929) 163–164.

- DOI: `https://doi.org/10.1103/PhysRev.34.163`

## Current Archived Original

`robertson-uncertainty-1929-original.pdf` is the complete original journal article obtained from
the University of Campinas academic archive. The downloaded PDF was installed byte-for-byte;
no page extraction, OCR replacement, recompression, or PDF rewriting was applied.

- Retrieved copy: `https://unicamp.br/~chibeni/textosdidaticos/robertson-1929.pdf`
- Resolved download URL: `https://www2.unicamp.br/~chibeni/textosdidaticos/robertson-1929.pdf`
- Verification and installation date: 2026-10-25.
- PDF pages: 2; original journal pages: 163–164.
- Current SHA-256: `fd14a277958a301aee98407624a8aa3a68c828e7b7b0b2d3e48055fe61e659b6`.
- File size: 175,206 bytes.

The complete two-page letter was checked visually. Robertson’s title begins in the lower half of page 163 after Harnwell’s letter, and his signature on page 164 precedes Wahlin’s letter. The adjacent articles remain on the shared journal pages and are outside the formalization scope.

This recovery verified the artifact’s citation identity, page coverage, and
checksum. It does not establish human semantic approval of the Lean formalization.

The authenticated publisher download obtained on 2026-10-25 through
`https://link.aps.org/doi/10.1103/PhysRev.34.163` has the same SHA-256 as this installed university-hosted
copy. Both downloads therefore confirm the same replacement bytes.

## Historical Artifact Replaced on 2026-10-25

The previously pinned PDF was unavailable in the recovered repository archive.
With user approval, the verified original-paper copy above replaces that artifact.
The replacement has different bytes; it is not an exact-hash restoration.

- Historical, superseded SHA-256: `d400b0906157f2dd5f79fc201440efe7cf414eb6de4a7f0839e6a944f600b816`.

The former record described a two-page extraction from the Internet Archive issue scan at `https://archive.org/details/sim_physical-review_1929-07-01_34_1`.

## Reading Aid

`robertson-uncertainty-1929-ocr.txt` is the existing historical OCR reading aid;
it was not regenerated from the replacement PDF. Its unchanged SHA-256 is
`059df0b16b135a038cfad9d75d020ea91795729803381e914b12388ff5b23bda`.

## Historical Review Notes

The review notes below predate the 2026-10-25 artifact replacement and are
preserved as history. Statements there that the PDF was unchanged, and any
checksum repeated there, refer to the former artifact identified above. This
recovery does not repeat or newly approve those semantic reviews.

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
