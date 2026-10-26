# Chandrasekhar 1931 and the Cited Polytropic Relation

## Original Article

S. Chandrasekhar, *The Maximum Mass of Ideal White Dwarfs*, Astrophysical
Journal 74 (1931), 81-82, DOI `10.1086/143324`.

- Original journal scan: <https://articles.adsabs.harvard.edu/pdf/1931ApJ....74...81C>
- Independent bibliographic record: <https://repository.ias.ac.in/70320/>
- Local scan: `chandrasekhar-1931-original.pdf`
- Reading extraction: `chandrasekhar-1931-original.txt`
- SHA-256 PDF: `e1cf9bcf386ae6358e2ae735e5599806db7b6d5a01a28be8c15e31a2aaebc32d`
- SHA-256 text: `42b884ff17b9ba7c96cf821898bec64e18e4400e6f75e240506643e3e0ce71cd`

Both original pages were read visually. The extraction is a reading aid;
equation signs, powers, and decimal reports were checked against the scan.
The pre-existing PDF and text have not been changed.

## Original Cited Book

A. S. Eddington, *The Internal Constitution of the Stars*, Cambridge
University Press (1926), original printed pp. 79-83. Chandrasekhar's p. 82
footnote specifically cites p. 83, equation (57.3).

- Full original scan: <https://upload.wikimedia.org/wikipedia/commons/9/91/Eddington_-_The_Internal_Constitution_of_the_Stars%2C_1926.pdf>
- Scan provenance: <https://commons.wikimedia.org/wiki/File:Eddington_-_The_Internal_Constitution_of_the_Stars,_1926.pdf>
- Underlying Internet Archive identifier: `internalconstitu0000unse_n4w5`
- Retrieved and read on 2026-08-23.
- Full-scan SHA-256: `c8b8d4a1c10c31fed06e24d6952d1125a4d4702ab95beb4000f1f451333e442a`

The entire 424-page original scan was downloaded outside the repository.
Only its five relevant pages are archived here: PDF pages 91-95 correspond
to printed pages 79-83. `qpdf --warning-exit-0 --empty --pages` extracted
these pages without replacing their page images. The source scan required
xref reconstruction; `qpdf --check` reports no syntax or stream errors in
the resulting excerpt. All five original page images were inspected.
`pdftotext -layout` produced the accompanying reading extraction.

- Excerpt: `eddington-1926-polytropic-mass-original.pdf` (5 pages, 2,329,317 bytes)
- Reading extraction: `eddington-1926-polytropic-mass-original.txt`
- SHA-256 excerpt: `9ec6e3bcc98685c06d3765773dcd4a5fab7cff4ac47952bb000345f893b13c50`
- SHA-256 text: `4674c57e481a5a44937cc7415dd7be5e7c5f898a55d057bac7bd92fecf750ad0`

## Verified Physical Content

- Eddington pp. 79-80: Newtonian spherical gravity, hydrostatic equilibrium,
  `gamma = 1 + 1/n`, and `rho = (phi/((n+1)K))^n`. The potential vanishes
  at the surface and is positive inside; this is not the convention of zero
  potential at infinity.
- Pp. 80-81, (55.5)-(55.8): the normalized Lane-Emden equation,
  `u(0)=1`, `u'(0)=0`, and surface at the first zero of `u`.
- P. 83, (57.11)-(57.12): `GM = -R^2 phi'(R)` and
  `M' = -R'^2 u'(R')`, with actual derivatives of the selected profile.
- P. 83, (57.2)-(57.3): the homology scale and mass-radius relation. At
  `n=3`, `R=R'/(alpha phi0)` but `M=M'/(G alpha)`, where
  `alpha^2=4 pi G/(4K)^3`. Thus the mass is independent of positive central
  potential for fixed profile and constants; the radius is not.
- The original table 6 reports `R'=6.9011`, `-u'(R')=0.04231`, and
  `M'=2.0150`. These are historical numerical reports, not exact
  simultaneous profile constraints and not modern tabulated replacements.
- Chandrasekhar p. 82 prints `(GM/M')^2=(4K)^3/(4 pi G)` immediately
  before the reports `1.822e33 g` and nearly `0.91` solar masses. The
  subsequent ideal-white-dwarf upper-limit interpretation is a separate
  physical inference.

The formalization does not assert a numerical error certificate absent from
these originals. Its exact mass relation, numerical reports, and physical
maximum interpretation are distinct. The quadratic test profile is not a
stellar solution. The rounding-bin examples are independent diagnostics,
not accuracy claims about Eddington's quadrature or Chandrasekhar's mass.

## Radial-Field Recheck

On 2026-08-24 the original pp. 79-80 were checked again against the actual
radial formalization. Equations (55.41)-(55.42) at n=3 give
`rho=(phi/(4K))^3` and `P=rho phi/4`. Equations (54.1)-(54.6), together
with the same rescaled Lane-Emden profile, give
`M=-r^2 phi'/G`, `M'=4 pi r^2 rho`, and `P'=-G M rho/r^2` on the
positive interior. The EOS and hydrostatic equation alone do not supply
Poisson's equation. The surface-zero potential convention is retained.
Neither archived PDF nor reading extraction was changed by this recheck.

## Pressure Reduction Recheck

On 2026-09-03 both original article pages were rendered and inspected again.
Equations (2)-(3) retain the factor `1+f`; p. 82 calls `f` usually negligible,
then gives the reduced-model equation (4) and numerical `K=3.619e14`.
The reconstruction distinguishes the pressure with `f` retained from the
pressure after dropping it, and derives their ratio `(1+f)^(-4/3)` within
the selected relativistic pressure law. The model coefficient is derived
from `h`, `c`, `mu`, and `H`; its printed numerical report is separate.
No finite-electron-mass, thermal, or numerical-calibration error bound is
asserted by this reconstruction. That recheck left the Chandrasekhar article's PDF and text hashes unchanged.

## Replacement provenance, 2026-10-25

The user-approved replacement of `eddington-1926-polytropic-mass-original.pdf`
is a newly reproducible derivative of the original scan, installed in the
configured reference cache. It contains 5 pages (2,329,317 bytes).

- Source download: <https://upload.wikimedia.org/wikipedia/commons/9/91/Eddington_-_The_Internal_Constitution_of_the_Stars%2C_1926.pdf>
- Download SHA-256: `c8b8d4a1c10c31fed06e24d6952d1125a4d4702ab95beb4000f1f451333e442a`
- Selected source PDF pages (one-based, inclusive): 91-95.
- Retained printed pagination: 79–83.
- Current PDF SHA-256: `9ec6e3bcc98685c06d3765773dcd4a5fab7cff4ac47952bb000345f893b13c50`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --warning-exit-0 --empty --deterministic-id --pages source-download.pdf 91-95 -- eddington-1926-polytropic-mass-original.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

This five-page excerpt begins with Chapter IV, Polytropic Gas Spheres, and ends
on printed page 83 with Table 6 and the cited mass relation. It is an excerpt,
not the entire book. The downloaded source requires xref reconstruction; the
derivative passes qpdf checking.

### Historical recovery note

The former PDF checksum
`ec2d0e2045e9d8790324cbfcccfa91e1e582c6fe65cafc33ba872ae81770f5e6` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
