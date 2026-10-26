# Korteweg-de Vries 1895 Primary Source

D. J. Korteweg and G. de Vries, *On the Change of Form of Long Waves
advancing in a Rectangular Canal, and on a New Type of Long Stationary
Waves*, *The London, Edinburgh, and Dublin Philosophical Magazine and
Journal of Science*, fifth series, **39** (1895), 422-443.

## Archived Files

- `korteweg-de-vries-1895-original.pdf`: the exact original article pages
  422-443, extracted without re-rendering from the scanned journal volume.
- `korteweg-de-vries-1895-ocr.txt`: local text extraction retained as a
  searchable reading aid. The scan is authoritative where OCR is imperfect.

## Source Location

- DOI: `10.1080/14786449508620739`
- Internet Archive journal volume:
  `https://archive.org/details/londonedinburgh5391895lon`
- Stable PDF:
  `https://archive.org/download/londonedinburgh5391895lon/londonedinburgh5391895lon.pdf`

The journal scan was contributed by Smithsonian Libraries. The archived
article uses PDF pages 436-457 of the complete fifth-series volume 39 scan.
The earlier extraction was recorded on June 9, 2026; the current replacement
is documented below. No author TeX source exists for this 1895
paper.

## Checksums

```text
8fddc518dabefe535b6f4468ac65912c5a8eda8397e7c5fdefe00568b93e763d  korteweg-de-vries-1895-original.pdf
add3cc0556df20196d56d1258126b3c7cc512e024ea7b6ee67bb88bd88b31abf  korteweg-de-vries-1895-ocr.txt
```

The paper derives a one-direction long-wave deformation equation from a
frictionless, incompressible, irrotational rectangular-canal model under a
successive-approximation regime. It separately studies localized solitary
waves, periodic cnoidal waves, nonstationary deformation, particle motion,
and higher-order stationary-wave approximations. Its stronger stationary
existence claim is retained with the authors' stated approximation and
convergence qualifications.

## Replacement provenance, 2026-10-25

The user-approved replacement of `korteweg-de-vries-1895-original.pdf` is a
newly reproducible derivative of the original scan, installed in the configured
reference cache. It contains 22 pages (1,311,980 bytes).

- Source download: <https://archive.org/download/londonedinburgh5391895lon/londonedinburgh5391895lon.pdf>
- Download SHA-256: `192904e2fc409efc67a1f7ea53943174f8960b8335d0287ec50964af10da77af`
- Selected source PDF pages (one-based, inclusive): 436-457.
- Retained printed pagination: 422–443.
- Current PDF SHA-256: `8fddc518dabefe535b6f4468ac65912c5a8eda8397e7c5fdefe00568b93e763d`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --warning-exit-0 --empty --deterministic-id --pages source-download.pdf 436-457 -- korteweg-de-vries-1895-original.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

Printed pages 422 and 443 establish the article boundaries. The preceding
article fragment above the target heading on page 422 is retained; the final
page includes the closing formulas and January 1895 date.

### Historical recovery note

The former PDF checksum
`33fd2a2cd2b6a3a8e60daec4b33586d2e3de139f4047fa9f6e5723dab8912614` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
