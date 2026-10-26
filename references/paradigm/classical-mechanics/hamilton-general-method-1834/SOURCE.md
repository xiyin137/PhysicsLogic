# Hamilton, On a General Method in Dynamics

## Primary source

William Rowan Hamilton, "On a General Method in Dynamics; by which the
Study of the Motions of all free Systems of attracting or repelling Points
is reduced to the Search and Differentiation of one central Relation, or
characteristic Function," *Philosophical Transactions of the Royal Society
of London* 124 (1834), 247-308.

- DOI: <https://doi.org/10.1098/rstl.1834.0017>
- Institutional scan: <https://archive.org/details/ongeneralmethodi00hami>
- Article-only PDF: `hamilton-1834-original-article.pdf`
- OCR derivative: `hamilton-1834-ocr.txt`
- PDF SHA-256:
  `1ea525902b8f48092d5c47e6018d10dd104c71fad79353891cb68c0680870e5a`
- OCR SHA-256:
  `17b97a46e160a34949c73a18116ea972550ceed694b995bec486fe81496c4d23`

The archived PDF contains only journal pages 247-308, extracted without
re-encoding from PDF pages 7-68 of the Boston Public Library scan. The OCR
was generated locally from that article-only PDF and is retained for search;
the scan is the authoritative source.

## Formalization scope

The formalization must keep distinct:

- the varying-action calculation and endpoint derivative relations;
- the final and initial first-order characteristic equations;
- recovery of intermediate and final integrals of motion;
- coordinate, constraint, centre-of-gravity, and relative-motion reductions;
- the general binary-system quadrature;
- the Newtonian two-body and Lambert-time specialization;
- the exact correction identity and its qualified first-order perturbative
  approximation for a system with one predominant mass;
- the time-dependent principal-function transformation; and
- Hamilton's explicit statement that the paper is a sketch rather than a
  complete treatment of all applications.

The earlier article extraction was recorded on 2026-06-13. The current
replacement is documented below.

## Replacement provenance, 2026-10-25

The user-approved replacement of `hamilton-1834-original-article.pdf` is a
newly reproducible derivative of the original scan, installed in the configured
reference cache. It contains 62 pages (3,870,592 bytes).

- Source download: <https://archive.org/download/ongeneralmethodi00hami/ongeneralmethodi00hami.pdf>
- Download SHA-256: `bbb6c23a20b4d908b9c630f609490df6f27d845f4a5c0c0db402402cbed6edca`
- Selected source PDF pages (one-based, inclusive): 7-68.
- Retained printed pagination: 247–308.
- Current PDF SHA-256: `1ea525902b8f48092d5c47e6018d10dd104c71fad79353891cb68c0680870e5a`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --warning-exit-0 --empty --deterministic-id --pages source-download.pdf 7-68 -- hamilton-1834-original-article.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

Printed page 247 contains the title and opening remarks; page 308 contains the
closing formulas and March 29, 1834 date. The source cover and other
preliminary pages are excluded.

### Historical recovery note

The former PDF checksum
`aa338112296e21f76e93a56848625dbf9e3a86e1b34061225391a3937689e27e` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
