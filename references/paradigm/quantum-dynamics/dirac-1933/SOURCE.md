# Dirac 1933 primary source

- P. A. M. Dirac, "The Lagrangian in Quantum Mechanics," *Physikalische
  Zeitschrift der Sowjetunion* **3** (1933), 64-72.
- University-hosted facsimile:
  `https://www.ifi.unicamp.br/~cabrera/teaching/aula%2015%202010s1.pdf`.
- Originally retrieved from the University of Campinas Institute of Physics on
  2026-06-13.

No author TeX exists for this paper. The university download contains a
facsimile of the nine original journal pages followed by twelve pages of
later course notes. `dirac-1933.pdf` contains only the original pages,
extracted without re-encoding. `unicamp-download.pdf` preserves the exact
download for provenance. The locally generated OCR is a reading aid; the
facsimile is authoritative.

SHA-256:

- `dirac-1933.pdf`:
  `c656aa46ab58407cedccfcc920148c0b61ea371648d922bd51a0b6192100b95d`
- `dirac-1933-ocr.txt`:
  `2f2a0c489b5515f17d57064a6fba9a296f12d89fcd4ee5c1910b7415717c3908`
- `unicamp-download.pdf`:
  `9375ca0c748ff0b3f638788cd3d56deaa31a353ecaa95faa0c48fcec9241ce8c`

## Formalization scope

The formalization must keep distinct:

- the operator-ordering conditions used to identify a transformation
  function with the quantum analogue of an exponential of a classical
  contact-transformation generator;
- the action-phase correspondence for finite and infinitesimal time
  intervals;
- composition through integration over intermediate configurations;
- the stationary-phase argument in the small-Planck-constant limit;
- the four-dimensional generalized transformation functional and its
  boundary composition law; and
- the conditional and relative-a-priori probability interpretations.

The paper does not postulate a modern path integral, derive the
Schroedinger equation from it, or supply a general integration measure over
histories. Those later steps must not be attributed to Dirac.

## Replacement provenance, 2026-10-25

The user-approved replacement of `dirac-1933.pdf` is a newly reproducible
derivative of the original scan, installed in the configured reference cache.
It contains 9 pages (845,221 bytes).

- Source download: <https://www.ifi.unicamp.br/~cabrera/teaching/aula%2015%202010s1.pdf>
- Download SHA-256: `9375ca0c748ff0b3f638788cd3d56deaa31a353ecaa95faa0c48fcec9241ce8c`
- Selected source PDF pages (one-based, inclusive): 1-9.
- Retained printed pagination: 64–72.
- Current PDF SHA-256: `c656aa46ab58407cedccfcc920148c0b61ea371648d922bd51a0b6192100b95d`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --warning-exit-0 --empty --deterministic-id --pages source-download.pdf 1-9 -- dirac-1933.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

The nine original pages correspond to printed 64-72 and collection pages
312-320. The source annotation icon is retained; the twelve later course-note
pages are excluded.

### Historical recovery note

The former PDF checksum
`19c64ccf25395e2f86ddb4ee8746fbd3ad686c360bdb4818e3cc02d21c9e1452` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
