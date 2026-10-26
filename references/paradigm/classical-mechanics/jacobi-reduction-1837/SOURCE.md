# Jacobi, Reduction of First-Order Partial Differential Equations

## Primary source

C. G. J. Jacobi, "Ueber die Reduction der Integration der partiellen
Differentialgleichungen erster Ordnung zwischen irgend einer Zahl Variabeln
auf die Integration eines einzigen Systemes gewoehnlicher
Differentialgleichungen," *Journal fuer die reine und angewandte Mathematik*
17 (1837), 97-162.

- Complete original journal article scan, Göttingen State and University Library:
  <https://gdz.sub.uni-goettingen.de/pdfcache/PPN243919689_0017/PPN243919689_0017___LOG_0012.pdf>
- Article-only PDF: `jacobi-1837-original-article.pdf`
- Historical OCR search derivative (missing printed pages 130-131):
  `jacobi-1837-ocr.txt`
- PDF SHA-256:
  `ba460475a1c15f64dd014b75bc8de4681b778dc0b220fe5f4c39b1c3c34a16a0`
- OCR SHA-256:
  `3a09dbb3f747dccf268982371f074acf33c3ca7385492207054dd016f4289674`

The current PDF contains all 66 journal pages 97-162, extracted without
re-rendering from PDF pages 2-67 of the Göttingen article scan. Its library
cover is excluded. The previously documented Internet Archive excerpt had
only 64 pages: its printed pagination jumped from 129 to 132.

The retained OCR is the checksum-exact historical excerpt from that older
Internet Archive full-volume OCR. It also omits printed pages 130-131 and
has imperfect Fraktur recognition. It has not been regenerated or corrected
from the complete replacement PDF. Use the current PDF and printed journal
page numbers for authoritative source anchors.

## Formalization scope

The formalization must keep distinct:

- Jacobi's reconstruction of mechanical trajectories from any complete
  integral of the time-dependent first-order equation;
- the autonomous reduced characteristic function and energy parameter;
- the critique of Hamilton's second characteristic equation as unnecessary
  for trajectory recovery and inapplicable to explicitly time-dependent
  force functions;
- homogeneous-force and stability consequences;
- the Kepler/Lambert example and its parabolic and hyperbolic limits;
- the general characteristic ordinary-differential system for a first-order
  partial differential equation;
- the converse recovery of that characteristic system from a complete
  integral; and
- the separate, broader Pfaffian reduction and its remaining sequence of
  systems.

The earlier incomplete extraction was recorded on 2026-06-13. The complete
replacement and its verification are documented below.

## Replacement provenance, 2026-10-25

The user-approved replacement of `jacobi-1837-original-article.pdf` is a newly
reproducible derivative of the original scan, installed in the configured
reference cache. It contains 66 pages (6,603,920 bytes).

- Source download: <https://gdz.sub.uni-goettingen.de/pdfcache/PPN243919689_0017/PPN243919689_0017___LOG_0012.pdf>
- Download SHA-256: `181ce79c830b5ca538509733f7128eef99009f3f88326de69688879bcd69fdef`
- Selected source PDF pages (one-based, inclusive): 2-67.
- Retained printed pagination: 97-162.
- Current PDF SHA-256: `ba460475a1c15f64dd014b75bc8de4681b778dc0b220fe5f4c39b1c3c34a16a0`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --empty --deterministic-id --pages source-download.pdf 2-67 -- jacobi-1837-original-article.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

All 66 printed page numbers, 97-162, were visually inspected in order,
including pages 130-131 absent from the earlier scan. The Göttingen library
cover is excluded. The retained OCR is a historical search derivative with that
earlier two-page gap; it was not regenerated or corrected.

### Historical recovery note

The former PDF checksum
`bbf0e35ea1eec90dfc27f5325c288c1b2713da25720d98a5cd400be9e62c63eb` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.

The historical 64-page source was
<https://archive.org/details/journalfrdierei48crelgoog>, PDF pages 107-170. The
historical OCR comes from
<https://archive.org/download/journalfrdierei48crelgoog/journalfrdierei48crelgoog_djvu.txt>
(full-volume OCR SHA-256
`8a1cfafc1fc5ac1d8e0ba41e7c5f538a60448a1c194fefdb3f1e6eac22c4d7dc`), Unicode
character slice `[171915:266814]`. Its existing checksum above is unchanged.
The complete Göttingen PDF supplies the missing pages 130-131; the historical
OCR does not.
