# Gurney-Condon Radioactive-Disintegration Primary Source

R. W. Gurney and E. U. Condon, *Wave Mechanics and Radioactive
Disintegration*, Nature 122, 439 (1928), dated July 30, 1928 and published
September 22, 1928.

DOI: `10.1038/122439a0`

## Archived Files

- `gurney-condon-1928-original.pdf`: the original Nature journal page
  containing the letter, extracted from the complete issue.
- `gurney-condon-1928-ocr.txt`: local OCR of that journal page for semantic
  search.

No author TeX is known for this 1928 paper. The PDF is therefore the
authoritative parsing source.

## Source Location

- Internet Archive Nature issue:
  `https://archive.org/details/sim_nature-uk_1928-09-22_122_3073`
- Complete issue PDF used for extraction:
  `https://archive.org/download/sim_nature-uk_1928-09-22_122_3073/sim_nature-uk_1928-09-22_122_3073.pdf`

The archived letter was extracted from PDF page 13, corresponding to journal
page 439.

## Checksums

```text
4a78374fecd68721ffba3ab23bfaeac9a83fb51daff99999e44e4a8892ad328d  gurney-condon-1928-original.pdf
4cc5de71a1faad31494b05cea3a7a01cd28a5f6cbe0fb2893fcdf9f118638acc  gurney-condon-1928-ocr.txt
```

Later accounts of alpha tunneling are not substituted for the original
overlapping-wave, conditional energy-rate, scattering, and analogy arguments.

## Article Boundary And Lifetime Logic

The page begins with the conclusion of the separate Kopfermann-Ladenburg
letter. The target begins at "Wave Mechanics and Radioactive Disintegration"
in the left column and continues in the right column through the Princeton
affiliation and July 30 date. The preceding Planck/Wien discussion is not
Gurney-Condon source material.

The first paragraph invokes the observed exponential radioactive law and
interprets the atom's future chance as independent of its previous history.
The formalization uses a selected probability law of lifetime records and
derives age independence conditional on survival. It does not derive
independence under all histories or interventions, or infer objective chance
from a numerical tail alone. Probability normalization and conditional-event
formulas are the mathematical realization, not additional printed equations
in this letter. No wave-overlap integral or numerical tunneling rate is
invented. Mixture and coherent-revival tests are independent diagnostics,
not calculations claimed by either author.

## Replacement provenance, 2026-10-25

The user-approved replacement of `gurney-condon-1928-original.pdf` is a newly
reproducible derivative of the original scan, installed in the configured
reference cache. It contains 1 pages (311,978 bytes).

- Source download: <https://archive.org/download/sim_nature-uk_1928-09-22_122_3073/sim_nature-uk_1928-09-22_122_3073.pdf>
- Download SHA-256: `28cb41ad279be05ebbb20a6c7aaae4e1bff9376fe3ab3a5f3e3bcf11223a21d6`
- Selected source PDF pages (one-based, inclusive): 13.
- Retained printed pagination: 439.
- Current PDF SHA-256: `4a78374fecd68721ffba3ab23bfaeac9a83fb51daff99999e44e4a8892ad328d`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --warning-exit-0 --empty --deterministic-id --pages source-download.pdf 13-13 -- gurney-condon-1928-original.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

The complete letter on printed page 439 was inspected from its heading through
the Princeton affiliation and July 30 date. The preceding letter fragment
remains on this original journal page and is outside the target source scope.

### Historical recovery note

The former PDF checksum
`8d65e8354f02dc87c8cddc948ad4fd90bb4db7925ad4917433c0139bc770e9a8` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
