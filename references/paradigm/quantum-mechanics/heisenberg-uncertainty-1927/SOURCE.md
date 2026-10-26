# Heisenberg 1927 Primary Source

W. Heisenberg, *Über den anschaulichen Inhalt der quantentheoretischen
Kinematik und Mechanik*, *Zeitschrift für Physik* **43** (1927), 172-198.

- DOI: `10.1007/BF01397280`
- Springer article record:
  `https://link.springer.com/article/10.1007/BF01397280`
- Internet Archive scan of the original journal volume:
  `https://archive.org/details/zeitschrift-fuer-physik-a-atoms-and-nuclei_1927_43`
- Local original article: `heisenberg-uncertainty-1927-original.pdf`
- Original article SHA-256:
  `6a60f7d5dd51862d2e7bd880a2b64fe41e37bd03459f77fde998318859a870a3`

The local original is the complete German article extracted from journal
pages 172-198 of the archived volume. It retains stable journal pagination.
No author TeX source is available.

For reading support, the directory also archives NASA Technical Memorandum
77379, an English translation published in 1983:

- NASA NTRS record: `https://ntrs.nasa.gov/citations/19840008978`
- Local translation: `heisenberg-uncertainty-1927-nasa-translation.pdf`
- Translation SHA-256:
  `2d6a19e8f6df69757860e9646e3b04fa94ecd0682a1bca8b437667deca1f977c`

The translation is supplementary and is not treated as the primary paper.
`heisenberg-uncertainty-1927-ocr.txt` is local OCR of the original German
article, checked against page images where equations or wording matter.
Its SHA-256 is
`8dde264a265783fb2b5dccc3ad702bf6613a22c2246883236ae280e65329266c`.

## Replacement provenance, 2026-10-25

The user-approved replacement of `heisenberg-uncertainty-1927-original.pdf` is
a newly reproducible derivative of the original scan, installed in the
configured reference cache. It contains 27 pages (1,500,692 bytes).

- Source download: <https://archive.org/download/zeitschrift-fuer-physik-a-atoms-and-nuclei_1927_43/zeitschrift-fuer-physik-a-atoms-and-nuclei_1927_43.pdf>
- Download SHA-256: `5ea46a1bad9ebaf49d9f1e939359ea155225866b07867cd2b1bdff5f18ed3ec4`
- Selected source PDF pages (one-based, inclusive): 184-210.
- Retained printed pagination: 172–198.
- Current PDF SHA-256: `6a60f7d5dd51862d2e7bd880a2b64fe41e37bd03459f77fde998318859a870a3`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --warning-exit-0 --empty --deterministic-id --pages source-download.pdf 184-210 -- heisenberg-uncertainty-1927-original.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

The title, author and received date on printed page 172 and the closing
Copenhagen affiliation on page 198 were inspected. The later NASA translation
remains supplementary.

### Historical recovery note

The former PDF checksum
`ddf7cb9f4410a24fd7fd06a52960605f8d84cf3ea76870d9c324b0fe4cfe4695` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
