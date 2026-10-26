# Friedmann 1922 Primary Source

A. Friedmann, "Uber die Krummung des Raumes," *Zeitschrift fur Physik*
**10** (1922), 377-386.

DOI: `10.1007/BF01332580`

## Archived Files

- `friedmann-1922-original.pdf`: the exact ten-page original German article.
- `friedmann-1922-ocr.txt`: local text extraction of that exact article for
  semantic search.

No author TeX exists for this 1922 paper. The journal article is therefore the
authoritative parsing source.

## Source Location

- Internet Archive item:
  `https://archive.org/details/friedmann-alexander-uber-die-krummung-des-raumes`

The Internet Archive PDF contains Friedmann's 1922 and 1924 papers together
with Einstein's 1922 note and 1923 correction. The archived article here was
extracted from PDF pages 2-11, preserving journal pages 377-386.

## Checksums

```text
e5dd1369eaf8ebc4415994598f00e3477323888fe49f9a850416cc67fa767aab  friedmann-1922-original.pdf
f8278a9e6ae47d5ec36e11fc5ac6a6baec51b40aaf632f5da0718da1faf5c6d0  friedmann-1922-ocr.txt
```

Later translations, textbook Friedmann equations, and modern cosmological
interpretations are not substituted for Friedmann's original stationary,
nonstationary, monotone, periodic, and epistemic-scope argument.

## Actual-History Review

The original p. 381 scan explicitly defines `R'=dR/dx4` and `R''=d2R/dx4^2`
before equations (4)-(6). The revised formalization uses derivatives of one
radius history on an open positive-radius domain. The proper-time interval
keeps `c` explicit, and equation (5) contains `kappa c^2 rho`.
Nonstationarity requires actual motion somewhere, not a nonzero rate at
every point. Turning radii and the sign choice in the integral are discussed
on pp. 382-383. A constant candidate satisfying the first integral but not
equation (4) is a reconstruction's logical counterexample, not a source
solution. No PDF or OCR content was changed during this review.

## Replacement provenance, 2026-10-25

The user-approved replacement of `friedmann-1922-original.pdf` is a newly
reproducible derivative of the original scan, installed in the configured
reference cache. It contains 10 pages (409,854 bytes).

- Source download: <https://archive.org/download/friedmann-alexander-uber-die-krummung-des-raumes/Friedmann-Alexander%20--%20%C3%9Cber%20die%20Kr%C3%BCmmung%20des%20Raumes.pdf>
- Download SHA-256: `3ac269a1fa3dcbc43cfdaba0d46beba8f40d92157f6168e1bce2cfc665c966ba`
- Selected source PDF pages (one-based, inclusive): 2-11.
- Retained printed pagination: 377–386.
- Current PDF SHA-256: `e5dd1369eaf8ebc4415994598f00e3477323888fe49f9a850416cc67fa767aab`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --warning-exit-0 --empty --deterministic-id --pages source-download.pdf 2-11 -- friedmann-1922-original.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

Printed page 377 contains the title and received date; page 386 ends with the
concluding qualifications and Petrograd, May 29, 1922. The other papers in the
combined source download are excluded.

### Historical recovery note

The former PDF checksum
`fa09f9fdb3c853d0b4f63611eb6331794a2bb0f83914a67bdbdf162a285394eb` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
