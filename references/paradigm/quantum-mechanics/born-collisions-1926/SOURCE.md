# Max Born, Quantenmechanik der Stossvorgaenge (1926)

## Primary source

Max Born, "Quantenmechanik der Stossvorgaenge," *Zeitschrift fuer Physik*
38 (1926), 803-827. Received 21 July 1926.

- DOI: <https://doi.org/10.1007/BF01397184>
- Publisher record: <https://link.springer.com/article/10.1007/BF01397184>
- Original-volume archive record:
  <https://archive.org/details/zeitschrift-fur-physik-vol-38>
- Archived file: `born-1926-original.pdf`
- SHA-256:
  `d6ef4b69339cac4edaea5752b287651bff407afd89a12808c8ed9e51c833b997`
- Pages: 25
- Size: 894,620 bytes

The publisher PDF endpoint is subscription-gated. The retained file is an
exact extraction of journal pages 803-827 from the Internet Archive scan of
the original 1926 volume. The source volume's PDF pages 821-845 were extracted
with `qpdf`; the first retained page carries journal page 803 and the last
carries journal page 827.

No author TeX source exists. A later English translation was consulted locally
for reading but is not retained as the primary source and is not used for
source-map pagination.

## Formalization scope

The active formalization uses the full paper rather than the preliminary
five-page communication. Source anchors refer to the original journal pages
and distinguish:

- periodic discrete-state weights and ensemble frequencies;
- continuum normalization and momentum-cell weights;
- one-dimensional asymptotic channels and flux balance;
- three-dimensional directional scattering weights;
- elastic and inelastic collision calculations;
- excitation thresholds and de-excitation channels;
- the tentative noncentral dipole approximation and its failures;
- qualitative diffraction evidence with deferred quantitative testing;
- practical indeterminism without exclusion of hidden parameters;
- the expected but unresolved radiation extension.

The historical source record documented download and verification on
2026-06-13. The current replacement is documented below.

## Replacement provenance, 2026-10-25

The user-approved replacement of `born-1926-original.pdf` is a newly
reproducible derivative of the original scan, installed in the configured
reference cache. It contains 25 pages (894,620 bytes).

- Source download: <https://archive.org/download/zeitschrift-fur-physik-vol-38/Zeitschrift%20f%C3%BCr%20Physik%20vol%2038.pdf>
- Download SHA-256: `8afe5d4d68e9d4880756ec619dbca7fb46c0874952c3ba84113717d08c3b7025`
- Selected source PDF pages (one-based, inclusive): 821-845.
- Retained printed pagination: 803–827.
- Current PDF SHA-256: `d6ef4b69339cac4edaea5752b287651bff407afd89a12808c8ed9e51c833b997`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --warning-exit-0 source-download.pdf --deterministic-id --pages . 821-845 -- born-1926-original.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

Printed pages 803 and 827 establish the boundaries of the full 25-page German
article. The source document metadata is retained by the command above; no
later translation or preliminary communication is substituted.

### Historical recovery note

The former PDF checksum
`fa2688a569f7196adddb5011e2bbc5517783bd419a2fb45d1b9e6606584e02c3` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
