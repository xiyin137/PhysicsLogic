# Prandtl 1904 Source Record

## Primary paper

Ludwig Prandtl, "Ueber Fluessigkeitsbewegung bei sehr kleiner
Reibung," in *Verhandlungen des dritten Internationalen
Mathematiker-Kongresses in Heidelberg vom 8. bis 13. August 1904*,
B. G. Teubner, Leipzig (1905), pp. 484-491.

The archived German PDF is an eight-page extraction from the International
Mathematical Union's scan of the original proceedings:

- proceedings source:
  `https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1904/ICM1904.ocr.pdf`
- extracted PDF pages: 494-501 of the scan, corresponding to printed pages
  484-491
- local file: `prandtl-1904-original-german.pdf`
- SHA-256: `6e5abc7d47c999353b0c187f431c08e49b8c4737c006eb6555770bbb17e620fb`

The original paper refers to a separately bound photographic plate. The IMU
scan does not include that plate. Its twelve photographs are retained in the
official NACA translation below.

## Official translation

L. Prandtl, "Motion of Fluids with Very Little Viscosity," translated by
Dwight M. Miner, National Advisory Committee for Aeronautics, Technical
Memorandum No. 452 (1928), pp. 1-10 and figures.

- NASA source:
  `https://ntrs.nasa.gov/api/citations/19930090813/downloads/19930090813.pdf`
- local file: `prandtl-1904-naca-translation.pdf`
- SHA-256: `cf25f6f5e223db05a1af2554084e327de69e48b8a123b7707e2ddc4455f057cd`

The translation is retained as a reading aid and for the photographic plate.
It is not treated as a replacement for the original German primary source.

## Search text

The two `.txt` files are layout-preserving `pdftotext` extractions used for
search and source-map drafting. They are not independent sources. OCR errors,
especially in equations and the NACA scan, must be checked against the PDF.

## Visual verification

All eight pages of the German paper and all eighteen pages of the NACA scan
were rendered and inspected. The German article is complete from its title
through printed page 491. The NACA file contains its cover and reproduction
notice, ten translated text pages, line figures, and the twelve-photo plate.

## Actual-Field Reduction Recheck

The German original pp. 486-487 was re-read and its equations visually
checked for the actual-field refinement. The source assigns second order
to the viscosity coefficient and first order to layer thickness and normal
velocity, retains the short-surface-path qualification, and neglects
streamline curvature and transverse pressure differences. The displayed
pair on p. 487 is steady and planar. Wall adherence does not itself require
a stationary wall.

The Lean residual identity uses actual derivatives of the selected fields.
Bounds on discarded streamwise diffusion, mixed pressure derivatives, and
edge-pressure-gradient mismatch are explicit sufficient conditions added
to make the approximation commitments precise. They are not attributed to
Prandtl as a proved uniform Navier-Stokes limit. Small pressure values do
not, without additional longitudinal control, justify matching their
streamwise derivatives. That historical recheck did not change the PDF or extracted text; the
current PDF replacement is documented below.

## Singular-Limit Scope Recheck

The original German pp. 486-488 were reread and visually inspected for wall
adherence, second-order viscosity, first-order thickness/normal velocity,
the steady planar equation pair, and the stronger separated-flow-pattern
claim. The new exponential suction family is an independently constructed
diagnostic, not a source-printed solution. Its checked full balances and
actual pointwise/uniform limits replace two unrelated scalar assignments.
Its normal boundary value varies with the small parameter; it neither
models an impermeable wall nor proves a fixed-boundary-data inviscid limit.
The source's separated-wake and flow-pattern-transfer inputs remain separate.

## Fixed Impermeable Boundary Diagnostic

Original pp. 486-488 were re-read, with the steady momentum equation on p. 487
visually checked. A separate independent consumer now uses the nondimensional
periodic field `exp(-y/epsilon) cos(t-y/epsilon)` with density one and viscosity
`epsilon^2/2`. Normal velocity is zero, wall velocity is `cos(t)` for every
parameter, and the actual profile tends to the resting outer fluid at infinity.
These are fixed boundary data, unlike the suction family. No initial profile
is fixed across this family, and it is not attributed to Prandtl as his solution.

The checked full balances retain time acceleration. Deleting that term leaves
a nonzero steady residual, so the diagnostic cannot stand in for the displayed
steady reduction. Its pointwise and uniform-away limits, moving interior
observation, and wall-shear/inner-diffusion contrast test the distinction between
small viscosity and uniformly negligible viscous effects. They do not prove
the source's separated-flow-pattern claim or a general inviscid-limit theorem.

## Replacement provenance, 2026-10-25

The user-approved replacement of `prandtl-1904-original-german.pdf` is a newly
reproducible derivative of the original scan, installed in the configured
reference cache. It contains 8 pages (816,788 bytes).

- Source download: <https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1904/ICM1904.ocr.pdf>
- Download SHA-256: `b6de32319f83be506329a2a711c76d41d5e256de45f557ec7a91c66edb5169e3`
- Selected source PDF pages (one-based, inclusive): 494-501.
- Retained printed pagination: 484–491.
- Current PDF SHA-256: `6e5abc7d47c999353b0c187f431c08e49b8c4737c006eb6555770bbb17e620fb`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf --warning-exit-0 --empty --deterministic-id --pages source-download.pdf 494-501 -- prandtl-1904-original-german.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

The title and final printed page 491 were inspected. The separate photographic
plate is absent from this IMU scan; the NACA translation remains the documented
reading aid for that plate.

### Historical recovery note

The former PDF checksum
`1bdf75e2941c68c55a6989e472b821aecaa723f10cced48b4a3b1df69c4270c0` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
