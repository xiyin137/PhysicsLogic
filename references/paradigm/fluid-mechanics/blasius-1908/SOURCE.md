# Blasius 1907/1908 Source Record

## Original primary work and recovered scan

Heinrich Blasius, *Grenzschichten in Fluessigkeiten mit kleiner Reibung*,
inaugural dissertation, University of Goettingen, printed by B. G. Teubner,
Leipzig (1907). The scientific text comprises 37 pages, numbered [3]-39;
the first argument page has no printed numeral. The related journal
publication is *Zeitschrift fuer Mathematik und Physik* 56 (1908), pp. 1-37.
Dissertation and journal page numbers must not be conflated.

On 2026-10-25 the missing Berkeley/Google PDF was replaced, with user
authorization, by an unmodified public color scan of the same 1907
dissertation hosted in Ulrich Stein's Blasius engineering-history collection.
The collection page links it explicitly as the 1907 dissertation and gives
the university and publisher; the scanned title page independently confirms
the title, author, Goettingen dissertation, Teubner, and 1907.

- collection page: `https://www.stein-ulrich.de/Blasius/forschungT3.php`
- actual PDF URL:
  `https://www.stein-ulrich.de/Blasius/doc/Grenzschichten_1907.pdf`
- local file: `1908_blasius_grenzschichten_original.pdf`
- current SHA-256:
  `96277168b07eaa1635872a94e04e9b2ace6082feb9110723601b77d8f743469c`
- bytes: 3,471,247; PDF pages: 20, each a two-page spread
- retrieval date: 2026-10-25; operation: direct byte-for-byte download,
  with no extraction, recompression, page splitting, or OCR replacement

Reproduction command (requires curl; the resulting bytes must match the
SHA-256 above):

```sh
curl --fail --location 'https://www.stein-ulrich.de/Blasius/doc/Grenzschichten_1907.pdf' --output 1908_blasius_grenzschichten_original.pdf
```

PDF spread 1 contains a blank verso and the title; spread 2 contains the
examination leaf and the opening argument page [3]. For every printed page
`p` from 3 through 39, the PDF spread is `floor(p/2)+1`: even pages are on
the left, odd pages on the right. Thus spread 3 is pp. 4-5, spread 4 is
pp. 6-7, spread 5 is pp. 8-9, spread 18 is pp. 34-35, and spread 20 is
pp. 38-39. All 37 scientific pages are present through Figure 12 and the
final sentence. This copy omits the curriculum vitae and library end matter
present in the previous Berkeley artifact; those are not part of the
scientific argument.

The scan has handwritten annotations, including crossed-through printed
`c_6 = 814823115` and `c_7 = 255164849103` on dissertation p. 8 with
handwritten alternatives beneath. The original printed values remain
legible and agree with the preserved Berkeley search text. The handwriting's
author and date are unverified; it is not promoted to an authorial correction
or a formalization premise. The scientific pages have been checked for
sequence, page boundaries, visible text/tables/figures, and correspondence
to the existing edition's key anchors, not certified as a new human semantic
review of the Lean development.

## Pagination concordance and source-anchor audit

The historical original-page anchors predominantly refer to the 1907
dissertation. They remain interpretable against this same-edition scan:

| Topic | Dissertation printed pages | Recovered PDF spreads | Journal printed pages |
| --- | --- | --- | --- |
| Introduction, potential-flow and small-friction setup | [3]-4 | 2 right-3 left | 1-2 |
| Order counting, curvature, reduced equations and wall conditions | 4-6 | 3-4 left | 2-4 |
| Separation discussion and Part I opening | 6 | 4 left | 4 |
| Similarity variables and profile equation | 7-8 | 4 right-5 left | 5-6 |
| Matched expansions, error bounds and drag | 8-15 | 5-8 | 6-13 |
| Steady separation (Part II) | 15-21 | 8 right-11 right | 13-19 |
| Impulsive start (Part III) | 22-27 | 12-14 | 20-25 |
| Accelerated start (Part IV) | 28-35 opening | 15-18 right | 26-33 opening |
| Negative -2.34 / -2.08 reports and about-ten-percent appraisal | 34-35 | 18 | 32-33 |
| Cylinder applications (Part V), including final figure | 35-39 | 18 right-20 right | 33-37 |

This is a locator concordance, not an assertion of word-for-word or numerical
identity between editions. The journal edition changes some near-wall series
coefficients. A journal scan was therefore not installed as a silent substitute.

The 2026-10-25 audit searched Blasius references in repository Lean sources,
Markdown documentation, JSON metadata, and tests. Existing `SourceMap.lean`
locators mix pagination systems: introduction `pp. 1-2` and reduction
`pp. 2-4` align with the journal, while similarity `pp. 7-8`, drag `p. 15`,
and accelerated-start `pp. 34-35` align with the dissertation. Whole-paper
`pp. 1-37` and Part V `pp. 35-37` do not describe the dissertation's full
scientific span [3]-39 and Part V 35-39. These pre-existing locator issues
are explicitly recorded here; repository Lean expressions and physics
meanings were not changed during artifact recovery. Use the topic and
edition-specific table above when resolving these historical locators.

## Historical recovery note

The unavailable prior artifact was the 48-PDF-page Google scan of the
University of California, Berkeley copy, cataloged at
`https://books.google.com/books?id=1lFIAQAAMAAJ`.
Its historical SHA-256 was
`4b725919f174156731dd59bc874307fc7bfb582b55d9b2a377c62ef626e68410`.
This is a historical hash, not the accepted hash of the current PDF.
The prior record's claim that its dissertation pagination was 1-37 was
incorrect: its retained OCR also records printed [3]-39. The original
Berkeley PDF bytes were not recovered. Its existing OCR is preserved as a
historical search derivative, not a fresh extraction of the current scan.

## Official translation

H. Blasius, "The Boundary Layers in Fluids with Little Friction," translated
by J. Vanier, National Advisory Committee for Aeronautics, Technical
Memorandum 1256 (1950), 57 numbered translation pages.

- NASA record: `https://ntrs.nasa.gov/citations/20050028493`
- NASA PDF:
  `https://ntrs.nasa.gov/api/citations/20050028493/downloads/20050028493.pdf`
- local file: `1950_naca_tm_1256_translation.pdf`
- PDF pages: 58
- SHA-256:
  `4e651d3e07cb33b44e17ec4b7448a3620edc7e8365b11d2d64a4595e2d23071f`

The translation is a reading aid, not a substitute for the German original.
Its old linearized PDF has inconsistent hint-table metadata, but independent
parsing and rendering recover all 58 PDF pages and all 57 numbered text
pages.

## Search text

The layout-preserving text extractions are retained for source search and
route drafting. The German text is the unchanged historical Berkeley/Google
dissertation extraction, not OCR generated from the recovered color scan. They are not independent sources, and equations and numerical
constants must be checked against rendered pages.

- `1908_blasius_grenzschichten_original.txt`
  SHA-256:
  `64a4310e1d4638b55c4f100cc5efef53522c0fd703dc2f06fb8a418e10ec3e16`
- `1950_naca_tm_1256_translation.txt`
  SHA-256:
  `634652dde4b0eacf54c43edecec1ea06015ab071167bc7ea7331dc81486e8bbd`

## Recovery validation (2026-10-25)

All 20 recovered dissertation PDF spreads were rendered with Poppler and
inspected for page sequence and visible content; printed [3]-39, the title,
examination leaf, tables and Figures 1-12 are present. Boundary and key-anchor
pages were inspected at larger resolution. Independent pypdf parsing decoded
an image on every page. qpdf 12.4.2 reports only stale linearization hint-table
metadata (shared-object offsets/identifiers); it completes with warnings,
and independent parsing and rendering recover every spread. The downloaded
PDF is preserved without repairing or rewriting those bytes.

The earlier record reports that all 58 NACA PDF pages were rendered and
inspected, covering its 57 numbered text pages and twelve figures. This
recovery did not repeat or expand that historical translation review.

The recheck notes below are retained historical development notes. Their
dissertation page anchors can be resolved using the concordance above.
Retrieval, checksum verification and visual completeness checks do not
constitute human semantic approval of the formalization.

## Actual-Field Reduction Recheck

Original pp. 3-7 were re-read and pp. 4-5 visually inspected for the
actual-field refinement. Blasius imports Prandtl's program explicitly.
His full and retained equations include time derivatives; the stationary
wall does not make the fluid motion steady. Continuity gives the normal
velocity order under the selected longitudinal scaling, and the streamwise
viscous second derivative is omitted while normal diffusion is retained.

The normal curvature term on p. 5 is proportional to rho*u^2/r, not the
third power suggested by imperfect OCR. Its pressure gradient can be of
order one while pressure variation across the thin strip is first order.
The planar second-order estimate therefore requires a separate curvature
restriction. The printed tangential equation also uses the outer Euler
acceleration U_t + U*U_x.

The new Lean finite-error bounds state actual derivative regularity,
discarded-term controls, and edge-pressure calibration as explicit
sufficient inputs. Neither small pressure variation nor formal order
counting is promoted to a rigorous uniform gradient estimate or convergence
of full-flow solutions. The leading-coordinate curvature balance is an
input, not a proved general curvilinear Navier-Stokes formula. At that historical recheck,
archived artifact hashes were unchanged; the PDF recovery above supersedes
that artifact hash.

## Accelerated-Start Comparison Recheck

Original printed pp. 34-35 were reread and visually inspected. The displayed
values are negative: t^2 w'(x) = -2.34 before the added correction and -2.08
after it, for the symmetric body's rear point where w w'' = 0. OCR omits
those minus signs. The following about-ten-percent appraisal compares these
truncations and is not a strict bound relative to an exact flow solution.
The reported magnitudes give relative changes 1/8 against the corrected
report and 1/9 against the earlier one. With a common negative gradient,
their squared-time ratio is 9/8; it is not a ratio of the times themselves.
The new formal comparison keeps the rounded-report status and requires a
separate corrected-to-target estimate. At that historical recheck, artifact hashes were unchanged; the PDF
recovery above supersedes that artifact hash.

## Similarity Reduction Recheck

Original printed pp. 7-8 were reread and visually checked on 2026-08-31.
The source has `xi=sqrt(rho*U/k)*y/(2*sqrt(x))`,
`psi=sqrt(k*U/rho)*sqrt(x)*zeta(xi)`, `u=U*zeta'(xi)/2`, and
`v=sqrt(k*U/rho)*(xi*zeta'-zeta)/(2*sqrt(x))`. Its profile equation is
`zeta*zeta''=-zeta'''`; the wall values are zero and the far-field slope
is two. Here `k` is dynamic, not kinematic, viscosity.

Page 7 refers to the problem and its solution being mapped into themselves.
The reconstruction therefore keeps selection of the similarity solution
explicit. It does not infer uniqueness or solution invariance merely from
covariance of the equations. Page 8 separately introduces near-wall and
far-field expansions and their matching, which remain later calculation
inputs. The new Lean route derives the original ODE and boundary conditions
from the actual selected fields, including the one-sided wall endpoint.

The linear shear, exponential trial profile, and independent suction layer
are constructed diagnostic models, not additional solutions attributed to
the original paper. They do not challenge the full flat-plate boundary-value
problem's uniqueness. At that historical recheck, the original PDF and text hashes were unchanged.
The PDF recovery above supersedes the PDF hash; the historical text remains
unchanged.
