# Blasius 1907/1908 Source Record

## Original primary work

Heinrich Blasius, *Grenzschichten in Fluessigkeiten mit kleiner Reibung*,
inaugural dissertation, University of Goettingen, printed by B. G. Teubner,
Leipzig (1907), 37 numbered text pages. The same work appeared in
*Zeitschrift fuer Mathematik und Physik* 56 (1908), pp. 1-37.

The archived PDF is a full scan of the original 1907 Teubner dissertation
from the University of California, Berkeley copy digitized by Google Books.
It contains the title and examination leaves, all 37 numbered pages, the
author's curriculum vitae, and library end matter.

- stable catalog page:
  `https://books.google.com/books?id=1lFIAQAAMAAJ`
- local file: `1908_blasius_grenzschichten_original.pdf`
- PDF pages: 48; printed argument pages: 1-37
- SHA-256:
  `4b725919f174156731dd59bc874307fc7bfb582b55d9b2a377c62ef626e68410`

This original dissertation is the canonical primary source used for claim
and inference anchors. Its argument and pagination are those of the 1908
journal publication cited in the literature.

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
route drafting. They are not independent sources, and equations and numerical
constants must be checked against rendered pages.

- `1908_blasius_grenzschichten_original.txt`
  SHA-256:
  `64a4310e1d4638b55c4f100cc5efef53522c0fd703dc2f06fb8a418e10ec3e16`
- `1950_naca_tm_1256_translation.txt`
  SHA-256:
  `634652dde4b0eacf54c43edecec1ea06015ab071167bc7ea7331dc81486e8bbd`

## Visual verification

All 48 pages of the German scan and all 58 pages of the NACA scan were
rendered and inspected. The original is complete from its title through
printed page 37 and includes every table and figure. The translation is
complete from its cover through numbered page 57 and reproduces all twelve
figures.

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
input, not a proved general curvilinear Navier-Stokes formula. Original
archived artifact hashes are unchanged.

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
separate corrected-to-target estimate. Archived artifact hashes are unchanged.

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
problem's uniqueness. The archived original PDF and text hashes are unchanged.
