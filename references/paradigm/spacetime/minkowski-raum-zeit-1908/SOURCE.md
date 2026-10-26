# Minkowski 1908/1909 Primary Source

Hermann Minkowski, *Raum und Zeit*, lecture delivered at the 80th Assembly of
German Natural Scientists and Physicians in Cologne on 21 September 1908;
separate print from volume 18 of the *Jahresbericht der Deutschen
Mathematiker-Vereinigung*, B. G. Teubner, Leipzig and Berlin, 1909.

## Archived File

- `minkowski-1908-original-compressed.pdf`: losslessly optimized PDF-container derivative of the
  complete 26-page Carnegie Mellon University scan of the original German
  Teubner separate print. No pages or textual content were removed.

The uncompressed 12.4 MB CMU scan and a later English translation remain
local reading aids and are not tracked. The original German separate print is
the primary source for pagination and provenance.

## Download Location

- CMU persistent record:
  `http://doi.library.cmu.edu/10.1184/OCLC/05366489`
- CMU original PDF:
  `http://iiif.library.cmu.edu/file/Posner_530.11_M66R_1909/Posner_530.11_M66R_1909.pdf`
- CMU IIIF manifest:
  `http://iiif.library.cmu.edu/manifest/Posner_530.11_M66R_1909/manifest.json`
- Rights statement: No Copyright - United States,
  `http://rightsstatements.org/vocab/NoC-US/1.0/`

## Checksum

```text
91abe446eb179df3fbb804e0ab14dd409c979d461dcf7b83dd9ed904db75fa68  minkowski-1908-original-compressed.pdf
```

The formalization follows sections I-V. It distinguishes the finite-c group,
experimental motivation, world postulate, causal and proper-time geometry,
four-dimensional mechanics, point-charge electrodynamics, the qualified
gravity analogy, and the author's closing expectation of universal validity.

## Time Orientation and Calibrated Readings (2026-09-07)

The original section-I upper-hyperboloid construction and section III,
printed pp. 8-9 (scan pages 16-17), were re-read. The latter defines the
past and future null cones separately, gives their light-exchange direction,
and distinguishes invariant timelike order from variable spacelike order.

The selected `OriginalConeProperTimeReadout` previously allowed unrelated
positive timelike readings and did not require an admissible Lorentz boost.
Its order contract now includes positive c, |beta| < 1, positive gamma,
gamma^2 (1-beta^2) = 1, identification of the first time with the selected
timelike separation, and the actual boost formula for the second time.
The same boost is used for the spacelike comparison. The existing 3/5, 5/4
numerical witness remains valid; two counterexamples reject unrelated time
labels and an inadmissible boost reproducing the selected spacelike value.

`tests/consumer/PhysicsLogicConsumer/LightConePropagation.lean` supplies
independent (ct,x) geometry. It tests the future cone, the quadratic interval,
boost orientation, and signal exclusion under an explicit speed bound. Its
unrestricted-future relation shows that the abstract `FinitePropagation`
predicate alone need not impose any numerical speed limit. These are logical
diagnostics, not historical measurements, a construction of signal devices,
or a universal coordinate realization of the paper's abstract relations.
The original geometric calculations remain explicit source hypotheses.
Human semantic review is pending.

## Worldpoint Coordinates and Cone Interiors (2026-09-07)

Section III, printed p. 8, uses all three spatial coordinates in the null
equation and distinguishes its t<0 and t>0 branches from the regions bounded
by them. The timelike hyperboloid is inside the future region, not on its
null boundary. The continuation on p. 9 supplies invariant timelike order.

`Papers/Minkowski1908/CausalCoordinates.lean` now interprets every worldpoint
pair in time and Euclidean three-space. The physical inputs are positive c,
a bijective global chart, exact spacelike and causal-reach meanings, and a
one-way direct-light condition. The main paper additionally identifies that
chart with its own first-frame coordinate values. These are explicit source
geometry inputs, not a derivation of physical spacetime from observations.

The old setup used its timelike interior points as direct-light endpoints.
Separate `pastLightPoint` and `futureLightPoint` fields repair that conflation;
the strict-interior and null properties imply that the respective endpoints
are distinct. A concrete coordinate witness jointly realizes both interiors,
both null boundaries, and a transverse spacelike point. Stationary causal
signals and a longitudinal-only cone retain nonvacuous relational laws but
fail the direct-light and full spatial interpretations respectively.

Only the causal-coordinate sector in one selected inertial frame is realized
here. The selected numerical proper-time/boost readout does not establish a
universal interpretation of worldline derivatives, forces, or frame changes.
Human semantic review remains pending.

## Replacement provenance, 2026-10-25

The user-approved replacement of `minkowski-1908-original-compressed.pdf` is a
newly reproducible derivative of the original scan, installed in the configured
reference cache. It contains 26 pages (13,036,568 bytes).

- Source download: <http://iiif.library.cmu.edu/file/Posner_530.11_M66R_1909/Posner_530.11_M66R_1909.pdf>
- Download SHA-256: `83efd2d83fc0845d64013464331c651407ad65bc8eed341687ba4610cf41ca1d`
- Selected source PDF pages (one-based, inclusive): 1-26.
- Retained printed pagination: lecture pages 1-14 plus covers and paratext.
- Current PDF SHA-256: `91abe446eb179df3fbb804e0ab14dd409c979d461dcf7b83dd9ed904db75fa68`

Reproduction uses qpdf 12.4.2. The verified run invoked its official QPDFJob C
API from the pikepdf 10.17.0 distribution with the same arguments as this
command. Save the source URL as `source-download.pdf`, verify its download
checksum above, then run:

```sh
qpdf source-download.pdf --object-streams=generate --deterministic-id minkowski-1908-original-compressed.pdf
```

The PDF passed `qpdf --check`; a second deterministic extraction reproduced the
current checksum. Every selected page's decoded content streams, image streams,
forms and page boxes were compared with the source. Rendered boundary pages
were inspected by the recovery agent. These artifact checks do not establish
human semantic review of the physics or Lean formalization.

All 26 scan pages, including covers and publisher advertisements, are retained.
The lecture starts on scan page 9 and ends on scan page 22, printed page 14.
This is lossless PDF-container optimization; the historical compression recipe
is unknown.

### Historical recovery note

The former PDF checksum
`e8c8f8b5a31d03d93ba2c215287dc935ba098d8461a7da77c209f2432a4725b0` is retained
only as historical recovery evidence; it is not the current artifact checksum.
The former bytes were not recovered. Default qpdf output was observed to vary
in its PDF IDs, but this does not prove that IDs alone explain the unavailable
former file. The current derivative uses `--deterministic-id`.
