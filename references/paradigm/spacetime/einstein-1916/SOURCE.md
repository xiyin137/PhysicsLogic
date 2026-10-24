# Einstein 1916 Primary Source

Albert Einstein, *Die Grundlage der allgemeinen Relativitätstheorie*,
Annalen der Physik 49 (1916), 769-822.

## Archived File

- `einstein-1916.pdf`: scan of the original German article archived by the
  University of Augsburg's Annalen der Physik historical collection.

## Download Locations

- University scan:
  `https://www.physik.uni-augsburg.de/annalen/history/einstein-papers/1916_49_769-822.pdf`
- DOI: `https://doi.org/10.1002/andp.19163540702`

## Checksum

```text
6047abb32c5b0bc23d4e954415133cd92a8a415c5ab9347d6a2ef205f84a45a8  einstein-1916.pdf
```

Sections 2-3 anchor the distinction between equivalent reference-system
descriptions and generally covariant equation form. Sections 13-18 anchor
the separate claim that the metric quantities obey field equations coupled
to material energy. The tensor calculations are not reconstructed here.

## Coordinate Conservation Review

The original scan was visually reviewed at journal pp. 805-810. Equation
(49a), on p. 806, uses inward normal components and therefore has positive
inward flux as the rate of change of enclosed charge. Equations (52a) and
(55), on pp. 808-809, use the same metric/connection expression: differentiating
the sourced equation and applying the separate identity gives (56). The
paragraph following (56) expressly reuses the integration argument from
(49a) for the total matter-plus-gravity complex.

`CoordinateBalance.lean` retains actual coordinate derivatives and volume
and surface integrals. The selected differentiated field equation, identity,
regularity, differentiation-under-integral, and Gauss inputs are explicitly
separated. A fixed-volume balance law is not unconditional constancy of
charge, and no tensorial transformation law for the gravitational
pseudotensor is inferred. The current-level diagnostics do not assert a
full metric solution or supply missing boundary geometry.
