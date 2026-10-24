# Anderson 1958 Source Audit

P. W. Anderson, *Absence of Diffusion in Certain Random Lattices*,
Physical Review 109 (1958), 1492-1505.
DOI: https://doi.org/10.1103/PhysRev.109.1492

The local `anderson-1958.pdf` is the original APS article, not a review or a
later localization theorem. Its fourteen pages include the original journal
pagination. The extracted `anderson-1958.txt` is a search aid; equations and
two-column reading order were checked against the page images.

SHA-256:

- PDF: `796c18ff1cb3941b59a7951994d7c62ccfcbf0e87cb0f5ccf881555aef810305`
- Text: `f602d8312e8efc99041caf5ce9391ea75752232a1140d943d308e7ef2b6bf01e`

## Spectral Return Review

Section V, pp. 1504-1505, was reread against the original page images.
Equation (87) extracts an energy-resolved amplitude from the Green function.
Equations (89), (91), and (92) retain the diagonal resolvent, selected pole
equation, and limiting imaginary-part reduction. The normalized locator,
not merely a finite unscaled imaginary self-energy, controls the residue.
Its finite nonnegative limit computes a positive weight `1/(1+X0)`.

The statement that this control remains valid as the lattice grows is a
separate requirement. The formal sufficient condition uses an eventual
uniform normalized-locator bound and convergence of the tracked pole weight.
It does not infer a disorder-dependent pole statement from an almost-sure
statement at every independently selected fixed energy, or assign a global
site-to-eigenstate correspondence.

The text after (87) describes a sum of squared energy-resolved amplitudes.
This is not an instantaneous coherent amplitude. The formal controls compute
an actual long-time mean in a two-site block and explicitly distinguish
degenerate energy grouping. They are not realizations of the full random
lattice and do not refute the paper's qualified localization conclusion.
The source-specific dynamical nontransport interpretation remains separate.

The printed (86) has `s=sigma+iE`, but multiplication by `i` gives
`is=i sigma-E`, not the `i sigma+E` denominator on the right of (88).
The formal resolvent uses that right-hand energy convention. A checked
diagnostic records the mismatch and the alternative negative-sign transform;
the original is not silently changed or treated as two consistent identities.

## Actual Site Dynamics Review

The original p. 1493 was reread and visually checked for the preparation at
zero and subsequent evolution, the orthogonal site basis, the frequency-unit
convention, and equation (1)'s exclusion of diagonal transfer terms. The
previous p. 1494 equation-(1) anchor has been corrected. The single-site
initial datum is stated in the Introduction and specialized on pp. 1493-1494.

The formal equation now uses derivatives of the actual amplitude on the
future-time domain and a defined summable hopping action. Hermitian
off-diagonal entries are explicitly required for the closed-Hamiltonian
realization, not attributed to an additional printed equation or inferred
from an isolated-system label. Local probability flow and finite-site norm
conservation follow from that dynamics. Infinite-site operator domains and
probability-sum interchange remain separate obligations.

Frozen amplitudes with fabricated derivatives, non-Hermitian one-way
evolution, and diagonal-only raw hopping are constructed controls. The
positive unbounded coherent lattice and independent three-site imaginary-
hopping client test actual dynamics; none is asserted to realize the full
random-disorder localization calculation. The archived PDF and text are
unchanged.
