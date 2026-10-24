# Bardeen-Cooper-Schrieffer 1957 Primary Source

J. Bardeen, L. N. Cooper, and J. R. Schrieffer, *Theory of
Superconductivity*, Physical Review 108 (1957), 1175-1204.

## Archived File

- `bcs-1957.pdf`: the publisher-hosted original article.

## Download Location

- APS full text:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysRev.108.1175/fulltext`
- DOI: `https://doi.org/10.1103/PhysRev.108.1175`

## Checksum

```text
f76a6f79b1497c0e82da0391e1c8e5da26fdc1547b5fa0317f703c72cb4bb1c9  bcs-1957.pdf
```

The original article is used for the paired-state, excitation-gap,
finite-temperature, thermodynamic, coherence-factor, electromagnetic, and
scope routes. Later textbook presentations are not substituted for the
paper's own assumptions or qualifications.

## Spatial Response Review

The original section-V pages 1192-1194 were reread and the scans of
1193-1194 visually checked. The static infinite-medium calculation fixes a
transverse gauge; a Meissner London coefficient concerns the nonzero
long-wavelength limit, not arbitrary finite-wavevector opposition. The
diamagnetic term is (5.14), the paramagnetic limit is (5.22), and the total
limit is (5.26). Equation (5.25) differentiates the finite-temperature gap
epsilon_0(T) with respect to beta. It does not differentiate the
zero-temperature gap as a constant. Footnote 36a retains the approximation
involving momentum-dependent cutoff effects and the assumed negligible
transverse collective contribution.

The new gap curves and response tensors are formal diagnostic models, not
the paper's microscopic solution. The original PDF and checksum are unchanged.

## Finite-Temperature Review

Section III, pp. 1184-1188, was reread on 2026-08-28; the complete scans of
1185-1187 were visually checked. Equations (3.13)-(3.16) retain the actual
occupations and entropy in the variational free energy. Equations
(3.19)-(3.25) supply the coherence probability, quasiparticle energy, and
Fermi occupation. Here the gap variable is epsilon_0, half the gap in the
single-particle density of states.

Equation (3.27) has divided by epsilon_0. Zero gap still solves the undivided
stationarity equation, including below Tc where it is not the minimum. The
critical equation (3.28) is obtained by a limit of positive-gap solutions,
not by dividing at a zero-gap endpoint. Kernel monotonicity, positive pair
response, and the actual variational derivative suffice to choose the two
equilibrium branches. Along this coherence/occupation family, with pair
amplitude P=N*gap*I, the derivative of (3.16) is
2*(gap-V*P)*P'. Omitting P' would instead use an auxiliary off-shell gap
potential. Minimization over all admitted variational states additionally
requires an explicit lower-bound reduction to this one-parameter family.
It is not a claim of exact many-body eigenstatehood.

The square-root expression (3.31) is a leading law as T approaches Tc from
below, not an exact equality at a freely selected finite temperature. The
formalization uses an actual ratio limit and a separate error budget for
the printed coefficient 3.2. A finite positive-temperature window, coverage
of that window by the physical temperature labels, and zero magnetic field
remain explicit. The normal state is a temperature-dependent state, not the
zero-temperature Fermi sea.

The heat jump requires the separate entropy and squared-gap derivative
calculation (3.45)-(3.49). The extension of thermal integration to infinity
is stated near (3.35). Retaining the finite phonon shell in the formalized
free energy gives the factor tanh(beta_c*cutoff/2) multiplying the leading
equation-(3.47) jump. The omitted fraction is positive and bounded by
2*exp(-beta_c*cutoff); it is not identically zero at a finite cutoff. This
finite-shell correction is a source-grounded reconstruction, not a new
equation attributed verbatim to the authors.

The original printed numerical references 3.2, 10.2, and 1.52 are retained
with distinct error budgets. The literal square-root curve with coefficient
3.2 has squared-gap slope coefficient 10.24, not 10.2. The diagnostic does
not declare an author-approved erratum or silently substitute modern values.
The comparison of the reported heat ratio uses an actual one-sided specific
heat limit, not a point derivative assigned at the discontinuity.

Actual near-critical polynomial free energies, a discontinuous endpoint
curve, a square-root curve with a nonzero subleading term, and an independent
variational-state client test the interfaces. They are not reconstructions
of the microscopic BCS solution. Integral estimates, kernel calculus, the
variational reduction, and the source heat calculation remain explicit
analytic inputs. The archived original PDF is unchanged.
