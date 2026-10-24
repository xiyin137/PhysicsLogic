# Kohn-Sham 1965 Primary Source

W. Kohn and L. J. Sham, *Self-Consistent Equations Including Exchange and
Correlation Effects*, Physical Review 140 (1965), A1133-A1138.

- DOI: `10.1103/PhysRev.140.A1133`
- Local PDF: `kohn-sham-1965.pdf`
- Downloaded from the APS archival full-text endpoint:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysRev.140.A1133/fulltext`
- Crossref metadata: `crossref-metadata.json`
- SHA-256:
  `99685aebe6c51a23ffe4288394f8b8fa5dfe9fd33956348851d1a0354155c83b`

The local file is the original six-page journal article. No author TeX source
is known to be available.

## Finite-N Ground-State Reaudit

All six original pages were inspected in the archived scan. The PDF and its
checksum are unchanged. The ground-state refinement retains the following
source distinctions:

- A1133 equations (2.1)-(2.3): the imported exact density minimum and exact
  decomposition `E_xc = G - T_s` precede the local uniform-gas approximation.
- Equations (2.4)-(2.9): variations have fixed particle number; the local
  potential differentiates `n epsilon_xc(n)`; the kinetic operator has
  coefficient `-1/2`; occupied orbitals reconstruct the density. The formal
  realization makes complex spin norm-squares, normalization, orthogonality,
  weak domain conditions, noninteracting reference, and potential gauge
  explicit rather than relying on a real-orbital shorthand.
  Actual energy-integral domains along admitted variations and genuine
  scalar differentiability are explicit analytic obligations in the formal
  reconstruction, not replaced by totalized integral or derivative values.
- Equation (2.10): total energy is the occupied eigenvalue sum minus Hartree
  energy plus local exchange-correlation energy minus its potential mean.
  The source does not identify the eigenvalue sum with the total energy.
- Equations (2.18)-(2.19): the exchange-only Kohn-Sham potential is `2/3` of
  Slater's, with the uniform-gas calculation retained as an input.
- Equations (2.21)-(2.25): nonlocal Fock exchange with local correlation is
  an alternative approximation, not an exact identity for the universal
  functional. Density alone does not identify the kinetic energy of an
  arbitrary occupied family; the selected reference identification is an
  explicit formal obligation.
  The occupied-orbital Fock action and both exchange-energy integrals also
  retain their integrability requirements separately from the contraction.
- A1138 note added in proof: formal exactness uses the variation of the
  exact exchange-correlation functional. A known usable formula is not
  required as a premise of the conditional representation theorem. The
  author's separate statement about the absence of an explicit potential
  is source status, not a Lean proof of mathematical nonavailability.

The actual two-site quantum countermodels and three-site independent
consumer are added inference tests, not computations reported in the paper.
They do not establish continuum Coulomb existence, general representability,
local-density accuracy, or convergence of self-consistent iteration. The
spin, gradient, and rapid-oscillation extensions retain separate calculation
obligations and still need deeper realization. The subsequent thermal review
below preserves the scan's literal conventions separately from reconstruction.

## Thermal and Caloric Reaudit

The original scan's A1136 and A1137 were visually reinspected, including the
equations and surrounding fixed-number qualification. The PDF is unchanged.

- (3.1) imports Mermin's exact minimum for the grand potential at fixed
  temperature and chemical potential. The local approximate stationary
  density is not thereby the exact minimizing density.
- (3.2)-(3.5) decompose the internal functional `G = G_s + F_xc`, with
  `G_s = T_s - T S_s`, and approximate `F_xc` by the density-weighted
  uniform-gas free-energy difference. This is not a decomposition of the
  entire grand potential into two internal terms.
- (3.6)-(3.9) use the chemical potential in unrestricted density variation,
  the derivative of `n f_xc`, the effective complex one-particle equations,
  Fermi occupations, and adjustment of the mean particle number. The scan
  prints an upper summation limit `N` in (3.9). Exactly `N` normalized modes
  at strictly positive temperature cannot have total occupation `N` when
  every occupation is strictly below one. The formal realization distinguishes
  a complete available spectrum from the calibrated mean particle number.
  Its domain and representation inputs are explicit, not attributed as
  analytic proofs supplied by the paper.
- (3.10)-(3.12) remove the density-variation term only using stationarity
  together with particle-number conservation. For a path with changing mean
  number the Helmholtz slope retains chemical work. Entropy is the negative
  fixed-density partial derivative; it is not defined as the full path slope.
- The scan prints a plus in (3.13), `S = S_s + integral n partial_T f_xc`.
  Differentiating the same internal free energy instead gives a minus.
  The scan also prints a plus in (3.15) for `partial_T f_xc` in terms of
  the interacting-minus-noninteracting DOS. Since `f_xc = f - f_0` and
  `s = -partial_T f`, the thermodynamic reconstruction has the opposite
  sign. The two intermediate sign changes cancel in the leading coefficient
  displayed in (3.16)-(3.17). Lean keeps the literal equations distinct from
  the consistent reconstruction and tests compatibility, rather than assuming
  both signs as contradictory premises. No author-approved erratum is claimed.
- (3.14)-(3.17) distinguish the effective-spectrum DOS normalized per
  electron from the two homogeneous reference DOS functions. The formal
  reconstruction requires actual state-count derivatives and explicitly
  controlled entropy remainders and derivative remainders. A finite discrete
  spectrum alone is not a bulk low-temperature estimate, and an entropy
  asymptotic alone does not justify its derivative asymptotic.
- The exact-exchange thermal alternative is mentioned but not developed at
  A1137. The formalization does not supply that missing calculation.

The two-mode ensemble controls, changing-mean single mode, normalized
Gaussian-density sign diagnostic, oscillatory positive-entropy/heat path,
and independent three-mode consumer are new inference tests. They are not
computations reported in the paper or microscopic models of a specific metal.
The product probability law and summed mode entropy do not assert a completed
unbounded-operator or Fock-space entropy construction. Analytic existence,
representation, integral differentiation, and the controlled DOS estimates
remain explicitly supplied mathematical or physical inputs.
