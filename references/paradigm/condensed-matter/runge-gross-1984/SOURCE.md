# Runge-Gross 1984 Primary Source

Erich Runge and E. K. U. Gross, *Density-Functional Theory for
Time-Dependent Systems*, Physical Review Letters **52** (1984), 997-1000.

- DOI: `10.1103/PhysRevLett.52.997`
- Local PDF: `runge-gross-1984.pdf`
- Extracted reading text: `runge-gross-1984.txt`
- APS version-of-record endpoint:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysRevLett.52.997/fulltext`
- Retrieved from the American Physical Society on 2026-06-15.
- SHA-256 of `runge-gross-1984.pdf`:
  `09aeb6e1fe2b5b7989f643b1fc9faa8ede19004b551400def657fb1933054f7d`
- SHA-256 of `runge-gross-1984.txt`:
  `763c294f87f99b90eea088599bcdbd027216c98f3cba84eaa9715c7a45582051`

The PDF is the original four-page journal article and supplies stable source
pagination. No author TeX source is known to be available. The extracted text
is a reading aid only.

## Formalization Scope

The formalization must keep distinct:

- the fixed initial state, common interaction, and time-analytic potential
  domain of theorem 1;
- literal potential equality from equivalence modulo an additive function of
  time, and wave-function equality from equivalence modulo a time-dependent
  phase;
- the current-density derivative calculation, continuity equation, and
  boundary-term reductio used to distinguish densities;
- invertibility of the potential-to-density map on the declared
  v-representable domain from unrestricted density representability;
- the density-functional hydrodynamic equations of theorem 2;
- the stationary density-action principle of theorem 3 from a minimum
  principle, which the paper explicitly says is unavailable, while retaining
  equation (10)'s universal-action and external-potential decomposition;
- the exact time-dependent effective single-particle construction of theorem
  4 from any practical approximation to its unknown functionals; and
- the fixed-initial-density scope and interaction dependence;
- the conditional extension in which initial states range over nondegenerate
  ground states, the extended map is invertible, theorems 2-4 retain their
  form, and the stationary ground-state limit is recovered; and
- the exact equivalence of the three schemes and the open size of the
  v-representable density domain.

Imported differentiability, commutator, continuity, integration-by-parts,
functional-variation, and effective-orbital calculations remain explicit
theorem hypotheses. The local Lean development does not claim to repair or
replace their mathematical proofs.
