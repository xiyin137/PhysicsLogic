# Section 07: Superstring perturbation theory: the general formalism

- Status: source-claim package layer retired; theorem-bearing substrate in progress
- Source page start: 137
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/SuperstringPerturbation.lean`

## Reading Summary
- Extracted the superconformal-gauge superstring amplitude setup with supermoduli
  integration and FP insertions (`gchiex`, `tnuinteg`, `delfpsuper`,
  `superampprescnl`, `gnuma`), including even/odd moduli counting relations.
- Extracted reformulation on super Riemann surfaces (SRS) with transition-map
  constraints (`scgau`, `ggepki`, `scatransfchar`, `splittrans`) and explicit
  worldsheet diffeomorphism/reparameterization invariance of the formalism.
- Extracted SCFT deformation package on SRS (`deltpre`, `deltsup`) and puncture
  treatment: NS puncture/PCO relations (`nspuncmoduli`, `vphipicraise`,
  `vzeropicrais`) and Ramond-sector coordinate constraints (`vgramon`,
  `simprpunctrans`, `ramooddtransmap`).
- Extracted supermoduli-space dimension and integration data
  (`doddcount`, `discgluingoddmod`, `berezianform`, `codimoneint`), including
  codimension-one boundary/gluing corrections.
- Extracted superstring unitarity/factorization near degenerations via
  super-plumbing fixtures (`supplumb`, `ramondplumb`, `ampnearxxbsuper`,
  `factofrakn`, `loopfrakn`).
- Extracted PCO formalism and BRST relations (`pcoregdef`, `superamppco`,
  `brstomgpco`), plus spurious-singularity control from determinant/theta
  structure (`thetabetadic`, `betamodzer`, `betazmdet`) and the full contour
  with vertical integration (`verttaut`, `vertamp`, `fullpcoconts`, `pcocompat`).

## Candidate Formalization Units
- `WorldsheetSpinParity` and positive-genus spin-structure count formulas.
- `supermoduliEvenRealDimension`, `supermoduliBerezinianEvenDegree`, and local
  plumbing dimension checks.
- `supermoduliOddComplexDimension`, `requiredHolomorphicPcoCount`, local
  odd-moduli checks, and exported PCO picture-balance facts.
- `diagonalOneOneBerezinian` for split `1|1` transition Jacobians.
- `superPlumbingEvenCoordinate`, `superPlumbingCylinderLength`, and regulated
  superstring channel propagators.
- `BetaGammaZeroModeMatrix`, `PcoCoordinatesNondegenerate`, and the determinant
  formula for beta-gamma zero-mode delta integrals.
- `pcoDifferentialInsertion`, `verticalPcoEndpointContribution`, and
  `verticalCompletedPcoContour` for local PCO-coordinate changes and
  codimension-one vertical interpolation.

## Hardening Notes
- Replaced the previous package/`StringSourceClaim` layer in
  `PhysicsLogic/StringTheory/SuperstringPerturbation.lean` with finite Lean
  formulas plus exported theorem content for reusable parity, picture-balance,
  cylinder-positivity, denominator, and PCO-contour coherence facts.
- Formula-unfolding identities for supermoduli dimensions, local plumbing maps,
  Berezinians, propagator denominator recovery, beta-gamma determinants, and
  theta-denominator cancellation are retained as anonymous local `example`s,
  not public theorem exports.
- Consulted `references/stringbook/string notes.tex` lines 3759-4480 before the
  rewrite.  The encoded facts now correspond to the explicit Section-07 formulas
  for spin-structure counts, `d_o = 2h-2+n_NS+n_R/2`, PCO replacement
  `X-dxi`, beta-gamma determinant denominators, plumbing maps, and
  vertical-integration endpoint corrections.
- The file deliberately does not claim the full supermanifold integration
  theorem, SCFT OPE derivation of the PCO, or analytic removal of all spurious
  singularities.  Those remain future theorem-bearing frontiers.

## Retired Source/Support Boundaries
- Retired source/support boundary: `stringSuperPerturbativeGaugeFixingSupermoduli`.
- Retired source/support boundary: `stringSuperPerturbativeSrsReparameterization`.
- Retired source/support boundary: `stringSuperPerturbativeOddModuliCounting`.
- Retired source/support boundary: `stringSuperPerturbativeBerezinianIntegration`.
- Retired source/support boundary: `stringSuperPerturbativePlumbingFactorization`.
- Retired source/support boundary: `stringSuperPerturbativePcoFormalism`.
- Retired source/support boundary: `stringSuperPerturbativeSpuriousSingularityControl`.
- Retired source/support boundary: `stringSuperPerturbativeVerticalIntegration`.

## Subsections
- [x] 7.1 Superconformal gauge with supermoduli (p.137)
- [x] 7.2 Reformulation in terms of super Riemann surfaces (p.139)
- [x] 7.3 Superconformal field theory on a SRS (p.142)
- [x] 7.4 The supermoduli space (p.147)
- [x] 7.5 Unitarity of superstring amplitudes (p.152)
- [x] 7.6 The picture changing operator formalism (p.154)
- [x] 7.7 PCO from supermoduli and spurious singularities (p.157)
- [x] 7.8 The full PCO contour with vertical integration (p.159)

## Subsubsections
- [x] 7.3.1 Even and odd spin structures (p.143)
- [x] 7.3.2 NS punctures (p.143)
- [x] 7.3.3 R punctures (p.146)
- [x] 7.4.1 Odd moduli (p.147)
- [x] 7.4.2 Integration (p.149)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Source/support boundaries triaged for typed Lean migration
