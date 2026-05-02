# Section 06: Quantization of superstrings

- Status: extraction complete; package layer retired for theorem-bearing RNS substrate
- Source page start: 117
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/SuperstringQuantization.lean`

## Reading Summary
- Extracted the super-Polyakov worldsheet action and local gauge symmetries:
  local worldsheet supersymmetry (`superp`, `localsusyws`) and super-Weyl
  invariance (`supweyl`), plus conformal-gauge reduction to the free
  `(X, psi)` CFT (`freezpsiact`, `stresstensorfreexpsi`).
- Extracted the superconformal ghost system construction:
  `beta-gamma` action in flat gauge and OPE/current data
  (`sbetagamflat`, `bgamsingope`, `ghostsupercurr`), with
  `c_bc=-26`, `c_beta_gamma=11`, and total ghost central charge `-15`.
- Extracted picture-number structure and bosonization dictionary
  (`bcdict`, `hprimapl`) including NS canonical picture `-1`,
  Ramond canonical picture `-1/2`, and genus-dependent anomaly in `beta-gamma`
  charge.
- Extracted chiral GSO projection and type-II choices (`iiaiibgso`) and
  their role in modular-invariant worldsheet sectors.
- Extracted BRST superfield/current formulas and mode relations
  (`qbsuperfields`, `brstcurpp`, `jbrstbetgams`, `jbrstetaxis`,
  `qblsuper`, `qabbetag`), including the critical-dimension nilpotency
  condition.
- Extracted physical-state conditions as BRST cohomology with Siegel/`beta_0`
  constraints (`siegelsupq`, `betasiegel`) and OCQ representatives
  (`calvsuper`, `vrsuperocq`).
- Extracted mass-shell and massless-spectrum formulas
  (`supersmash`, `emunusuper`, `fthethe`, `kgammaspaeom`, `falphaind`,
  `gauginovert`, `sustertrans`, `uzetagauge`) for `(NS,NS)`, `(R,R)`,
  and mixed fermionic sectors.
- Extracted spacetime-supersymmetry-current and algebra relations
  (`stsusycurrents`, `qalphaminsh`, `susyope`, `susyalgaa`, `susyalgab`)
  up to picture-raising.

## Retired Formalization Units
- The previous `SuperPolyakovGaugePackage`,
  `SuperconformalGhostPackage`, `PictureNumberPackage`,
  `TypeIIGsoProjectionPackage`, `SuperBRSTCurrentPackage`,
  `SuperBRSTNilpotentInCriticalDimension`,
  `SuperstringSiegelConstraintPackage`,
  `SuperstringPhysicalCohomologyPackage`,
  `SuperstringOcqRepresentativePackage`,
  `SuperstringMassSpectrumPackage`,
  `SuperstringMasslessSectorPackage`, and
  `SpacetimeSupersymmetryAlgebraPackage` records were retired from the active
  library because they were source-claim package surfaces, not derivations.
- Their active legacy source/support rows were removed.  Full super-Polyakov gauge
  fixing, BRST-current OPEs, picture-changing cohomology, massless
  vertex-operator classification, and spacetime-SUSY current algebra must
  return only as typed substrates with theorem-bearing examples or as explicit
  future source/support boundaries.

## Current Formalization Mapping
- `PhysicsLogic/StringTheory/SuperstringQuantization.lean` now contains the
  theorem-bearing RNS quantization substrate:
  `rnsMatterC`, `superGhostCFromComponents`, and `rnsTotalC`, with
  `rns_totalC_zero_iff_dimension_ten` deriving `D = 10` from central-charge
  cancellation.
- The same file keeps NS/R level arithmetic:
  `neveuSchwarz_half_level_is_massless`,
  `ramond_ground_level_is_massless`, and `genusPictureShift_succ_succ`.
- The type-II GSO distinction is represented by `TypeIIGSOChoice`, with
  `typeIIGSOChoice_chiral_iff_iib` and
  `typeIIGSOChoice_iia_right_is_opposite_left`.
- The closed type-II mass formula is represented by `ClosedRNSLevel`,
  `closedRNSMassSq`, `closedRNSMassSq_nonnegative`, and
  `closedRNSMassSq_zero_iff_level_zero`.
- The surviving BRST interface is the mathematical square-zero complex
  `SuperBRSTComplex`; `superBRST_exact_is_closed` derives exact states are
  closed from nilpotency.

## Subsections
- [x] 6.1 Supersymmetric extension of Polyakov's action (p.117)
- [x] 6.2 The superconformal ghost system (p.119)
- [x] 6.3 The space of ghost states and picture number (p.121)
- [x] 6.4 The Gliozzi-Scherk-Olive projection (p.124)
- [x] 6.5 BRST symmetry (p.129)
- [x] 6.6 The physical superstring states (p.131)

## Subsubsections
- [x] 6.4.1 Neveu-Schwarz and Ramond sectors of the matter CFT (p.124)
- [x] 6.4.2 Chiral GSO projection (p.126)
- [x] 6.4.3 Modular invariance on the torus (p.127)
- [x] 6.4.4 Type IIA and IIB GSO projection (p.129)
- [x] 6.6.1 Light cone and OCQ representation (p.132)
- [x] 6.6.2 The superstring spectrum (p.133)
- [x] 6.6.3 Spacetime supersymmetry (p.135)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Retired package source/support boundaries removed from `PhysicsLogic/Assumptions.lean`
