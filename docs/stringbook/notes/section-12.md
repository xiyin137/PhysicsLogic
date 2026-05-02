# Section 12: D-branes

- Status: extraction complete; source-claim package layer retired
- Source page start: 241
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/DBranes.lean`

## Reading Summary
- Extracted bosonic D-brane boundary-condition setup from open-string endpoint
  constraints, including Neumann/Dirichlet splitting, stress-tensor/ghost
  boundary consistency, boundary BRST structure, and doubling-trick treatment
  of upper-half-plane correlators (`bcjcont`, `bcjcond`, `ttboundary`,
  `bcbdryc`, `imzxxdp`, `doublingtrick`, `bcbdrytst`, `dpbosbdrystcond`).
- Extracted bosonic boundary-state construction and normalization via
  oscillator/ghost gluing and cylinder open/closed-channel modular crossing
  (`dpbdryst`, `bccylcross`, `ndpbosc`).
- Extracted open bosonic-string spectrum on D-branes (Siegel/BRST constraints,
  mass-shell relation, level-0 tachyon, level-1 gauge/scalar multiplet), plus
  worldvolume marginal boundary deformations and D-brane translation by
  transverse scalar zero mode (`qbodef`, `opensiegel`, `openmasshell`,
  `opengaugcoll`, `delsbdry`, `delsbdryz`, `amuxcoup`, `exppsigdxx`).
- Extracted multiple-D-brane Chan-Paton structure and gauge enhancement:
  matrix-factorized open-string Hilbert space, stretched-string masses, and
  coincidence limit with nonabelian enhancement (`chanpatondefoneop`).
- Extracted type-II BPS D-brane sector: superconformal boundary conditions,
  fermion/spin-field gluing, preserved half-supersymmetry, open superstring NS/R
  spectra with GSO projection, and BPS boundary states with RR charge and
  anti-brane sign flip (`gbetagambdry`, `imzpsidp`, `jalbdrycond`, `susydbrane`,
  `doublingtrickii`, `dsugauge`, `dsucoll`, `dsugoldst`, `dpbryst`,
  `psibdrystcond`, `nsdryst`, `rrdryst`, `psibccond`, `dpavg`, `dpabr`,
  `ndnsnsrrres`, `jalbdryconddpbar`, `dsugoldstbar`).
- Extracted non-BPS constructions from brane-antibrane sectors with opposite
  GSO projection, pure-NSNS boundary states, vanishing RR charge, complete
  supersymmetry breaking, and open-string tachyon instability (`hbbproj`,
  `dsugaugenonbps`, `ddbartach`, `nonbpsbdryst`, `dpabrnonbps`).
- Extracted more general configurations: intersecting D-branes classified by
  ND direction count and mod-4 supersymmetry pattern, and D-branes-at-angles
  with explicit low-lying NS masses and equal-angle quarter-BPS/tachyon-free
  condition (`xlldoulbndmix`, `nsndbdry`, `mkdnd`, `rndbdry`, `epssuperq`,
  `zlldoulbndmix`, `zlmodexp`, `psizmodexp`, `twolowns`, `dangltach`,
  `openddtwos`, `epsdtdt`, `uvgeomsimp`, `deformttuv`).

## Formalization Units
- `DbraneBoundaryKind`, `bosonicDbraneBoundaryKind`,
  `dbraneNeumannDirectionCount`, `dbraneDirichletDirectionCount`
- `dbraneBoundaryReflectionSign`
- `openBosonicDbraneMassSq`, `openSuperstringDbraneMassSq`,
  `openSuperstringUnprojectedNsTachyonMassSq`
- `dbraneTranslatedPosition`, `orientedOpenStringEndpointCharges`
- `dbraneChanPatonMatrixModeCount`,
  `dbraneChanPatonDiagonalModeCount`,
  `dbraneChanPatonOffDiagonalModeCount`,
  `dbraneStretchedStringMass`
- `TypeIITheory`, `typeIIDbraneParityCompatible`,
  `typeIIBpsDbranePreservedSupercharges`, `typeIITotalSupercharges`
- `DbraneOrientation`, `dbraneRrChargeSign`,
  `braneAntibraneNetRrCharge`, `braneAntibranePairTension`,
  `nonBpsBoundaryStateNorm`
- `intersectingDbraneNsMassSq`,
  `intersectingDbranePreservedSupercharges`
- `d1d1PrimeLowestNsMassSq`, `d2d2PrimeModeOneMassSq`,
  `d2d2PrimeModeTwoMassSq`,
  `d2d2PrimeIntersectionPolynomial`,
  `d2d2PrimeSmoothingPolynomial`

## Formalization Progress
- Replaced the Section-12 source-claim packages in
  `PhysicsLogic/StringTheory/DBranes.lean` with typed D-brane substrate plus a
  theorem/local-check split.
- Current exported derived facts include the critical 26D and 10D
  Neumann/Dirichlet splits, oscillator reflection involutivity, open bosonic
  level-zero tachyonicity, Chan-Paton diagonal/off-diagonal decomposition and
  positivity, stretched-string zero iff coincidence, Type-II half-supersymmetry
  count, GSO-projected open superstring masslessness, unprojected NS
  tachyonicity, brane-antibrane RR charge cancellation, ND=2 tachyonicity,
  broken supersymmetry in the `d_ND = 2 mod 4` case, and equal-angle
  masslessness.
- Formula-unfolding checks for mass-shell denominator recovery, constant-scalar
  displacement, endpoint charge sums, brane-antibrane tension doubling,
  non-BPS normalization squaring, ND=4 masslessness, the elementary quarter-BPS
  count, D1-D1' angle tachyonicity, D2-D2' angle-pair cancellation, and
  zero-modulus recovery are retained only as local `example`s.

## Source/Support Boundaries
- Retired from the active registry:
  `stringDbraneBosonicBoundaryConditions`,
  `stringDbraneBosonicBoundaryStateNormalization`,
  `stringDbraneOpenBosonicSpectrum`,
  `stringDbraneBoundaryMarginalDeformations`,
  `stringDbraneChanPatonGaugeEnhancement`,
  `stringDbraneTypeIIBpsBoundarySupersymmetry`,
  `stringDbraneOpenSuperstringSpectrum`,
  `stringDbraneBpsBoundaryStateRrCharge`,
  `stringDbraneNonBpsConstruction`,
  `stringDbraneIntersectingNdSpectrum`,
  `stringDbraneAtAnglesStabilityBpsCondition`.
- Remaining frontiers are explicit theorem work, not active source/support boundaries:
  BRST cohomology equivalences, boundary CFT gluing construction from
  oscillator algebras, full cylinder modular crossing, Ramond spin-field
  Clifford analysis, GSO projection as a constructed Hilbert-space quotient,
  tachyon-condensation endpoint geometry, and rigorous supersymmetry-projector
  eigenspace counts for general brane angles.

## Subsections
- [x] 12.1 D-branes in critical bosonic string theory (p.241)
- [x] 12.2 BPS D-branes in type II superstring theory (p.248)
- [x] 12.3 Non-BPS D-branes (p.253)
- [x] 12.4 More general configurations of D-branes (p.255)

## Subsubsections
- [x] 12.1.1 Open string states (p.244)
- [x] 12.1.2 Deformations of a D$p$-brane (p.245)
- [x] 12.1.3 Multiple D$p$-branes (p.247)
- [x] 12.2.1 Open superstring states (p.249)
- [x] 12.2.2 The boundary state (p.250)
- [x] 12.4.1 Intersecting D-branes (p.255)
- [x] 12.4.2 D-branes at angles (p.257)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Stale Section-12 source/support boundaries retired from `PhysicsLogic/Assumptions.lean`
