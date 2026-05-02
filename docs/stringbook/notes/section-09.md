# Section 09: Superstrings in general backgrounds

- Status: source-claim package layer retired; formula substrate with local checks
- Source page start: 184
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean`

## Reading Summary
- Extracted the general NSR-sector background setup with sector decomposition and
  ghost-picture assignment (`hilnsrdec`, `hnsrsuperdetail`), together with chiral
  GSO/modular-invariance assumptions.
- Extracted NSNS SCFT deformation by integrated `(1,1)` superprimary
  descendants (`defssuperns`) and the supersymmetric sigma-model form
  (`susynlsm`, `cpact`, `dzcurvdef`) including `H=dB` structure and quantum
  Weyl constraints leading to spacetime equations from
  `S_eff[G,B,Phi]` (`treeeff`).
- Extracted Calabi-Yau sigma-model structure:
  Kahler geometry (`kahlermet`, `kahlercond`), `(2,2)` superspace action
  (`twotwoact`, `twotwoaction`), R-symmetry/current decomposition
  (`rrsympsi`, `jjrsym`, `clcurr`), Ricci-flat condition and top-form
  constraints (`ricciflatkahler`, `logdetgh`, `hzz`), and flat-`B`/instanton
  phase effects (`deltasbfi`) with Kahler-class correction logic (`bkdelfk`).
- Extracted Green-Schwarz flat-background construction:
  supersymmetry transformations (`gsusy`), action decomposition
  (`gsactionone`, `gsaction`, `gsactiontwo`), `kappa`-symmetry and projector
  constraints (`kappasym`, `kappaproj`), and light-cone gauge reduction to free
  transverse fields (`lckappafx`, `slcsimp`, `sxthas`).
- Extracted superspace reformulation for general massless type-II backgrounds:
  superspace coordinates (`zmsupercod`), super-vielbein metric and super-`B`
  forms (`gscurv`, `emform`, `supbfiex`, `hdbsuper`, `eaform`), kappa-variation
  machinery (`kappazvar`, `delee`, `deleform`, `kapdeone`, `kapdetwo`,
  `delskagen`), and torsion/`H` constraint sets
  (`ommnsoon`, `torcons`, `hcons`) ensuring `kappa`-invariant GS action on
  on-shell type-II supergravity superspaces.

## Candidate Formalization Units
- `NsrBoundaryCondition`, `ClosedNsrSector`, and
  `closedNsrCanonicalPicture`.
- `SuperprimaryWeight` and `nsnsIntegratedDescendantWeight`.
- `nsnsSuperspaceActionCoefficient`,
  `nsnsComponentBosonicKineticCoefficient`, and `nsnsTreeIntegrand`.
- `calabiYauNlsmFreeFieldContent`, `nlsmFreeFieldC`,
  `calabiYauSpectralFlowWeight`, and `calabiYauCompactificationSuperchargeCount`.
- `flatBInstantonPhaseExponent`.
- `stretchedSuperstringBpsEnergy`, `greenSchwarzTransverseBosonCount`, and
  `kappaGaugePhysicalFermionCount`.
- `GreenSchwarzSpinorBlock`, `gsTorsionVectorCoefficient`, and
  `gsHVectorSpinorCoefficient`.

## Formalization Progress
- The previous `*Package` / `StringSourceClaim` layer has been removed from
  `PhysicsLogic/StringTheory/SuperstringGeneralBackgrounds.lean`.
- The replacement keeps finite formula substrate corresponding to the explicit
  Section-09 formulas: closed NSR sector picture sums, marginality of the
  integrated NSNS descendant, equality of superspace and component
  normalizations, the pure-`H` term in the tree integrand, Calabi-Yau central
  charge `3n`, threefold spectral-flow weight `3/2`, threefold supercharge
  count `8`, flat-`B` period additivity, BPS denominator recovery, GS light-cone
  field counts, and the opposite signs of the dimension-zero `H` constraints.
  The closed-sector picture sums remain exported theorem facts; the remaining
  formula-unfolding checks are anonymous local `example`s, not public theorem
  exports.
- `references/stringbook/string notes.tex` lines 5065-5480 were consulted for
  this rewrite.  Full SCFT deformation theory, Ricci-flat/Yau existence,
  kappa-symmetry variation in curved superspace, and explicit non-flat
  supergravity backgrounds remain theorem frontiers.

## Retired Source/Support Boundaries
- Retired source/support boundary: `stringSuperBackgroundNsrHilbertGsoDecomposition`.
- Retired source/support boundary: `stringSuperBackgroundNsnsScftDeformation`.
- Retired source/support boundary: `stringSuperBackgroundNsnsNlsmSuperspaceAction`.
- Retired source/support boundary: `stringSuperBackgroundNsnsTreeEffectiveAction`.
- Retired source/support boundary: `stringSuperBackgroundCalabiYau22Structure`.
- Retired source/support boundary: `stringSuperBackgroundCalabiYauRicciFlatTopForm`.
- Retired source/support boundary: `stringSuperBackgroundCalabiYauInstantonBFieldPhase`.
- Retired source/support boundary: `stringSuperBackgroundGreenSchwarzKappaSymmetry`.
- Retired source/support boundary: `stringSuperBackgroundLightConeGaugeSpectrum`.
- Retired source/support boundary: `stringSuperBackgroundSuperspaceTorsionHConstraints`.

## Subsections
- [x] 9.1 General (NS,NS) backgrounds (p.184)
- [x] 9.2 Superstrings in Calabi-Yau spaces (p.186)
- [x] 9.3 Green-Schwarz formulation of the (effective) superstring (p.191)
- [x] 9.4 Superstring (effective) action in general massless backgrounds (p.194)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Source/support boundaries triaged for typed Lean migration
