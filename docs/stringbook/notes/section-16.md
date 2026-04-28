# Section 16: D-instantons

- Status: source-claim package layer retired; theorem-bearing substrate in progress
- Source page start: 333
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/DInstantons.lean`

## Reading Summary
- Extracted the non-perturbative D-instanton transseries setup for closed-string
  amplitudes: perturbative plus D-instanton sectors, moduli-space integration
  over D-instanton boundary conditions, disconnected-worldsheet
  exponentiation/decomposition, and the role of open-string boundary
  divergences in defining non-perturbative prescriptions (`ainstgend`,
  `acdecom`, `naiveacexp`).
- Extracted the `c=1` ZZ-instanton sector: instanton action
  `S_ZZ = 1/(2 g_s)`, matrix-model bounce-action matching, non-perturbative
  unitarity-deficit interpretation, leading `1 -> n` amplitude from disc
  one-point functions, and normalization matching to particle-hole amplitudes
  (`szzact`, `oneminusp`, `sinstconef`, `ninstampa`, `ninstmatch`).
- Extracted type-IIB D(-1)-instanton data: axio-dilaton action dictionary for
  `(n,m)` instantons, breaking of continuous axion shift to integer shifts,
  and instanton expansion of the four-supergraviton coupling function
  (`fstamp`, `leadingdinstiib`, `thetaxrela`, `leadingdinstiibb`,
  `discderiv`, `susydacond`, `vdkocq`, `vakaxocq`, `dadisconept`,
  `ampdssupsim`, `fonezero`).
- Extracted open+closed SFT treatment of D-instantons: D-instanton contribution
  as open-field functional integral in BV formalism, collective-mode/moduli
  reparameterization via open-field background independence, zero-weight mode
  subtleties, singular Siegel gauge, FP replacement by gauge-volume division,
  and contour/Wick-rotation handling (`dinstpertsft`, `openkinet`,
  `zeroweightbos`, `zeroweightsup`, `varkkin`, `infgauh`, `fpsub`,
  `kappaprop`, `ddspeccoup`, `thetachi`, `thetachiz`).
- Extracted normalization computations in the SFT framework:
  ZZ-instanton normalization from open-string zero-mode integrals and trace
  cancellation (`szzpertsft`, `tracezz`, `ceezz`), and type-IIB
  single-instanton zero-mode measure fixing yielding
  `N^(1,0) ~ tau_2^(-7/2)` and leading
  `f^(1,0) = 4 pi tau_2^(-3/2) + O(tau_2^(-5/2))`
  (`hodinstsup`, `osftinstdd`, `psizerocrelax`, `annusupdinst`,
  `siegsupinst`, `siegsupinstsub`, `xthetaidaa`, `cdtwosupaa`,
  `nonezerores`, `dinstiibres`).
- Extracted multi-D-instanton extension and IKKT reduction: `(k,0)` amplitude
  structure with `U(k)` Chan-Paton factors, matrix-valued zero modes, reduced
  supersymmetric matrix action, normalization in terms of IKKT matrix integral
  `Z(k)`, and resulting leading scaling for the four-supergraviton coupling
  (`leadingdinsmulti`, `siegsupinstsubmulti`, `sintexpxxkk`, `nkkzerores`).

## Candidate Formalization Units
- `DInstantonTransseriesTruncation`
- `DInstantonSectorData`
- `dInstantonBoltzmannWeight`
- `cOneZzInstantonAction`
- `typeIIBAxioDilaton`
- `dMinusOneInstantonAction`
- `DInstantonZeroModeGaugeData`
- `singleDInstantonZeroModeNormalization`
- `leadingSingleDInstantonRFourCoefficient`
- `chanPatonMatrixZeroModeCount`
- `ikktPositiveTermSum`

## Formalization Progress
- Implemented in `PhysicsLogic/StringTheory/DInstantons.lean` with the former
  `*Package` / `*_via_source_claim` layer removed.
- The file now proves finite formula facts: subtracting the perturbative
  sector from a three-sector transseries leaves the displayed non-perturbative
  sectors; additive instanton actions give multiplicative semiclassical
  weights; generic exponential instanton weights are positive and the `c=1`
  ZZ action is positive at positive coupling; the type-IIB D(-1)
  axio-dilaton action has real part `2 pi tau2` and imaginary part
  `-2 pi tau1`, while the anti-instanton has the same real part and opposite
  axion-dependent imaginary part; the zero-mode gauge-volume repair recovers
  the original Faddeev-Popov integral; the displayed single-instanton
  normalization powers are positive; positive instanton number gives positive
  Chan-Paton matrix mode count; and the finite IKKT positive-term sum is
  nonnegative.

## Retired Assumption Candidates
- Removed from the active assumption registry:
  `stringDinstantonTransseriesAndModuliIntegral`,
  `stringDinstantonCOneZzContributionAndNormalization`,
  `stringDinstantonTypeIIBAxioDilatonExpansion`,
  `stringDinstantonOpenClosedSftZeroModeGaugeFixing`,
  `stringDinstantonNormalizationFromZeroModeMeasure`, and
  `stringDinstantonMultipleIkktIntegralScaling`.
- Full moduli-space integration over D-instanton boundary conditions,
  disconnected-worldsheet exponentiation from worldsheet topology,
  matrix-model bounce matching, supermoduli zero-mode measures, the exact
  `tau2^(-7/2)` normalization, and IKKT localization remain future theorem
  frontiers.

## Subsections
- [x] 16.1 The effect of D-instantons (p.333)
- [x] 16.2 D-instantons in $c=1$ string theory (p.336)
- [x] 16.3 D-instantons in type IIB string theory (p.337)
- [x] 16.4 Open+closed string field theory of D-instantons (p.342)
- [x] 16.5 The normalization of D-instanton amplitudes (p.345)
- [x] 16.6 Multiple D-instantons (p.349)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Retired package assumptions removed from `PhysicsLogic/Assumptions.lean`
