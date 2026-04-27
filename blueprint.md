# PhysicsLogic Balanced Development Blueprint

Date: 2026-04-27
Active branch: `development`
Status: binding active plan

PhysicsLogic is a Lean 4 library for theoretical physics.  The library is
definitions-first: sound typed definitions and structures are the product, and
theorems certify coherence, compute canonical examples, and reconstruct paper
arguments when feasible.  Prose, manifests, ledgers, and audits are useful only
when they protect or clarify Lean content.

## Line-Read Rewrite Mandate

The active rewrite is literal and file-by-file.  A file is not reviewed until
every line has been read.  A file is not rewritten until its retained,
replaced, or deleted content has been checked against that line-read pass.
Search results, summaries, theorem counts, and generated inventories are aids,
not substitutes for reading the file.  `agents_chat.md` must carry an exact
running counter of unique lines read end-to-end and rewritten line changes,
with the counting convention stated beside the numbers.

The historical archive remains at
`docs/indexes/blueprint-archive-2026-04-26.md`.  Treat archived plans as
context, not authority.  This file incorporates the latest `agents_chat.md`
correction: the prior deletion-heavy O1-O6 plan is retracted.

## Product Split

`PhysicsLogic/` excluding `PhysicsLogic/Papers/` is the library substrate.
It should contain faithful definitions of physics concepts, sparse coherence
theorems, well-established reusable results, and canonical examples when those
examples are feasible.

`PhysicsLogic/Papers/` is the benchmark layer.  Paper files import library
definitions and present the source paper's substantive content as Lean
theorems.  Metadata may remain when it documents provenance, gaps, or source
structure that helps a reader.  Metadata alone is not a successful benchmark.

The correct division of labor is:

- library files define `WightmanQFT`, `WittenIndexData`, `FlatModuli`,
  `Z2GradedStateSpace`, regulator bridges, gauge data, spectra, and actions;
- paper files prove or invoke named theorems corresponding to the source
  paper's claims;
- out-of-reach physics or mathematics is represented as a typed
  `MathSupportAssumption`, `PhysicsAssumption`, `SourceClaim`, support id, or
  named replacement target.

## Non-Negotiable Invariants

1. No `sorry`, `axiom`, `Classical.choose`, `fun _ => True`, direct `:= True`,
   fake `Bool` checklists, or theorem-shaped assumption pass-throughs.
2. No singleton label enums pretending to be geometry, gauge sectors,
   regulators, boundary conditions, spectra, or physical configurations.
3. No scalar stand-ins for states, operators, actions, spectra, regulators,
   fields, gauge data, Hilbert spaces, manifolds, or compactifications.
4. No semantic physics content only in `notes : String`; notes are commentary
   after typed fields, support ids, assumptions, anchors, or laws exist.
5. No false strengthening of a physics claim while moving it into the library.
   Hypotheses, conclusions, gaps, and misconceptions must remain visible.
6. Category-D-style theorems are acceptable when they are coherence checks for
   sound definitions.  They are not acceptable when they advertise a paper's
   substantive derivation without doing the paper's work.
7. Key paper derivations should be theorem-shaped whenever feasible.
8. If a definition encodes the wrong physics object, rewrite it.  Low-risk
   patches are not acceptable when the model is unsound.

## Current Baseline To Preserve

These recent improvements should not be undone:

- `SpaceTime.Tori` defines `Torus n := Fin n -> UnitAddCircle` and `T3` as a
  Mathlib-backed compact topological additive group carrier.
- `QFT.GaugeTheory.FlatConnectionsOnTori` defines commuting torus holonomy
  tuples and `FlatModuli G n` as a quotient by simultaneous conjugation.
- The false raw claim `Fintype.card (FlatModuli (SU N) 3) = N` is forbidden;
  Witten's finite count is represented at the quantized vacuum-sector boundary
  by `wittenSUNQuantizedVacuumSectorCardEqN`.
- `QFT.Supersymmetry.PairedSpectrum` uses real energies, positive real beta
  values, and `Real.exp (-beta * E)` finite Boltzmann weights.
  Paper-side wrappers over this boundary do not count as Witten 1982
  derivations; the pairing must be derived in the SUSY algebra substrate
  before it can carry the benchmark.
- `FiniteBlockPairedSpectrum` converts positive-energy SUSY pairing blocks
  into a finite paired-spectrum interface, deriving multiplicity equality from
  block bijections instead of accepting it only as a spectrum field.  Its
  zero-mode sectors are typed finite objects, not raw numeric counts.
  It also proves the finite implication from nonzero index to a nonempty
  zero-mode sector, produces an inhabited zero-mode type from a nonzero index,
  offers an enriched finite ground-state bridge from zero-mode sectors to
  actual zero-energy states, proves the finite integer-valued trace theorem,
  and now composes a nonzero computed finite trace directly into a zero-energy
  state without asking paper files to insert a separate nonzero-index premise.
- `Examples.SUSYQuantumMechanics` now exposes a concrete positive-energy
  pairing block tied to the displayed supercharge and Hamiltonian action; this
  is the finite-model seed for B1, not a substitute for the full
  harmonic-oscillator or SU(N) T3 derivations.
- `Examples.SUSYHarmonicOscillator` proves the exact finite-cutoff
  supertrace cancellation for the SUSY oscillator spectrum and packages each
  cutoff as a block-paired finite spectrum.  It also has an explicit finite
  cutoff state carrier, proves the bosonic vacuum is the unique zero-energy
  state, instantiates the finite ground-state bridge, and proves the cutoff
  trace sequence converges to `1` because every cutoff already equals `1`.
  The cutoff model now also derives a zero-energy state from the nonzero
  computed finite trace itself.  It is not yet the full analytic infinite-trace
  theorem for an untruncated Hilbert space.
- `WittenConstraints.lean` no longer uses the old single-case compactification
  enums; T3 geometry, boundary condition, spin structure, gauge twist,
  finite-volume regulator, and preserved supercharge selection are typed.  It
  now imports the SUSY harmonic-oscillator cutoff theorem family and the SU(2)
  quantized-sector carrier theorem family while still failing the full SU(N)
  `T^3` reader-reconstruction benchmark.
- `Examples.SU2T3VacuumSector` provides a concrete SU(2) quantized
  vacuum-sector carrier with two sectors and proves both the cardinality and
  the constant projection to the classical trivial flat connection.  This is a
  finite carrier at the honest quantum-sector boundary, not a raw
  `FlatModuli` cardinality theorem and not the full Witten SU(N) derivation.
- `Examples.PoiseuilleFlow` is the first theorem-bearing FluidMechanics
  canonical instance: it differentiates the explicit parabolic pipe-flow
  profile, computes its cylindrical radial Laplacian, proves wall no-slip
  facts, and proves the reduced steady pressure-driven axial Navier-Stokes
  residual vanishes in the pipe interior.
- `Examples.ClassicalHarmonicOscillator` is the first theorem-bearing
  ClassicalMechanics canonical instance: it computes the partial derivatives
  of `H(q,p)=p^2/(2m)+kq^2/2`, proves the displayed sinusoidal trajectory
  satisfies Hamilton's equations for `k=mω^2`, derives local energy
  conservation from those equations, and simplifies the exact energy to
  `(mω^2/2)(A^2+B^2)`.
- `QuantumInformation.Channels` now has concrete Pauli `X` and `Z` operators
  on the actual `Qubit` Hilbert carrier, proves their linearity, basis action,
  involution laws, and the `XZ = -ZX` anticommutation relation.  This begins
  replacing the non-Bell QI schema layer with computable finite-qubit content.
- `QuantumInformation.InformationTheorems` now has a reusable
  `PageEntropySnapshot` with derived Page-time and remaining-entropy theorems.
  `Examples.AMPSPageTime` consumes it on the half-evaporated entropy snapshot,
  and `AMPS.lean` bridges its black-hole entropy data to this library substrate
  instead of listing `BlackHole.is_old` as an unresolved paper blocker.
- `GeneralRelativity.Schwarzschild` now derives basic Schwarzschild radius
  and horizon-area algebra: `r_s c^2 = 2GM`, `A = 4πr_s^2`, and the substituted
  area formula `A = 16πG^2M^2/c^4` on numeric representatives.  It also
  derives the photon-sphere radius `3GM/c^2`, the ISCO radius `6GM/c^2`, and
  their ratios `r_ph = 3r_s/2`, `r_ISCO = 3r_s = 2r_ph`.
- `ClassicalFieldTheory.Electromagnetic` now has a concrete affine U(1)
  Maxwell substrate: affine potentials, field strength `F=dA`, gauge
  transformation by a quadratic phase, derived gauge invariance, Bianchi, and
  source-free constant-field Maxwell equations.  `Examples.MaxwellU1` computes
  a constant electric field from `A_0=-Ex` and consumes those theorems.
- `QFT.GaugeTheory.VectorLike` now has theorem-bearing vector-like positivity
  substrate: positive Euclidean measure and determinant factors multiply to a
  positive total weight, and the trivial complex-line left/right fermion pair is
  instantiated with explicit action and pairing theorems.  It also proves the
  finite reflection-pair cancellation theorem: an invariant positive weight and
  a reflection-odd real order parameter have zero weighted expectation.
  `VafaWitten` exposes this concrete cancellation as a benchmark theorem and no
  longer carries an unused `rp_massive` field in the paper setup.
- `Examples.Phi4OneLoopBetaFunction` is the first concrete RG computation:
  it builds the `phi^4` one-loop logarithmic counterterm coefficient from the
  three contraction channels and the scalar bubble coefficient, differentiates
  the log counterterm, proves `beta(lambda)=3 lambda^2/(16π^2)`, and checks the
  Gaussian beta-zero condition.
- `QFT.RG.TwoDimensionalFlows` now contains theorem-bearing unitary minimal
  model central-charge computations and a concrete monotone linear c-flow from
  tricritical Ising (`c=7/10`) to Ising (`c=1/2`).  `Examples.ZamolodchikovCFlow`
  consumes these theorems, and `cTheorem` no longer lists the entire
  two-dimensional RG lane as a reader-reconstruction blocker.
- `QFT.CFT.TwoDimensional.Examples` now derives free-boson `c=1` from the
  stress-tensor OPE double-contraction coefficient, proves the `sqrt(2)` vertex
  has holomorphic weight one, and proves the momentum/winding T-duality weight
  invariance.  `Examples.Free2DBosonCFT` consumes these CFT-lane theorems and
  proves logarithmic IR fluctuation unboundedness; `Coleman2D` no longer lists
  the free-boson example itself as a reader-reconstruction blocker.
- The rest of the FluidMechanics lane now has first-pass coherence theorems:
  kinematic-viscosity recovery, incompressible-continuity density transport,
  potential-flow irrotationality, zero-viscosity Helmholtz vorticity transport,
  subsonic/supersonic incompatibility, and K41 dimensional-analysis exponent
  uniqueness for the second-order structure function, third-order structure
  function, and one-dimensional energy spectrum.  `Examples.KolmogorovScaling`
  consumes these dimensional exponent theorems.
- `IndexObstructionData` requires the three named Witten gap tokens:
  T3 regulator preserves SUSY, regulated-spectrum analytic control, and the
  continuum/vacuum bridge from an integer beta-independent index.
- `PaperLogic.FaithfulnessLedger`, `ReaderReconstructionTest`, and
  `StringTheory.SourceClaims` exist and are useful when they expose real gaps
  or provenance.
- `BellCHSH` is the model paper absorption: finite CHSH content lives in the
  library and `Papers/Bell.lean` is a benchmark client.

## Correct Diagnosis

The repo's problem is not that a definitions-first physics library has a high
line-to-theorem ratio.  That is expected.  The real risks are:

- unsound definitions: labels in place of objects, unconstrained carriers, or
  misstated physics;
- paper files that only mirror claim graphs and do not provide theorem-level
  reconstructions;
- metadata layers that add no reader value;
- support boundaries that hide gaps instead of naming them.

`WittenConstraints.lean` is the lead failure.  It imports useful typed
substrate, but as a paper benchmark it still lacks enough theorem-bearing
Witten 1982 content.  It must become a theorem provider, not just an argument
map.

## S Plan: Library Soundness

### S1. Definition Soundness Audit

Maintain `docs/audits/definition_soundness.csv` with one row per
`structure`, `class`, and `inductive`:

```csv
file,line,name,kind,faithful,non_vacuous,coherent,honest_gaps,reader_useful,verdict,reason
```

This is a first-pass inventory, not a final verdict.  It seeds the human
review needed for high-stakes definitions.

Priority reviews:

- single-case inductives and label wrappers;
- unconstrained `Type` carriers with no laws or documented intended instance;
- structures with several axiom fields but no coherence theorem;
- high-stakes definitions used by paper benchmarks: `WightmanQFT`,
  `OSAxioms`, `HaagKastlerQFT`, `BlackHole`, `CurvatureTheory`,
  `WittenIndexData`, `WittenIndexFramework`, `IndexObstructionData`,
  `SUSYBoundaryConditionData`, `CompactifiedSYMRegulator`, and
  `SYMSourceTheoryInput`.

### S2. Targeted Vacuity Fixes

Delete or rewrite definitions flagged by S1 as vacuous.  This is targeted, not
wholesale staging.  Sound schema survives; wrong schema is rewritten.

### S3. Coherence Theorems

For high-stakes structures, add short theorems showing that the fields imply
an expected consequence.  These theorems may project or combine axiom fields;
their role is coherence certification, not paper derivation.

### S4. Reader-Usefulness Audit

For every paper benchmark, ask whether the Lean file helps a reader reconstruct
the source argument.  If the file only wraps the paper in metadata, it fails
until theorem-bearing content or useful typed gap structure is added.

### S5. Audit Gates

Keep gates against known unsoundness:

- no old Witten single-case compactification enums;
- no raw `FlatModuli` cardinality-N claim;
- no collapsed `vacuumFromNonzeroIndex` bridge;
- no theorem-shaped assumption pass-throughs;
- no raw StringTheory `PhysicsAssumption` outside the shrinking allow-list;
- definition soundness inventory generation.

Add paper benchmark theorem-provider gates as paper content lands.  These are
paper-side gates, not per-lane theorem-density gates.

### S6. Methodology

Definitions are written from the physics literature.  Each reusable definition
should have a documented intended inhabitant or a concrete/noncomputable
inhabiting example when feasible.  Metadata must earn its existence by
clarifying provenance, gaps, or reader reconstruction.  Paper files derive the
paper's content as theorems using the library.

## P Plan: Paper Benchmarks

### P1. Per-Paper Theorem Audit

Classify each paper benchmark's theorem declarations as substantive paper
content, coherence/structural content, trivial content, or typed-gap discharge.
The initial priority list is:

- `Bell.lean`: model benchmark, already passes for finite CHSH.
- `WeinbergWitten.lean`: mostly passes for stress/current rotation algebra;
  analytic bridge fields remain typed gaps.
- `WittenConstraints.lean`: fails as a paper benchmark until Witten-index
  content is theorem-bearing.  It now has the concrete SUSY harmonic-oscillator
  cutoff theorem family and the SU(2) quantized-sector carrier theorem family,
  but the SU(N) `T^3` computation is still open.
- `AMPS.lean`, `Coleman2D.lean`, `cTheorem.lean`, `VafaWitten.lean`,
  `Kolmogorov.lean`: review and fill gaps with theorem content.

### P2. WittenConstraints Theorem Fill-In

Near-term WC work must add theorems corresponding to Witten 1982:

1. finite paired-spectrum cancellation and beta-independence;
2. Witten-index definition from a paired finite regulated spectrum;
3. nonzero-index obstruction using the three explicit Witten gap tokens;
4. a canonical SUSY-QM index computation, ultimately the SUSY harmonic
   oscillator index `= 1`; the finite-cutoff theorem family is now imported
   into WC, while the analytic untruncated theorem remains open;
5. a SU(2) flat-connection or quantized-vacuum-sector theorem at the honest
   boundary;
6. SU(N) count as `wittenSUNQuantizedVacuumSectorCardEqN` until the
   Lie-theoretic/semiclassical derivation is formalized.

WC may remain `readerReconstruction.status := fails` while these items are
incomplete.  It should not be described as passing until a reader can locate
the paper's central claims as Lean theorems or typed gaps.
New theorem names in WC must not be wrappers over `FinitePairedSpectrum` or
`IndexObstructionData`; they must consume theorem-bearing library substrate or
expose the missing substrate as an explicit support boundary.

### P3. Weinberg-Witten Completion

Preserve the real stress and current rotation derivations.  Where feasible,
derive remaining forward-limit normalization and bridge fields from concrete
Wightman/Smatrix definitions; otherwise keep the gaps typed and ledgered.

### P4. Other Paper Fill-In

Develop each paper in step with the library substrate it needs:

- AMPS now has reusable Page-time entropy snapshot derivations and a concrete
  half-evaporated entropy example.  It still needs Page theorem derivation,
  pure-subsystem factorization from Hilbert-space entropy, and real Wightman
  entropy inputs rather than paper-local setup fields.
- Coleman2D needs free 2D boson and explicit IR divergence content.
- cTheorem needs concrete RG flow data.
- VafaWitten now has the finite reflection-pair cancellation core, but still
  needs action/reflection-positivity/fermion-determinant substrate derived from
  QCD/path-integral interfaces rather than setup fields.
- Kolmogorov now has a first Navier-Stokes canonical example via Poiseuille
  flow plus FluidMechanics coherence theorems and concrete K41 dimensional
  exponent derivations.  It still needs statistical structure-function,
  inertial-range, exact four-fifths coefficient, and incompressible-turbulence
  canonical examples.

## B Plan: Balanced WC Library Substrate

The WC benchmark demand-pulls the following library work:

- B1: SUSY algebra paired-spectrum theorem, deriving nonzero-energy
  boson/fermion pairing from the supercharge/Hamiltonian structure rather than
  treating multiplicity equality as primitive.
- B2: SUSY harmonic oscillator canonical instance with computed Witten index
  `1`.  The finite-cutoff cancellation theorem now exists, with explicit
  cutoff states, a unique zero-energy bosonic vacuum, and a cutoff-limit
  theorem for the constant finite trace sequence.  The analytic untruncated
  Hilbert-space trace theorem remains future work.
- B3: zero-mode signature theorem: Witten index equals bosonic zero modes minus
  fermionic zero modes, with nonzero index implying a supersymmetric ground
  state.  The finite block-derived layer now produces an inhabited typed
  zero-mode sector from a nonzero index, and the enriched finite layer maps
  zero-mode sectors to actual zero-energy states in graded sectors.  The full
  Hilbert-space analytic ground-state theorem remains future work.
- B4: SU(2) flat-connection/quantized-vacuum-sector content at the honest
  classical-versus-quantized boundary.  A concrete two-sector SU(2) T3
  quantum carrier now exists and proves cardinality `2`; the theorem that
  Witten's regulated SU(2) dynamics realizes this carrier remains future work.
- B5: Witten-index integrality theorem.  The finite block-derived substrate now
  proves integer-valued regulated traces; the continuum/SU(N) theorem remains
  future work.

These are not optional polish.  They are the library-side definitions and
theorems WC needs before it can become a serious benchmark.

## Acceptance Criteria

The active campaign succeeds when:

1. every surviving high-stakes definition has a `definition_soundness.csv` row
   and no known vacuous-wrapper verdict remains unresolved;
2. paper files derive their substantive source content as Lean theorems or name
   typed gaps with replacement targets;
3. WC has several theorem-bearing Witten-index results and a clear path to the
   full B1-B5 substrate;
4. metadata layers are tied to reader value, provenance, or gap visibility;
5. local validation passes:

```text
lake build PhysicsLogic
lake build PhysicsLogicTest
scripts/audit_physicslogic.sh --skip-build
```

The old O1-O6 wholesale deletion plan is retracted.  The current mandate is
balanced development: sound definitions in the library, derivations in paper
benchmarks, and honest typed gaps where the physics is not yet formalized.
