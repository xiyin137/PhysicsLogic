# Next Stage Development Plan

Date: 2026-05-06

This is the tracked execution mirror for the audit and coordination record.
The historical `agents_chat.md` audit thread has been archived locally as
`agents_chat_archive_2026-04-26.md`, and the fresh `agents_chat.md` file is now
the concise active coordination line.  Both are taken seriously regardless of
whether they are tracked by git; this file makes the current executable plan
easy to find, review, and keep in sync with repository docs.

For the current end-to-end completion roadmap, use
`docs/indexes/completion-plan.md` and
`docs/indexes/foundational-source-design.md`.  This file keeps the staged
execution plan and historical issue disposition; the completion plan is the
compact checklist for finishing the overhaul.

## Vision

PhysicsLogic is building a physics-faithful Lean architecture for theoretical
physics.  The aim is not to prove every supporting mathematical theorem locally.
The aim is to represent physics claims with the right typed objects, explicit
assumptions, honest theorem boundaries, source/provenance links, framework
relations, and canonical examples.

The next stage should answer the central criticism from the archived
agents-chat audit: the architecture has become substantially sound, but it must
now prove that it is load-bearing by producing canonical physics instances
rather than more metadata.

The latest Witten review sharpens that criticism.  A typed derivation from
supplied paper parameters is useful argument-shape scaffolding, but it is not
the paper computation.  The near-term rewrite must therefore prioritize
source-aligned mechanics and statistical-mechanics foundations, using the local
lecture notes under `/Users/xiyin/mechanics` and `/Users/xiyin/statmech`, then
make papers consume those foundations.

## Planning Rules

- Treat `agents_chat_archive_2026-04-26.md` as the absorbed historical audit
  ledger and fresh `agents_chat.md` as the active coordination line.
- The complete rewrite mandate is literal: every file must be read line by line
  before it is marked reviewed or rewritten, and `agents_chat.md` must maintain
  exact counters for unique lines read and rewritten line changes.
- Prefer execution over another broad audit pass until substantial new code
  lands.
- Do not add a new architectural layer unless it is tied to a canonical
  instance, a local proof, or a concrete regression gate.
- Keep papers as benchmark clients.  Reusable physics definitions belong in
  domain modules.
- A paper benchmark is not complete unless its logical flow is reconstructible
  from Lean declarations alone.  Docstrings, summaries, notes, and prose
  metadata do not count; the reconstruction surface must be theorem signatures,
  typed argument-chain records, claim dependencies, support ids, and
  faithfulness ledgers.
- Keep free-text `notes : String` commentary-only; move semantic content into
  typed fields, support ids, anchors, or explicit laws.
- Use `docs/indexes/mission-readiness-audit.md` as the refined mission gate:
  accurate definitions, logical-flow capture, typed misconception correction,
  bridge explicitness, and canonical-instance load tests.
- Every stage must pass `scripts/audit_physicslogic.sh`.

## Current Immediate Queue

The next production slices should run in this order unless a build or audit
failure forces a narrower repair:

1. Extend `scripts/audit_semantic_patterns.sh` after the new substrate exists
   so source-study claims, paper-ledger dependencies, produced claims,
   supports, theorem anchors, and closed gaps resolve structurally.
2. Finish the source-study ledger for the mechanics and statistical mechanics
   notes.  The current studied/pending split is tracked in
   `docs/indexes/foundational-source-design.md`.
3. Land the first `ClassicalMechanics` substrate slice from the mechanics
   notes: variational mechanics, regular Legendre transform boundaries,
   Hamiltonian systems, symplectic/Poisson data, continuum balance laws, and
   fluids records needed by paper clients.
4. Land the first `StatisticalMechanics` substrate slice from the statistical
   mechanics notes: algebraic states, finite density representations,
   composites/partial trace, entropy taxonomy, coarse graining, finite
   ensembles, thermodynamic representations, and response forms.
5. Refactor Kolmogorov, AMPS, Coleman2D, cTheorem, Weinberg-Witten, and
   WittenConstraints to consume those domain modules and to classify any
   remaining supplied content honestly.
6. Keep hardening WittenConstraints, but keep its reconstruction status failing
   until the `SU(N)` index computation, regulator preservation, analytic
   control, and continuum-vacuum bridge are theorem-bearing rather than
   supplied through `gaugeRank` or sector-count parameters.

## Agents-Chat Issue Disposition

| # | Audit issue | Current status | Next-stage action |
| --- | --- | --- | --- |
| 1 | Proper lambda-zero-valued Berezinian | Closed in Lean | Keep regression tests and downstream audit |
| 2 | Lambda-zero-valued action functionals for fermions | Closed for core boundary | Keep `FermionicActionBoundaryAudit` in downstream consumers |
| 3 | `BlackHole` must enforce event horizon | Closed in Lean | Keep regression tests |
| 4 | QFT UV-completion framework typing | Closed in Lean | Use in canonical examples |
| 5 | QFT theorem assumptions should avoid generic physics tokens | Closed for named sites | Keep scan gate |
| 6 | Schwarzschild from explicit metric | Partial | Coordinate lapse, diagonal metric symmetry, and explicit lapse-zero horizon axis point landed; Stage 2 still needs connection/curvature/EFE derivation |
| 7 | Free Klein-Gordon/Wightman canonical instance | Open, with scalar/AQFT pre-steps | Stage 3 milestone; affine and plane-wave massless KG substrates plus a concrete commutative AQFT load test now landed; full nonzero Wightman/KG remains open |
| 8 | Infinite-dimensional SUSY oscillator | Open | Stage 4 milestone |
| 9 | U(1) Maxwell canonical instance | Partial | Affine electric, magnetic, and combined constant-field computations, gauge-invariant action/energy/stress observables, and first framework realization landed; full quantized Maxwell remains open |
| 10 | Paper reconstruction harnesses beyond Bell | Partial | Deepen WittenConstraints and Weinberg-Witten with typed argument chains, claim dependencies, nonempty ledgers, and bridge/support records |
| 11 | Standard Model as composite | Closed as first slice | Continue technical SM content |
| 12 | Notes-policy count refresh | Closed, but stale prose remains | Keep docs synchronized to audit budget |
| 13 | AQFT old projection cleanup | Closed | Keep scan gate |
| 14 | Semantic audit of `notes : String` | Open | Stage 5 migration sprint |
| 15 | `Dimful` to `Quantity dimension` | Open | Stage 5 units sprint |
| 16 | Typed `FrameworkRealization` witness | Closed in Lean for first client | Keep applying `FrameworkRealization` to canonical instances; first client is affine U(1) Maxwell |
| 17 | Typed `IsLimitOf` relation | Partial | First concrete SUSY cutoff-trace client landed; extend next to KG/Wightman-AQFT/EFT limits |
| 18 | Black-hole first law variational identity | Partial | Thermodynamics/singularity theorem records removed; first-law solved variation now proves zero residual; continue toward concrete horizon-area and surface-gravity derivations |
| 19 | Liouville theorem should not be a structure field | Closed in Lean | Keep regression tests |
| 20 | Generalize canonical-instance audit witnesses | Superseded | Keep typed local scope audits on partial/canonical examples; do not add a generic wrapper layer |
| 21 | Retire `Catalog.Frameworks`/`Catalog.Paradigms` shorthand | Closed | Paper claim headers, supports, bridges, and ledgers use canonical ID constructors directly; core/domain files use philosophy/domain IDs and load-bearing relations |
| 22 | Goldstone conclusion as imported conclusion | Closed in Lean | Keep regression tests |
| 23 | QuantumInformation finite kernels, entropy, correlations, separability, and channels | Partial | Bell `Φ+` partial traces, reduced entropy `log 2`, projector fidelity/trace-distance, product-projector partial traces, finite Pauli-X kernel channel, and finite dephasing channel landed; continue density-operator/channel computations |
| 24 | Audit other wrapper-over-scalar structures | Partial | Include in downstream lambda-zero audit |
| 25 | Definition-compatibility policy | Closed | Maintain |
| 26 | Archive or summarize `agents_chat.md` | Closed | Archived full chat and created fresh active line |
| 27 | FluidMechanics exact-solution load tests | Partial | Poiseuille pipe flow now derives reduced Navier-Stokes plus the Hagen-Poiseuille flow-rate primitive/value; Couette planar shear carries reduced Navier-Stokes derivations; planar stagnation flow derives divergence, convective acceleration, pressure gradient, Laplacians, and both steady residuals; planar potential flow derives generated velocity, zero scalar vorticity, and zero vorticity-advection residual; Rankine-Hugoniot shock derives downstream velocity/pressure and jump conditions; continue toward turbulence examples |
| 28 | GR singularity theorem-record cleanup | Partial | Cosmic-censorship, BKL, Kerr-ring, Schwarzschild-spacelike, compactification, RN singularity, Kerr energy-extraction, uninstantiated `SchwarzschildTheory`, `KerrTheory`, `RNTheory`, and Kerr/RN parameter-wrapper records removed; inverse-radius blow-up and RN/Kerr extremal horizon-coincidence proofs landed; continue toward Schwarzschild/Kerr/RN curvature scalar derivations |
| 29 | GR gravitational-wave theorem-record cleanup | Partial | `GWTheory`, `GWSources`, `GWDetection`, `PerturbedMetric`, and `MinkowskiPerturbationMetricData` records removed; chirp-mass positivity, plus/cross tensor symmetry, and plus/cross detector-response contractions now derive concrete amplitudes; continue toward TT plane-wave and quadrupole-power derivations without promoting first-order `η+h` formulas to global metrics |
| 30 | GR cosmology theorem-record cleanup | Partial | Cosmological parameter, solution, maximal-symmetry, and observation records removed; de Sitter positivity/Hubble, redshift-ratio, and CMB-scaling value theorems landed; continue toward concrete matter/radiation FLRW solutions |
| 31 | GR energy-condition cleanup | Partial | `PerfectFluidEnergyConditionData` and its combined wrapper removed; generic stress-contraction/NEC/WEC predicates remain, and a concrete Minkowski rest-frame perfect fluid now derives its stress contraction, WEC, and NEC from `ρ ≥ 0`, `ρ+p ≥ 0`, and timelike/null metric equations |
| 32 | GR Einstein-equation cleanup | Partial | `EFETheory`, `DifferentiatedEFEConservationData`, and unused total-action wrapper removed; vacuum EFE now derives zero-stress EFE, and stress conservation consumes the explicit differentiated-EFE relation directly |
| 33 | GR supergravity source-claim package cleanup | Partial | Appendix-N source-claim package records removed from `Supergravity.lean` and the active assumption registry; the lane now derives the 11D massless multiplet graviton, three-form, gravitino, boson/fermion-balance, and total-state counts from explicit little-group formulas. Remaining supergravity geometry/form/action topics need typed substrate or theorem-bearing examples before promotion |
| 34 | String MatrixTheory source-package cleanup | Partial | BFSS/DVV/matrix-string source-claim package records removed from `MatrixTheory.lean` and the active assumption registry; the lane now derives finite BFSS commutator-potential facts for separated diagonal D0 backgrounds and a Pauli-like noncommuting two-D0 configuration. BFSS thermodynamics, S-matrix, DVV, and matrix-string amplitude claims need typed substrate before returning |
| 35 | Euclidean MQM assumption-package cleanup | Partial | Appendix-Q MQM assumption-discharge package records removed from `QFT/Euclidean/MatrixQuantumMechanics.lean` and the active assumption registry; the lane keeps coefficient/formula substrate and local algebra checks for canonical commutator coefficients, Fermi density, Born-amplitude symmetry, and long-string counterterm recovery, while the public theorem product is the `c=1` inverted-potential derivative. Singlet reduction, instantons, reflection, and integral equations need real substrate before returning |
| 36 | Superstring quantization package cleanup | Partial | Section-6 superstring source-claim package records removed from `SuperstringQuantization.lean` and the active assumption registry; the lane now derives RNS central-charge criticality, NS/R massless level arithmetic, type-II GSO chirality facts, closed RNS level-zero mass criterion, and BRST exact-implies-closed from explicit formulas/structures. Full super-Polyakov gauge fixing, BRST-current OPEs, picture-changing cohomology, massless vertex operators, and spacetime-SUSY current algebra need real substrate before returning |
| 37 | String convention package cleanup | Partial | Appendix-A convention source-claim package records removed from `Conventions.lean` and the active assumption registry; the lane now derives formula facts for the genus handle exponent shift, heterotic coupling rewrite, bosonic open/closed positivity, type-II D3 tension simplification, and M2/M5 tension relation. Dimensionful unit typing and quantity-aware cross-lane convention semantics remain future work |
| 38 | String anomaly package cleanup | Partial | Appendix-O string anomaly source-claim package records removed from `Anomalies.lean` and the active assumption registry; the lane now derives type-IIB 12-form coefficient cancellation from explicit rational triples and type-I/heterotic dimension-496 factorization, while keeping the Green-Schwarz counter-variation as a formula. Full anomaly descent and characteristic-class derivations remain future QFT/path-integral work |
| 39 | String effective-string package cleanup | Partial | Section-02 Regge and bosonic-criticality source-claim wrappers removed from `EffectiveString.lean` and the active assumption registry; the lane now derives the folded rotating closed-string Regge relation from explicit `E`/`J` formulas and derives `D=26` from `c_total = D - 26`. NG/Polyakov classical equivalence remains an open theorem target until the metric EOM and gauge-fixing argument are represented |
| 40 | Type-I orientifold package cleanup | Partial | Section-17 type-I/orientifold source-claim package records removed from `TypeIOrientifolds.lean` and stale package ids removed from the active assumption registry; the lane now derives one-loop `chi=0` topology facts, the type-I RR two-form projection criterion, O9/D9 tadpole cancellation `N=32`, the induced `SO(32)` Chan-Paton dimension `496`, O9/two-O8 charge conservation, and the non-BPS D0 D0-D9 flavor count from tadpole cancellation. Crosscap oscillator states, amplitude normalization, D1/D5 spectra, and effective-action matching remain future theorem-bearing substrate |
| 41 | Bosonic quantization package cleanup | Partial | Section-03 BRST/cohomology, Siegel, and mass-spectrum source-claim wrappers removed from `BosonicQuantization.lean` and stale bosonic support ids removed from the active assumption registry. The lane now builds BRST closed/exact submodules and the closed-state quotient setoid, derives exact-implies-closed from square-zero nilpotency, derives integer level matching from left/right oscillator mismatch, keeps tachyon and first-massless mass values as formula-substrate checks, proves the positive-alpha massless level criterion, and proves strict positive mass spacing under simultaneous oscillator increments. Full BRST-current OPEs, DDF equivalence, and old-covariant classification remain future theorem-bearing substrate |
| 42 | String prologue package cleanup | Partial | Section-01 prologue source-claim wrappers removed from `Prologue.lean` and stale prologue support ids removed from the active assumption registry. The lane now keeps only theorem-bearing large-`N` flux-string suppression content: explicit real `1/(N+1)` amplitudes and the public theorem that paired splitting/joining amplitudes built from nonnegative coefficients satisfy the large-`N` string-limit predicate. Full source-faithful Weinberg-Witten no-go content remains in the QFT/Papers benchmark lanes |
| 43 | String background package cleanup | Partial | Section-03 background source-claim wrappers removed from `Backgrounds.lean` and stale background support ids removed from the active assumption registry. The lane now derives beta-to-spacetime-EOM transport from componentwise `BetaEOMIdentification`, derives flat finite-coordinate zero-beta system consistency, and derives the `c=1` massless relation plus residual cancellation from lightlike momentum alternatives. Full sigma-model beta-function formulae, dilaton curvature terms, and CFT deformation/OPE derivations remain future theorem-bearing substrate |
| 44 | AdS3/CFT2 bridge wrapper deletion | Closed | The old `AdS3CFTBridge.lean` bridge structure/package/theorem layer and its later compatibility import boundary were deleted. Section-22 content remains in `AdS3CFT2.lean` and the shared 2D-CFT lanes; future cross-lane work must be functorial or theorem-bearing, not package restatement. |
| 45 | Singularity/CFT bridge wrapper deletion | Closed | The old `SingularityCFTBridge.lean` orbifold/DSLST/Liouville/conifold bridge package layer and its later compatibility import boundary were deleted. Section-19 content remains in `GeometricSingularities.lean` and the shared 2D-CFT lanes; future cross-lane work must be functorial or theorem-bearing, not package restatement. |
| 46 | Closed string field-theory package cleanup | Partial | Section-05 closed-SFT source-claim package records removed from `ClosedStringFieldTheory.lean` and stale `stringSft*` support ids removed from the active assumption registry. The lane now derives off-shell sphere cycle dimension, unit-normalized tree amplitude evaluation, scalar BRST/exterior cancellation, plumbing boundary cancellation, Siegel propagator zero-preservation, zero-interaction 1PI evaluation, classical and `L_infinity` cancellation criteria, zero-field massless dictionary values, and identity background-map preservation. Full BRST-form, moduli-cycle, geometric-master-equation, and background-independence derivations remain future theorem-bearing substrate |
| 47 | Superstring field-theory package cleanup | Partial | Section-10 super-SFT source-claim package records removed from `SuperstringFieldTheory.lean` and stale `stringSuperSft*` support ids removed from the active assumption registry. The lane now derives four-NS tree chain dimension/PCO count, unit-normalized amplitude evaluation, separating NS plumbing PCO additivity, picture-adjusted zero preservation, finite Ramond cutoff bounds, BV residual cancellation, RR kinetic positivity, field-equation and flat-bracket cancellation criteria, and pp-wave residual cancellation. Full supermoduli chain geometry, PCO independence, quantum BV master equation, RR supergravity matching, and all-order pp-wave construction remain future theorem-bearing substrate |
| 48 | Open string field-theory package cleanup | Partial | Section-15 open-SFT source-claim package records removed from `OpenStringFieldTheory.lean` and stale `stringOsft*` support ids removed from the active assumption registry. The lane now derives four-puncture disk dimension, classical action reduction, cubic equation/gauge residual cancellation, level-zero tachyon residual factorization, wedge-width associativity/identity, `KBc` homotopy exactness, marginal/rolling-tachyon residual cancellation, Erler-Maccaferri projection idempotence, and open+closed bosonic/super BV residual cancellation. Full boundary moduli-chain geometry, BV master equations, analytic tachyon vacuum, marginal OPE regularization, rolling-tachyon phase space, and open+closed super-SFT tadpole analysis remain future theorem-bearing substrate |
| 49 | D-instanton package cleanup | Partial | Section-16 D-instanton source-claim package records removed from `DInstantons.lean` and stale `stringDinstanton*` support ids removed from the active assumption registry. The lane keeps formula substrate for finite transseries amplitudes, semiclassical instanton weights, ZZ actions, type-IIB D(-1)/anti-D(-1) action formulas, zero-mode gauge-volume repair, single-instanton normalization powers, Chan-Paton mode counts, and finite IKKT positive-term sums. Exported theorem content is limited to D(-1)/anti-D(-1) action components and finite IKKT nonnegativity; formula-unfolding checks are local examples only. Full D-instanton moduli integration, matrix-model bounce matching, supermoduli measures, exact `tau2^(-7/2)` normalization, and IKKT localization remain future theorem-bearing substrate |
| 50 | Perturbative scattering package cleanup | Partial | Section-04 perturbative-scattering source-claim package records removed from `PerturbativeScattering.lean` and stale `stringPerturbative*` support ids removed from the active assumption registry. The lane now keeps formula substrate for moduli-dimension plumbing counts, plumbing coordinates, cylinder length, tree-channel propagators, sphere normalization, Virasoro-Shapiro kinematics, torus ghost measure, and the `c=1` thermal density. Exported Lean theorems are limited to reusable relational facts such as ghost-number selection, equality from zero Beltrami/contour mismatch, BRST boundary cancellation, and nonvanishing of the `i epsilon` denominator; formula-unfolding arithmetic checks are local examples only. Full moduli-space forms, ghost CFT correlators, BRST contour manipulations, tachyon-amplitude regularization, and higher-loop modular integrals remain future theorem-bearing substrate |
| 51 | Superstring perturbation package cleanup | Partial | Section-07 superstring-perturbation source-claim package records removed from `SuperstringPerturbation.lean` and stale `stringSuperPerturbative*` support ids removed from the active assumption registry. The lane keeps formula substrate for spin-structure counts, supermoduli even/odd dimensions, local NS plumbing, Berezinians, super-plumbing coordinates, regulated propagators, normalization phases, beta-gamma determinants, regularized PCO integrands, and vertical PCO endpoint data. Exported Lean theorem content is limited to reusable facts such as spin-parity sign involutivity, four-NS/tree picture balance, plumbing cylinder positivity, channel denominator nonvanishing, PCO-coordinate shift invariance, endpoint reversal, and vertical contour cancellation; formula-unfolding checks are local examples only. Full supermanifold integration, SCFT OPE derivation of the PCO, all-spin-structure GSO sums, and analytic control of spurious singularities remain future theorem-bearing substrate |
| 52 | Superstring general-background package cleanup | Partial | Section-09 superstring-general-background source-claim package records removed from `SuperstringGeneralBackgrounds.lean` and stale `stringSuperBackground*` support ids removed from the active assumption registry. The lane keeps formula substrate for closed NSR picture assignments, NSNS descendant weights, superspace/component action coefficients, the NSNS tree-action integrand, Calabi-Yau free-field content, spectral-flow and supercharge counts, flat-`B` instanton phases, Green-Schwarz BPS/light-cone counts, and dimension-zero superspace `H` sign data. Exported theorem content is limited to closed NSR sector picture-bookkeeping facts; formula-unfolding checks are local examples only. Full SCFT deformation theory, Ricci-flat/Yau existence, curved-superspace kappa variation, and explicit non-flat supergravity actions remain future theorem-bearing substrate |
| 53 | Bosonic D-brane dynamics package cleanup | Partial | Section-13 bosonic D-brane-dynamics source-claim package records removed from `DBraneDynamicsBosonic.lean` and stale `stringDbraneDynamicsBosonic*` support ids removed from the active assumption registry. The lane now keeps formula substrate for open/closed moduli-dimension plumbing, disc three-tachyon normalization, cubic-potential relation, Chan-Paton matrix mode counts, D-brane tension, T-dual circle normalization, `B+2 pi alpha' F`, D2/D1 Born-Infeld tilt matching, graviton-dilaton exchange coefficients, ZZ mass, FZZT real-slice weights, ZZ-FZZT energy, and long-string renormalized energy. Formula-unfolding arithmetic checks are local examples only, with no public theorem export. Full boundary-CFT crossing, moduli integrals, tachyon condensation, DBI derivative corrections, and MQM long-string duality remain future theorem-bearing substrate |
| 54 | Type-II D-brane dynamics package cleanup | Partial | Section-14 type-II D-brane-dynamics source-claim package records removed from `DBraneDynamicsTypeII.lean` and stale `stringDbraneDynamicsTypeII*` support ids removed from the active assumption registry. The lane now keeps formula substrate for boundary supermoduli counts, spin-structure/open-closed normalization factors, disc Yang-Mills and four-field correction coefficients, BPS cylinder terms, RR Dirac pairing, Type-IIA/IIB coupling formulas, BIon/F1 densities, stretched-string masses, leading D0 scattering, and BFSS center-of-mass kinetics. The exported theorem content is limited to the boundary-supermoduli shift identity; formula rescalings and cancellations are local examples only. Full kappa-symmetric DBI/WZ invariance, wrapped-brane calibration, non-Abelian SYM derivation, and the BFSS threshold-bound-state index remain future theorem-bearing substrate |
| 55 | Section-12 D-branes package cleanup | Partial | Section-12 D-brane source-claim package records removed from `DBranes.lean` and stale `stringDbrane*` support ids removed from the active assumption registry. The lane now keeps typed substrate for bosonic/type-II D-brane boundary splits, reflection signs, open-string mass-shell formulas, Chan-Paton mode counts, stretched-string masses, RR charges, brane-antibrane data, intersecting-ND masses, and branes-at-angles polynomials. Exported theorem content is limited to reusable split/sign/tachyonicity/coincidence, Chan-Paton, RR-cancellation, and equal-angle facts; formula-unfolding checks such as denominator recoveries, literal masslessness/tension/normalization arithmetic, elementary quarter-count arithmetic, and zero-modulus recovery are local examples only. Full BRST cohomology, boundary-state oscillator construction, cylinder crossing, Ramond spin-field Clifford analysis, tachyon condensation, and general brane-angle supersymmetry projectors remain future theorem-bearing substrate |
| 56 | Appendix-R holography source-package cleanup and arithmetic audit | Partial | Appendix-R holography source-claim package records removed from `Holography.lean` and stale `stringHolography*` support ids removed from the active assumption registry. The lane now keeps only formula-level substrate for scalar dimensions, source rescaling, two-point coefficients, current/stress dimensions, regularized action composition, cubic Witten coefficients, three-point Mellin variables, contact amplitudes, exchange pole locations, and flat-space correction bounds. Arithmetic-on-definition checks are not exported as theorems; the declaration classifier now has an `ArithmeticOnDefinition` category so such proofs no longer inflate derivation density. Holographic renormalization, Witten-diagram integration, Mellin inversion, and the Penedones transform remain future theorem-bearing substrate |

## Stage 0: Coordination And Gates

Target duration: 1-2 days.

Deliverables:

- This tracked plan exists and is linked from the index atlas.
- README root-target description matches `PhysicsLogic.lean`.
- Stale notes-count references are marked historical, and current docs state the
  semantic rule: notes are commentary only; load-bearing content must move into
  typed fields, laws, support ids, anchors, theorem statements, or local audit
  data.
- The audit script checks all forbidden forms named by the blueprint:
  `sorry`, `axiom`, `Bool`, theorem-shaped `_via_assumption`,
  `Classical.choose`, `fun _ => True`, direct `True` placeholders, and blanket
  unused-variable linter masks.
- The historical agents-chat audit is archived as
  `agents_chat_archive_2026-04-26.md`; fresh coordination continues in the
  compact `agents_chat.md`.
- One-time spot checks for the remaining "Closed in Lean" rows requested by
  Claude are represented in tests or the audit gate:
  AQFT locality uses Mathlib multiplication, black-hole first law has a typed
  variational identity plus a solved-residual derivation, GR singularities and
  RN/Kerr have no uninstantiated censorship/compactification/singularity theorem
  records, gravitational-wave source/detection records are replaced by concrete
  chirp/detector theorems, cosmology solution/observation records are replaced
  by de Sitter/redshift/CMB formula theorems, EFE field-bundle records are
  replaced by zero-stress and differentiated-relation theorems, perfect-fluid
  energy-condition bundles are replaced by concrete Minkowski rest-frame
  stress-contraction theorems, Goldstone mode conclusions are
  imported conclusions, and definition-compatibility boundaries exercise
  Grassmann-even actions.
- `docs/indexes/mission-readiness-audit.md` exists and records the
  definition-accuracy dependencies for WittenConstraints and Weinberg-Witten.

Acceptance:

```bash
scripts/audit_physicslogic.sh
```

## Stage 1: Regression And Small Semantic Fixes

Target duration: 1 week.

Deliverables:

- Add or confirm regression assertions for:
  - lambda-zero Berezinian and `BerezinianWeightProjection`;
  - `GradedActionFunctional`;
  - `BlackHole.eventHorizon_nonempty`;
  - QFT framework UV status distinctions;
  - AQFT Mathlib multiplication usage;
  - Standard Model composite UV-status separation.
- Keep the repaired GHS interface in
  `PhysicsLogic/QFT/Euclidean/Lattice.lean`: the typed statement consumes the
  displayed ferromagnetic hypothesis and no longer routes through an assumption
  discharge.
- Use typed local scope-audit records for partial and canonical examples.  The
  integrated one-mode Wightman and SUSY-QM examples expose their validated and
  missing capabilities directly; each Stage 2-4 example should add similarly
  concrete local audit data without a generic wrapper layer.
- Start the misconception-catalog completeness pass: for each active benchmark,
  record whether its relevant misconceptions are covered by typed
  `MisconceptionFormalization` payloads.
- Start the bridge-explicitness pass: compare each benchmark's cross-lane steps
  against the bridge targets in `mission-readiness-audit.md`.
- Keep `QFT.Supersymmetry.PairedSpectrum` as the reusable derivation layer for
  finite paired spectra: explicit real energies and Boltzmann weights enter
  the real graded trace, positive-energy boson/fermion multiplicities cancel,
  and a theorem relates the real trace to the integer zero-mode index.
- Add the Weinberg-Witten current-branch algebraic derivation as a mirror of
  the existing stress-branch derivation, and replace the remaining
  `wwCurrentBranchHelicityBound` assumption discharge where possible.
- Use the new `forwardStressTensorEntry_energy_energy_nonzero` and
  `forwardTensorModeValue_energyEnergy_nonzero` lemmas where a stress-branch
  bridge selects the `T^{00}` tensor mode; prove analogous selected-mode
  nonzero lemmas as needed.
- Keep paper claim headers, supports, bridges, and ledgers on canonical ID
  constructors directly; do not recreate `PaperLogic.Catalog.Frameworks` or
  `PaperLogic.Catalog.Paradigms` shorthand.

Acceptance:

- Every partial example has typed scope/audit data, not only prose.
- Active benchmark dependencies have a definition-accuracy row or an explicit
  follow-up in `mission-readiness-audit.md`.
- The GHS typed statement continues to expose its ferromagnetic hypothesis.
- Downstream fermionic or mixed path-integral consumers can demand
  `FermionicActionBoundaryAudit` when a complex action is projected from a
  Grassmann-even action.
- WittenConstraints no longer owns a paper-local regulated-system schema. It
  imports and advertises theorem-bearing finite paired-spectrum and SU(2) `T^3`
  carriers, while the full SU(N) and continuum bridges remain explicit gaps.
- Local audit passes.

## Stage 2: Schwarzschild From Coordinates

Target duration: 2-3 weeks.

Deliverables:

- Add `PhysicsLogic/Examples/SchwarzschildFromCoordinates.lean`.
- Define the Schwarzschild metric in coordinates.
- Prove metric symmetry and nondegeneracy on the exterior region, or isolate the
  hard algebra in a single named mathematical-support boundary.
- Construct the Levi-Civita connection by the existing connection interface.
- Build curvature from the connection and tie Ricci/Einstein tensors to that
  curvature.
- Do not resurrect `SchwarzschildTheory`; add named theorems for connection,
  curvature, vacuum EFE, static Killing behavior, horizon identity, and
  Kretschmann blow-up as those derivations become available.
- Build a `BlackHole` instance only after explicit asymptotic and event-horizon
  data are derived.

Acceptance:

- The canonical Schwarzschild example no longer relies on a raw
  metric-well-formed support token in place of explicit metric/domain laws.
- No core file exports an uninstantiated `SchwarzschildTheory` field bundle.
- `PhysicsLogicTest.lean` checks the constructor and the resulting black-hole
  horizon fields.
- If the vacuum-EFE coordinate calculation exceeds one focused week, isolate it
  as a single named theorem/data boundary with a stable support id and a
  replacement target to the future local theorem.

## Stage 3: Free Klein-Gordon/Wightman

Target duration: 2-3 weeks.

Deliverables:

- Use the new affine scalar substrate as the first theorem-bearing classical
  KG stepping stone: affine scalar fields compute `□φ = 0`, and the concrete
  `1 + 2t` example proves its massless KG residual is zero.
- Use the massless plane-wave example as the next classical KG stepping stone:
  `φ(t,x)=sin(k(x-t))` now has Lean-proved first/second time and spatial
  derivatives and a derived wave-operator cancellation.
- Use `Examples.ComplexScalarAQFT` as the first concrete AQFT load test:
  a commutative `ℂ` local net with derived locality, a positive normalized
  canonical state, singleton zero-momentum spectrum closure, and Haag-Kastler
  packaging.  It is intentionally not the free KG net.
- Add `PhysicsLogic/Examples/KleinGordonFreeField.lean`.
- Define a nonzero smeared two-point Wightman distribution.
- Add Wick-style higher-point data where feasible.
- Represent positivity, spectrum, covariance, and clustering as local proofs or
  named law-bearing theorem boundaries recorded in the support registry.
- Provide pointwise boundary representatives only through the existing
  distributional representative interface.
- Exercise `QFT.Bridges.WightmanAQFT` with this nontrivial example.

Acceptance:

- A nonzero `WightmanFunctionTheory` builds.
- `PhysicsLogicTest.lean` checks nonzero two-point behavior and bridge
  reachability.
- If spectral-representation positivity is not locally proved in the first
  pass, use a single named support boundary while keeping the nonzero
  distributional theory and bridge wiring concrete.

## Stage 4: Second Canonical-Instance Wave

Target duration: 4-6 weeks.

Deliverables:

- Infinite-dimensional SUSY harmonic oscillator:
  - actual state/spectrum data;
  - supercharge and Hamiltonian relation;
  - positive-energy boson/fermion pairing;
  - Witten index computed from spectral data.
- U(1) Maxwell:
  - gauge field, curvature, gauge equivalence;
  - Maxwell action and field equations;
  - gauge-invariant observables;
  - a concrete framework/status view.
- Extend the existing affine U(1) Maxwell `FrameworkRealization` toward the
  full quantized Maxwell and observable-algebra layer before promoting it beyond
  partial canonical validation.  The current affine example already supplies
  classical gauge-invariant quantities for field-strength components,
  `F_{μν}F^{μν}`, and the Maxwell Lagrangian density.
- Add `FrameworkRealization` witnesses for additional canonical instances only
  when the concrete object supplies an interpretation map and non-vacuous
  admissibility predicate.

Acceptance:

- At least one additional row in `concrete-instance-program.md` moves from
  partial/pending to canonical validation.
- New framework-instance relation remains exercised by a real instance and is
  not used as a label-only marker.

## Stage 5: Notes, Units, And Limits

Target duration: 2-3 weeks.

Deliverables:

- Migrate high-risk semantic `notes : String` content into typed records.
- Start `Dimful -> Quantity dimension` migration in new and touched modules.
- Add `IsLimitOf` with concrete users:
  - SUSY harmonic-oscillator cutoff spectra now instantiate the relation for
    the real graded-trace observable and integer index `1`;
  - Wightman boundary/continuum limits;
  - Wightman-AQFT bridge limits;
  - EFT/UV theory limits.
- Make the Wightman-AQFT bridge limit the next `IsLimitOf` consumer; EFT/UV
  limits can follow after Maxwell or KG supplies an additional concrete client.

Acceptance:

- Note-bearing interfaces do not add load-bearing prose without typed migration.
- New unit-facing code prefers `Quantity dimension`.
- `IsLimitOf` has at least one nontrivial consumer.

## Stage 6: Paper And Frontier Readiness

Target duration: 2-4 weeks.

Deliverables:

- Deepen WittenConstraints and Weinberg-Witten benchmark harnesses beyond
  singleton theorem-carrier shape where the paper content supports it.
- After the full Stage 4 SUSY oscillator and SU(N) `T^3` count land, promote
  WittenConstraints beyond its current partial argument-map role by replacing
  remaining support-only links with theorem-bearing computed-index,
  regulator-preservation, analytic-control, and continuum/vacuum bridge
  declarations.
- Keep paper theorem surfaces honest: theorem-carrier files expose direct theorem
  names and claim headers; multi-step paper benchmarks expose typed argument
  chains and dependency-aware argument ledgers; partially proved benchmark
  files advertise imported theorem carriers and disclose support/source debt
  through ledgers.
- Extend Standard Model technical content: representations, covariant
  derivatives, Yukawa/Higgs data, anomaly derivations, and BRST/BV
  renormalization hooks.

Acceptance:

- Paper stacks expose multi-claim structure where appropriate.
- Active paper stacks are reconstructible from Lean declarations alone, without
  relying on docstrings or prose metadata.
- Paper argument ledgers have no orphan dependencies, produced claims, support
  ids, theorem anchors, or closed gaps.
- No reusable physics definitions are owned only by `Papers/`.
- Every promoted benchmark passes the definition-accuracy and logical-flow
  capture gate in `mission-readiness-audit.md`.

## Deferred Until Canonical Instances Land

The following are important but should not displace the next canonical-instance
work:

- broad new audit cycles over already-reviewed axes;
- physics-aware proof automation;
- full KMS/thermal QFT;
- functorial AdS/CFT;
- higher-form symmetry and anomaly inflow;
- lattice gauge theory restoration beyond the Maxwell/U(1) validation path.

## Weekly Gate

At the end of each development week:

```bash
lake build PhysicsLogic
lake build PhysicsLogicTest
scripts/audit_physicslogic.sh --skip-build
```

The week is not complete if any gate fails, note-bearing interfaces add
load-bearing prose without typed migration, or a new public interface lands
without a test/example assertion.
