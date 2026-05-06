# Mission Readiness Audit

Date: 2026-05-06

This audit tracks the refined mission standard from `agents_chat.md`:
PhysicsLogic should accurately define physics concepts so Lean can represent
the typed shape of essential physics-paper arguments, with sound architecture,
explicit misconception correction, and honest content-boundary classifications.
It is not mission-ready as a proof-bearing paper-computation library until at
least one nontrivial exemplar beyond the current Bell/CHSH island demonstrates
that workflow end to end.

The purpose is not to count theorem density for its own sake.  A paper benchmark
may remain an argument map when the source mathematics is out of local scope,
but the definitions, hidden assumptions, bridge interfaces, and misconception
corrections it depends on must be accurate and load-bearing.

The current development priority is source-aligned foundations.  Mechanics and
statistical mechanics should be built from the local lecture-note sources
tracked in `docs/indexes/foundational-source-design.md`; paper files should
then consume those domain modules instead of recreating paper-local substitutes.

Readiness has two tiers:

- **Scope-corrected readiness:** the library is honest typed scaffolding for
  paper arguments, with source/content boundaries visible and audited for shape.
- **Content-bearing readiness:** benchmark papers actually prove or import the
  mathematical/physical computations they advertise.

## Gates

| Gate | Required check | Current status |
| --- | --- | --- |
| Definition accuracy | Concepts used by benchmark papers match the physics object they claim to model. | Ongoing; high-risk fixes for Berezinian, black holes, fermionic actions, curvature, Wightman distributions, and counterterms are closed. |
| Logical-flow capture | Paper steps are represented as typed claims, supports, bridges, argument chains, dependency-aware ledgers, or derived theorems; hidden assumptions are explicit. | Shape capture is now audited for active papers. Content capture remains uneven: Bell is the clearest proof-bearing paper benchmark, Weinberg-Witten is partial, Kolmogorov now derives its dimensional exponent computations and four-fifths coefficient extraction through shared `FluidMechanics` Karman-Howarth radial-balance/inertial-limit records, mean-dissipation normalization, and a paper-local residual-identification boundary while keeping statistical similarity laws, flux-balance derivation, residual-vanishing assumptions, and high-Reynolds limiting hypotheses as source boundaries, and most other active papers are shape-only. |
| Content-boundary honesty | Reader records distinguish `derivedInLean` content from supplied parameters, source boundaries, physics assumptions, external mathematics, and argument shape. | Local audit enforces nonempty content-boundary ledgers and blocks passing records with supplied/assumed/external content. Human review is still required to judge whether a `derivedInLean` classification is physically faithful. |
| Source-aligned foundations | Mechanics and statistical-mechanics records preserve the source-note object semantics, hypotheses, limiting regimes, and support boundaries needed by paper clients. | New gate. Mechanics core chapters 00-08 and statistical mechanics Volume I chapters 01-11 have been line-read; mechanics auxiliary TeX and statistical mechanics Volume II remain pending before phase-transition/RG/topological/nonequilibrium claims are promoted. |
| Misconception correction | Relevant misconceptions have typed `MisconceptionFormalization` payloads and nonanonymous anchors. | Catalog has typed payloads; benchmark-specific coverage review remains open. |
| Bridge explicitness | Cross-lane arguments use typed bridge records rather than prose slogans. | Wightman-AQFT is the template; more bridges are needed for Lagrangian-Hamiltonian, classical-quantum, and Wightman-Schwinger flows. |
| Canonical-instance load test | At least one concrete example exercises each major lane's definitions. | Stages 2-4 cover GR, Wightman/KG, SUSY, and Maxwell. |

## WittenConstraints Dependency Accuracy

| Dependency | Accuracy target | Status |
| --- | --- | --- |
| `WittenIndexData` | Trace expression, trace value, and integer index are tied by equality, not prose. | Closed for finite paired spectra; `QFT.Supersymmetry.PairedSpectrum` now uses explicit real energies and Boltzmann weights, with a theorem relating the real trace to the integer index. Continue toward the infinite-dimensional oscillator. |
| `SUSYQuantumMechanics` | State space, algebra, trace-class support, spectrum support, and vacuum criterion are explicit. | Usable; infinite-dimensional oscillator remains open. |
| `Z2GradedStateSpace` | Bosonic/fermionic sectors are parity eigensectors with decomposition and intersection laws. | Closed for current interface; finite validation exists. |
| `PositiveEnergyPairingData` | Positive-energy pairing uses a supercharge, preserves positive energy, and swaps sectors. | Interface present; canonical oscillator consumer remains open. |
| `SUSYBoundaryConditionData` | Boundary data must state preserved supercharges through typed witness/action data and completeness, not an arbitrary predicate list. | Strengthened with selected preserved-supercharge and periodic `T^3` boundary data; source-specific WC reconstruction still needs the full regulator-preservation theorem. |
| `CompactifiedSYMRegulator` | Regulator-to-SYM bridge must remain explicit, not identified with the physical theory. | Strengthened; WC now uses typed `T^3` geometry, finite-volume regulator data, spin-cycle data, selected preserved-supercharge data, flat gauge-twist holonomy, and framework-identity bridge laws. Concrete SU(N) quantized-sector computation remains deferred. |
| `FlatModuli` | Classical flat connections on `T^n` should be commuting holonomy tuples modulo simultaneous conjugation, not labels. | Initial carrier landed in `QFT.GaugeTheory.FlatConnectionsOnTori`; for abelian gauge groups Lean now proves the quotient is equivalent to raw holonomy tuples/functions `Fin n -> G`, giving a theorem-bearing sanity case. Witten's paper boundary still depends on the commuting-holonomy quotient and a separate flat-sector quantization source boundary before the `gaugeRank` count can be used. The SU(N) dual-Coxeter count is still open. |

## Completion Roadmap

The end-to-end completion plan is maintained in
`docs/indexes/completion-plan.md`; the mechanics/statistical-mechanics source
alignment plan is maintained in
`docs/indexes/foundational-source-design.md`.  Mission readiness is reached
only when the paper reconstruction gates, source-aligned foundation gates,
canonical instance gates, bridge-explicitness gates, and source-boundary gates
in that roadmap are all satisfied.

## Weinberg-Witten Dependency Accuracy

| Dependency | Accuracy target | Status |
| --- | --- | --- |
| `MasslessOneParticleState` | Momentum/helicity eigenstate data with positive-energy on-shell momentum. | Present. |
| `StressBranchSetup` | Rotation modes are selected tensor modes with allowed weights. | Stress branch has real algebraic derivations. |
| `EnergyStressForwardLimitBridge` / `StressForwardLimitBridge` | Off-forward convergence and forward normalization are explicit. | Partly closed: the active paper path now derives the selected `T^{00}` mode law from a component-level client and derives a nonzero off-forward tensor mode from on-shell momentum normalization; analytic/local-QFT construction of the component client remains open. |
| `CurrentBranchSetup` | Mirror vector-current branch should derive the helicity/no-charge bound from explicit rotation and forward-limit data. | Partly closed: `CurrentForwardLimitBridge` now records charge normalization, an off-forward sequence, energy-current mode continuity, and extraction of a nonzero rotation mode; the active path derives the selected energy-current mode law from a component-level `J^0` client. Analytic/local-QFT construction of that component client remains open. |
| `WightmanQFT` | Operator-distribution and locality data are distributional/smeared. | Present; free KG canonical instance remains open. |
| `NoetherCurrentData` | Current data must be tied to action symmetry, not a bare label. | Present, but benchmark consumers need further review. |

## Misconception Coverage Targets

Benchmark-specific coverage review should check at least:

- AMPS: firewall contradiction, complementarity, ER=EPR, and locality/factorization
  misconceptions.
- WittenConstraints: zero Witten index is inconclusive; finite-volume regulator
  is not the physical theory; gauge redundancy is not physical multiplicity.
- Weinberg-Witten: Lorentz-covariant current/stress tensor hypotheses are not
  optional; S-matrix objects are framework-relative, not universal observables.
- Bell: measurement independence is a distinct premise, not a hidden theorem of
  locality and definite outcomes.
- c-theorem/Coleman: two-dimensional IR fluctuations and monotone RG quantities
  require the stated analytic hypotheses.

## Bridge Explicitness Targets

| Bridge | Current best interface | Next action |
| --- | --- | --- |
| Wightman to AQFT | `QFT.Bridges.WightmanAQFT` | Instantiate with free KG once Stage 3 lands. |
| Wightman to Schwinger/OS | `QFT.Euclidean.WickRotation` and OS support records | Add typed `IsLimitOf`/continuation bridge after KG. |
| Lagrangian to Hamiltonian | Mechanics and field-theory action records | Add a bridge record when the first canonical mechanics/field example needs it. |
| Classical to quantum | Philosophy relations and benchmark stacks | Keep explicit support/bridge IDs; avoid prose-only quantization slogans. |
| Gauge quotient to physical observables | Gauge-theory observable/equivalence records | Use Maxwell as the first canonical bridge client. |

## Acceptance Use

Before a benchmark is promoted in maturity, it should pass:

- every dependent concept has a row in this audit or a more specific lane audit;
- each hidden theorem is either locally derived or represented by a named
  support/assumption with replacement target;
- any paper promoted as content-bearing has the relevant computation classified
  as `derivedInLean`, with no supplied parameter or source-boundary shortcut for
  that computation;
- misconceptions relevant to the benchmark are covered by typed records;
- any cross-lane step uses a bridge record or a deliberately named support
  boundary;
- the paper's logic can be reconstructed from Lean declarations alone, without
  relying on docstrings, comments, summaries, or prose notes as evidence.
