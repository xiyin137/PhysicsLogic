# Concrete Instance Program

The abstract interfaces are now substantive enough that the next validation
step is canonical examples. These examples are not paper organization; they are
engineering tests for the reusable physics architecture.

## Required Examples

| Target | QFT/framework status | Purpose | Current status |
| --- | --- | --- | --- |
| Free Klein-Gordon/Wightman theory | `UVCompletionStatus.rigorousUVComplete` through `QFTFramework` | Validates smeared Wightman distributions, pointwise boundary representatives, positivity, and cluster interfaces. | Pending as full analytic content. `Examples.WightmanZero` validates the zero distributional API shape; `Examples.IntegratedOneModeWightman` adds a nonzero smeared two-point distribution with scalar smeared field operators and a typed audit explicitly marking Klein-Gordon equation, spectrum, covariance, positivity, and cluster decomposition as still missing. |
| Schwarzschild black hole | Classical/GR exact metric example; gravity-as-EFT status should be added only when the EFT-of-gravity interface exists. | Validates metric to Levi-Civita connection to curvature to Einstein-equation pipeline. | Initial wrapper exists in `Examples.SchwarzschildBlackHole`; full coordinate derivation remains content work. |
| SUSY harmonic oscillator/Witten index | Quantum-mechanical exact model; SUSY-QFT examples should later expose `QFTFramework` status. | Validates graded Hilbert spaces, supercharge pairing, trace support, and index obstruction logic. | Partial positive validation now exists. `Examples.SUSYQuantumMechanics` includes a finite paired-spectrum model with a nonzero odd supercharge, Hamiltonian computed from `{Q,Q}`, and Witten index derived from `QFT.Supersymmetry.PairedSpectrum` zero-mode imbalance. The true infinite-dimensional harmonic oscillator remains canonical content work. |
| Fermionic Fock parity grading | Quantum/Fock-space exact model; QFT Fock examples should later expose `QFTFramework` status. | Validates `Z2GradedStateSpace` on a finite-dimensional canonical model. | Two-mode grading exists in `Examples.SUSYQuantumMechanics` and is the substantive part of that file. |
| Affine U(1) Maxwell field | `FrameworkRealization` for `framework.classical_field.u1_maxwell.affine`; full QFT status is deferred until quantized Maxwell data exists. | Validates gauge potentials, field strength, gauge invariance, Bianchi/source-free Maxwell equations, action-density arithmetic, gauge-invariant observables, and framework-instance wiring on a concrete field. | Partial positive validation exists. `Examples.MaxwellU1` computes the constant electric field from `A_0=-Ex`, derives `F_{μν}F^{μν}=-2E^2` and Lagrangian density `E^2/2`, evaluates the field-strength, contraction, and Lagrangian gauge-invariant quantities, and realizes the affine Maxwell framework through a non-vacuous admissibility predicate. |
| QCD sector | `UVCompletionStatus.asymptoticallyFreeUVCompleteSector` through `QCDSector.toQFTFramework` | Validates the distinction between an asymptotically-free nonperturbative sector and the perturbative Standard Model EFT presentation. | Initial status interface and smoke tests exist; full lattice/continuum construction remains content work. |
| Perturbative Standard Model EFT | `UVCompletionStatus.perturbativeDerivativeExpansionOnly` through `PerturbativeDerivativeEFT.toQFTFramework` | Validates derivative expansion, truncation, symmetry constraints, matching data, and EFT-domain claims. | Initial classification exists in `ParticlePhysics.StandardModel`; explicit representation theory, covariant derivatives, Yukawa/Higgs data, and anomaly derivations remain content work. |
| Wilsonian effective action from a microscopic model | `UVCompletionStatus.nonperturbativeWilsonianDescendant` through `WilsonianEffectiveActionFromNonperturbativeTheory.toQFTFramework` | Validates nonperturbative coarse graining as distinct from perturbative derivative EFT. | Initial status interface and smoke tests exist; concrete Ising/QCD examples remain content work. |

## Acceptance Standard

An example counts only if it builds as Lean code and uses the actual framework
structures. A prose note, `Unit` carrier, unconstrained support token, or
pointwise fake distribution does not count.

Each example should include at least one local `example` theorem or
construction check in `PhysicsLogicTest` so future refactors exercise it.

For examples that are intentionally partial, their scope must be represented by
typed Lean data, not only by a prose note.  The SUSY-QM examples use
`SUSYQMExampleAudit` as the template: it lists validated capabilities and
missing canonical-benchmark capabilities separately, including the distinction
between the finite paired-spectrum validation model and the still-missing
infinite-dimensional oscillator.

The reusable Stage-1 form of this pattern is
`PhysicsLogic.Examples.CanonicalInstanceAudit`.  New partial or canonical
examples should expose one of these audits in addition to any domain-specific
audit record, so tests can ask uniformly what capabilities the example validates
and what canonical physics remains missing.

## Structural Smoke Targets

Several non-example structures now have smoke assertions in `PhysicsLogicTest`
so the architecture stays derivation-ready while canonical examples are built:

- theorem-bearing philosophy relations in `Philosophy.Relations`;
- `AssumptionDischargeHandle` and `ClaimJustificationKind`;
- Standard Model counterterm-as-term, BRST nilpotency, and physical
  coupling-definition relation hooks;
- QFT framework status conversions for UV-complete local QFTs, derivative EFTs,
  Wilsonian effective actions, and QCD sectors;
- integrated one-mode Wightman construction checks for nonzero smeared
  two-point data and no unjustified pointwise regularity domain;
- finite paired-spectrum Witten-index derivation checks through
  `QFT.Supersymmetry.PairedSpectrum`;
- StringTheory source fields migrated to `SourceClaim`.

These are not substitutes for canonical instances. They are regression checks
for the infrastructure that future canonical instances must use.
