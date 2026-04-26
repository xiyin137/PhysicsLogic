# Concrete Instance Program

The abstract interfaces are now substantive enough that the next validation
step is canonical examples. These examples are not paper organization; they are
engineering tests for the reusable physics architecture.

## Required Examples

| Target | Purpose | Current status |
| --- | --- |
| Free Klein-Gordon/Wightman theory | Validates smeared Wightman distributions, pointwise boundary representatives, positivity, and cluster interfaces. | Pending as full analytic content; `Examples.WightmanZero` now validates the distributional API shape. |
| Schwarzschild black hole | Validates metric to Levi-Civita connection to curvature to Einstein-equation pipeline. | Initial wrapper exists in `Examples.SchwarzschildBlackHole`; full coordinate derivation remains content work. |
| SUSY harmonic oscillator/Witten index | Validates graded Hilbert spaces, supercharge pairing, trace support, and index obstruction logic. | Partial positive validation now exists. `Examples.SUSYQuantumMechanics` includes a finite paired-spectrum model with a nonzero odd supercharge, Hamiltonian computed from `{Q,Q}`, and Witten index computed from zero-mode imbalance. The true infinite-dimensional harmonic oscillator remains canonical content work. |
| Fermionic Fock parity grading | Validates `Z2GradedStateSpace` on a finite-dimensional canonical model. | Two-mode grading exists in `Examples.SUSYQuantumMechanics` and is the substantive part of that file. |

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
