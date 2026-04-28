# Appendix Q: Double-scaled matrix quantum mechanics

- Status: initial extraction complete
- Source page start: 809
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/QFT/Euclidean/MatrixQuantumMechanics.lean`

## Reading Summary
- Formulates one-matrix quantum mechanics with canonical matrix-coordinate/momentum commutators and a `U(N)`-invariant Hamiltonian.
- Rewrites the model in eigenvalue/angular variables with Vandermonde redefinition and identifies gauged-singlet reduction to non-interacting identical fermions.
- Specializes to the `c=1` matrix model with inverted harmonic potential and semiclassical Fermi-sea background.
- Introduces collective-field description of Fermi-surface fluctuations, including `λ = sqrt(2μ) cosh τ` and asymptotic massless scalar behavior.
- Records perturbative `1 -> 2` collective-field amplitude and non-perturbative particle-hole reflection formalism.
- Captures leading instanton corrections to `1 -> n` amplitudes and the non-singlet long-string renormalized-energy/integral-equation structure.

## Candidate Formalization Units
- `matrixCanonicalCommutatorCoefficient`: coefficient-level canonical
  commutator formula.
- `cOneInvertedHarmonicPotential`: inverted harmonic oscillator potential.
- `cOneInvertedHarmonicPotential_hasDerivAt`: derivative of the potential.
- `cOneFermiPPlus`, `cOneFermiPMinus`, `cOneFermiDensity`,
  `cOneGroundDensity`: semiclassical Fermi-surface branches and density.
- `cOneFermiDensity_eq_groundDensity`: density algebra theorem.
- `collectiveBornOneToTwoAmplitude` and
  `collectiveBornOneToTwoAmplitude_symm`: tree-level amplitude formula and
  outgoing-leg symmetry theorem.
- `longStringRenormalizedEnergy` and
  `longStringRenormalizedEnergy_add_counterterm`: non-singlet long-string
  counterterm formula and solved identity.

## Assumption Candidates
- No active MQM assumption ids remain in the registry after the package cleanup.
  Future instanton, singlet-sector, reflection, and integral-equation claims
  should return only as narrow typed gaps with replacement targets, or as
  theorem-bearing Lean derivations from the matrix-model substrate.

## Current Formalization Mapping
- Retired the old assumption-discharge package records from
  `PhysicsLogic/QFT/Euclidean/MatrixQuantumMechanics.lean`.
- Current Lean content derives local algebraic/calculus facts: diagonal
  canonical commutator coefficients, the inverted-oscillator derivative,
  the Fermi branch-density identity, Born-amplitude outgoing-leg symmetry,
  and long-string counterterm recovery.

## Subsections
- [x] Q.1 One-matrix quantum mechanics (p.809)
- [x] Q.2 The $c=1$ MQM (p.810)
- [x] Q.3 Particle-hole scattering and non-perturbative effects in the $c=1$ MQM (p.813)
- [x] Q.4 Non-singlet sector and long string states (p.814)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Assumptions mapped to `PhysicsLogic/Assumptions.lean`
