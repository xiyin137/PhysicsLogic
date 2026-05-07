# Foundational Source Design Plan

Date: 2026-05-06

This document records the design consequence of the latest review:
PhysicsLogic cannot finish the overhaul by polishing paper ledgers alone.  The
paper layer is only credible when it rests on physically faithful domain
libraries.  The next stage therefore uses the local mechanics and statistical
mechanics lecture-note repositories as source material for the foundational
substrate, then refactors paper benchmarks onto that substrate.

The scope correction is deliberate.  A paper file may encode the shape of an
argument before it encodes the computation.  It must not claim the computation
is encoded until the relevant Lean declarations actually derive it or import a
named theorem that does.  In particular, Witten's 1982 `SU(N)` index argument
is not complete while the rank, flat-sector count, regulator bridge, analytic
control, or continuum-vacuum transfer remain supplied boundaries.

## Source Study Status

The user pointed to `mechancs/` and `statmech/` under `/Users/xiyin`.  The
mechanics repository present on this machine is `/Users/xiyin/mechanics`; no
`/Users/xiyin/mechancs` directory was found.

Fully line-read source material so far:

- `/Users/xiyin/mechanics/notes/tex/00_notation_assumptions.tex`
- `/Users/xiyin/mechanics/notes/tex/01_lagrangian_mechanics.tex`
- `/Users/xiyin/mechanics/notes/tex/02_hamiltonian_phase_space.tex`
- `/Users/xiyin/mechanics/notes/tex/03_integrability_rigid_body.tex`
- `/Users/xiyin/mechanics/notes/tex/04_perturbation_kam_torus_breakdown.tex`
- `/Users/xiyin/mechanics/notes/tex/05_three_body_problem.tex`
- `/Users/xiyin/mechanics/notes/tex/06_elastic_bodies.tex`
- `/Users/xiyin/mechanics/notes/tex/07_deforming_body_gauge.tex`
- `/Users/xiyin/mechanics/notes/tex/08_fluid_mechanics.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch01_quantum_principles_states_observables.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch02_composite_systems_density_entropy.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch03_classical_probability_commutative_limit.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch04_macroscopic_observables_coarse_graining.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch05_dynamics_equilibration_irreversibility.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch06_convexity_duality_variational_principles.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch07_microcanonical_ensembles_reservoirs.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch08_canonical_grand_canonical_equilibrium.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch09_thermodynamic_entropy_convex_thermodynamics.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch10_fluctuations_response_stability.tex`
- `/Users/xiyin/statmech/tex/volume_i/chapters/ch11_ideal_matter_interactions_correlations.tex`

Line-read scope:

- Mechanics core chapters 00-08: 14,354 lines read end to end.
- Mechanics TeX inventory: 16,353 lines total, so appendices/front matter and
  auxiliary TeX material remain pending.
- Statistical mechanics Volume I chapters 01-11: 14,587 lines read end to end.
- Statistical mechanics Volume II chapter inventory: 17,860 lines pending.
- Full statistical mechanics TeX inventory: 53,158 lines total, so Volume II,
  appendices, front matter, and auxiliary TeX material remain pending.

No design task may cite the unread source material as reviewed.  The pending
Volume II material is especially important before building phase-transition,
renormalization, critical phenomena, topological matter, and nonequilibrium
interfaces.

## Review Consequence

`claude_review.md` is right on the central issue.  Current PhysicsLogic has
many useful typed interfaces and some proof-bearing islands, but many paper
benchmarks still derive conclusions from supplied parameters or source
boundaries.  That is argument-shape encoding, not content encoding.

The development priority changes accordingly:

1. Keep the scope honest in every public document and reader record.
2. Build source-aligned mechanics and statistical mechanics foundations.
3. Promote one or two papers to content-bearing exemplars by deriving the
   computations they advertise.
4. Return to flagship hard papers, especially Witten 1982, with clear
   theorem-bearing replacement targets for every supplied boundary.

## Mechanics Substrate

The mechanics notes organize the library around object semantics first:
configuration, path, action, variation, boundary data, and then Hamiltonian,
rigid-body, perturbative, celestial, continuum, gauge-frame, and fluid
specializations.  PhysicsLogic should follow that order.

Implementation status:

- `PhysicsLogic/ClassicalMechanics/Variational.lean` has landed as the first
  source-aligned mechanics slice.  It adds fixed-endpoint boundary data,
  admissible variations, stationary-action records, the theorem boundary from
  stationary action to Euler-Lagrange residuals, regular Legendre-transform
  data, Legendre-lifted trajectories, and a Lagrangian-Hamiltonian bridge.
- `PhysicsLogic/ClassicalMechanics/RigidBody.lean`,
  `PhysicsLogic/ClassicalMechanics/Celestial.lean`, and
  `PhysicsLogic/ClassicalMechanics/Continuum.lean` have landed as the second
  mechanics substrate slice.  They add finite Lie-algebra bracket data,
  `SO(3)` rotation-path laws, rigid-body inertia/energy/Euler residual
  records, Euler-Poincare and Lie-Poisson reduction interfaces, finite
  three-body Newtonian force models, finite-time ensemble experiment and
  escape/capture estimator records, continuum body/motion/deformation-gradient
  interfaces, objective strain, constitutive/stress bridges, weak balance
  laws, and material-frame gauge curvature/torsion records.
- `PhysicsLogic/FluidMechanics/Turbulence.lean` has landed as the first
  fluids/Kolmogorov-facing substrate slice in the existing standalone
  `PhysicsLogic.FluidMechanics` lane.  It adds finite flow ensembles,
  Reynolds-transport theorem boundaries, Cauchy momentum balance records,
  Newtonian stress closures, incompressible Navier-Stokes problem data,
  pressure-projection records, viscous energy identities, velocity-increment
  and structure-function diagnostics, radial Karman-Howarth balance records,
  inertial-range/four-fifths limit records, Orr-Sommerfeld problem data, and
  point-vortex Hamiltonian systems.  The Kolmogorov reader now consumes the
  radial-balance/inertial-limit records in its four-fifths coefficient
  extraction path, while the paper-specific residual identification and
  statistical limiting hypotheses remain explicit source boundaries.

Planned module spine:

- `PhysicsLogic/ClassicalMechanics/Variational.lean`
- `PhysicsLogic/ClassicalMechanics/Hamiltonian.lean`
- `PhysicsLogic/ClassicalMechanics/RigidBody.lean`
- `PhysicsLogic/ClassicalMechanics/Perturbation.lean`
- `PhysicsLogic/ClassicalMechanics/Celestial.lean`
- `PhysicsLogic/ClassicalMechanics/Continuum.lean`
- `PhysicsLogic/ClassicalMechanics/Continuum/Elasticity.lean`
- `PhysicsLogic/ClassicalMechanics/Continuum/DeformingBodyGauge.lean`
- `PhysicsLogic/ClassicalMechanics/Continuum/Fluids.lean`
- `PhysicsLogic/FluidMechanics/Turbulence.lean`

Core interfaces to land:

- `ConfigurationSpace`, `MechanicalPath`, `ActionFunctional`,
  `AdmissibleVariation`, `BoundaryCondition`, and
  `EulerLagrangeResidual`.
- `RegularLegendreTransform`, `HamiltonianSystem`, `SymplecticForm`,
  `PoissonBracket`, `HamiltonianVectorField`, and `CanonicalTransformation`.
- `RigidBodySO3`, `EulerPoincareReduction`, and `LiePoissonSystem`.
- `LiouvilleIntegrableSystem`, `ActionAngleChart`, `KAMBoundary`,
  `ResonantNormalFormBoundary`, and `MelnikovBoundary`.
- `ThreeBodyModelHierarchy`, `FiniteTimeEnsembleExperiment`,
  `EscapeOrCaptureCriterion`, `IntegratorInvariantDrift`, and
  `ProbabilityEstimator`.
- `ContinuumBody`, `Motion`, `DeformationGradient`, `ObjectiveStrain`,
  `CompatibilityCondition`, `PiolaStress`, `CauchyStress`,
  `ConstitutiveLaw`, and `WeakBalanceLaw`.
- `CosseratConnection`, `MaterialFrameGauge`, `DefectCurvature`,
  and `DefectTorsion`.
- `FluidBalanceLaw`, `NewtonianStressLaw`, `NavierStokesClosure`,
  `ReynoldsTransport`, `VorticityCirculation`, `OrrSommerfeldProblem`,
  and `FiniteVortexHamiltonian`.

Design rules from the mechanics notes:

- A Lagrangian action is a functional on paths with admissible variations and
  boundary conditions.  It is not a scalar label.
- The Legendre transform is a theorem or support boundary requiring a regular
  velocity Hessian.  Singular and gauge systems must expose constrained
  Hamiltonian data rather than silently using ordinary Hamiltonian mechanics.
- Hamiltonian mechanics should use cotangent phase space, canonical one-form,
  symplectic form, Poisson bracket, Hamiltonian vector field, and phase-space
  action as separate typed objects.
- Rigid-body reduction must retain the group, algebra, inertia operator,
  momentum map or coadjoint action, and reduced equations.  Euler-top facts
  should not be plain coordinate formulas detached from `SO(3)` or
  Lie-Poisson structure.
- Perturbation and KAM interfaces must expose analytic domain,
  nondegeneracy or twist, Diophantine condition, smallness, small-divisor
  control, resonant normal forms, and the theorem/support status of each
  survival or breakdown claim.
- Three-body probability claims require a finite-time ensemble experiment:
  model, dimension, initial-data law, time horizon, integration scheme,
  loss/capture criterion, invariant drift budget, estimator, and limiting
  interpretation.
- Continuum mechanics must separate material and spatial tensors, objectivity,
  stress measures, weak forms, boundary data, and constitutive laws.
- Fluid mechanics must start from mass and momentum balance; Navier-Stokes is a
  closure obtained after adding a constitutive stress law and incompressibility
  or equation-of-state hypotheses.

## Statistical Mechanics Substrate

The statistical mechanics notes start from states as expectation functionals,
then build finite quantum systems, composite systems, entropy, commutative
probability, coarse graining, dynamics, variational principles, ensembles,
thermodynamics, response theory, and ideal/correlation benchmarks.  The Lean
library should preserve those distinctions instead of collapsing them into one
entropy or equilibrium predicate.

Implementation status:

- `PhysicsLogic/StatisticalMechanics/Foundations.lean` has landed as the first
  source-aligned statistical-mechanics slice.  It adds algebraic states as
  positive normalized expectation functionals, density representations as
  trace-pairing theorem boundaries, entropy-kind tagging, finite probability
  expectation, composite/product expectation records, coarse-graining
  tolerance records, finite microcanonical and canonical records, and static
  and Duhamel/Kubo-Mori response boundaries.
- `PhysicsLogic/StatisticalMechanics/CompositeEntropy.lean` has landed as the
  first composite-entropy refinement.  It adds bipartite entropy profiles,
  product, strict-correlation, and pure-pair entropy certificates, mutual
  information algebra, and algebraic-state reduction records for future partial
  trace/conditional-expectation instantiations.  The reusable AMPS entropy model
  now consumes these certificates while keeping Page-time correlation and
  product-from-purity as explicit source-boundary inputs.
- `PhysicsLogic/StatisticalMechanics/Dynamics.lean`,
  `PhysicsLogic/StatisticalMechanics/Thermodynamics.lean`, and
  `PhysicsLogic/StatisticalMechanics/IdealMatterCorrelations.lean` have landed
  as the second substrate slice.  They add state evolution, stationarity,
  equilibration, thermalization, ergodicity, mixing, Markov effective dynamics,
  dephasing channels, convex trial families, variational principles,
  Legendre-Fenchel pairs, thermodynamic representations, thermal-contact
  records, derivative/limit interchange boundaries, ideal finite-mode
  benchmarks, density-of-states approximations, correlation diagnostics,
  virial expansions, and cluster-expansion regimes.

Planned module spine:

- `PhysicsLogic/StatisticalMechanics/FiniteQuantum.lean`
- `PhysicsLogic/StatisticalMechanics/CompositeEntropy.lean`
- `PhysicsLogic/StatisticalMechanics/ClassicalProbability.lean`
- `PhysicsLogic/StatisticalMechanics/CoarseGraining.lean`
- `PhysicsLogic/StatisticalMechanics/Dynamics.lean`
- `PhysicsLogic/StatisticalMechanics/Variational.lean`
- `PhysicsLogic/StatisticalMechanics/Microcanonical.lean`
- `PhysicsLogic/StatisticalMechanics/Canonical.lean`
- `PhysicsLogic/StatisticalMechanics/Thermodynamics.lean`
- `PhysicsLogic/StatisticalMechanics/Response.lean`
- `PhysicsLogic/StatisticalMechanics/IdealMatterCorrelations.lean`

Core interfaces to land:

- `AlgebraicState`, `FiniteQuantumSystem`, `DensityRepresentation`,
  `TracePairingRepresentation`, and `ExpectationState`.
- `CompositeSystem`, `TensorFactorization`, `PartialTraceExpectationIdentity`,
  `ProductState`, and `EntanglementEntropyBoundary`.
- `EntropyKind`, with separate constructors or records for von Neumann,
  Shannon/Gibbs, Boltzmann, coarse-grained, thermodynamic, and entanglement
  entropy.
- `ClassicalProbabilityAlgebra`, `RandomVariableObservable`,
  `ProbabilityRole`, `LawOfLargeNumbersBoundary`, and
  `LargeDeviationBoundary`.
- `FiniteProductAsymptoticRecord`, carrying one-site law, product law,
  observable, topology, speed, rate function, and support theorem status.
- `FiniteCoarseGrainingRecord`, `MacroPartition`, `CoarseSubalgebra`,
  `ProjectionChannel`, `RepresentativeRule`, `Tolerance`, and
  `RobustnessCertificate`.
- `EquilibrationRecord`, `ThermalizationClaimRecord`,
  `ErgodicityBoundary`, `MixingBoundary`, `MarkovEffectiveDynamics`,
  `DephasingChannel`, and `TimeWindowDiagnostic`.
- `VariationalPrincipleRecord`, `FeasibleSet`, `TrialFamily`, `ConstraintSet`,
  `ConvexDualPair`, `LegendreFenchelBoundary`, and `RemainderBound`.
- `FiniteMicrocanonicalFamilyRecord`, `EnergyWindowScheme`,
  `DensityOfStatesConvention`, `ReservoirRemainderRecord`, and
  `ThermodynamicLimitClaim`.
- `FiniteCanonicalEnsemble`, `GrandCanonicalEnsemble`,
  `ConstrainedGibbsState`, `PartitionFunction`, and
  `FiniteEnsembleCalculationRecord`.
- `ThermodynamicRepresentationRecord`, `PotentialNaturalVariables`,
  `StabilityRegion`, `PhaseRegion`, `SubgradientConvention`, and
  `ThermalContactRecord`.
- `StaticResponseCoefficient`, `CumulantResponseIdentity`,
  `DuhamelResponseForm`, `KuboMoriInnerProduct`, and
  `DerivativeLimitInterchangeBoundary`.
- `IdealBenchmarkRecord`, `ContinuumDensityOfStatesApproximation`,
  `BoseTraceConvergence`, `FiniteCapacityCondensationBoundary`,
  `CorrelationDiagnosticRecord`, `VirialExpansionBoundary`, and
  `ClusterExpansionRegime`.

Design rules from the statistical mechanics notes:

- A state is a positive normalized expectation functional.  A density operator
  is a finite-dimensional representation theorem, not the primitive object for
  every system.
- Tensor-factor decompositions and partial traces require explicit composite
  system data.  Factorization must not be assumed in gauge theories or QFT.
- Entropy declarations must state which entropy is meant and which variables,
  coarse graining, ensemble, or limit make it meaningful.
- Classical probability is the commutative-observable limit of the same
  expectation-state language, plus explicit probability roles such as
  preparation, reduced description, frequency, typicality, inference, or
  effective stochasticity.
- Coarse graining needs a map, partition, subalgebra or projection,
  tolerance, representative rule, and robustness statement.
- Stationarity, equilibration, thermalization, ergodicity, mixing, effective
  Markovianity, and dephasing are distinct records with different diagnostics.
- Legendre-Fenchel duality is the safe primitive.  Differentiable Legendre
  transforms need convexity, domain, and differentiability hypotheses.
- Microcanonical and canonical ensembles are exact finite constructions first.
  Thermodynamic meaning comes from reservoir records, scaling limits, and
  remainder control.
- Thermodynamic potentials require a representation record: system family,
  variables, domain, natural variables, stability or phase region,
  differentiability or subgradient convention, ensemble equivalence, and
  contact assumptions.
- Equal-time covariance formulas are not valid substitutes for quantum Kubo
  response.  Noncommuting response should use Duhamel or Kubo-Mori forms.
- Ideal-matter claims require a benchmark record and, when continuum
  integrals replace sums, an approximation theorem or explicit boundary with
  test function and remainder.

## Paper Benchmark Consequences

Paper files are benchmark clients of the domain libraries.  They should become
thinner, not richer, as the mechanics/statistical-mechanics substrate improves.

Immediate paper implications:

- Bell remains the current proof-bearing exemplar.
- Kolmogorov has started moving through the fluids substrate: its four-fifths
  coefficient extraction consumes shared Karman-Howarth radial-balance and
  inertial-limit records.  The next pass should move correlation diagnostics,
  ensemble hypotheses, and high-Reynolds limits into shared domain objects.
- AMPS should be refactored through finite quantum information and entropy
  interfaces before any Page-theorem content claim is made.
- Coleman2D should depend on theorem-bearing infrared fluctuation and
  Goldstone/Mermin-Wagner substrate, or else remain an honest shape-only map.
- cTheorem should wait for response/RG/monotonicity support after the unread
  statistical mechanics Volume II material is studied.
- WittenConstraints should remain failing until the `SU(N)` flat-sector count,
  paired-spectrum index computation, regulator preservation, analytic control,
  and continuum-vacuum bridge are theorem-bearing or imported theorem-bearing
  facts.  A supplied `gaugeRank` or quantized-sector count is not Witten's
  computation.

## Execution Order

1. Finish the source-study ledger for mechanics and statistical mechanics,
   especially the unread mechanics auxiliary TeX files and statistical
   mechanics Volume II.
2. Extend `ClassicalMechanics` from the landed variational, rigid-body,
   celestial, and continuum records toward concrete canonical examples and
   theorem-bearing replacement targets for each reduction boundary.
3. Continue the Kolmogorov refactor through the landed fluid records, replacing
   remaining paper-local correlation, ensemble, and asymptotic objects with
   domain objects where the content is genuinely shared, and keeping
   statistical similarity, Karman-Howarth derivation, and high-Reynolds limits
   as explicit theorem/support boundaries until proved.
4. Land finite statistical-mechanics foundations: algebraic states, density
   representations, composite systems, partial trace identities, entropy
   taxonomy, and finite ensemble calculations.
5. Land coarse-graining, dynamics, thermodynamic representation, response, and
   ideal/correlation records.
6. Refactor paper benchmarks to consume these domain modules and update their
   content-boundary ledgers.
7. Promote only those papers whose advertised computation is `derivedInLean`
   or theorem-bearing through named imports; otherwise keep them as failing or
   partial reconstruction maps.
8. Add audit checks only after the new interfaces exist, so the audit enforces
   real source-aligned structure rather than another metadata layer.

## Completion Gates

- Every source file claimed as reviewed has been fully line-read and logged in
  `agents_chat.md`.
- Mechanics and statistical mechanics roots expose source-aligned typed
  structures, laws, theorem boundaries, and examples, not scalar wrappers.
- At least one non-Bell paper becomes genuinely content-bearing by computing
  or proving its advertised result through the substrate.
- WittenConstraints is not promoted until the Lean interface reconstructs the
  index calculation itself rather than the consequence of a supplied rank.
- Documentation, paper ledgers, and audits use the same classification
  vocabulary for derived content, supplied parameters, source boundaries,
  physics assumptions, external mathematics, and argument-shape-only steps.
