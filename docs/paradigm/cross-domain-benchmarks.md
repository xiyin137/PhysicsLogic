# Cross-Domain Paradigm Benchmarks

This file is an audit aid. The deliverable remains Lean definitions and
theorems; the table records why a shared abstraction is being considered and
which primary source must be able to instantiate or challenge it.

| Domain | Primary paper | Logical pressure on the shared layer |
|---|---|---|
| Statistical mechanics | Lee and Yang 1952, Parts I-II | Finite systems can remain regular while a phase boundary appears only through an infinite-volume limiting process; accumulation of partition-function zeros needs an explicit physical-singularity bridge. |
| Statistical mechanics | Kadanoff 1966 | Coarse-graining selects collective variables and assumes approximate closure; a projected cell description must not be identified with an exact RG transformation without an explicit preservation claim. |
| Statistical inference and mechanics | Jaynes 1957, Parts I-II | Maximum-entropy epistemic probability, objective frequency, physical state enumeration, macroscopic concentration, thermodynamic entropy, exact unitary dynamics, information loss, and approximate Markovian rates must remain distinct; a thermometer dictionary and time-scale assumptions are substantive bridges. |
| Brownian statistical mechanics | Einstein 1905 and Smoluchowski 1906 | A frequency law or equiprobable binomial model can support distinct predictive outcomes without establishing ontic branching; state completeness, support soundness, physical-possibility coverage, and exact agreement are separate commitments. |
| Nonequilibrium statistical mechanics | Jarzynski 1997 | An equilibrium quantity is inferred from a nonequilibrium ensemble; preparation, averaging, weak coupling, and practical estimability are distinct logical conditions. |
| Nonequilibrium statistical mechanics | Onsager 1931, Part I | Thermodynamic positivity, detailed balance, microscopic reversibility, ensemble-average regression, reciprocal coefficients, dissipation extrema, and magnetic-field reversal are distinct; the proved anisotropic heat result must not be promoted to the deferred general transport theorem. |
| Statistical transport | Mori 1965 | Conserved small-wave-vector variables become slow collective modes, but their retention in a local equation additionally requires the paper's finite-memory and time-scale-separation approximation. |
| Fluid dynamics | Forster, Nelson, and Stephen 1977 | Hydrodynamics requires a joint long-distance and long-time regime with retained conserved slow modes; Model C flowing to the Model A infrared class is not microscopic identity or unrestricted universality. |
| Fluid turbulence | Kolmogorov 1941 | Local homogeneity, local isotropy, whole-flow isotropy, first and second similarity, selected-statistic universality, viscosity independence, dimensional consequence, coefficient determination, experimental testability, and rigorous establishment must remain distinct. |
| Nonlinear dynamics | Fermi, Pasta, and Ulam 1955; Lorenz 1963 | A finite executed run with selected validation checks can support a model-scoped dynamical claim without proving the exact trajectory or continuum flow, exhausting every relevant check, or licensing atmospheric or long-time transfer. |
| Computational statistical mechanics | Metropolis et al. 1953 | Finite-cycle equation-of-state evidence with statistical checks remains open with respect to finite-size systematics and the thermodynamic-limit claim. |
| Condensed matter | Hohenberg and Kohn 1964 | A reduced variable can determine a fuller description only on a stated admissible class, here including a nondegeneracy restriction; determination does not by itself establish ontological fundamentality. |
| Condensed matter | Laughlin 1983 | A proposed collective state is supported by variational, numerical, screening, and gauge-invariance routes; an emergent excitation requires defining physical properties, not merely assigning a particle name. |
| Nuclear physics | Kaplan, Savage, and Wise 1998 | Couplings run with subtraction scale while amplitudes remain scale independent; power counting is regime- and scheme-sensitive, and selected interactions are resummed rather than uniformly treated perturbatively. |
| Cosmology | Guth 1981 | A mechanism can solve explicitly formulated horizon and flatness problems while failing viability through a separate exit problem; the judgment that initial data are unnatural is model-relative and is not a mathematical consequence alone. |
| Black-hole thermodynamics | Bekenstein 1973 | Merger consistency and a selected universal area scale support a linear entropy form without fixing its dimensionless coefficient or establishing the later exact normalization; candidate scope, constraint coverage, and physical establishment are separate. |
| Observational cosmology | Penzias and Wilson 1965 | A calibrated mathematical residual becomes a physical background value only through foreground separation, interpretation, detection, and a faithful quantity-value representation bridge. |
| Quantum foundations | Bell 1964 | No-signalling, locality, factorization, deterministic completion, and empirical agreement must remain distinct. |
| Quantum foundations | Bohm 1952, Part II | A standard observable can assign a recorded value without faithfully representing the corresponding premeasurement physical quantity; formal association and physical possession must remain distinct. |
| Quantum mechanics | Aharonov and Bohm 1959 | Predicted flux dependence, an available within-exposure intervention, control of the transient induced electric field, completed observation, calculational phase mediation, and selection of a physical causal interpretation must remain distinct. |
| Atomic, molecular, and optical physics | Ramsey 1950 | Absence of an oscillating drive is not absence of a fixed field; matched pulses, intervening phase accumulation, single-velocity probability, velocity averaging, operational accessibility, actual performance, and observer-independent existence must remain distinct. |
| Quantum field theory | Seiberg-Witten 1994 | Local effective variables, dual descriptions, charged excitations, and confinement interpretations require separate bridge propositions. |
| Lattice gauge theory | Creutz 1980 | Independent starts, finite-size checks, and a loop fit support a finite-cutoff string tension; continuum confinement and coexistence require additional regime and evidential bridges. |
| Quantum gravity | Maldacena 1997 and Witten 1998 | Exact duality proposals, strong/weak calculational regimes, observable dictionaries, and interpretive identity must not collapse into one relation. |

## Admission Rule

A generic concept enters `PhysicsLogic/Philosophy` or
`PhysicsLogic/Paradigm` only when:

1. its Lean definition is relational and meaningful after renaming;
2. it supports a substantive implication theorem;
3. an overstrong converse is rejected by a checked countermodel when
   feasible;
4. at least two independent domains need the same relation or inference
   pattern;
5. paper-specific physical vocabulary remains outside the shared module.
