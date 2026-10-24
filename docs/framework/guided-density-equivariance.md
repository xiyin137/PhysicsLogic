# Guided-Density Equivariance

`PhysicsLogic/Framework/GuidedDensityEquivariance.lean` extracts the narrow
density-equivariance inference independently used by Bohm 1952 and
Durr-Goldstein-Zanghi 1992.

## Shared Route

A paper selects a wave, an ensemble, an initial time, a later time, and a
regime. The setup says that the selected ensemble density initially equals
the density determined by the selected wave, and that both densities obey one
common guided continuity evolution in the declared scope. A separate
paper-local propagation or uniqueness calculation yields equality at the
selected later time.

## Paper Realizations

Bohm 1952 uses the continuity equation and its added guidance law to preserve
quantum equilibrium, while keeping relaxation from arbitrary nonequilibrium
as an expectation rather than a derivation. Durr-Goldstein-Zanghi 1992 uses
equation (3.14) for equivariance, while keeping typicality, conditional
probability, absolute uncertainty, and nonrelativistic scope paper-local.

The source-sensitive adapters do not assume the common-flow premise. Bohm's
typed derivation starts with polar Schrödinger continuity, the configuration
guidance postulate, particle-ensemble continuity, and the calculation that
identifies their flow before invoking density propagation. The 1992 typed
derivation separately establishes ensemble guidance-continuity, Schrödinger
current-continuity, the identity `J = |psi|^2 v`, substitution to obtain wave
guidance-continuity, and only then the common-flow premise.

These derivations are intentionally not identified. The ordinary structural
explanation retains the shared initial-agreement, common-flow, and propagation
route. The source-sensitive explanation additionally carries one typed
paper-local derivation and its proposition-valued realization relation.

## Grounding And Transfer

The established result is defined directly as exact selected semantics
together with initial agreement, common evolution, and later agreement. The
complete setup, imported propagation calculation, and route applicability are
reconstructed from that direct endpoint rather than stored in its definition.
Each paper separately supplies theory use and world representation, then
transfers every shared claim through a named theorem.

Grounding requires the selected pre-output setup: exact semantics, initial
agreement, and common guided evolution. It does not assume the propagation
calculation, later agreement, route applicability, or established
equivariance.

## Direct Result And Audit

`NonvacuousGuidedDensityEquivarianceAt` states the model-native stopping
point without implication-valued calculation bridges: initial density
agreement, the selected common guided continuity evolution, and later density
agreement all hold together for the same five selected indices. Both paper
adapters project their complete source-shaped routes to this proposition.

A false-setup countermodel keeps an implication-valued propagation
calculation true while withholding common evolution, so it cannot establish
the direct result or theory-model grounding. A second countermodel has the
complete grounded setup but no later agreement, proving that grounding does
not manufacture the propagation calculation or route. The finite sensitivity
witness realizes the direct proposition and makes all five selected indices
and all three semantic families truth-sensitive. Changing any one of the
eight retained model components breaks
`NonvacuousGuidedDensityEquivarianceAt`, rather than merely changing exact
record equality.

A separate Bool countermodel completes the route and realizes the ordinary
structural explanation while making the selected derivation relation false.
It therefore refutes recovery of source-sensitive explanation from successful
equivariance alone.

## Exclusions

The component defines no wave function, configuration space, probability
current, guidance equation, Born rule, typicality, relaxation, measurement,
conditional probability, or ontic randomness. Those meanings remain
paper-local until another independent paper earns a narrower shared
extraction.

The two paper-local countermodel families are finite and value-backed. Bohm's
polar witness retains a regular point, positive mass and reduced Planck
constant, the Hamilton-Jacobi relation, and the quantum-potential formula
while falsifying continuity. His other witnesses retain a conserved density,
equilibrium and nonequilibrium histories, separated packet supports with an
occupied branch, and distinct remote configurations while withholding the
separate actual-configuration, relaxation, fundamental-collapse, or signalling
relation. The 1992 witnesses similarly keep equilibrium histories,
conditional-wave identity tied to the actual environment configuration, a
finite universal measure and one-world frequency, a determinate history with
quantum statistics, and an explicit
uncertainty resolution bound. The non-implications therefore do not depend
on proposition names or truth-table fixtures.
