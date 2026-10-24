# Supersymmetric Vacuum Energy

## Repeated use

`PhysicsLogic/Framework/SupersymmetricVacuumEnergy.lean` is extracted from
two independent primary-paper uses:

- Witten 1981 derives that a zero-energy state gives zero ground energy and,
  through the global breaking-energy criterion, unbroken supersymmetry.
- Witten 1982 uses a nonzero finite-volume index to force a zero-energy state
  and then applies the same zero-state-to-unbroken inference.

The selected-regime route is retained. Both papers also use actual Hermitian
charge squares and normalized invariant states, now represented by the
shared `SupersymmetricOperator` core. The 1981 global breaking criterion and
its extension to Goldstino physics remain paper-local.

## Actual Operators

`ChargeEnergyData` stores linear supercharges and a real normalization, not
their desired conclusions. The Hamiltonian is computed as
`H = c sum_alpha Q_alpha^2`; energy is `Re <psi,H psi>`. Symmetry and
`c > 0` imply positivity and identify zero expectation with the common
charge kernel. A normalized kernel vector is an actual ground state.
`AttainedGroundEnergyAt` requires a normalized minimizer, not just an
infimum. Absence of invariant states implies positive ground energy only
when that minimum is attained.

The common invariant inner-product domain need not be finite dimensional or
complete. Domain symmetry is not essential self-adjointness or a proof that
this is the correct domain for a physical theory. Witten 1981 equation (1)
retains four charges and `c = 1`; this does not assert the remaining
super-Poincare relations. The distinct one-charge convention used in Witten
1982 is `Q^2 = H`.

`GradedChargeData` contains an actual symmetric involution `Gamma` that
anticommutes with `Q`. For a normalized even eigenstate at `E > 0`,
`Q psi / sqrt(E)` is a normalized odd eigenstate at the same energy.
The partner operation is involutive and opposite parities are orthogonal.
At zero energy, the charge annihilates the state instead.

The two source adapters use this core differently. Witten 1981 derives its
Hamiltonian-square calculation from represented charge actions and retains
selected ground-state attainment as input. Witten 1982 supplies a complete
paired Hilbert basis in an invariant subdomain and requires summability of
the heat weights. Its nonzero regulated index supplies an actual normalized
zero state, which then proves attainment. A greatest-lower-bound bridge
identifies this energy with the selected paper value without presupposing
attainment.

A constructed `l2(N) plus l2(N)` system has charge coefficients
`1/(n+1)`, positive energy for every normalized state, and energy infimum
zero, but no ground-state minimizer. It violates finite-energy-sublevel
finiteness and is not claimed to model finite-volume Yang-Mills theory.
The separate consumer constructs finite two-, three-, and four-state
operators without importing either paper or a production countermodel.
It tests actual pairing, additive energy shifts, and zero-index ambiguity.
The countable spectral trace and its convergence counterexamples remain
paper-local to Witten 1982; no second source has justified extracting that
interface yet.

## Exact model

`SupersymmetricVacuumEnergyCalculationModel` is proof-free. It retains the
physical regime, calculated ground-state energy, zero-energy value, and three
relation families: existence of a zero-energy state, ground-state energy as a
function of regime, and supersymmetry breaking as a function of regime.

`SelectedSupersymmetricVacuumEnergyDataAt` requires equality with the unique
model at the context-owned `selectedRegime`. It asserts no state existence,
spectral bridge, breaking criterion, route applicability, or conclusion.
`SelectedVacuumEnergySetupAt` applies that certificate to the regime entering
the technical route, preventing direct relations at an unselected regime from
establishing the result.

The mutation audit changes all three selected values and all three relation
families and proves that each change fails exact selected-data semantics. A
second direct audit shows that each of those components also changes the
model-native nonvacuous endpoint.

## Technical route

The shared route contains:

1. exact selected-regime setup;
2. existence of a zero-energy state;
3. a paper-local bridge from that state to zero ground energy;
4. the criterion relating supersymmetry breaking to nonzero ground energy.

Those inputs establish `EstablishedUnbrokenZeroEnergyVacuumAt`. Its direct
model proposition, `NonvacuousUnbrokenZeroEnergyVacuumAt`, requires the
selected ground-energy coordinate, actual zero state, exercised one-way
spectral bridge, breaking criterion, zero-energy output, and unbroken
conclusion together. The ten shared claim constructors are exhaustive for
this route.

Countermodels show that a zero-energy state does not supply the spectral
bridge, zero ground energy does not definitionally imply unbroken
supersymmetry, and direct outputs at an unselected regime do not establish the
selected result.

The same route now projects into
`Paradigm/ExplanationModes.StructuralExplanationContext`. The ordinary
`SupersymmetricVacuumRouteConstraint` retains the selected regime, ground
energy, and zero-energy value without storing a proof. The source-sensitive
`SupersymmetricVacuumDerivationConstraint` adds one typed paper-local
derivation and its proposition-valued realization relation. A completed route
realizes the ordinary explanation; a realized source derivation plus that
route realizes the source-sensitive explanation. The latter exposes its
derivation and entails the former after forgetting only provenance.

Witten 1981 instantiates the source relation with its Hamiltonian-square,
ground-state, and zero-state premises. Witten 1982 instantiates a distinct
source relation with realized finite-volume index, nonvanishing index, and the
zero-state-to-ground-energy bridge; the zero-energy state remains derived from
that nonzero index. A countermodel has the completed ordinary explanation
while its source relation is false, so common zero-energy output does not
identify the two derivations.

## Grounding boundary

Theory/model/world grounding is independent of the technical route.
`theory_model_inputs_establish_grounding` consumes only exact model selection,
paper-local theory use, paper-local world representation, and conditional
claim transfer to theory and world. It consumes no zero-state evidence,
spectral bridge, breaking criterion, applicable route, or established vacuum
result.

Converse countermodels show that a completed technical result does not supply
missing grounding, while universally declared theory and world claims do not
reconstruct the route. No branch or assessment tag remains: the shared module
has exactly the one route justified by two independent papers.

## Paper scope

Witten 1981 uses the shared route only in the selected global-supersymmetry
regime. Its Hamiltonian calculation establishes the stronger paper-local
`GlobalVacuumEnergyCriterionAt`, and its absence-of-zero-state, positive-
energy, broken-supersymmetry, Goldstino, instanton, and supergravity arguments
remain local. In particular, the global positive-vacuum-energy criterion is
not extended to local supergravity.

Witten 1982 grounds the shared route in the selected pure four-dimensional
`N = 1`, `SU(N)` theory at finite spatial volume. Supersymmetry-preserving
boundary conditions, graded-trace realization, nonzero-index calculation,
zero-state inference, and energy bridge remain separate route premises. Its
one-way passage from zero energy at every finite volume to zero energy at
infinite volume, the failure of the converse, and the boundary-condition
comparison remain paper-local.

Primary-source anchors are Witten 1981, journal pp. 515-518, and Witten 1982,
journal pp. 254-258. Both active paper modules retain more detailed anchors in
their source maps.
