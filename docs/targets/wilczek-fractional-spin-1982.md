# Wilczek 1982 Fractional-Spin Target

## Primary Source

Frank Wilczek, *Quantum Mechanics of Fractional-Spin Particles*, Physical
Review Letters 49 (1982), 957-959.

The archived original APS Letter is:

- `references/paradigm/condensed-matter/wilczek-fractional-spin-1982/wilczek-fractional-spin-1982.pdf`

No author TeX is known to be available. The stable three-page journal PDF is
used for semantic parsing and pagination.

## Formal Scope

`PhysicsLogic/Papers/WilczekFractionalSpin1982.lean` must capture:

1. a charged particle bound to a flux tube in an effectively
   two-dimensional system sees an azimuthal vector potential even where the
   exterior magnetic field vanishes;
2. a singular gauge removes the exterior potential but uses a multivalued
   gauge function and therefore produces the twisted full-rotation boundary
   condition of equations (1)-(4);
3. that boundary condition shifts the one-anyon orbital-angular-momentum
   spectrum by `Delta = q Phi/(2 pi)`;
4. for two identical composites, weak electrostatic forces are treated
   perturbatively by taking `q -> 0` at fixed `q Phi`, and center-of-mass and
   relative coordinates are introduced;
5. equations (5)-(6) distinguish a full relative winding from an exchange,
   establish that the full winding is two exchanges, and assign phases
   `4 pi Delta` and `2 pi Delta`;
6. `Delta = 0` gives effective bosons, `Delta = 1/2` gives effective
   fermions, every `0 <= Delta <= 1/2` is realized by an actual typed
   charge-flux composite and pair, the exact source phase laws imply genuine
   continuity, and selected intermediate values satisfy
   `0 < Delta < 1/2` and give fractional exchange statistics;
7. the anyon spin combines intrinsic spin with `Delta`, and the exchange
   phase agrees with the paper's generalized spin-statistics relation;
8. equation (7) shifts relative angular momentum to even integer plus
   `2 Delta`, so nonzero `Delta` produces a centrifugal barrier;
9. the harmonic-well calculation of equations (8)-(9) separates
   center-of-mass and relative oscillators and shows that intermediate-
   statistics two-anyon levels are not simple combinations of one-anyon
   levels;
10. path amplitudes carry a phase proportional to relative winding, which
    can be represented as a topological long-range interaction or absorbed
    into extended, generally non-`2 pi`-periodic states;
11. for three or more identical anyons the physical configuration space
    identifies permutations and excludes coincidences, wavefunctions live on
    its universal cover, and the paper explicitly leaves its useful
    parametrization and many-anyon statistical mechanics unresolved.

## Shared Framework

The paper and Arovas-Schrieffer-Wilczek 1984 independently realize
`Framework/PlanarExchangeStatistics`.

The shared component retains only:

- identical excitations in a planar configuration;
- a full winding path and an exchange path;
- the fact that two exchanges trace the full winding;
- paper-local full-winding and exchange phase calculations;
- the composition of the two exchange phases into the full-winding phase;
- a separate fractional-statistics interpretation.

The adapter also grounds the exact selected exchange model in the
paper-local theory role `chargeFluxCompositeQuantumMechanics` and the world
role `selectedPlanarCompositePair`. The theory bridge retains effective
two-dimensionality, weak electrostatic forces at fixed charge-flux product,
and the named exact sixteen-component model. The world bridge retains the
identical pair, planar restriction, both paths, and their winding relation.
Neither bridge assumes the phase calculation, classification bridge, route,
or established result.

`two_anyon_setup_realizes_shared_selected_exchange_setup` maps those five
pair/path facts into the shared pre-output setup. Both route construction and
grounding consume that adapter. The established endpoint stores the direct
setup and phase/classification outputs, then reconstructs its
implication-valued contracts.

The completed two-anyon route also realizes
`DirectStructuralPlanarExchangeStatisticsExplanationAt`. Its typed
constraint retains Wilczek's selected composite system, identical pair,
full-winding and exchange paths, both phases, and weak-electrostatic regime.
It is satisfied only after the complete setup, phase calculations,
composition, and fractional-classification bridge are established. The
distinct phenomenon retains the selected pair, exchange phase, and regime;
the shared converse countermodel shows that declaring this phase fractional
without calculating it is not an explanation.

The source-sensitive adapter retains a distinct Wilczek derivation token.
`SingularGaugeExchangeCalculation` narrows the p. 958 argument to regular-
gauge exchange invariance, singular-gauge removal of the pair potential, and
boundary conditions (5)-(6); it excludes the later relative-momentum and
harmonic-well results. Together with the narrow fractional-classification
contract, it makes
`singular_gauge_inputs_make_shared_planar_exchange_route_applicable`.
`singular_gauge_inputs_realize_source_structural_planar_exchange_statistics_explanation`
executes that route directly. A shared countermodel proves that complete
fractional exchange statistics and the ordinary explanation do not recover
this regular-gauge/singular-gauge provenance.

Wilczek's charge-flux construction, singular gauge, boundary conditions,
angular-momentum spectrum, harmonic well, and universal-cover discussion
remain paper-local. Arovas-Schrieffer-Wilczek's adiabatic Hall-state
calculation, fractional charge, variational caveat, and nondynamical
statistical potential also remain paper-local.

Wilczek's endpoint classification and physically realized continuous
interpolation in `Delta` also remain paper-local. A typed family supplies a
charge-flux composite, identical pair state, flux tube, exterior potential,
and full-winding/exchange paths at every parameter between the endpoints.
Every member retains the exact source equations
`q(Delta) Phi(Delta) = 2 pi Delta`, `theta_exchange = 2 pi Delta`, and
`Theta_winding = 4 pi Delta = 2 theta_exchange`. Lean derives
`ContinuousOn` from the exchange formula, recovers exchange phases zero and
`pi` at the endpoints, and proves that their charge-flux products differ.
The selected paper calculation is one identified family member; its
fixed-`q Phi` controlled approximation is not incorrectly imposed across
physically different family members. The shared component retains only the
selected fractional exchange classification independently repeated by the
two papers; it does not silently promote Wilczek's continuous charge-flux
family into a shared assumption for the Hall-quasihole route.

The source map now keeps the one-anyon gauge calculation, two-anyon phase
calculation, classification bridge, spin calculation, relative-motion
assessment, harmonic-spectrum calculation, winding calculation, and
many-anyon assessment as independent implication-valued inputs. Two-anyon,
spin, harmonic, and many-anyon local setups are separate atoms and are
assembled only from checked predecessor outputs. The selected intermediate
`Delta` condition appears explicitly in both the exchange-classification
route and the harmonic-spectrum route, while nonzero `Delta` is a separate
local datum for the centrifugal-barrier conclusion. Every nonempty step
reopens its exact `ClaimsHold` premises rather than extracting hidden
physics from a route certificate.

## Logical Cautions

- A vanishing exterior magnetic field does not remove the quantum effect of
  the vector potential.
- Removing the potential by a singular gauge does not restore ordinary
  periodic boundary conditions.
- A full winding phase does not determine an exchange phase without the
  explicit two-exchanges/full-winding relation.
- A calculated exchange phase does not classify itself as fractional
  statistics; the boson/fermion comparison is a separate bridge.
- Bose/Fermi endpoints, a selected intermediate classification, and a
  fractional exchange phase do not by themselves supply continuous
  interpolation in `Delta`; every intermediate physical composite and its
  exact source equations are separate paper-local content.
- A real-valued formula does not realize the physical composites it labels;
  three actual samples also do not supply every member of the interval.
- Merely differing from the two endpoint values does not make `Delta`
  intermediate; the source conclusion requires `0 < Delta < 1/2`.
- Fixing `q Phi` during one weak-electrostatic calculation must not be
  confused with holding the same product fixed across distinct family
  members, which would make Bose/Fermi interpolation impossible.
- The weak-electrostatic limit is a controlled regime assumption, not a
  statement that all interactions vanish.
- The harmonic-well spectrum is one solvable example and does not solve
  generic external potentials.
- The paper does not provide a complete many-anyon quantum mechanics or
  statistical mechanics.

## Acceptance Criteria

- Every source-mapped route ends in a substantive Lean theorem.
- Every route has exhaustive semantic realization.
- Downstream setup steps combine exact checked predecessor claims with
  explicit local data rather than extracting witnesses from route
  certificates.
- Intermediate `Delta`, nonzero `Delta`, and every implication-valued
  calculation remain named source inputs until their exact result steps
  consume them from `ClaimsHold`.
- The shared planar-exchange adapter is realized independently by Wilczek
  1982 and Arovas-Schrieffer-Wilczek 1984.
- The Wilczek adapter proves theory/model/world grounding and the resulting
  grounded shared exchange-statistics proposition.
- Grounding requires the selected identical planar-pair and path setup but no
  full-winding phase, exchange phase, composition, or fractional
  classification output.
- The Wilczek adapter separately exposes
  `NonvacuousPlanarExchangeStatisticsAt` from the source-backed two-anyon
  route.
- The same source-backed route exposes the typed structural explanation, and
  a declared fractional classification without an exchange-phase calculation
  does not satisfy its constraint.
- The p. 958 regular-gauge/singular-gauge route has a distinct source token;
  complete exchange statistics cannot reconstruct that derivation.
- The shared sensitivity theorem proves that changing every selected system,
  pair, path, phase, regime, or retained relation family falsifies the direct
  nonvacuous exchange proposition itself, independently of exact whole-model
  equality.
- The Wilczek adapter restricts two-exchange composition to the paper's
  selected exchange and full-winding paths, phase composition to its selected
  phases, and fractional classification to its selected pair, phase, and
  weak-electrostatic regime.
- `FractionalStatisticsResult` separately retains the Bose endpoint, Fermi
  endpoint, strictly intermediate classification, continuous interpolation
  across the explicit `0` to `1/2` parameter interval, the fractional
  exchange-phase conclusion, and an actual physical charge-flux family.
- The physical-family source claim is independently reviewed and appears as
  an explicit output of the two-anyon exchange route.
- The source phase equations prove `ContinuousOn` and recover both
  endpoint exchange phases without assuming a named continuity predicate.
- Independent inhabited countermodels distinguish finite samples, formal
  unrealized phase families, a globally fixed charge-flux product, wrong
  exchange-phase scaling, parameters outside the interpolation interval,
  and unresolved many-anyon dynamics.
- `grounded_two_anyon_exchange_transfers_every_shared_claim` transfers every
  retained winding, exchange, composition, classification, and direct
  nonvacuity claim.
- Gauge, oscillator, path-integral, and configuration-space calculations
  remain explicit theorem hypotheses.
- The APS source is checksum-audited.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the singular gauge transformation or oscillator spectrum;
- constructing braid groups or their representations;
- introducing Chern-Simons or topological quantum field theory;
- proving a relativistic spin-statistics theorem in `2+1` dimensions;
- solving three-or-more-anyon configuration spaces;
- deriving fractional quantum Hall physics from the charge-flux model.
