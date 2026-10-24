# Bernstein-Greene-Kruskal 1957 Formalization Target

## Primary Source

I. B. Bernstein, J. M. Greene, and M. D. Kruskal, *Exact Non-Linear
Plasma Oscillations*, Project Matterhorn report NYO-7898, Princeton
University, June 10, 1957. The authors' complete original report predates
the article in *Physical Review* **108** (1957), 546-550.

The original report is archived as:

`references/paradigm/plasma-physics/bernstein-greene-kruskal-1957/bernstein-greene-kruskal-1957-original.pdf`.

No author TeX exists. `SOURCE.md` records the DOE OSTI copy and checksums;
the adjacent OCR is search-only, while the PDF remains authoritative for
equations and pagination. Source anchors use the report's internal pages
v-vii and 1-19.

## Required Formal Content

`PhysicsLogic/Papers/BernsteinGreeneKruskal1957.lean` must distinguish and
connect:

1. the one-dimensional, fully ionized, collisionless electron-ion plasma;
2. the wave frame in which the nonlinear electrostatic wave and all selected
   quantities are stationary;
3. the collisionless Boltzmann equation coupled self-consistently to
   Poisson's equation, including the report's printed equations (1)-(4) as
   typed value-level readouts calibrated to actual derivatives and velocity
   integrals: the opposite ion/electron force signs,
   electron-minus-ion charge density, species energies, and a distribution
   that depends on energy separately in the positive and negative velocity
   branches and on the connected orbit component rather than incorrectly
   forcing both direction branches or disconnected trapped wells to be equal;
4. particle energy as a constant of motion and distribution functions that
   depend on energy in the stationary solution;
5. trapped particles with the opposite ion/electron potential-energy
   thresholds, two real zero-velocity turning points around an allowed
   interior, a forbidden barrier separating a second allowed region, equal
   occupation of the two velocity directions within each region, and the
   independent nonnegative populations of disconnected trapping regions;
6. untrapped particles and the remaining freedom to partition them between
   velocity directions, including physically admissible unequal directional
   occupations at the same particle energy;
7. the direct differential-equation route from prescribed ion and electron
   distributions to an effective-potential equation, quadrature, and
   periodic or aperiodic stationary solutions, including the report's
   printed equations (6)-(8) as typed value-level readouts: the first
   integral, the two species energy integrals defining the effective
   potential, the turning-point derivative condition, and the signed
   quadrature;
8. the inverse integral-equation route from a prescribed potential, ion
   distribution, and untrapped-electron distribution to a calculated trapped
   distribution, including the report's printed equations (9)-(11) as typed
   value-level readouts: the trapped-density convolution, known-density
   decomposition, endpoint condition, profile-range scope, below-threshold
   domain, and Laplace inversion, together with equation (12)'s separate
   substituted three-term formula from the net-density derivative,
   passing-electron distribution, and ion-distribution derivative;
9. the boundary condition and nonnegativity requirement that make the
   calculated trapped population a legitimate physical distribution;
10. the interval-by-interval construction in which disconnected trapped
    populations are adjusted while untrapped populations remain common;
11. the qualified construction of essentially arbitrary twice-differentiable
    potential profiles, including isolated pulses and nondissipative fronts;
12. arbitrary periodic wavelength and independently chosen Galilean wave
    velocity, with the untrapped partition used to set laboratory mass
    velocity to zero;
13. the resulting absence of a one-to-one wavelength-velocity or
    frequency-wave-number dispersion relation for this solution family;
14. the small-amplitude calculation, under the paper's analytic
    passing-distribution condition, yielding half-integral rather than
    ordinary integral powers for the trapped distribution;
15. the consequent inadequacy of a regular first-order linear distribution
    for representing these stationary waves;
16. the separate moment-matching argument: trapped particles affect only the
    density moment at first order, the Dirac-delta coefficient is fixed by
    that density correction, and the resulting principal-value surrogate
    recovers every moment to first order;
17. the interpretation of the singular term as a linear representation of
    trapped-particle effects, while the exact nonlinear distribution remains
    well behaved;
18. the absence of Landau damping for the selected singular linear surrogate,
    not a refutation of Landau's analytic-initial-data result;
19. the Galilean transformation from wave-frame stationarity to a traveling
    laboratory-frame wave; and
20. the explicit open obligations concerning interparticle collisions and
    stability, which block an unconditional claim that the waves exist in an
    actual plasma.

## Logical Routes

The source map and coverage module must realize eight routes:

1. collisionless wave-frame setup, energy-orbit solution, and the distinct
   trapped and untrapped population rules;
2. the direct differential-equation and quadrature construction;
3. the inverse trapped-population integral-equation construction with
   boundary and nonnegativity conditions;
4. interval extension, pulse/front construction, arbitrary periodic waves,
   and nonunique dispersion data;
5. the half-integral small-amplitude expansion and regular-linearization
   obstruction;
6. the moment-matched singular first-order surrogate and its physical
   trapped-particle interpretation;
7. laboratory-frame travel together with the unresolved collision and
   stability conditions on physical existence; and
8. a complete scoped assessment retaining all preceding routes.

Every source-local setup, calculation contract, interpretation bridge, and
open-scope assessment is an independent semantic hypothesis. A dependent
result step may use a predecessor conclusion only through the exact premise
list declared by its source-map rule: coverage extracts those propositions
from `ClaimsHold`, not from a route certificate. Route certificates certify
the dependency graph and derivability, but do not smuggle physics facts into
later theorem applications.

The sentence immediately following equation (4) explicitly says its
stationary energy solution is independent of how particles at a given energy
are partitioned between velocity directions. A single direction-blind
function of energy would instead make the two passing populations equal and
therefore contradict the original construction. The actual stationary Lean
equations now select distinct positive/negative direction branches and
distinct connected orbit components. Trapped particles reversing direction
remain within one well component, disconnected trapped wells remain separate,
and passing particles retain the same direction-specific component across
potential intervals. The
completed orbit result additionally retains a value-level readout for each
species: positive charge and mass, the bounded potential profile,
charge-signed trapping and passing thresholds, two turning roots, an allowed
interior and forbidden separating barrier, opposite physical velocities,
nonnegative occupations, equal directional populations within each trapped
well, independently admissible disconnected-well populations, and freely
assignable passing-direction populations. Separate inhabited ion and electron
witnesses realize opposite potential-energy signs; their normalized witness
values are logical countermodels, not quantitative measurements asserted by
the paper.

The equation-(1) energy-profile argument now has a direct chain-rule
realization. Only a local profile on the selected connected orbit and
velocity-direction branch is required; a global direction-blind function is
not imposed. The certified orbit route exposes the actual stationary kinetic
equations and two-species Poisson equation. Positivity and an inhabited
population remain additional premises for a physical Vlasov-Poisson model.
A neutral homogeneous control realizes that model, while a positive
stationary nonneutral control fails Poisson closure. A separate positive
integrable density has a nonzero actual spatial gradient, refuting an
uncalibrated derivative readout that would falsely solve the printed kinetic
equation.

## Shared-Layer Decision

BGK 1957 is an independent second kinetic-plasma benchmark after Landau 1946,
but it does not reproduce Landau's initial-value contour-deformation route.
Landau derives late-time damping of a collective field for selected analytic
data; BGK constructs stationary nonlinear distributions with trapped
particles and obtains a singular small-amplitude surrogate that does not
exhibit that damping. Therefore no shared kinetic-damping framework is earned.

The two sources do independently realize the narrower
`Framework/CollisionlessKineticPoisson.lean` contract. BGK selects a
stationary nonlinear wave-frame equation, separate dynamical electron and ion
distributions, an electrostatic potential, collisionless kinetic evolution,
and two-species Poisson self-consistency. Its source-sensitive explanation
additionally retains the original printed equations (1)-(4). Landau instead
selects a fixed-ion linear Fourier initial-value branch with distinct evolved
and equilibrium electron distributions. Trapping, singular surrogates,
analytic damping, and actual-plasma existence are not shared consequences.

The paper may exercise the existing representation and idealization layers:
the exact mathematical solution does not by itself establish existence in an
actual collisional, perturbed plasma, and the singular first-order object is a
moment-level representative rather than the exact nonlinear distribution.
These representation and idealization adapters remain distinct from the
narrow shared kinetic-Poisson contract.

The de-idealization adapter distinguishes the collisionless arbitrary-profile
source regime from the actual-plasma target regime. The inverse construction
establishes only the source-side ideal property; the paper's explicit open
collision and stability assessment proves that the selected transfer to
actual existence is not established.

## Acceptance Criteria

- The original primary report is archived and checksum-audited.
- Every substantive claim and inference step has a primary-source anchor.
- The report's equations (1)-(4) are retained as explicit Real-valued
  ion/electron Boltzmann, Poisson, energy, and energy-distribution equalities;
  equation (4) keeps independently selected velocity-direction branches, and
  a named Boltzmann-Poisson coupling alone cannot supply them.
- The report's equations (6)-(8) are retained as explicit Real-valued
  first-integral, effective-potential energy-integral, turning-point, and
  signed-quadrature relations; a named direct quadrature calculation alone
  cannot supply them.
- The report's equations (9)-(11) are retained as explicit Real-valued
  trapped-density convolution, net-density decomposition, endpoint, and
  below-threshold Laplace-inversion relations; a named inverse-population
  calculation alone cannot supply them.
- The report's equation (12) is retained as a separate explicit three-term
  substituted inversion formula with net-density, passing-electron, and ion
  derivative contributions; a named substituted inversion calculation alone
  cannot supply it.
- The four printed-formula countermodels retain meaningful setup domains:
  positive charge and species masses with nonnegative densities/distributions
  for equations (1)-(4), a signed quadrature and zero turning derivative for
  equations (6)-(8), and an in-range potential with zero endpoint trapped
  density for equations (9)-(12). These domains withhold the corresponding
  stationary, direct, inverse, and substituted calculations; no constant
  named-output predicate replaces these BGK distinctions.
- Trapped and untrapped particles are defined by their physical orbit and
  population properties, not by labels alone.
- The actual electron and ion orbit results retain positive charge and mass,
  opposite charge-signed trapping thresholds, ordered real turning positions,
  an inaccessible separating barrier between two allowed wells, reversed
  nonzero velocities, equal trapped occupation within each well, independent
  nonnegative occupation across disconnected wells, and freely selectable
  asymmetric passing-direction populations.
- Seven inhabited physical countermodels independently separate energy
  thresholds from turning orbits, turning orbits from disconnected wells,
  velocity reversal from equal trapped occupation, within-well equality from
  cross-well independence, distinct wells from equal populations,
  direction-resolved stationary distributions from equal passing populations,
  and direction resolution from unrestricted passing assignments.
- The direct and inverse construction routes remain distinct.
- The inverse route cannot conclude a physical distribution without the
  explicit nonnegativity requirement.
- A legitimate trapped population must still be assembled with passing and
  ion populations before the exact nonlinear distribution is obtained.
- "Essentially arbitrary" retains the twice-differentiable profile,
  compatibility, boundary, and nonnegativity qualifications.
- A nondissipative front is not promoted to a dissipative shock.
- Freedom of wavelength and wave velocity is not confused with a conventional
  dispersion law.
- The half-integral expansion and singular moment-matched surrogate remain
  separate calculations.
- The passing-distribution analyticity assumption used in the expansion is
  visible rather than silently absorbed into the calculation.
- The density-only trapped-particle correction and the density-fixed
  Dirac-delta coefficient remain explicit rather than being replaced by a
  bare assertion that all moments agree.
- Moment agreement to first order is not identified with pointwise equality
  of distributions.
- The singular linear surrogate is not identified with the regular exact
  nonlinear solution.
- Absence of damping for the singular surrogate does not negate Landau's
  analytic-data damping result.
- Mathematical construction does not imply actual-plasma existence without
  collision and stability bridges.
- Countermodels enforce each of the preceding separations.
- The finite countermodels retain both stationary Boltzmann equations with
  opposite ion/electron force signs, Poisson's electron-minus-ion density
  relation, both species energies, and both direction-resolved
  energy-distribution equalities.
  Their other witnesses retain inversion and endpoint residuals, minimum
  trapped population, derivative jump, direct/inverse residuals, wave speed
  and dissipation, repeated wavelength with distinct velocity, selected
  moment and pointwise values, trapped-density and higher-moment corrections,
  delta coefficient, analytic defect and decrement, half-integral
  coefficient and boundary derivatives, collision rate, unstable-mode count,
  and separate theory/world residuals. None may regress to a constructor-to-
  truth table or a bare truth-value proposition.
- Every route has a premise-aware semantic realization theorem; all eight
  routes are constructed exhaustively from raw paper-local inputs without
  assuming route certificates.
- Source-map audits fix the exact predecessor graph, transitive closure,
  terminal outputs, premise-free source contracts, and result-step premise
  maps.
- Source, policy, build, formal-logic, and axiom audits pass.
