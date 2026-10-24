# Einstein 1905 Special Relativity Target

## Primary Source

Albert Einstein, *Zur Elektrodynamik bewegter Koerper*, *Annalen der Physik*
17 (1905), 891-921.

The archived original article is:

- `references/paradigm/spacetime/einstein-special-relativity-1905/einstein-1905-original.pdf`

No author TeX source exists. Source anchors use the original journal pages.

## Formal Scope

`PhysicsLogic/Papers/EinsteinSpecialRelativity1905.lean` captures:

1. the relativity postulate and finite invariant speed of light;
2. operational synchronization of distant clocks by symmetric light exchange;
   this includes the necessity claim that local clock readings do not yet
   define common distant time without the specified synchronization setup;
3. the moving-rod argument for relativity of simultaneity;
4. the frame-indexed mathematical representation of one physical event by
   the stationary and moving coordinate tuples;
5. the linear coordinate calculation and physical no-preferred-frame bridge
   establishing Lorentz kinematics, including the subluminal domain,
   `beta = 1/sqrt(1 - (v/V)^2)`, the initially unfixed common `phi(v)`
   scale, its reciprocal and transverse-length normalization, and the final
   `tau`, `xi`, `eta`, `zeta` coordinate formulas;
6. longitudinal length contraction, moving-clock retardation, and closed-path
   clock lag;
7. non-Galilean velocity composition, preservation of the speed bound, and
   the parallel-transformation group;
8. Maxwell-Hertz covariance, electric-magnetic mixing, and removal of the
   magnet-conductor asymmetry;
9. Doppler shift, aberration, amplitude transformation, light energy, and
   radiation pressure;
10. convection-current transformation and invariant total charge;
11. the slow-acceleration rest-frame route to relativistic electron dynamics,
    kinetic energy, the invariant-speed energy barrier, definition-dependent
    longitudinal and transverse masses, and experimental relations.

## Logical Cautions

- Local clock readings do not define distant simultaneity without a
  synchronization convention and light-exchange assumptions.
- Light-speed constancy alone does not calculate the Lorentz transformation.
- Preservation of the spherical light equation alone does not fix the unit
  coordinate scale; the section's reciprocal-product, transverse-symmetry,
  and positive-length-scale logic is retained separately.
- Law-form covariance and reciprocal inertial status are kept distinct; the
  physical no-preferred-frame conclusion uses an explicit bridge.
- A coordinate tuple is a mathematical representative of an event relative
  to a frame, not the event itself. The same event can therefore have two
  physically sound frame-indexed representatives without being duplicated.
- A reference frame is represented by the neutral frame context, not by an
  epistemic-agent or measurement-apparatus predicate. The postulate setup
  proves that both coordinate tuples refer to the same selected event.
- Length contraction is a frame-relative measurement result, not an absolute
  deformation of the body.
- Velocity composition does not supply electromagnetic or electron dynamics.
- Every coordinate, field, optical, energy, charge, and electron calculation
  remains an explicit theorem hypothesis.
- The electron route retains its slow-acceleration approximation.
- This paper does not contain the later standalone mass-energy-equivalence
  argument and the formalization does not add it retroactively.

## Acceptance Criteria

- All ten source-mapped substantive routes terminate in checked Lean theorems.
- Every source-map claim and inference has an original-paper anchor.
- Every atom has paper-local proposition-valued semantics.
- Every route has a semantic realization theorem and exhaustive route
  coverage.
- The all-routes theorem reconstructs all eleven route certificates in source
  order from the raw postulate, setup, calculation, bridge, and approximation
  premises. The exhaustive corollary accepts no completed route certificate as
  an input.
- Local setups, physical principles, calculation contracts, and bridge
  contracts are independent source hypotheses; downstream result steps apply
  them only after recovering the exact selected local and inherited atoms from
  `ClaimsHold`. Route certificates establish predecessor availability only.
- Coverage policy rejects certificate-output extraction, premise-ignoring
  helpers, and ignored premise maps in every Einstein 1905 route.
- The synchronization calculation is not manufactured from the postulates and
  clock setup; the synchronized-time result explicitly consumes all four
  inputs: postulates, setup, definition necessity, and calculation contract.
- The synchronization route realizes procedure-grounded physical meaning for
  the selected distant-time concept and the necessity of a specified
  light-clock arrangement.
- Section 3 retains value maps for the four coordinate components and speed,
  the explicit `beta` expression, the pre-normalized `phi(v)` equations, the
  reciprocal/even/positive scale-fixing chain, and the final normalized
  Lorentz formulas. A finite light-cone report shows spherical-wave
  preservation alone does not fix unit coordinate scale.
- The checked synchronization boundary retains emission/reflection/return
  values `0,2,4` and `0,1,4`: both have the same ordered local endpoint
  readings, only the midpoint assignment satisfies equal outbound and return
  light durations, and the general midpoint theorem derives the unique
  reflection value from that equality. The length boundary retains rest,
  measured, intrinsic, relative-speed, and light-speed values `5,4,5,3,5`,
  satisfying the squared contraction formula without intrinsic deformation.
  The velocity/electron boundary retains speeds `0,3,3`, light speed `5`,
  rest/longitudinal/transverse masses `64,125,100`, zero accelerations, and
  force components `1,0`: velocity composition and both stated mass formulas
  hold, while the longitudinal force equation fails.
- Postulates, imported laws, calculations, approximations, and interpretations
  remain visible in theorem signatures and epistemic provenance.
- No conclusion is projected from a proof-carrying data field.
- Countermodels block the principal invalid implication shortcuts.
- No clock, kinematic, body, or electron-dynamics enum truth table replaces
  these value-bearing distinctions.
- The generic representation adapter requires mathematical admissibility,
  the paper-local event-coordinate relation, and an explicit soundness
  theorem before deriving physical possibility.
- The frame adapter proves invariant physical reference and both selected
  coordinate assignments without asserting that the coordinates are equal.
- Shared framework extraction occurs only after comparison with an independent
  primary paper using the same logical role.
- Source, policy, build, formal-logic, and axiom audits pass.

## Shared Framework

Einstein 1905 and Minkowski 1908 independently earn
`Framework/InertialFrameKinematics`. Einstein's adapter uses the selected
light signal as the shared light structure and consumes the paper's exact
postulate setup, transformation calculation, and physical no-preferred-frame
bridge. Typed shared countermodels prevent light preservation, law covariance,
or the no-preference conclusion from reconstructing either of the other route
stages, and the exact model's seven indices and eight relations all have
mutation witnesses. The setup now retains the distinctness of the stationary
and moving coordinate systems stated at the opening of Section 3; a collapsed
one-frame instance cannot realize the shared route. Every other section
remains paper-local.

The source-sensitive adapter additionally realizes the typed
`operationalSynchronizationAndLinearTransformation` derivation from raw
original-paper premises. It retains the synchronization setup, definition
necessity, synchronization calculation, postulates, transformation
calculation, and frame bridge separately. It then constructs the shared route
and its structural explanation without assuming established Lorentz or shared
kinematics. The shared finite converse proves that even a complete route and
ordinary explanation do not recover this operational derivation.

The adapter separately proves that `PostulateSetup` supplies the shared
inhabited two-frame and finite-light setup. Theory/model/world grounding uses
that setup and explicit interpretation bridges, but not the Lorentz
calculation, covariance result, no-preferred-frame bridge, applicable route,
or established kinematics. The established shared result is instead
output-led: it retains the direct selected kinematic facts, from which the
route contract can be reconstructed without storing its proof history.

The established Lorentz route also realizes
`Philosophy/Covariance.NonvacuousLawCovariant`: the relativity postulate is
paired with the selected admissible Lorentz transformation relating the
stationary and moving frames. The adapter does not obtain physical sameness
from covariance; that remains a separate represented-situation premise in the
paper route.

The section-3 coordinate values remain paper-local. The shared inertial-frame
component consumes an admissible light-preserving transformation but does not
promote Einstein's beta formula, phi-normalization argument, or coordinate
coefficients into a generic framework law.

Independently of that technical framework, Einstein 1905 and Heisenberg 1927
exercise `Philosophy/Observability`'s operational-meaning interface. Here the
concept is distant time between the selected places, the procedure is the
selected light signal and two clocks, and the adapter is exactly scoped to
the stationary frame and selected regime. This does not identify operational
definition with observer-dependent existence.

## Non-Goals

- proving the algebra of Lorentz transformations or Maxwell's equations;
- reconstructing the mathematical foundations of real coordinates, fields,
  or differential equations;
- importing later relativistic mechanics or experimental confirmation;
- treating every section as one undifferentiated consequence of two postulates.
