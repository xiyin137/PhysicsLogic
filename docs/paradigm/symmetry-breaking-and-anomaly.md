# Symmetry, Breaking, and Anomaly

This source map records why the shared Lean predicates are separated. The
formal content is in `Philosophy/Symmetry.lean`,
`Philosophy/SymmetryAndGauge.lean`, and
`Paradigm/SymmetryBreakingAndAnomaly.lean`.

## Relational action semantics

Raw non-invariance and an exhibited distinct image differ for a general
relation: a nonfunctional relation can include both a self-image and a
distinct image, while a partial relation can have no image at all. Neither
defect now qualifies as physical spontaneous breaking.

`selectedStateForLaw` specifies the relevant vacuum, equilibrium, or other
physical state family for a particular law and regime. `SelectedStateAt`
retains both that condition and physical admissibility. The family includes
all eligible symmetry-related states, not just one chosen member of a
degenerate family. It need not always be an energy-minimizing family.

`SelectedActionAt` requires functionality and a selected image for every
selected state. Both `SpontaneouslyBrokenAt` and
`MovedStateSpontaneouslyBrokenAt` require that action, law-specific selection,
and physical symmetry classification. Their equivalence follows from those
retained obligations. These are local requirements for the transformation,
not a construction of an entire group representation.

`LawSymmetricMovedStateAt` remains the weaker statement about an admissible
state. `LawSymmetricSelectedMovedStateAt` additionally keeps both selected
endpoints. Even that stronger neutral statement needs physical classification
and the actual action obligations before giving physical spontaneous
breaking. The six superseded weak helper names have been removed.

`SymmetryActionContext` contains law invariance, state action, and
admissibility. `UnclassifiedSymmetryContext` adds law-specific selection.
`PhysicalSymmetryContext` instead adds physical classification and observable
readouts; `SelectedPhysicalSymmetryContext` combines the two extensions with
one shared action. `VariationalSymmetryContext` independently contains
variational invariance and conservation predicates. The full
`SymmetryContext` combines explicitly supplied roles, including descriptive
classification. Forgetting a role does not prove its negation.
`BreakingContext.toUnclassifiedSymmetryContext` now returns the neutral type;
it no longer fills a full context with false interpretation predicates.
The misleading unconditional Kibble classification theorem is removed, and
Nambu's selected-orbit theorem retains movement without a classification denial.

Two finite interpretations share exactly the same law, selected minima,
and representative flip. One uses the signed coordinate as its complete
physical-state image; the other identifies opposite signs by squared
magnitude. Their classifications differ. An independent quantum consumer
does the same with actual three-level operators and pure-state density
matrices: global phase is invisible in every pure density, while exchanging
orthogonal ground states changes it. Neither control infers gauge redundancy
from an incomplete set of observables or claims a thermodynamic transition.

The paradigm `BreakingContext.SpontaneouslyBrokenIn` records the source's
continuous selected-phase orbit witness. It is not identified with the full
physical predicate: a checked partial-relation control has such an orbit but
no total selected action. Goldstone-Salam-Weinberg 1962, Anderson 1963, Nambu
1960, and Kibble 1976 expose law-specific selected-state realizations from
their source-mapped vacuum inputs. Gauge-related representatives are not
silently classified as a physical transformation.

The Witten and Seiberg-Witten chiral adapters additionally match the state to
the law's color number or parent group order. Their modular successor maps
are proved functional and closed on the selected vacuum family. Condensate
and breaking expectations still enter as explicit physical premises.

Noether's adapter uses only `VariationalSymmetryContext`: it does not invent
a physical transformation, state action, observable, or vacuum family.
Microscopic reversal in Onsager-Casimir and the reflection tests in Wu and
Garwin-Lederman-Weinrich use `PhysicalSymmetryContext` without a vacuum or
variational claim. Witten and Seiberg-Witten use the selected physical
interface without filling unrelated roles with false predicates.

## Variational realization controls

The independent mechanics consumer constructs unit-mass motion with
q''=-gamma*q'. Spatial translation preserves its actual differential
equations for both gamma=0 and gamma=1. The kinetic function v^2/2 is
translation invariant in either case, but its Euler-Lagrange equation is
realized by the free dynamics, not by the tested damped motion. The free
solution q=t has nonzero constant momentum. The damped solution
q=1-exp(-t) has mechanical momentum 1 at t=0 and 1/2 at t=log(2).

The time-weighted function exp(gamma*t)*v^2/2 is also translation invariant.
Its actual velocity derivative gives canonical momentum exp(gamma*t)*v;
the damped differential equation proves this quantity constant. Both
positive conservation routes use the public variational bridge theorem.
Thus the negative control does not assert that damping permits no action
or no conserved quantity. It distinguishes physical equation covariance,
the variational realization, and the specific current being conserved.
These one-time-variable first integrals are not identified with the
paper's separate multidimensional conservation interpretation.

## Primary-source anchors

### Noether 1918

On the original opening p. 235, Noether distinguishes variational problems
from arbitrary differential equations admitting a Lie group. She relates
invariance of a variational problem under finite-parameter
groups to conservation relations and treats groups depending on arbitrary
functions separately. The philosophy layer records this as a named
`NoetherBridge`; it does not identify every descriptive invariance with a
conservation law or classify a variational transformation as physical.
The independent damped-motion control is constructed for testing and is
not attributed to the original article.

### Onsager 1931 and Casimir 1945

Onsager's equilibrium-reversal route and Casimir's pp. 344-345 retain
observable parity, field reversal, and a separately stated regression
hypothesis. In particular, Casimir's equation (8') reverses the magnetic
field and equation (15) introduces the intermediate-time regression input.
These are physical symmetry and transport claims, not a Noether
conservation argument. The adapter no longer fills absent variational or
conservation roles with falsehood.

### Nambu 1960

Nambu requires gauge-independent physical results even though the
quasiparticle description and the pairing field depend on gauge. Collective
solutions and Ward identities restore the physical invariance. This supports
separating:

- representative change from physical transformation;
- gauge invariance from invariance of a chosen mathematical state;
- a broken-state realization from the technical collective-mode calculation.

### Goldstone, Salam, and Weinberg 1962

The paper states its central alternatives explicitly: a continuous
transformation leaves the Lagrangian invariant, and either the vacuum is
invariant or a zero-mass excitation follows under the paper's assumptions.
The Lean layer retains a selected vacuum, not an arbitrary excited state.
Perturbative self-consistency is not silently promoted to a global energy
minimum; the Goldstone conclusion still requires its own field-theoretic
bridge.

### Kibble 1976

Original pp. 1388-1389 select the thermal expectation by minimizing free
energy or the temperature-dependent effective potential. Equation (3) is the
stated one-loop approximation. The degenerate low-temperature vacuum family
and later dynamical domain selection are different steps. This independently
grounds selected-state scope in cosmology without a universal ground-state
axiom or a classification of gauge transformations as physical.
Printed p. 1391 also treats the discrete N=1 reflection model with no gauge
fields and two ordered phases. It does not justify a universal nonphysical
classification. The continuous vacuum-orbit helper remains explicitly
conditional and is not a formalization of that discrete case.

### Anderson 1963

The plasma and superconductor examples retain gauge invariance and
conservation while the physical spectrum contains massive rather than
massless gauge modes. This blocks the inference from exact gauge redundancy
to a massless observable spectrum and warns against treating change of a
gauge representative as physical spontaneous breaking.

### Adler 1969

Adler shows that formal field-equation manipulation gives a classically
conserved axial current, while the quantum triangle contribution modifies the
Ward identity and current divergence. This anchors
`QuantumCurrentObstruction`: classical conservation and quantum conservation
are separate propositions.

### Gaiotto, Kapustin, Seiberg, and Willett 2014

The Maxwell example has exact electric and magnetic one-form global
symmetries, but coupling a background for one obstructs conservation of the
other and prevents simultaneous gauging. This mixed-background route remains
paper-local: no second independent active paper requires the same generic
contract. The former shared `MixedBackgroundObstruction` prototype is
archived in
`deprecated/paradigm-prototypes/PhysicsLogic/Paradigm/MixedBackgroundAnomaly.lean`
rather than conflated with an ABJ-type failure of one quantum current.

The active `CurrentAnomalyContext` therefore has exactly three relations:
classical current conservation, quantum current conservation, and identified
quantum current anomaly. Adler 1969, Witten 1982, and Seiberg-Witten 1994
independently realize this contract. None must manufacture global-symmetry,
background-coupling, current-improvement, simultaneous-gauging, or mixed-
anomaly fields.

## Checked distinctions

- descriptive covariance does not imply a substantive physical symmetry;
- spontaneous breaking preserves the law symmetry;
- a witnessed distinct image need not exclude a self-image unless the action
  is functional;
- absence of a self-image need not provide a distinct image unless the action
  is total on admissible states;
- exact law symmetry with a moved state does not classify the transformation
  as physical without a separate premise;
- omitting physical classification is not asserting its negation, and the
  same neutral orbit can admit different complete physical interpretations;
- both physical breaking formulations retain selection and valid action;
- an asymmetric excited configuration need not belong to the selected family;
- selection for one law does not transfer to another law;
- a non-invariant state without a symmetric law is not spontaneous breaking;
- variational symmetry yields conservation only through the relevant
  mathematical bridge;
- physical equation covariance and an invariant candidate kinetic function
  do not supply that function's Euler-Lagrange realization;
- mechanical momentum and the canonical momentum of a time-dependent
  variational description can have different conservation behavior;
- exact law symmetry alone does not imply a broken phase;
- a broken phase does not contain the Goldstone calculation definitionally;
- a quantum current anomaly can preserve the corresponding classical
  symmetry claim;
- the Gaiotto-Kapustin-Seiberg-Willett paper-local mixed anomaly can coexist
  with both exact global symmetries while obstructing simultaneous gauging,
  without becoming a generic active paradigm from one paper.
