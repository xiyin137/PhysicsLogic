# Accelerated-Frame Gravity

`PhysicsLogic/Framework/AcceleratedFrameGravity.lean` extracts the narrow
accelerated-frame equivalence route independently used by Einstein 1911 and
Einstein 1916.

## Shared Route

A paper selects a reference frame, an accelerated frame, a physical
experiment, and a regime. The setup supplies universal free fall for that
experiment. A separate paper-local calculation establishes both that the
accelerated description represents gravity and that the selected
descriptions are physically equivalent in the declared regime.

## Paper Realizations

Einstein 1911 compares a homogeneous gravitational frame with a uniformly
accelerated gravity-free frame and calculates agreement of a body's free-fall
motion. Einstein 1916 compares an inertial coordinate system with a relatively
accelerated system and uses its own assessment of the selected trial and
region.

## Source-Sensitive Explanation

`AcceleratedFrameGravityConstraint` retains only the repeated selected
comparison. `AcceleratedFrameGravityDerivationConstraint` additionally pairs
it with a typed paper-local derivation and a proposition-valued realization
relation. The ordinary structural explanation requires the complete shared
route; the source-sensitive explanation also requires that independent source
relation.

Einstein 1911 realizes the source relation with the homogeneous-field,
gravity-free uniformly accelerated-frame, matched-acceleration, and universal
free-fall setup plus the mechanical comparison. Einstein 1916 realizes it
with the inertial/accelerated coordinate setup, selected universal-free-fall
premise, explicit distinct-body composition-independent fall content, and the
accelerated-coordinate assessment. The shared framework does not identify
these derivations or import the 1911 all-process hypothesis or the 1916
extension to general relativity.

## Grounding And Transfer

The established result is output-led: it retains exact selected semantics, the
setup, the free-fall premise, reproduced motion, and scoped equivalence. The
implication-valued calculation bridges are reconstructed from those inhabited
facts when bridge- or route-valued claims are needed.

Each paper separately supplies theory use and world representation. Grounding
requires the source-backed comparison setup and universal-free-fall premise,
but not either calculation bridge or output. The completed technical route is
then combined with this independent grounding certificate, and every shared
claim is transferred through a named theorem.

## Direct Result And Audit

`NonvacuousAcceleratedFrameGravityAt` states the model-native stopping point
without implication-valued bridges: the selected comparison setup and
universal-free-fall premise hold, the accelerated description reproduces the
selected gravitational motion, and the two descriptions are equivalent in the
declared scope. Both Einstein adapters project their complete source-shaped
routes to this proposition.

A false-setup countermodel keeps both bridge implications true while the
direct result is false. The finite sensitivity witness then makes all four
selected objects and all four relation families truth-sensitive: changing any
one of them breaks `NonvacuousAcceleratedFrameGravityAt`, rather than merely
changing record equality. Its selected finite reference and accelerated frame
values are distinct, without adding a stronger generic inequality premise
that the two paper adapters do not independently expose.

Additional countermodels make grounding impossible without comparison setup or
without universal free fall. A setup-complete grounded model can nevertheless
lack reproduced motion and description equivalence, so grounding does not
perform either paper's calculation.
A separate Bool countermodel retains the completed route and ordinary
structural explanation while its selected source relation is false, excluding
the source-sensitive explanation.

## Weak-Equivalence Foundation Contract

`WeakEquivalenceRealization` is a separate proposition-valued contract from a
model's selected comparison setup and `UniversalFreeFall` premise to a
`Paradigm/EquivalencePrinciples` nonvacuous weak-equivalence proposition. The
generic elimination theorem consumes both an established technical route and
that contract. It therefore cannot infer weak equivalence from the technical
predicate's name.

Einstein 1911 constructs the contract from its structured homogeneous-field
setup: two distinct free bodies participate and equal free-fall results hold.
Einstein 1916 requires a more explicit adapter because its paper-local
`universalFreeFallIn` relation is opaque. `UniversalFreeFallBodyContentAt`
records an actual distinct-body comparison and composition-independent
acceleration for the selected trial and region;
`UniversalFreeFallBodyContentRealizationAt` connects the opaque predicate to
that content. A Unit-indexed free-fall context keeps this export restricted to
the selected trial rather than silently quantifying over every trial in the
paper-local vocabulary.

A finite composition-dependent free-fall model has two test bodies and an
inhabited comparison scope, completes the accelerated-frame technical route,
and still refutes weak equivalence and the realization contract. This makes
the foundation boundary deductively observable.

Einstein 1911's paper-local converse witness now makes the adjacent scope
distinction value-bearing as well. It has distinct gravitational and
accelerated frames, two distinct free bodies, equal acceleration value one for
both bodies and both frames, and one mechanically matched process. Two
physical processes are selected but only one is matched, while an arbitrary
field has two components and the single accelerated frame eliminates only
one. Universal free fall and mechanical agreement therefore do not establish
all-process equivalence or elimination of an arbitrary gravitational field.
No proposition pair or `Unit`-carrier truth table replaces that distinction.

## Exclusions

The component is not a generic equivalence principle. Its optional contract
exports only nonvacuous weak equivalence. It defines no local Lorentz or local
position invariance, self-gravitating free-fall universality, local
gravitational-experiment invariance, metric, connection, curvature, field
equation, covariance principle, frequency shift, light deflection, or
extension from mechanics to all physical laws.
