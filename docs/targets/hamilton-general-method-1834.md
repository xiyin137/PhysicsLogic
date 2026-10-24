# Hamilton 1834 General Method in Dynamics Target

## Primary source

William Rowan Hamilton, *On a General Method in Dynamics*, *Philosophical
Transactions of the Royal Society of London* 124 (1834), 247-308.

Archived artifacts:

- `references/paradigm/classical-mechanics/hamilton-general-method-1834/hamilton-1834-original-article.pdf`
- `references/paradigm/classical-mechanics/hamilton-general-method-1834/hamilton-1834-ocr.txt`

Source anchors use printed journal pages. The PDF is the authoritative
article scan; the text is an OCR derivative.

## Formal scope

`PhysicsLogic/Papers/HamiltonGeneralMethod1834.lean` must capture these
distinct routes:

1. force-function dynamics, conservation of living force, action between
   endpoint configurations, Hamilton's fixed-endpoint stationary comparison
   through a geometrically admissible but dynamically impossible neighboring
   motion, and the distinct calculation of varying action across neighboring
   dynamically possible motions, retaining equation (A) as final endpoint
   momentum pairing minus initial endpoint momentum pairing plus `t δH`;
2. endpoint derivatives of the characteristic action, yielding positive final
   momentum and negative initial momentum as the value equalities in groups
   (C)-(D) before any complete parameter-family recovery;
3. complete parameter-family, parameter-derivative, and energy-derivative
   recovery of elapsed time, selected motion, and complete intermediate and
   final integrals, retaining equation (E), `partial V / partial H = t`;
4. the two initial/final first-order characteristic equations, recovery of
   the equations of motion, and retention of translation and rotation
   integrals;
5. Hamilton's method-applicability boundary: geometrical constraints and
   foreign agencies remain admissible when consistent with conservation of
   living force, nonconservative cases are excluded, and application combines
   the known living-force law with varying action;
6. coordinate transformation, constrained-coordinate multipliers, separation
   of centre-of-gravity motion, and the explicit reduction from the selected
   system to the relative problem;
7. the section-17 specialization to a general three-point system with
   pairwise distance forces, paired characteristic equations, nine
   intermediate and nine final full-system integrals, six intermediate and
   six final relative integrals, and time recovered from the energy
   derivative;
8. the section-18 centre/relative action and energy recombination,
   translation and rotation derivative constraints, dependence of the
   relative characteristic function only on invariant endpoint geometry, the
   ternary pentagon count (ten distances, one condition, nine independent
   quantities), the four-point heptagon count (twenty-one distances, six
   conditions, fifteen independent quantities), and the stated extension to
   arbitrary multiple systems;
9. the explicit specialization from the relative problem to an arbitrary
   binary system, its quadrature, and recovery of centre motion, relative
   planar motion, area law, orbit equation, and time law;
10. the further specialization from the selected binary system to Newtonian
   attraction, conic branches, the chord-plus-sum-of-radii characteristic
   function, and the Lambert-time consequence;
11. the exact split-action correction identity, its first-order approximation,
   and the predominant-mass perturbation application to the certified
   multiple-system setting; and
12. the time-dependent principal function, its endpoint/time derivatives,
   first-order equation, and approximation rule.

The route interfaces keep inherited results separate from local setup facts.
Endpoint differentiation has no independent setup node: it directly consumes
the checked varying-action result. Complete recovery and characteristic-
equation verification both consume checked endpoint derivatives but remain
independent branches. Relative reduction and the principal function consume
varying action; ternary recovery consumes both varying action and relative
reduction; invariant multiple-system geometry consumes ternary recovery; and
the predominant-mass approximation consumes both varying action and the
multiple-system result. Binary motion consumes relative reduction, while
Kepler specialization consumes binary motion. The selected relative, binary,
ternary, four-point, and Kepler systems are connected by paper-local
reduction, specialization, or family-selection propositions rather than merely
appearing in route order. `Coverage.lean` recovers inherited propositions from
exact `ClaimsHold` premise maps; route certificates establish predecessor
availability only.
Each named `...Calculation` proposition is an implication-valued source
contract. The source map introduces those contracts independently; only the
paired `derive...` result step applies a contract to its local setup and
checked inherited-output premises. This keeps Hamilton's imported variation,
elimination, quadrature, geometry, perturbation, and principal-function work
explicit without pretending that the contract itself was derived by the
route graph.

## Logical cautions

- Stationary action and varying action have different logical roles.
- Hamilton's stationary comparison fixes the extreme configurations and
  living-force constant, permits a geometrically imaginable but dynamically
  impossible neighboring motion, and yields only the differential equations.
  The varying-action comparison instead uses a distinct dynamically possible
  neighboring motion while varying endpoints and, in general, living force.
- Conservation of living force is an explicit premise and limits the initial
  scope of the method.
- The varying-action law alone does not make the characteristic method
  applicable when conservation of living force fails.
- Geometrical constraints and foreign agencies are not excluded wholesale;
  Hamilton retains them only under consistency with living-force conservation.
- Endpoint derivative identities require the varying-action calculation; an
  arbitrary scalar function does not supply them.
- Oppositely signed endpoint derivatives do not by themselves supply the
  complete parameter-family, elapsed-time, or motion-recovery result.
- The characteristic-equation verification uses the signed endpoint
  derivatives, not the stronger complete-recovery conclusion.
- The final and initial endpoint derivatives have opposite coefficients:
  final momentum is retained with `+1`, initial momentum with `-1`. They
  may not be collapsed into one undirected momentum-readout predicate.
- Equations (A), (C), (D), and (E) are source-level value equalities. Exposing
  them does not prove Hamilton's imported variational calculation.
- A positive final derivative does not itself supply the separate negative
  initial derivative.
- Positive particle mass and the final inverse-mass-weighted characteristic
  equation (F) do not supply the independent initial equation (G).
- The shared complete-integral proposition is the conjunction of satisfying
  the selected first-order characteristic equation and carrying a complete
  parameter family. Neither obligation alone yields complete motion integrals.
- The structural explanation requires Hamilton's granular varying-action,
  endpoint-derivative, complete-family recovery, and selected final
  characteristic-equation inputs; an established recovery output is not
  itself an explanatory premise.
- Reconstructing a selected motion does not establish forward determinism or
  unique forward evolution.
- The binary and Kepler formulas are paper-local calculations, not definitions
  of the shared framework.
- Nine full-system and six relative endpoint-integral counts do not themselves
  imply the translation/rotation constraints or invariant geometry reduction.
- Ten pairwise pentagon distances become nine independent quantities only
  after Hamilton's one condition is retained; distance labels alone do not
  perform that reduction.
- The four-point heptagon count and arbitrary multiple-system extension are
  explicit imported calculations, not consequences Lean manufactures from
  the ternary count.
- A binary calculation is not enough unless the selected binary system is
  linked to the relative problem, and the Newtonian calculation is not enough
  unless the selected Kepler system is linked to that binary system.
- The perturbative formula drops higher-order terms and must retain its
  predominant-mass and order qualifications.
- Hamilton explicitly presents a sketch and does not claim a completed theory
  of every dynamical application.

## Acceptance criteria

- Every route ends in a substantive checked theorem.
- Every source claim and inference step has a printed-page anchor.
- Imported variation, quadrature, elimination, and perturbation calculations
  occur as explicit proposition-valued theorem hypotheses.
- Source-supply steps for all twelve implication-valued calculations are
  independent hypotheses; paired result steps explicitly apply them to the
  selected setup and inherited outputs recovered from exact `ClaimsHold`
  premise maps.
- Coverage policy rejects certificate-output extraction, premise-ignoring
  helpers, and ignored premise maps throughout Hamilton's routes.
- The endpoint-derivative route contains no redundant setup step, while later
  setup steps are local and predecessor physics enters through calculation and
  result steps.
- The varying-action route retains a separate source-local
  `StationaryActionComparisonScope`; the result step applies its independent
  calculation contract to both the general dynamically possible neighbor and
  the stationary comparison instead of collapsing them into one varied motion.
- `varying_action_retains_stationary_and_dynamically_possible_variations_distinct`
  exposes the two scopes from the completed varying-action result, and a
  finite countermodel blocks fixed-endpoint stationary variation from
  supplying the dynamically possible endpoint-varying comparison.
- The source map checks the endpoint/recovery/equation fork, the
  relative/binary/Kepler chain, the relative/ternary/invariant-geometry chain,
  the geometry-dependent predominant-mass perturbation route, the
  principal-function fork, and complete synthesis through certified
  predecessor outputs.
- Source-map coverage is exhaustive and dependency-aware.
- The shared adapter exports only the repeated complete-integral trajectory
  reconstruction, with exact paper-local semantic retention.
- A source-anchored theorem combines Hamilton's derivative recovery with the
  separately verified characteristic equation and realizes
  `NonvacuousCompleteIntegralDynamicsAt` for the selected model.
- A separate source-anchored theorem builds the shared structural explanation
  from general/stationary setup and calculation contracts without assuming
  `EstablishedCharacteristicRecovery`,
  `EstablishedCharacteristicEquationVerification`, or the output-led shared
  endpoint.
- A checked projection theorem retains the positive final and negative initial
  endpoint momentum coefficients after characteristic recovery is packaged.
- Checked projection theorems expose equation (A)'s signed endpoint-energy
  value relation, groups (C)-(D)'s opposite derivative equalities, and
  equation (E)'s energy-derivative/time equality.
- A checked projection theorem retains the selected-to-relative,
  relative-to-binary, and binary-to-Newtonian specialization chain after the
  Kepler result is packaged.
- The shared finite audit realizes the complete route, and changing any
  selected field or relation family destroys its active semantics.
- Theory/model/world grounding requires Hamilton's general dynamics,
  characteristic-family, and characteristic-equation setups, while remaining
  independent of endpoint/parameter derivative outputs, recovered dynamics,
  complete motion integrals, and the completed shared route.
- Countermodels block the main invalid converse inferences, including the
  shortcut from a binary calculation to a relative-system specialization and
  the shortcut from varying action alone to method applicability, from ternary
  integral recovery to invariant geometry, and from ten unqualified distances
  to nine independent quantities. A finite endpoint-report countermodel also
  blocks positive final differentiation from supplying the negative initial
  relation, and a real-valued one-particle equation countermodel retains (F)
  while falsifying (G).
- The twelve directional paper-local countermodels are value-bearing. The
  stationary witness fixes both endpoint displacements and energy variation,
  is geometrically admissible, and remains dynamically impossible; the
  varying-action witness retains `5=4-1+2*1` and a dynamically possible
  neighbor. Groups (C)-(D) retain derivative values `(2,-3)` against momenta
  `(2,3)`, complete recovery requires six parameters and the equation-(E)
  value `2=t`, the ternary full/relative counts are `(9,9)/(6,6)`, and the
  pentagon reduction is `10-1=9`. Binary quadrature leaves a three-body
  problem unsolved; the truncation caution reuses the checked nonzero
  `(O5)/(P5)` remainder. No proposition-pair or action/variation status
  truth table replaces these Hamilton distinctions.
- The complete result retains the conservation-limited applicability scope,
  including its positive constrained/foreign-agency case, negative
  nonconservative case, and combined-law requirement.
- All repository source, policy, build, formal-logic, and axiom audits pass.

## Non-goals

- proving variational calculus, PDE existence, quadratures, or perturbation
  estimates internally;
- treating Hamilton's 1835 second essay as part of this paper;
- replacing Hamilton's paper-local action and living-force vocabulary with a
  later universal symplectic formalism.
