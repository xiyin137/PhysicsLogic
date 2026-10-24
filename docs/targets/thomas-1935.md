# Thomas 1935 Three-Body Collapse

## Primary Source

- L. H. Thomas, *The Interaction Between a Neutron and a Proton and the
  Structure of H^3*, Physical Review 47 (1935), 903-909.
- `references/paradigm/nuclear/thomas-1935/` contains the original APS
  publisher PDF and provenance record.

## Target

Parse four logical routes:

1. the actual finite-range neutron-proton potential and two-body equation,
   normalized exterior deuteron wave, signed binding-energy relation, both
   neutron-proton pair potentials and the mixed three-body relative kinetic
   term, symmetric-neutron assumption, trial function, and the printed
   equation (36) lower bound leading to arbitrarily deep triton binding as
   the range shrinks;
2. the use of the observed triton mass defect to require a finite lower range
   under those assumptions, first as an established observed-range constraint
   and then as its projected lower-bound conclusion, before deriving Thomas's
   three physical alternatives;
3. the actual zero-range neutron-proton boundary
   `psi(r) - A(1/r-lambda) -> 0`, normalized
   `phi(r)=A exp(-lambda r)/r` deuteron, `4 pi A^2=2 lambda`, two
   independent neutron-proton contact limits, absence of an independent
   condition at simultaneous triple coincidence, mixed relative derivative,
   distinct admissible three-body eigenstate and trial-energy families,
   equation (50)'s comparison, and equation (51)'s two contact-surface
   corrections, together implying that no algebraically least three-body
   energy exists;
4. the weak numerical status of the range estimate and the note-added
   Majorana-force qualification, retaining Thomas's stated reason that the
   chosen trial state is symmetric wherever the interaction is nonzero.

The scope route must retain the qualitative lower-range requirement together
with the uncontrolled numerical estimate as one proposition. The poor
numerical status limits precision; it does not erase the qualitative
constraint.

The finite-range route must retain the actual p. 907 bound, not only a named
collapse predicate. `PrintedEquationThirtySixVariationalBoundAt` records the
substitutions `l = a / epsilon` and
`mu = (1 / a) epsilon exp (-1 / (K epsilon^2))`, positivity,
explicit imported smallness predicates for both `epsilon` and
`K epsilon^2`, an explicit imported `O(epsilon)`
correction-status relation, and
`E1 / E0 > ((1.6 / (a^2 lambda^2)) exp (-2 / (K epsilon^2)) /
(K^3 epsilon^4)) (1 + O(epsilon))`. The corresponding family quantifies
over every real binding threshold, retains admissibility, deuteron
calibration, trial-state admissibility, and the predicted binding, and then
requires a smaller range whose value-level bound exceeds the threshold.
The variational calculation supplies the formula family together with an
explicit bridge to the older abstract `ArbitrarilyDeepThreeBodyBinding`
conclusion.

The singular route must also retain actual energy values rather than an
opaque "least energy exists" proposition. An algebraically least three-body
energy means that an admissible eigenstate attains a signed energy no greater
than that of every other admissible eigenstate. Equations (51)-(58) supply a
separate family of admissible variational trial states whose signed energies
lie below every real threshold. Equation (50) is an independently retained
comparison principle: if an algebraically least eigenstate existed, its
energy would be no greater than every admissible trial energy. Only the
combination of this comparison with the unbounded trial family excludes the
least eigenstate.

`ThomasFiniteRangeSourceReadout.FiniteRangePairwiseEquationsAt` now retains
the original source physics before either variational argument is invoked.
The potential is negative inside its positive range and vanishes outside it;
the exterior radial wave is `A exp(-lambda r)/r`; the normalization is
`4 pi integral(phi^2 r^2 dr)=1`; and
`h^2 lambda^2/(4 pi^2 m)=-E0`. The selected two-body equation has its exact
`h^2/(8 pi^2 m)` coefficient. The three-body relative-coordinate equation
retains both neutron-proton potentials,
`grad_1^2 + grad_1.grad_2 + grad_2^2`, its exact
`h^2/(4 pi^2 m)` coefficient, and zero neutron-neutron potential.

`ThomasSingularContactSourceReadout.SingularPairwiseContactEquationsAt`
retains the genuinely one-sided limit at positive radii rather than a named
contact predicate. A Lean theorem derives
`A exp(-lambda r)/r - A(1/r-lambda) -> 0` from the derivative of the
exponential. The same readout retains `4 pi A^2=2 lambda`, both distinct
spectator-amplitude contact limits from equation (45), the mixed
relative-coordinate equation (48), the selected double-contact amplitude,
and `independentTripleContactConditionValue = none`. Thus Thomas's exact
observation below equation (46), that the two pairwise conditions impose no
extra condition at simultaneous coincidence, becomes actual formal logic.

`ThomasSingularSurfaceSourceReadout.SurfaceCorrectedSingularVariationalFormAt`
separately retains the failed uncorrected gradient-quadratic integral and
the equation-(51) numerator correction from both pair-contact surfaces and
the outer matching surface. The singular variational calculation must carry
this correction in addition to its independently supplied unbounded trial
family and ground-state comparison. No finite-range integration-by-parts
formula is silently reused after the singular limit.

Two independently certified countermodels protect these distinctions. The
strictly positive real spectrum has no attained least eigenenergy but is
bounded below by zero, so absence of a least eigenstate does not imply
unbounded-below trial energies. Conversely, an eigenstate family consisting
solely of the zero-energy state can coexist with trial energies of every real
value when the variational comparison is absent; unbounded trial energies do
not then refute the selected lowest eigenstate.

Twelve further independently certified physical countermodels exclude
attraction outside the stated finite range and removal of the exterior
`1/r` factor; distinguish positive contact data from the exact deuteron
normalization and reject a shifted contact inverse length; separate the two
neutron-proton coincidence conditions; and refuse to manufacture a
triple-contact boundary condition. Two complete contact models have the
same Planck constant, nucleon mass, inverse deuteron length, signed deuteron
energy, normalization, and radial wave but different double-contact
amplitudes (`4` versus `8`) and different three-body energies (`-10`
versus `-5`). The remaining witnesses reject omission of the mixed
three-body derivative, replacing the corrected singular form by a
convergent naive quadratic form, dropping every contact surface, or
retaining only one of the two pair-contact surfaces.

## Shared Framework Extraction

Thomas 1935 and Bedaque-Hammer-van Kolck 1998 independently realize
`Framework/ThreeBodyPairwiseInputInsufficiency.lean`.

The shared route contains only:

- a selected pairwise two-body input calibrated in a declared regime;
- a three-body construction using that pairwise input without an independent
  short-distance three-body ingredient;
- a paper-local short-distance instability calculation;
- an explicit bridge from pairwise sufficiency to stability of the selected
  three-body prediction;
- an explicit bridge showing that the calculated instability excludes that
  stability;
- a checked reductio deriving a direct, output-led insufficiency endpoint;
- a typed source-sensitive explanation of instability and pairwise-input
  insufficiency from the singular setup and variational calculation;
- separate theory/model/world grounding.

The grounding bridge depends only on Thomas's declared singular pairwise
setup and the independently selected observed deuteron-triton system. It does
not consume the variational collapse calculation, the completed shared route,
or the insufficiency conclusion that it later transfers. It independently
consumes the exact model-retention certificate; the paper interpretation
retains the selected interaction, observable, and regime without duplicating
the shared model's six relation families.

The shared model must retain the four selected indices and all six predicates
used by this route. Thomas's paper-local context owns a `DeuteronTritonSystem`
with one proton, two neutrons, the deuteron reference state, and the selected
three-body trial state, as well as `singularInteraction`,
`tritonBindingObservable`, and `nuclearRegime`, then exposes its unique
`selectedModel`. Every route-used relation checks equality to that system.
The adapter proves exact
selected-semantics retention before the reductio theorem is applied; a
candidate cannot select different physical indices from its own fields.
The established endpoint is exact selected semantics conjoined with a direct
nonvacuous proposition in which validity, calibration, pairwise-only
construction, instability, excluded stability, and excluded pairwise
sufficiency all hold at that same selected model. The singular route
constructs this endpoint explicitly. The generic implication-valued route can
be reconstructed from it but is not stored as the evidence for establishment.

The shared instability stage does not apply Thomas's variational calculation
to a cached setup. `shared_pairwise_setup_replays_singular_setup` recovers the
singular two-body boundary, singular three-body boundary, neglected
neutron-neutron force, pairwise compounding, and symmetric-neutron premise
from the supplied shared setup, then passes that reconstructed setup to
`SingularVariationalCalculation`.
The selected shared calibration additionally carries
`SourceSingularPairwiseContactAt`, so
`shared_pairwise_setup_retains_original_singular_contact_equations` recovers
the actual calibrated exponential, both contact limits, and absent triple
boundary from the shared setup itself; those semantics are not stored beside
an otherwise weaker shared adapter.
Conversely, `established_shared_insufficiency_exposes_singular_source_setup`
recovers Thomas's complete singular source setup from any established shared
endpoint.

`singular_source_inputs_realize_structural_pairwise_input_insufficiency`
starts before that endpoint. It executes the ordinary shared instability and
reductio route and explains the absence of a stable pairwise-sufficient
triton prediction without making paper provenance part of the physical
constraint. The stronger
`singular_source_inputs_realize_source_structural_pairwise_input_insufficiency`
retains the typed singular boundary-condition setup and variational
calculation as source provenance. Neither theorem consumes the established
shared result or any of Thomas's possible model revisions.

Thomas realizes instability as absence of an algebraically least energy in
the singular limit. Bedaque-Hammer-van Kolck realize it as nonuniqueness and
cutoff sensitivity of the resummed amplitude. Thomas's finite range,
neutron-neutron repulsion, and symmetry alternatives remain paper-local, as
does Bedaque's running leading three-body force.

## Logical Cautions

- Reproducing the deuteron binding does not control the triton prediction.
- The finite-range attractive potential and singular contact boundary are
  different physical constructions, even with the same deuteron datum.
- Two neutron-proton coincidence conditions do not imply a triple-contact
  boundary or select a unique three-body amplitude or energy.
- The mixed kinetic derivative and both contact-surface corrections are
  independent physical ingredients of the singular three-body calculation.
- Arbitrarily deep finite-range binding and absence of a lowest singular
  energy are related but distinct routes.
- The observed triton mass defect constrains the model assumptions; it does
  not select one of Thomas's three alternatives.
- Pairwise-input insufficiency does not identify a unique remedy.
- A completed instability and insufficiency output does not reconstruct the
  singular variational derivation that explains it.
- Bedaque's three-body counterterm is not retroactively inserted into
  Thomas's 1935 model.
- The checked shared remedy-boundary witness retains zero calibration
  residual, positive short-distance scale and instability magnitude, nonzero
  pairwise-prediction residual, three candidates (finite range, repulsion,
  and symmetry), zero selections, unequal two-cutoff predictions, and nonzero
  repair residual. The p. 903 triton constraint therefore does not select one
  of Thomas's physical revisions.
- The numerical range estimate is explicitly less controlled than the
  qualitative lower-range conclusion.
- A Majorana interaction label alone does not preserve the variational
  argument; the support-local symmetry of the chosen trial state is a
  separate premise.

## Printed-Formula Domain Audit

The finite-range countermodel retains positive range, inverse-length, kinetic,
and deuteron-binding scales, `0 < epsilon < 1`, and a positive correction
factor while withholding the equation-(36) variational bound. No constant
named-output predicate replaces this distinction.

## Acceptance

- The original paper is archived and checksum-audited.
- Every main route terminates in a substantive Lean theorem.
- The finite-range route exposes the printed equation (36) family as a
  separate source-mapped output from the exact finite setup and variational
  calculation, and the collapse theorem consumes that retained formula.
- A reduced countermodel shows that a bare finite-collapse label does not
  supply the equation-(36) value inequality.
- The singular route realizes the shared pairwise-input insufficiency
  component, its exact model-retention certificate, and its explicit
  interpretation boundary.
- A named theorem exposes the selected triton's proton and neutron counts,
  deuteron reference state, and three-body trial state from the shared model.
- The shared instability adapter must reconstruct Thomas's singular local
  setup from the supplied shared calibration and pairwise-construction facts
  before applying the variational calculation.
- Ordinary and source-sensitive structural explanations are separate: the
  former uses the shared reductio, while the latter additionally retains
  Thomas's typed singular-boundary derivation.
- The shared finite audit model realizes a calibrated pairwise-only setup and
  instability, retains a nonempty off-route sufficiency/stability case, and
  proves direct nonvacuous-proposition activity for all four selected indices
  and all six relation families.
- Thomas's singular route constructs the output-led established endpoint and
  exhibits its direct nonvacuous shared obstruction,
  while a false-setup framework countermodel blocks vacuous implication
  bridges from counting as an inhabited route.
- The distinct source-sensitive theorem realizes structural explanation from
  `SingularPairwiseSetup` and `SingularVariationalCalculation`; policy forbids
  it from consuming the established or nonvacuous shared endpoint.
- The shared mutation audit proves that changing any selected index or
  relation family fails Thomas's original context's exact semantics.
- `thomas_model_inputs_establish_theory_model_grounding` establishes that
  interpretation boundary from the named exact-model certificate and actual
  singular pairwise setup, without assuming the singular variational
  calculation or its insufficiency result.
- The note-added Majorana route separately retains the exchange-type
  interaction, symmetry of the trial state where the interaction is nonzero,
  and the explicit bridge to an unchanged finite-range collapse argument.
- A finite countermodel keeps the finite-range collapse and Majorana-type
  interaction while removing support-local trial-state symmetry, so the
  unchanged-argument conclusion cannot be obtained from the label alone.
- A named grounded certificate transfers every retained pairwise-setup,
  instability, reductio, and insufficiency claim to the selected nuclear
  theory and deuteron-triton world.
- Every source-map atom and route has exhaustive semantic coverage.
- Source-map audits pin the exact predecessor graph, transitive dependency
  closure, terminal outputs, premise-free source contracts, and result-step
  premise lists; the raw all-routes theorem reconstructs every route from
  paper inputs instead of completed certificates.
- Finite-range, observed-constraint, alternative-exhaustion, singular, and
  Majorana calculations are independent implication-valued contracts applied
  only at their result steps.
- The observed triton binding, poor numerical-control qualification, and
  Majorana support-local symmetry setup are independent paper inputs rather
  than consequences of earlier outputs.
- The finite-range route exports both its selected setup and its collapse
  result; the observed-range and Majorana routes reconstruct their
  `EstablishedFiniteRangeCollapse` from their checked `ClaimsHold` premise
  maps instead of accepting a fresh finite-range setup or mining a route
  certificate.
- The observed route first constructs
  `EstablishedObservedRangeConstraint` from finite setup, finite collapse,
  observed binding, and the independent comparison calculation. The lower
  bound is a projection of that proposition, while the alternatives
  calculation consumes the full established constraint rather than a bare
  lower-bound atom.
- The shared pairwise-input step consumes the certified singular-collapse
  output together with the selected singular setup through its checked
  `ClaimsHold` map; it does not bypass the named no-lowest-energy conclusion
  by reusing the raw calculation contract.
- The scope route separately derives
  `QualitativeRangeConstraintWithUncontrolledEstimate` from the checked
  range-constraint premise and the independent numerical qualification.
- Every nonempty coverage step reconstructs its exact selected propositions
  from `ClaimsHold` before applying a paper-local theorem, and the exhaustive
  coverage theorem starts from raw paper inputs rather than completed route
  certificates.
- Source, policy, build, formal-logic, and axiom audits pass.
