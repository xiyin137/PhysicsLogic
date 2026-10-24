# Hughes-Robinson-Beltran-Lopez 1960 Formalization Target

## Primary Source

V. W. Hughes, H. G. Robinson, and V. Beltran-Lopez, *Upper Limit for the
Anisotropy of Inertial Mass from Nuclear Resonance Experiments*, Physical
Review Letters **4** (1960), 342-344.

The original APS paper and a searchable extraction are archived under
`references/paradigm/spacetime/hughes-robinson-beltran-lopez-1960/`.

## Required Formal Content

`PhysicsLogic/Papers/HughesRobinsonBeltranLopez1960.lean` must distinguish:

1. the selected Machian galactic `P2` anisotropy model from exact isotropy;
2. journal p. 342 equation (2), with the anisotropic binding-energy shift
   equal to the selected mass-anisotropy ratio times average kinetic energy
   times the explicit order-two Legendre polynomial of the galactic-angle
   cosine, bound to the selected chlorine transition and orientation;
3. predicted orientation-dependent atomic variation from predicted nuclear
   triplet or line broadening;
4. a genuinely distinct near/far galactic orientation pair, and sidereal
   Earth rotation connecting that same pair to both the chlorine and lithium
   scans;
5. the Atomichron and proton field references from the chlorine null result;
6. the printed chlorine readout: 22-degree and 104-degree galactic
   orientations over twelve hours, the approximately 9190 Mc/sec transition
   in 4730 gauss, the 30 kc/sec error, and the reported `10^-10` atomic
   ratio, tied to the selected orientation, interval, error, and bound
   objects;
7. the finite atomic error and chlorine outer-shell-hole Coulomb model from
   the calculation producing its atomic bound;
8. the independent oxygen comparison from the chlorine scan, including its
   reported `10^-10` ratio;
9. the lithium single-line observation, instrumental width, and excess-width
   limit from the single-p-three-halves-proton central-potential nuclear model
   calculation;
10. the printed lithium readout: about 4700 gauss, 4.3 ppm observed width,
   expected `5.0 +/- 1` ppm instrumental width, at most 8 cycles/sec
   residual broadening, the reported `10^-20` ratio, and the quoted
   `3 x 10^-10` galactic estimate;
11. the strictly stronger, distinct nuclear bound from excluding the selected model's predicted
   resolved-triplet or unresolved-broadening signature above the finite
   excess-width allowance;
12. model-scoped support from support for the full Machian theory, with an
   explicit transfer required between them;
13. untested angular dependences, arbitrary directions, and proposed improved
    sensitivity as open scope.

## Acceptance Criteria

- Every main route terminates in a substantive checked theorem.
- The atomic and nuclear calculations remain explicit theorem hypotheses.
- The p. 342 `P2` law is a proposition-valued source formula with an
  explicit Legendre polynomial and binding-energy-shift equality, not a named
  orientation-dependence relation. The atomic-bound calculation consumes the
  selected formula separately from the model setup, scan, null record, and
  Coulomb structure model.
- Direct observations, structure-model calculations, finite-scope
  qualifications, and support bridges enter the source map as independent
  propositions; only substantive bounds and support conclusions consume
  checked premise maps.
- A relation merely named as orientation dependence cannot satisfy the model
  or scan setup when the selected near/far galactic orientations collapse to
  one value; both atomic and nuclear scans retain the same distinct
  half-sidereal orientation change.
- The reported chlorine bound retains the paper's outer-shell-hole Coulomb
  model as a premise; the reported lithium bound retains the single
  p-three-halves proton in a central nuclear potential as a separate premise.
- Null frequency variation or a single narrow lithium line cannot by
  themselves supply either anisotropy bound without those structure-model
  conversions.
- The atomic observation retains the literal 22/104-degree, twelve-hour,
  9190-Mc/sec, 4730-gauss, 30-kc/sec, and `10^-10` source numbers;
  the independent oxygen comparison retains its own `10^-10` source
  number; the nuclear observation retains the literal 4700-gauss, 4.3-ppm,
  `5.0 +/- 1`-ppm, 8-cycles/sec, `10^-20`, and
  `3 x 10^-10` source numbers.
- The selected readout binds those numbers to the same orientation, interval,
  error, width, and bound objects used by the argument. Lean checks that the
  reported nuclear ratio is below the atomic ratio and that the atomic ratio
  is below the quoted galactic estimate.
- The conclusion retains finite sensitivity and the selected model.
- The claimed nuclear sensitivity improvement retains both the comparison
  relation and inequality of the nuclear and atomic bounds; a named
  stronger-than relation at equal retained bounds is rejected.
- The lithium route separates the predicted triplet-or-broadening signature,
  the observed single line and residual width, the finite signature
  exclusion, and the later nuclear-model conversion into a bound.
- The selected `P2` bound does not establish exact isotropy, test other
  angular dependences, or test arbitrary preferred directions.
- The shared `ControlledResonanceModelTest` realization selects the bounded
  `P2` model, actual lithium resonance, distinct 22/104-degree galactic
  configurations, protected Atomichron and proton references, finite
  eight-cycles/sec sensitivity, and orientation-null finite-bound branch.
- The source-sensitive shared explanation retains equation (2) and both
  printed atomic/nuclear readouts while keeping the single-p-three-halves
  nuclear structure conversion independent; its scoped result continues to
  reject exact isotropy, untested angular laws, and arbitrary directions.
- Any bounded model supported by the null evidence is explicitly related to
  the tested `P2` model and the reported finite bound.
- The generic evidence result requires an explicit support bridge and does
  not transfer model support to theory support automatically.
- The named-P2 witness retains unit mass ratio, kinetic energy, and aligned
  cosine with zero polynomial/shift values, so the false `P2(1)` value cannot
  satisfy equation (2)'s source-formula package. The collapsed-orientation
  witness retains 22/22 degrees, twelve hours, the printed chlorine/lithium
  readouts, and zero prediction/rotation/scan residuals while both scans fail
  their distinct-orientation requirement.
- The sensitivity witness retains equal `10^-10` atomic/nuclear ratios below
  the `3 x 10^-10` estimate with zero named-strength residual, so a named
  comparison cannot establish strict improvement. The null/conversion
  witnesses retain the full chlorine, oxygen, lithium, linewidth, and bound
  values while nonzero Coulomb-hole, central-potential, or signature-exclusion
  residuals block precisely the corresponding inference. The finite P2
  witness retains zero coverage of other angular laws/directions and a
  nonzero exact-isotropy residual.
- Finally, the evidence witness retains zero accessibility, acquisition,
  bounded-model-support, and model-theory residuals but theory-support
  residual one. It exercises the shared evidence contract using the selected
  bounded model without silently transferring support to the Machian theory;
  no `Unit`/`Bool` or truth-table witness may replace these distinctions.
- Every source-map atom and route has exhaustive semantic coverage.
- The source map exposes separate retained atomic, oxygen, and nuclear readout claims
  from the established bound routes; the literal source numbers are not
  hidden inside prose or an opaque `boundStrongerThan` relation.
- `all_routes_are_semantically_realizable` constructs all six routes from
  the twenty raw paper-local setup, formula, observation, calculation, scope, and
  evidence inputs rather than assuming route certificates.
- Source, policy, build, formal-logic, and axiom audits pass.
