# Townsend 1995

## Primary Source

- P. K. Townsend, *The eleven-dimensional supermembrane revisited*,
  arXiv:hep-th/9501068v1 (1995).
- Complete 10-page PDF, SHA256
  `7967f3e124a22c414136cbf0886c1ce18046c97be960a789594be932ec76eba5`.
- Author TeX, SHA256
  `a1584bec0875b6b4f98cb772d58cf1ef0b50adc11c9db8860e24657ae5db2155`.
- `references/paradigm/string-theory/townsend-supermembrane-1995/` contains
  the original arXiv PDF, compressed author TeX, extracted TeX, and reading
  text. The PDF and both TeX artifacts are checksum-audited.

## Target

Parse eight source-ordered routes:

1. match massless eleven-dimensional circle reduction to Type IIA;
2. retain the qualified fundamental/solitonic membrane identification;
3. construct the quantized half-BPS black-hole tower;
4. identify that tower with Kaluza-Klein modes only through an explicit bridge;
5. retain equations (1)-(6) for the magnetic sixbrane: the
   eleven-dimensional Kaluza-Klein fiber metric, `V = 1 + mu/rho`,
   `F = mu epsilon_2`, the `4 pi mu` regularity period, the reduced
   ten-dimensional string-frame metric and dilaton, and the shifted-radius
   metric and dilaton, before lifting the sixbrane to a regular
   eleven-dimensional geometry;
6. assess the common origin of the Type IIA extended-object spectrum;
7. retain the unresolved Type IIB, fivebrane, and interacting-spectrum scope;
8. synthesize the complete qualified argument.

## Logical Cautions

- Fundamental/solitonic identity is conjectural.
- Discreteness of the fully interacting supermembrane spectrum is assumed.
- Exact semiclassical BPS quantization is an author expectation.
- Matching quantum numbers does not definitionally identify states.
- A regular classical lift does not calculate the quantum spectrum.
- Source order does not make a calculation, conjectural assessment,
  interpretation bridge, or spectrum assumption follow from the preceding
  setup. Those are independent paper inputs until a named result step applies
  them to selected premises.

## Lean Semantics

`PhysicsLogic/Papers/TownsendSupermembrane1995.lean` gives paper-local
proposition-valued semantics and substantive route theorems. `SourceMap.lean`
records provenance and order; `Coverage.lean` certifies every route.

The source map now separates premise-free calculation, assessment,
interpretation, and assumption inputs from the result steps that apply them.
Dependent coverage rules recover their inherited physics from checked premise
maps: the charged-tower setup retains only its local magnetic-sixbrane input,
the Kaluza-Klein and brane-origin setups are rebuilt entirely from certified
predecessor outputs, and the scope atom carries the certified membrane,
sixbrane, and brane-origin conclusions together with the fresh open
obligations. The complete route extracts all seven component outputs from its
premise map instead of replaying them as theorem parameters.
Each dependent coverage theorem receives the exact transitive
`routeDependencyIds` bundle declared by the source graph. The raw
`all_routes_are_semantically_realizable` theorem assembles those bundles
from the independent reduction, membrane, and sixbrane routes and certifies
the declared `routedArgument.routeIds` list; the exhaustive name is a
checked alias of that stronger statement.

The regular-sixbrane branch now keeps the original author-TeX equations
(1)-(6) as `SixbraneMetricFormulaReadout.SourceFormulaAt`. The readout has
typed eleven-dimensional, ten-dimensional, and shifted-radius metric
coefficient slots; a typed Kaluza-Klein fiber combination; typed magnetic
two-form and unit-sphere roles; the harmonic function; the `4 pi mu` circle
period; and both dilaton charts. `SelectedSixbraneMetricFormulaAt` binds
that package to the selected sixbrane before
`SixbraneLiftCalculation` may establish vacuum equations, coordinate
regularity, reduction, and nonsingularity. The checked theorem
`sixbrane_lift_calculation_retains_printed_equations_one_through_six`
exposes the package, while a countermodel rejects a named regular lift with
no printed equations: it retains positive `mu,rho` and the `4 pi mu` period,
but fails both the `V = 1 + mu/rho` harmonic equation and the magnetic-flux
coefficient relation.

The paper independently realizes `Framework/KaluzaKleinTowerOrigin.lean`.
The shared route retains a calculated all-charge KK tower and charge/mass
match, state identity, and compactified-origin support in the terminal
`SupportedCompactifiedSupermembraneOrigin`. The paper-local constructor first
consumes Townsend's conjectural state-identification bridge and a separate
compactified-origin bridge. No shared mode label stands in for those steps.
The two paper-local propositions are named
`KaluzaKleinStateIdentificationBridge` and
`CompactifiedSupermembraneOriginBridge`. Its p-brane and sixbrane content
remains paper-local. The shared route/result adapters consume only the
terminal origin result, not the matching calculation, reduction, charged
tower, or either interpretation contract separately. The setup adapter
`townsend_reduction_realizes_selected_compactification_setup` derives the
shared compactification prerequisite from `EstablishedLowEnergyReduction`.
Consequently, independent theory/world grounding is setup-bound without
depending on tower calculations or conclusions; the final grounded theorem
recovers the reduction from the terminal origin result. The paper also proves
`townsend_routes_exhibit_nonvacuous_shared_kaluza_klein_tower_origin`, which
projects the completed paper-local route to the direct model-native shared
endpoint without treating either bridge as a calculation. A staged
countermodel keeps all three implication-shaped contracts true while the
terminal origin result is false, with explicit radius, nonzero charge,
black-hole/KK mass and charge values, and setup/identity/origin residuals.
The other countermodels retain exact massless/action matching with no charged
tower, the classical BPS mass-charge law and sixteen of thirty-two preserved
supercharges with no quantum multiplet, equal black-hole/KK quantum numbers
with distinct state labels, a regular Taub-NUT lift with a nonzero
interacting-spectrum residual, and a matched IIA lift with no IIB analogue.
No constant proposition or assumed countermodel conclusion replaces these
physical distinctions.

The same terminal route now proves
`townsend_tower_origin_realizes_compactification_derivational_reduction`.
Townsend's compactified eleven-dimensional description supplies the realized
higher/lower pair, its calculated KK tower and charge/mass match supply micro
support, and the protected black-hole tower plus physical state identity
supply macro exhibition. The conjectural state-identification status remains
in the paper-local premise that establishes the route. The further
compactified-supermembrane-origin interpretation is not part of the reduction
projection.

The stronger source-facing theorem
`townsend_source_inputs_realize_compactification_derivational_reduction`
does not assume `SupportedCompactifiedSupermembraneOrigin` or either shared
endpoint. It applies `ChargedTowerCalculation` to `ChargedTowerSetup`, builds
the paper-local identification setup, applies
`KaluzaKleinTowerMatchingCalculation`, and then uses only
`KaluzaKleinStateIdentificationBridge`. The separate
`CompactifiedSupermembraneOriginBridge` is deliberately absent. This matches
original arXiv pp. 4-5, where charge and mass quantization, KK matching, and
the conjectural state identification precede the stronger compactified-
supermembrane interpretation.

The source-sensitive theorem
`townsend_source_inputs_realize_source_compactification_derivational_reduction`
retains that route as the typed token
`chargedBlackHoleAndKaluzaKleinTowerIdentification`. Its proposition-valued
relation contains the raw low-energy reduction setup and calculation,
discrete-spectrum assumption, magnetic sixbrane premise, charged-tower and KK
matching calculations, and state-identification bridge. It contains neither
`EstablishedChargedBlackHoleTower` nor any origin endpoint. Thus the shared
framework can expose that Townsend's reduction was obtained by the black-
hole/KK argument rather than merely observing the same final tower data.

The full source route now separately realizes structural explanation of the
supported compactified origin. The helper
`townsend_source_inputs_make_shared_kaluza_klein_tower_route_applicable`
executes low-energy reduction, charged-tower calculation, KK matching,
state identification, and `CompactifiedSupermembraneOriginBridge` directly
from raw inputs. The ordinary theorem
`townsend_source_inputs_realize_structural_kaluza_klein_tower_origin_explanation`
therefore does not consume a terminal origin result or reduction wrapper.
The source-sensitive theorem
`townsend_source_inputs_realize_source_structural_kaluza_klein_tower_origin_explanation`
uses the distinct token
`chargedBlackHoleTowerMatchingIdentificationAndOriginInterpretation`, whose
relation extends the narrower reduction token by exactly the origin bridge.
This keeps explanation of origin support distinct from reduction of the
identified tower.

## Acceptance

- Every substantive claim and inference has an original-TeX anchor.
- The regular-sixbrane route retains equations (1)-(6) as a selected,
  proposition-valued formula package, including the KK-fiber minus sign,
  harmonic function, magnetic two-form coefficient, circle period, both
  reduced metric charts, and both dilaton formulas.
- Conjecture, expectation, assumption, interpretation, and open scope remain
  distinguishable.
- Every named route has a semantic realization theorem.
- Source calculation, assessment, interpretation, and assumption inputs remain
  independent hypotheses; selected result steps apply them through checked
  premise maps.
- Dependent route certificates recover predecessor outputs rather than
  restating Kaluza-Klein setup, brane-origin setup, or final result
  propositions as fresh theorem parameters.
- Charged-tower, Kaluza-Klein, brane-origin, scope, and complete coverage
  theorems consume exact certified dependency bundles; only the raw
  all-routes theorem assembles them from paper-local inputs.
- Output-led route/result adapter policy prevents replay of paper-local
  matching and interpretation contracts, while grounding separately requires
  the selected compactification setup.
- The source-input reduction executes the charged-tower and matching
  calculations and the conjectural identity bridge while consuming no
  terminal origin result, shared established endpoint, or compactified-origin
  interpretation bridge.
- The source-sensitive reduction retains the Townsend derivation token and
  its raw proposition-valued relation; policy prevents replacement by the
  ordinary source reduction or any output-led route.
- The source-sensitive structural explanation retains a distinct origin token
  including `CompactifiedSupermembraneOriginBridge`; policy requires the raw
  full route and forbids terminal results, ordinary explanation, and either
  reduction wrapper.
- Source, policy, build, formal-logic, and axiom audits pass.
