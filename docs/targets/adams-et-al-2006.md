# Adams et al. 2006 Formalization Target

## Primary Source

Allan Adams, Nima Arkani-Hamed, Sergei Dubovsky, Alberto Nicolis, and
Riccardo Rattazzi, *Causality, Analyticity and an IR Obstruction to UV
Completion*, JHEP **10** (2006) 014, arXiv:hep-th/0602178v2. The archived
primary artifacts are:

- `references/paradigm/qft/adams-et-al-2006/adams-et-al-2006.pdf`;
- `references/paradigm/qft/adams-et-al-2006/adams-et-al-2006-source.tar.gz`;
- `references/paradigm/qft/adams-et-al-2006/source/v2_final.tex`.

Version 2 is the first complete author version containing the corrected and
expanded analyticity argument used in the published paper.

## Required Formal Content

The paper-local Lean semantics must distinguish:

1. a local Lorentz-invariant derivative EFT from a proposed UV completion;
2. the controlled nontrivial backgrounds used for fluctuation analysis;
3. the selected wrong sign of a leading derivative coefficient;
4. the imported linearized fluctuation calculation;
5. superluminal propagation from the enlarged effective cone;
6. failure of Lorentz-invariant causal ordering and local evolution;
7. a small-mass infrared regulator for forward scattering;
8. the exact regulated crossing equation `A(s) = A(4m^2 - s)`, hence
   evenness about `s = 2m^2`, together with positive regulator mass,
   physical-sheet analyticity, and Froissart-type boundedness;
9. the contour sum rule and optical-theorem cross-section identification;
10. nonnegative versus strictly positive spectral input;
11. strict positivity of the selected low-energy forward coefficient;
12. explicit transport of the coefficient sign between the background and
    regulated scattering regimes;
13. the conditional obstruction to a standard local analytic UV completion;
14. infrared-modified or macroscopically nonlocal alternatives;
15. DGP, chiral, perturbative-string, gravity, and open-extension scope.

## Shared-Layer Decision

Comparison with Komargodski-Schwimmer 2011 earns only the route from a
selected forward elastic amplitude, through controlled infrared behavior,
analyticity, crossing, high-energy boundedness, a dispersion relation, the
optical theorem, and nonzero nonnegative spectral weight, to strict
positivity of a selected low-energy coefficient.

Superluminality, effective metrics, causal ordering, Wilson-coefficient sign
transport, UV completion, DGP, anomaly matching, and RG monotonicity remain
paper-local.

The original author TeX v2 lines 970-1084 adapter now executes the regulated
setup and four calculation contracts directly into
`ForwardAmplitudePositivityRouteApplicableAt`. The output-led shared endpoint
is downstream of that route and conjoins exact selected semantics with the
realized outputs.

`regulated_setup_realizes_shared_forward_setup` and
`shared_forward_setup_replays_regulated_setup` prove both directions of the
setup boundary. The paper-local theorem applies
`AnalyticDispersionCalculation` and `OpticalTheoremCalculation` to that setup;
the shared adapter retains those calculations in their original logical order.

The paper-local crossing input is now an exact complex equation rather than an
opaque predicate. `regulatedCrossingReflection` is the author-TeX map
`s ↦ 4m^2 - s`; `massiveForwardAmplitudeEvenAboutCrossingPointAt` retains the
selected amplitude, channel, regulated regime, positive mass squared, and the
universal equality under that map. A checked involution theorem and a
countermodel show that agreement at the fixed point `s = 2m^2` alone does not
supply global crossing symmetry.

`AdamsForwardAmplitudePositivityDerivationObtains` records the typed
`smallMassRegulatorFroissartContourAndOpticalTheorem` derivation without
storing either terminal positivity result. The source-sensitive theorem
`paper_calculations_realize_source_structural_forward_coefficient_positivity`
combines that raw derivation with the route-first shared adapter. Matching
positive outputs alone do not reconstruct this Adams-specific provenance.

The paper-local source graph now keeps background selection, wrong-sign
selection, fluctuation/causality diagnosis, dispersion, optical theorem,
strict-integral, sign, regulator transport, completion, obstruction, and
scope calculations as independent proposition-valued inputs. The controlled
background is assembled only from the checked scalar-EFT setup and explicit
background-local data. Every nonempty result step reconstructs its exact
semantic inputs from `ClaimsHold`; route certificates establish availability
but are not used as hidden witnesses. The UV-obstruction route depends only
on the background route whose wrong-sign output it consumes; the forward
positivity route remains parallel and is joined again by the final scoped
synthesis.

## Acceptance Criteria

- Every main route terminates in a checked Lean theorem.
- Every source-map route has an exhaustive semantic realization.
- Background-local data, implication-valued calculations, sign transport,
  completion contracts, and scope inputs remain independent source claims
  until exact checked steps consume them.
- The route graph contains no unused positivity edge in the UV-obstruction
  route, and every nonempty source-map step reconstructs its exact
  `ClaimsHold` premises.
- Background, amplitude, contour, and application calculations remain
  explicit theorem hypotheses.
- Massive crossing retains the positive regulator and exact complex reflection
  equation, rather than collapsing to an unindexed crossing label.
- A countermodel separates equality at the massive crossing point from the
  universal reflected-amplitude equation.
- Strict positivity requires nonzero scattering, not nonnegativity alone.
- The five paper-local scope countermodels retain value-level source data.
  The stable-vacuum witness has positive kinetic term/cutoff, controlled
  constant-gradient invariant, negative `c_3`, the Goldstone relation
  `k^2 + 4 c_3 (C dot k)^2/Lambda^4 = 0`, and `v^2 > 1`; a separate
  wrong-sign witness fails the fluctuation calculation. The regulator
  witness retains zero analytic/crossing residuals but no positive mass gap
  or closed contour. The regulated zero-interaction witness retains the
  crossing point `2m^2`, cuts at `0` and `4m^2`, poles at `m^2` and `3m^2`,
  nonnegative optical data, and zero power correction but no strictness. The
  gravity witness retains the massless `G_N s^2/t` pole and does not assert a
  gravitational forward extension.
- The five shared countermodels retain value-level regulator/cut,
  infrared/analytic/crossing, contour/dispersion, optical/cross-section,
  spectral/integral, coefficient/sign, interpretation, and grounding data;
  no proposition-valued witness or truth-table replaces those distinctions.
- The shared context owns exactly the selected channel, amplitude,
  coefficient, spectral data, and regime; its unique model retains all
  fourteen route-used relation families.
- A named reflexive certificate proves that the selected shared model retains
  the paper-local semantics exactly.
- Shared route applicability consumes that certificate before the regulated
  setup, dispersion, optical-theorem, integral, and sign calculations.
- The source-sensitive explanation requires the typed regulator, contour,
  optical-theorem, integral, and sign derivation and consumes no terminal
  paper-local or shared positivity result.
- The forward setup maps to and from the regulated paper-local setup, while
  the shared established endpoint consumes direct paper outputs rather than
  replaying calculation contracts.
- Theory/model/world grounding requires the regulated forward-channel setup
  and interpretation inputs, but no analytic-dispersion, optical-theorem,
  integral, sign, route, or positivity output.
- A named grounded certificate transfers every retained dispersive
  positivity claim to the selected completion theory and scattering world.
- Countermodels separate grounding from both the technical route and direct
  output. Five index mutations and fourteen relation-family mutations each
  fail the original context's exact selected semantics.
- The direct shared positivity certificate is anchored to author TeX v2 lines
  970-1084; a false-forward-setup countermodel prevents vacuous calculation
  contracts from counting, and the inhabited finite witness fails under all
  five selected-index and fourteen relation-family direct mutations.
- The massless-gravity limitation and open extensions remain explicit.
- Source, policy, build, formal-logic, and axiom audits pass.
