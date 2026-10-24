# Nyquist 1928 Formalization Target

## Primary Source

H. Nyquist, *Thermal Agitation of Electric Charge in Conductors*,
Physical Review 32 (1928), 110-113.

The archived original publisher PDF is:

`references/paradigm/statistical-mechanics/nyquist-1928/nyquist-1928.pdf`

## Required Formal Content

`PhysicsLogic/Papers/Nyquist1928.lean` must distinguish:

1. two conductors at one uniform temperature from conductors in unequal
   thermal states;
2. equality of total exchanged power from equality of exchanged power in
   each selected frequency interval;
3. the second-law filter argument establishing the frequency-local balance;
4. universality of the electrical noise spectrum in frequency, resistance,
   and temperature as part of the second-law/filter conclusion;
5. the nondissipative transmission line matched to both conductor
   terminations, together with absence of reflection;
6. isolation of the line, its natural modes, and mode counting in a frequency
   interval;
7. the equipartition calculation from the circuit power readout;
8. the exact classical voltage-noise value for a pure resistance;
9. extension from a pure resistance to an arbitrary equilibrium impedance
   network through bidirectional power balance;
10. transfer-admittance propagation from source voltage noise to a measured
    current;
11. the fact that charge, carrier number, and carrier mass enter only through
    the resistance rather than appearing explicitly in the universal law;
12. the gas-filled tube, weightless piston, ideal nondissipative telephone
    receiver, gas-bombardment electromotive force, and statistical-equilibrium
    analogy, together with Nyquist's expected but unperformed and less-direct
    kinetic-theory alternative;
13. equation (7)'s thermal Planck energy
    `h*nu/(exp(h*nu/(k*T))-1)`, literal equation (8)'s numerator
    `4*R_nu*h*dnu`, and the distinct substitution-consistent numerator
    `4*R_nu*h*nu*dnu`; the missing factor must not be silently corrected;
14. the replacement spectrum as an alternative to `4*R*k*T`, not an exact
    simultaneous equality of the two predictions;
15. the absence of Callen-Welton's later positive half-quantum zero-point
    term and Nyquist's qualified experimental indistinguishability.

## Shared Framework Test

Nyquist 1928 and Callen-Welton 1951 independently use the narrow shared
equilibrium noise-dissipation component. The shared component contains
only:

- a regime-valid equilibrium linear dissipative system;
- a selected generalized force and frequency sector;
- represented dissipation and equilibrium-noise values;
- the one-sided positive-frequency mean-square convention of the selected
  voltage-noise value;
- explicit paper-local calculations and interpretation bridges;
- the checked frequency-scoped equality between observed noise and the value
  predicted from dissipation.

Electrical circuits, transmission lines, mode counting, equipartition,
impedances, transfer admittances, carrier properties, and the explicit
classical formula remain paper-local. Numerical quantities are now `Real`,
with actual spectra, probability laws, line parameters, complex circuit data,
and integrals. The paper-local prediction is the computed expression
`4*R*k*T`, not an arbitrary field. The classical route derives
`E^2 dnu = 4 R k T dnu` from the finite standing-mode count, thermal moments,
long-line limit, source correspondence, and actual Joule-power readout.
The density at this stage is a band average; an additional local
spectral-representation input connects shrinking bands to a pointwise
spectrum before the general-impedance route uses it. The shared framework
retains only the represented noise/dissipation relation, so the circuit
coefficient is not promoted to a generic law. The gas-piston-receiver analogy and its unperformed kinetic-theory
alternative also remain paper-local; they do not enter the shared
equilibrium-noise route.

The Planck replacement likewise stays paper-local. Its proof-free readout
retains ordinary frequency `nu`, Planck's constant `h`, positive temperature
and interval width, nonnegative resistance, the thermal oscillator energy,
separate literal and substitution-consistent voltage spectra, and an explicitly zero-valued
zero-point contribution. Equations (7) and (8) are sourced as a separate
intermediate claim before the qualified replacement conclusion can consume
them. The alternative noise value is different data from the classical noise
value, so observational indistinguishability is not misrepresented as
mathematical identity. A checked theorem proves that adding
`h*nu/2` to the source's thermal oscillator energy is inconsistent with the
positive-frequency equation (7).

## Thermal Circuit Refinement

The original four-page PDF was reread and visually checked. The ideal
standing-mode representation and thermalization remain physical inputs;
no completeness proof for the electromagnetic modes is claimed. Matching
the loaded line gives reflection zero, whereas subsequent shorting gives
reflection minus one. Positive mode frequencies and band membership are
actual functions, not mode-count labels. The finite count has a floor
difference and an endpoint error strictly below one; only its controlled
long-line limit gives the continuum power.

The filter argument uses nonnegative integrable voltage spectra at a common
positive resistance, actual transmitted and reflected integrals, and a
lossless notch of positive strength. Equilibrium before and after an admitted
notch is an explicit thermodynamic premise. Band balance is derived from it.
Balance for all measurable notches determines spectra almost everywhere,
not at every point. The finite-power domain is not asserted for an
unfiltered classical white spectrum.

Each standing mode has an actual phase probability law with finite electric
and magnetic energy moments. Equipartition supplies `k*T/2` for each;
their sum, trapped energy, and one-way power are derived. The source-to-line
power discrepancy must tend to zero. This is not a requirement of exact
finite-line equality or uniformly bounded total boundary energy. A
constructed family of two-point distributions realizes these moment
contracts without pretending to be a canonical Gibbs distribution.

The network route derives equations (4)-(6) from a regular complex circuit
denominator, bidirectional Joule power balance, and modulus-squared transfer.
The ordinary/angular frequency Jacobian is retained. The local classical law
is required only in the nonzero transfer passband. The selected continuous
readout identifies the same physical quantities and requires finite current
and response integrals before interpreting total current noise.

The Planck route retains the literal printed record separately. The exact
equation-(7) oscillator-energy evaluation is an imported calculation input.
Its matched-power representation derives the `h*nu` substitution; the
qualified source conclusion consumes the actual formulas and a distinct
experimental assessment. No author-approved erratum or constant quantum
density across a finite band is claimed.

Twelve new independently stated fidelity boundaries bring the paper's matrix
from eight to twenty cases. They test equal totals versus unequal bands,
pointwise versus almost-everywhere density, finite versus continuum counting,
thermal modes without source correspondence, ordered length/bandwidth
limits, reactive impedance, imaginary transfer, divergent white response,
literal versus reconstructed Planck formulas, matching versus shorting, two
quadratures versus two thermal energies, and one-way versus both-way power.
The limit control uses a computed finite-count family: length first gives
unit noise density, while bandwidth first gives zero. It invokes the public
`OrderedLimits` paradigm. The already separate statistical-mechanics consumer
uses that API on its own rate/time family; no new independent consumer or
shared circuit framework is claimed for this stage.

`Coverage.lean` now treats route certificates only as predecessor-
availability witnesses. Every nontrivial result step recovers its exact
selected atoms from `ClaimsHold` before applying the matching paper-local
theorem. The shared noise-dissipation result is a parallel projection of the
raw pure-resistance, linear-dissipation, voltage-fluctuation,
frequency-balance, matched-line, mode, readout, and relation contracts; it is
not reconstructed from the already-completed classical-law endpoint.

## Acceptance Criteria

- Every main route terminates in a substantive checked theorem.
- Every source-map route has exhaustive semantic coverage.
- The source map checks the exact immediate predecessor graph, transitive
  dependency closure, and terminal-only route outputs.
- Coverage recovers each substantive step's exact local and inherited
  `ClaimsHold` atoms; certificates establish dependency availability only.
- Frequency-by-frequency equilibrium is derived through the filter argument,
  not projected from total equilibrium.
- The filter proof retains the finite-integral domain, reflected power, and
  equilibrium before and after a selectable notch. Total balance alone has
  a concrete unequal-band countermodel.
- Positive finite bands, positive standing frequencies, actual finite mode
  counts, thermal moments, and source correspondence feed the classical
  route. Its final voltage formula is not an input to that route.
- Both actual iterated limits are proved before the shared paradigm rejects
  their interchange; no assigned limiting values substitute for convergence.
- The network conclusion retains the local band-to-density representation,
  `Re Z`, complex `normSq`, the `2*pi` Jacobian, and finite integral domain.
- The classical spectrum is an equality of represented values.
- The classical route additionally retains equation (1) as the nonvacuous
  value-level equality `E^2 dnu = 4 R k T dnu`, with positive selected
  interval width, positive Boltzmann constant and temperature, and
  nonnegative represented resistance.
- A named classical-noise relation cannot replace the printed coefficient:
  `named_classical_noise_relation_does_not_supply_equation_one` gives a
  reduced value countermodel.
- Equation (7) retains `h*nu`; literal equation (8) has `h` in its numerator.
  The substitution has `h*nu`. Both retain the exponential thermal factor,
  one-sided convention, factor four, and absence of zero-point energy.
  The substitution is an alternative to the classical prediction, and is
  not silently identified with the literal print.
- `named_planck_replacement_does_not_supply_equations_seven_and_eight`
  rejects a positive-domain replacement label with zero thermal energy.
- `nyquist_planck_formula_does_not_include_callen_welton_zero_point`
  inhabits the formulas at numerical frequency one while disproving a
  positive half-quantum energy term. A separate frequency-two witness
  distinguishes literal equation (8) from the substitution.
- `planck_result_depends_on_printed_equations_seven_and_eight` checks that
  the qualified source conclusion actually depends on its printed formulas.
- Implication-shaped filter, mode-counting, readout, network, gas-receiver,
  kinetic-theory, and Planck-replacement contracts are independent paper
  hypotheses; source-map result steps apply them to the exact local setups
  and certified predecessor outputs they require.
- Pure resistance, linear dissipation, voltage fluctuation, matched-line,
  network, carrier, and gas-receiver inputs remain local source claims rather
  than being recorded as consequences of earlier route outputs.
- The classical voltage-noise result explicitly consumes pure resistance,
  linear dissipation, and thermal voltage fluctuation before applying the
  frequency-balance, matched-line, mode, readout, and relation contracts.
- Nyquist's paper-local inputs directly construct the established shared
  noise-dissipation result; the endpoint is not obtained merely by applying a
  generic route-to-result theorem.
- The shared result consumes the raw resistance, dissipation, fluctuation,
  equilibrium, line, mode, readout, and relation route rather than
  masquerading as a consequence of the completed classical-law endpoint.
- `all_routes_are_semantically_realizable` constructs every route from raw
  paper-local inputs and preserves `route_semantic_realization_is_exhaustive`
  only as a compatibility alias; it does not assume finished route
  certificates.
- A named proof-free calculation model retains Nyquist's selected conductor,
  regime, temperature, force, frequency sector, resistance and voltage-noise
  maps, classical prediction map, equilibrium and fluctuation semantics,
  physical readouts, and three calculation predicates; a definitional theorem
  identifies all nineteen components with the adapter's exact semantics.
- The established shared result directly retains Nyquist's exact
  resistance readout, circuit-noise readout, one-sided positive-frequency
  convention, and classical sector-wide relation. The implication-valued
  bridges remain reconstructible route contracts.
- The matched-line setup matches both conductor terminations, places the
  paper's selected frequency in the declared sector, and the established
  result exposes that nonempty-sector witness.
- The established result realizes all ten shared claims, and a grounded
  Nyquist theorem transfers that complete claim family to both the classical
  circuit theory and selected pure resistive conductor.
- `nyquist_route_exhibits_nonvacuous_shared_noise_dissipation` exposes the
  inhabited setup together with sector-wide readouts, convention, and equality
  derived from the filter, mode-counting, resistance, noise, and
  classical-relation calculations.
- `nyquist_source_inputs_realize_structural_noise_dissipation_explanation`
  sends those same source inputs through the applicable route directly. It
  does not consume the established or nonvacuous shared result and does not
  import the later Planck replacement.
- All nineteen retained components are covered both by exact-model
  observability and direct route-activity theorems.
- The spectral calculation, classical equilibrium circuit theory, and
  represented pure resistive conductor are distinct Lean objects.
  Theory/world grounding retains equal-temperature exchange, the matched
  line and its frequency-sector witness, pure resistance, linear dissipation,
  and thermal fluctuations, but
  does not assume the established noise relation or its calculation route.
- The gas-receiver branch retains typed gas, piston, and receiver data,
  statistical equilibrium with conductor noise, expected kinetic-theory
  calculability, noncompletion, and the claim that it is less direct than the
  transmission-line calculation.
- Gas-receiver equilibrium does not imply that the kinetic-theory calculation
  has been completed, and the branch does not become a premise of the shared
  noise-dissipation adapter.
- The reduced countermodels retain source-shaped values: equation (1) keeps
  positive interval width, temperature, and Boltzmann constant with
  nonnegative resistance, while the gas model keeps equal nonnegative
  gas-bombardment and conductor noise, receiver resistance, and an explicit
  zero kinetic-evaluation count. No constant proposition or
  `GasAnalogyCase` truth table supplies either boundary.
- Nyquist's positive thermal oscillator energy excludes the zero-point term
  later included by Callen and Welton; an independent cross-paper audit shows
  the two energies cannot be identified at the same positive quantum and
  temperature scale.
- The original paper's experimental qualification is retained.
- Shared extraction occurs only after the Callen-Welton realization is
  independently complete.
- All source, policy, build, formal-logic, and axiom audits pass.
