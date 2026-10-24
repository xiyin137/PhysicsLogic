# Chandrasekhar 1931

## Primary Source

- S. Chandrasekhar, *The Maximum Mass of Ideal White Dwarfs*, Astrophysical
  Journal **74** (1931), 81-82, DOI `10.1086/143324`.
- `references/paradigm/astrophysics/chandrasekhar-1931/` contains the
  original ADS journal scan, extracted reading text, provenance, and
  checksums.
- The same directory archives original printed pp. 79-83 of Eddington's
  1926 *Internal Constitution of the Stars*, including the equation (57.3)
  explicitly cited by Chandrasekhar. The full original scan was downloaded;
  only the five-page excerpt and its reading text are retained in the
  reference archive. `SOURCE.md` records extraction and checksum provenance.

No author TeX exists. Source anchors use the original journal pagination.

## Target

The pressure reduction distinguishes three quantities: pressure with the
source composition factor retained, the reduced-model pressure obtained by
dropping that factor, and the printed coefficient report. With
`A=(1/8)(3/pi)^(1/3)hc`, `b=mu H`, and `K_model=A/b^(4/3)`, the Lean model
derives `P_retained=P_reduced/(1+f)^(4/3)` and
`P_reduced=K_model rho^(4/3)`. Positive physical domains imply both pressures
are positive; they agree exactly if and only if `f=0`. The normalized
omission error relative to the reduced pressure is
`1-1/(1+f)^(4/3)`.

The coefficient passed to the Lane-Emden model is `K_model`, not an exact
identification with the printed `3.619e14`. That decimal has its own report
field. These identities are conditional on the source's relativistic
pressure law; finite-electron-mass, thermal, spatially varying composition,
and numerical-calibration errors are not newly controlled. The paper's
qualitative negligible-`f` premise does not supply a numerical tolerance.
The two new fidelity boundaries retain actual positive pressure models
while rejecting exact pressure replacement and exact numerical reporting.

Parse five source-ordered routes:

1. recall the earlier nonrelativistic Fermi-polytrope density calculation and
   its improvement over Stoner's uniform-density comparison;
2. select the stated relativistic-degeneracy regime, use the relativistic
   Fermi pressure and composition formulas, retaining the threshold
   `n > 6e29`, equation (2), `n = rho/(mu H (1+f))`, `mu = 2.5`, the
   positive physical domains of `n`, `rho`, `mu`, `H`, `h`, and `c`, the
   nonnegative ion/electron count ratio `f`, the paper's
   usually-negligible-`f` qualifier, and
   the reduced-model law `P = K rho^(4/3)` with the separate numerical report
   `K = 3.619e14`;
3. import the normalized Lane-Emden profile, derive `n = 3` from
   `gamma = 4/3 = 1 + 1/n`, and derive the unique positive model mass from
   Eddington's actual surface derivative and mass relation; retain the
   separate numerical reports `1.822e33 g` and nearly `0.91` solar masses;
4. retain the ideal extreme-degeneracy conditions, separately interpret the
   calculated mass as an upper limit, and preserve the qualified comparison
   with Stoner's `2.2e33 g` estimate;
5. combine the recalled comparison, equation-of-state, mass, and
   interpretation routes without erasing imported, calculated, approximate,
   or interpretive status.

The maximum-mass interpretation remains a distinct physical hypothesis, but
its conclusion is no longer an opaque label. It requires the selected ideal
white-dwarf equilibrium to support the computed positive model mass and
quantifies over every supported equilibrium mass in the same ideal,
extreme-degeneracy regime. Each candidate must have positive mass and lie at
or below that computed bound, not an exactly identified printed decimal.
An inhabited two-candidate countermodel keeps
the selected reported mass supported while admitting a heavier supported
equilibrium, proving that an attained mass report alone does not establish a
universal maximum.

## Actual Polytropic Mass

`PolytropicMass.Profile` contains a real potential function and a first
surface, not independently assigned derivative or mass readouts. Its physical
conditions retain `u(0)=1`, `u'(0)=0`, `u(R')=0`, positive interior potential,
negative surface derivative, and the actual equation
`u'' + 2 u'/z + u^3 = 0` on the positive interior. The imported mathematical
existence and numerical integration of this profile remain explicit inputs.

The model defines `M'=-R'^2 u'(R')`,
`alpha=sqrt(4 pi G/(4K)^3)`, `a=1/(alpha phi0)`, `R=a R'`,
`phi(r)=phi0 u(r/a)`, and `M=-R^2 phi'(R)/G`. Lean derives
`M=M'/(G alpha)` from these actual functions, proves the printed relation
`(GM/M')^2=(4K)^3/(4 pi G)`, and proves uniqueness on the positive mass branch.
The same source ODE supplies `d(-z^2 u')/dz=z^2 u^3`; this physical mass
balance is consumed by the main mass route. Doubling positive central
potential halves the radius without changing the surface mass.

`PolytropicMassCalculation` now supplies only the exponent relation, EOS
coefficient binding, positive central potential, realization of the selected
mass by the surface derivative, and numerical reports. It does not supply
`n=3`, the completed mass equation, or uniqueness as premises. Those are
derived in `index_three_polytrope_establishes_unique_model_mass`. The
polytropic construction stays paper-local; its actual radial mass balance
also independently earns the shared component described below.

## Actual Radial Fields

Eddington's original pp. 79-80, equations (54.1)-(54.6) and
(55.41)-(55.42), define the physical fields used by the same mass route:

```text
rho(r) = (phi(r)/(4K))^3
P(r) = rho(r) phi(r)/4 = K rho(r)^(4/3)
M(r) = -r^2 phi'(r)/G
M'(r) = 4 pi r^2 rho(r)
P'(r) = rho(r) phi'(r) = -G M(r) rho(r)/r^2
```

These are actual functions and derivatives. The ODE supplies the mass
balance, while the reconstructed pressure and gravitational mass give the
hydrostatic relation. Positive `G`, `K`, and central potential and
`0 < r < R` remain explicit. The selected first zero has zero density and
pressure. Every positive-central-potential member has an actual positive
mass slope at `R/2`.

The existing self-gravitating framework now shares `SphericalMassProfile`
with the independently reconstructed Oppenheimer--Volkoff Einstein
reduction. Its `NonvacuousMassGrowthAt` result is consumed by this main
mass conclusion, not merely imported. Newtonian mass density is not
identified with relativistic proper energy density or proper rest mass;
the different pressure equations remain paper-local.

The smooth diagnostic `u(z)=1-z^2` supplies positive reconstructed density,
pressure, the four-thirds EOS, and actual hydrostatic force balance, but
fails gravitational density balance at an actual interior point. It is
not a Lane-Emden solution or a white dwarf. This prevents the pressure law
from replacing the independent Poisson/ODE input.

Eddington's original table 6 reports `R'=6.9011`, `-u'(R')=0.04231`, and
`M'=2.0150`. The exact decimal readouts do not obey the exact surface identity
simultaneously. They are neither exact constraints on the analytic profile
nor silently replaced by modern table entries. Likewise,
`reportedMassInGramsAt` is distinct from `massInGramsValueAt`: no numerical
error certificate or equality between reported and computed mass is asserted.
This preserves the unproved numerical evaluation rather than inventing a
precision guarantee absent from the originals.

The source's equation (3) is now interpreted only together with
`PhysicalCompositionDomainAt`: electron and mass density, molecular weight,
and hydrogen-atom mass are positive, while the ion/electron ratio is
nonnegative. `PhysicalPressureConstants` separately retains positive Planck
constant and light speed. Lean proves that the exact `mu H (1+f)` denominator
is strictly positive, that equation (3) genuinely recovers `rho`, and that
equation (2) yields positive pressure. For `f > 0`, the exact electron density
is strictly below `rho/(mu H)`; exact agreement with the dropped-`f` equation
would force `f = 0`. The qualitative reduction premise is still an explicit
paper hypothesis, not a numerical error bound or an exact zero-ratio claim.

## Logical Cautions

- The relativistic Fermi pressure formula and the existence of Eddington's
  normalized Lane-Emden solution remain external inputs. The surface-mass
  relation, positive-root uniqueness, and local mass balance are derived
  from the explicit profile equations; their conclusions are not input fields.
- The p. 81 pressure and composition formulas are value-level outputs of an
  imported calculation; exposing their equations does not silently prove
  them.
- The paper calls the ion/electron ratio usually negligible; the Lean layer
  retains that qualitative reduction premise without replacing it by an exact
  `f = 0` claim.
- The physical signs are reconstructed from the meanings of electron density,
  mass density, molecular weight, hydrogen-atom mass, Planck constant, light
  speed, and ion/electron number ratio; the paper does not separately list
  them as axioms.
- A positive unit-scale `f = 1/10` is only an inhabited countermodel witness;
  it is neither a paper-reported ratio nor a source-stated error tolerance.
- The exact source equation can otherwise hold under Lean's totalized division
  at a zero denominator, so its physical domain must be carried explicitly.
- Selecting relativistic degeneracy does not calculate the equation of state.
- The four-thirds equation of state does not by itself calculate a mass.
- A unique mass in the limiting model is not definitionally an upper mass
  bound; the paper adds that interpretation under ideal conditions.
- The quadratic smooth-profile countermodel has a normalized first surface
  but is not a Lane-Emden solution. Its homology and signed-mass tests are
  mathematical diagnostics, not models of an actual white dwarf.
- The rounding-bin examples demonstrate that even a correctly rounded
  maximum need not be an exact decimal bound. Their chosen bin is not a
  certified accuracy claim about either original calculation.
- Agreement with Stoner's estimate does not validate uniform density. The
  paper calls the agreement surprising and recalls serious nonrelativistic
  deviations.
- The paper does not establish a modern general-relativistic stability bound
  for realistic white-dwarf matter.

## Lean Semantics

`PhysicsLogic/Papers/Chandrasekhar1931.lean` defines paper-local stars,
matter, gravity descriptions, equations of state, polytropes, formulas,
masses, comparison models, regimes, theory, and represented world. Its
value maps make the source's threshold, equations (2)-(4), index-three
selection, Eddington's actual surface-mass relation, equation (5) mass
reports, and equation (6) Stoner estimate
inspectable as real equalities or inequalities rather than opaque labels.
The relativistic setup, established pressure/composition intermediate,
equation-of-state result, complete result, and corresponding semantic atoms
all retain the physical composition domain and the distinction between exact
composition and qualitative approximation. Four
substantive established propositions retain their local setups and
calculations, together with inherited predecessor results where applicable.
Implication-shaped calculation and interpretation contracts are introduced
independently; established result steps apply them to the selected local
inputs and checked predecessor premise entries;
`CompleteScopedResult` combines them only after every route is supplied.

Together with Oppenheimer--Volkoff 1939, the paper realizes
`Framework/SelfGravitatingEquilibriumMassLimit.lean`. Only the cold degeneracy-supported body,
selected gravity and equation of state, equilibrium construction, calculated
finite mass, an explicit interpretation bridge, maximum-equilibrium
interpretation, and retained scope are shared. The bridge consumes the
calculated finite mass and ideal extreme-degeneracy scope before yielding the
paper's upper-limit reading. White-dwarf composition, formulas, polytropes,
and numerical value remain paper-local.
Its source-shaped validation witness retains a positive nonzero ion/electron
ratio rather than silently imposing `f = 0`; independently changing that ratio,
dropping its exact contribution to `rho`, or erasing the qualitative
approximation each invalidates the physical Chandrasekhar readout.

The shared context owns the selected star, matter, gravity description,
equation of state, construction, mass, and regime. The paper's
shared model is exactly that context-owned `selectedModel`; it cannot replace
the selected ideal limiting calculation and its nearly `0.91`-solar-mass
report with another candidate.

The journal p. 82 adapter also projects to
`NonvacuousSelfGravitatingEquilibriumMassLimitAt`, requiring the actual
ideal-degeneracy setup, equation-of-state calculation, polytropic mass
calculation, finite model mass, retained scope, and explicit upper-limit
interpretation rather than only implication-valued route contracts.
The same route realizes `RouteStructuralMassLimitExplanationAt`. A second
source-granular theorem constructs the relativistic equation of state,
index-three polytropic mass, and upper-limit interpretation internally; it
does not accept `EstablishedIdealWhiteDwarfMassLimit` as a premise.

The adapter now separately extracts
`SelectedIdealWhiteDwarfMassLimitSetup`. This source-native conjunction retains
the physical ideal white dwarf, fully ionized cold electron matter above the
relativistic threshold, selected Newtonian polytropic gravity, and imported
index-three mass relation, together with the ideal extreme-degeneracy
conditions. The later four-thirds equation, `n = 3` selection, application of
the relation, unique mass, numerical value, retained-scope witness, and
upper-limit interpretation remain outputs. That scope witness explicitly
carries the setup conditions into the result. A checked bridge maps only the
setup into `SelectedEquilibriumLimitSetupAt` for grounding. The shared
established result is conversely output-led and reconstructs its calculation
and interpretation contracts from direct facts.

`SourceMap.lean` records fifteen semantic atoms in five routes.
`Coverage.lean` interprets every atom and certifies every route through the
paper-local theorems. `all_routes_are_semantically_realizable` constructs
the route-indexed certificate family from raw paper-local setups,
calculations, and interpretation; the exhaustive theorem only projects that
family to an arbitrary route identifier.
The dependent routes now keep the paper's logical order operational. The
polytropic-mass route receives the local gravity, polytropic framework,
imported-relation assumptions, and an independent calculation contract, then
recovers the established relativistic equation of state from its checked
result-step premise map and applies the contract to select the index-three
polytrope.
The maximum-mass route receives the local ideal-degeneracy condition and an
independent interpretation contract, then recovers the checked unique-mass
premise and applies that contract. The complete assessment reconstructs all
four established results from its checked premise map rather than replaying
them from route certificates or accepting fresh copies as hypotheses.
Exact route-graph, local-setup, inherited-step, no-wrapper, and transitive
consumption guards make that dependency direction mechanically stable.

The twenty-five independently certified paper-local boundaries are value-level.
They separate an electron density above the `6e29` threshold from equation
(4); a merely formal composition equation from its physical domain,
nonnegative ion ratio, nonzero denominator, positive hydrogen mass, and
positive molecular weight; exact nonzero-`f` composition from the dropped-`f`
equation in both directions; `mu = 2.5` from an exact zero-ratio assertion;
and a formal pressure equation from positive Planck constant or positive
pressure. They also retain positive pressure/composition data while
withholding the numerical insertion and four-thirds reduction; separate the
gram and solar reports; distinguish a four-thirds EOS from the index-three
mass calculation; separate an attained model mass from its universal
upper-bound interpretation; reject uniform-density validation; and distinguish
completed technical routes from theory/world grounding. Six further boundaries
separate a normalized surface from the Lane-Emden equation, the squared mass
equation from its positive physical branch, equal homologous mass from equal
radius, original table reports from the exact surface identity, a rounded
mass report from exact computed mass, and a rounded computed maximum from a
universal bound at the printed decimal. No candidate enum or
proposition-valued truth table supplies these distinctions.

## Acceptance

- The original paper is archived and checksum-audited.
- Every claim and substantive step has a journal-page anchor.
- All five routes terminate in checked semantic certificates.
- Dependency certificates establish predecessor availability only; dependent
  result steps recover the equation of state, unique mass, and final
  component results from their checked source-map premise entries. Local
  setup propositions contain only assumptions introduced at their own stage.
- Implication-shaped calculations and the upper-limit interpretation are
  independent hypotheses; only established result steps consume their selected
  antecedents and checked predecessor premises.
- The polytropic-mass and maximum-mass routes have no predecessor-bearing
  setup wrappers: their result steps consume the checked equation of state or
  unique mass premise together with the independent calculation or
  interpretation contract.
- The raw-input route-family theorem builds all five certificates from
  paper-local setup, calculation, and interpretation propositions; exhaustive
  coverage does not assume completed route certificates.
- Exact route-graph, local-setup, inherited-step, no-wrapper, and
  certified-consumption guards preserve both downstream chains.
- External calculations and the maximum-mass interpretation remain explicit.
- The p. 81-82 threshold, pressure/composition formulas, `mu = 2.5`
  insertion, usually-negligible-`f` premise, `K = 3.619e14`, `gamma = 4/3`,
  `n = 3`, both equation (5) mass reports, and equation (6) Stoner estimate
  are value-level propositions.
- The source setup retains positive `n`, `rho`, `mu`, `H`, `h`, and `c` and
  nonnegative `f`; equations (2)-(3) imply positive pressure and a strictly
  positive composition denominator.
- Positive `f` strictly corrects the electron density; exact agreement with
  the dropped-`f` formula forces `f = 0`, while the qualitative reduction
  premise never supplies such an equality or an invented numerical tolerance.
- The shared stellar-framework source witness uses positive `f` and
  separately detects erasure of that ratio, its exact composition correction,
  or the source's qualitative approximation.
- A checked countermodel prevents the gram report alone from supplying the
  separately reported solar-unit value.
- All twenty-five paper-local fidelity boundaries retain source-shaped density,
  pressure, composition, denominator, EOS, index, mass-report,
  density-profile, or model/world values and contain no enum-to-`Prop` truth
  table.
- The original Eddington excerpt is checksum-audited; actual derivative,
  profile, mass relation, positive-root uniqueness, homology, and local
  mass-balance definitions enter the main paper route.
- The exact computed mass and both historical reports remain separate, and
  the interpreted universal bound applies to the computed mass.
- Six downstream paper-API examples exercise raw source inputs, uniqueness,
  local balance, radius variation, separate report/bound outputs, and the
  typed fidelity matrix. They are not counted as new independent primary
  papers or new external framework consumers.
- The shared adapter is independently earned with Oppenheimer--Volkoff 1939
  without identifying their physical constructions.
- The source-ordered equation-of-state, polytropic-mass, and interpretation
  stages directly realize the typed structural explanation without a shared
  established/nonvacuous endpoint; a finite mass alone remains insufficient.
- Shared grounding consumes the extracted source-native setup but no
  equation-of-state, mass, limit, scope, or interpretation output.
- Mutating any of the seven selected components or eleven retained predicate
  families directly invalidates both the exact selected-semantics certificate
  and the direct nonvacuous result.
- Source, policy, build, formal-logic, and axiom audits pass.
