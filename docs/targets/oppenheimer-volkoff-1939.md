# Oppenheimer--Volkoff 1939

## Primary Source

- J. R. Oppenheimer and G. M. Volkoff, *On Massive Neutron Cores*, Physical
  Review **55** (1939), 374-381, DOI `10.1103/PhysRev.55.374`.
- `references/paradigm/astrophysics/oppenheimer-volkoff-1939/` contains the
  official APS version-of-record PDF, extracted reading text, provenance, and
  checksums.

No author TeX exists. Source anchors use the original journal pagination.

## Target

Parse seven source-ordered routes:

1. derive the static spherical perfect-fluid Einstein and hydrostatic system,
   retaining equation (5)'s pressure-gradient relation and the regular-
   interior coupled mass/pressure equations (9)-(10), together with the zero-
   pressure boundary, exterior Schwarzschild matching, and distant mass;
2. select the cold ideal neutron Fermi equation of state, retain equations
   (11)-(15) for density, pressure, EOS scale, maximum-momentum parameter,
   and proper particle density, retain the geometrized radial system
   (16)-(17), derive the dimensionless unit choice and actual rescaled
   system, distinguish the conflicting printed equation (19), and retain
   the separate numerical inputs for the center-to-boundary
   family and derive its separately represented zero-Fermi-parameter
   vacuum surface;
3. calculate the mass curve, its turning point, equilibrium multiplicities,
   and the attained `0.71`-solar-mass Table I maximum bounding every
   supported cold-neutron static equilibrium, while distinguishing the
   separately rounded approximately `0.7`-solar-mass discussion; retain the
   same equilibrium's fixed particle number, neutron rest mass, greater
   proper rest mass, positive gravitational binding deficit, and only
   approximately ten-percent rest-mass excess;
4. use the expected low-density match to nonrelativistic polytrope reasoning,
   its stable free-energy minimum, continuity of the fixed-particle-number
   free-energy curve in the central parameter, and the second equilibrium
   position to classify that point as a maximum or inflection rather than a
   second minimum, then distinguish the stable quasi-Newtonian branch from
   condensed and singular unstable branches;
5. compare Tolman's analytic solutions IV and VI with the finite mass scale
   and singular high-density behavior;
6. retain imported stellar mass scales, high-density equation-of-state
   uncertainty, the distinct but finite upper bound obtained from the paper's
   extreme repulsive-force correction, the need for nonstatic analysis, and
   the qualified contraction expectation;
7. combine the static calculation, stability argument, analytic check, and
   stellar scope without converting expectations or open dynamics into a
   theorem.

## Logical Cautions

- The cold ideal neutron gas neglects thermal energy and interparticle
  forces; its mass limit is model-scoped.
- Equation (9)'s enclosed-mass derivative does not by itself supply equation
  (10)'s relativistic pressure derivative; the interior problem is coupled.
- A named relativistic hydrostatic system does not itself supply the printed
  equation-(5)/(9)/(10) package. The formal source route projects that
  value-level package separately from the established system.
- The equation of state does not itself provide the numerical mass curve.
- The gravitational mass measured from the exterior geometry is not the
  fixed-particle-number proper rest mass. The paper says the latter is
  "some ten percent greater"; this is an approximation, not an exact
  `11/10` relation. Positive particle number, neutron rest mass, and binding
  deficit must be retained independently, and a source-valid nonexact
  ten-percent witness must remain possible.
- A named Fermi equation-of-state output does not provide the physical EOS,
  unit conversion, radial rescaling, or numerical integration. The raw
  calculation supplies (11)-(17) and represented dimensional constants;
  the actual rescaled system is a derived output.
- Equation (19) is retained with the original paper's printed
  `+ 8 sinh(t/2)` bracket, while equations (12) and (17) retain
  `- 8 sinh(t/2)`. Actual rescaling preserves the minus sign. Lean proves
  that the two parameter derivatives differ at every positive-density
  regular interior; it does not silently identify the printed formula with
  the derived one or certify which was used in the historical numerics.
- The separately selected zero-Fermi-parameter stellar surface is not a
  regular point of the radial Fermi-parameter equation. Its zero maximum
  momentum, energy density, pressure, particle density, and enclosed-mass
  derivative follow from equations (11)-(15) and (18); the radial Fermi-factor
  denominator vanishes there. A physically inhabited boundary is not a
  regular interior point, so equation (19) is not asserted at the endpoint.
- A turning point does not itself establish stability; the paper supplies a
  separate free-energy argument.
- Stable and unstable branch labels do not themselves supply continuity of
  the fixed-particle-number free-energy curve. The paper's second-equilibrium
  classification uses the expected low-density polytrope match, an imported
  first minimum, explicit continuity in the central parameter, and a
  separate classification rule.
- Tolman's solutions provide a deliberately rough qualitative comparison,
  not an independent exact derivation of the numerical curve.
- The central density exceeds nuclear density, where the ideal Fermi equation
  of state is explicitly uncertain.
- The paper's repulsive-force argument may increase the ideal-gas limiting
  mass. It does not preserve the numerical `0.7`-solar-mass value; it supplies
  a separate finite upper bound under the stated nonnegative
  energy-density-minus-three-pressure condition, which the paper relates to
  positive proper energy.
- No static equilibrium above the model limit does not prove finite-time
  collapse, an event horizon, or a black-hole region.
- The paper says nonstatic solutions are essential and under investigation.
  Indefinite contraction and distant-observer slowing remain qualified author
  expectations.

## Lean Semantics

`PhysicsLogic/Papers/OppenheimerVolkoff1939.lean` defines paper-local cores,
matter, metrics, stress energy, equations of state, equation systems,
boundaries, central parameters, solution families, masses, radii, free
energy, analytic comparison solutions, force models, processes, regimes,
theory, and represented world. Six substantive established propositions keep
the equilibrium, numerical, stability, comparison, and scope routes separate.
The equilibrium route now uses actual radial and temporal metric potentials,
pressure, and the EOS energy-density function. Each equation system selects
its metric explicitly; the imported reduction binds that metric to the one
in the physical setup. Enclosed gravitational mass is defined by
`u(r)=r(1-exp(-lambda(r)))/2`, not stored independently. All metric,
pressure, mass, Fermi-parameter, and dimensionless derivative readouts are
computed with `deriv` from their respective functions. On regular interior
points with positive radius, positive pressure, and `2u < r`, equation (5) retains
`dp/dr = -((p + rho(p))/2) nu'`, while equations (9)-(10) retain
`du/dr = 4 pi rho(p) r^2` and the coupled relativistic pressure equation with
denominator `r (r - 2u)`. Differentiability and the literal Einstein reduction
equations (3)-(5) are explicit imported outputs. Lean differentiates the
metric mass, uses equation (4) to derive equation (9), and eliminates `nu'`
between equations (3) and (5) to derive equation (10). The raw calculation
does not assume the first-order rewrite. Boundary matching and central
conditions remain separate inputs, not consequences of totalized values
at `r=0`.

Here `r` is areal radius, `G=c=1`, and `rho` is proper energy density.
The coordinate-volume mass derivative does not insert a proper-volume
factor or identify energy density with conserved particle/rest-mass density.
Finite real metric potentials cover the positive static patch, not a
continuation through a horizon or a proof of central regularity.

The cold-neutron readout selects a genuine positive-pressure,
positive-energy-density interior, not a potentially empty conditional
domain. Its Fermi and rescaled mass fields are differentiable at their
separately stated radial points. The completed family derives and consumes
`SphericalMassProfile.NonvacuousMassGrowthAt` from the Einstein equations.
The surface readout separately requires differentiability of its rescaled
mass function, so the derived zero surface slope is an actual derivative.

Three smooth local counterexamples separate mass balance plus pressure
conservation from the missing Einstein pressure equation, equations (3)-(4)
from the missing pressure-conservation equation, and relativistic equilibrium
from the Newtonian pressure law. They retain positive pressure, energy
density, and mass at their diagnostic point; they are not claimed global
neutron-star solutions.

The numerical route separately exposes a solar-mass value map and a
model-scoped supported-equilibrium relation. Its no-static-solution statement
requires a positive, actually attained selected maximum and bounds every
supported equilibrium in the same cold ideal-neutron regime. Table I retains
`M_max = 0.71 M_sun`, while the later rounded discussion retains
`M_max approximately 0.7 M_sun`; their difference is explicitly
`0.01 M_sun`. The mass-curve and complete-result atoms both project the
attained universal `0.71 M_sun` bound. None of these statements asserts a
universal realistic-matter bound, dynamical collapse, or horizon formation.

The cold-neutron route owns an actual `ColdNeutronUnits` calibration and a
`ColdNeutronEquationOfStateFormulaReadout` attached to the selected matter,
metric, EOS, radial functions, and corresponding points. Length-preserving
geometrization uses `m_g=G*m/c^2`, `h_g=G*h/c^3`, `p_g=G*p_max/c^3`, and
`K_g=G*K_phys/c^4`, where `K_phys=pi*m^4*c^5/(4*h^3)` and `h` is Planck's
constant, not hbar. The original Fermi parameter and proper particle
density are recovered in dimensional variables.

The positive length unit is `a=1/sqrt(4*pi*K_g)`, the mass unit is
`b=c^2*a/G`, and the time unit is `a/c`. Lean derives the positive-squared
form `a^2=h^3/(pi^2*m^4*c*G)`, the normalized EOS coefficient, and the unit
values `c=G=1`. Changing only particle mass by a positive factor `q` changes
both `a` and `b` by `1/q^2`; this does not prove that arbitrary global
stellar solutions have the same dimensionless profile.

Dimensionless mass, Fermi parameter, EOS scale, and surface radius are
computed, not independent fields: `R=a*s`, `v(s)=u(a*s)/a`, `T(s)=t(a*s)`,
`K_dimensionless=a^2*K_g`, and `s_b=R_b/a`. Actual derivatives give
`v'=u'` and `T'=a*t'` at corresponding points. Restoring gravitational mass
gives `M=b*v`, without identifying it with proper rest mass or a table label.

`ColdNeutronIntegrationCalculation` supplies
`SelectedColdNeutronEquationOfStateSourceInputsAt`, not the completed
`SelectedColdNeutronEquationOfStateFormulaPackageAt`. Its geometric source
equations (11)-(17), unit representation, and actual field attachment derive
the latter package. That package includes equation (18) and the minus-sign
rescaling of (17), while the literal plus-sign (19) remains separately
defined and is excluded at the selected positive-density interior. The
later mass-curve route cannot consume a formula-free family. Reported
numerical curves, integration, and stability remain separate inputs; this
audit does not revalidate their numerical computation.

Five new fidelity boundaries use positive non-unit controls. Smooth affine
germs at `R=2`, with `a=2`, `s=1`, `u=1/2`, and `t=log(4)`, satisfy the
actual local source equations and have positive pressure and density.
Their geometric, derived dimensionless, and printed parameter rates are
`27/2-12*log(4)`, `27-24*log(4)`, and `-69-24*log(4)`. The same functions
reject a missing chain-rule factor and omitted mass normalization. Separate
positive dimensional constants reject rest-mass conversion of energy
density and inverse-linear particle-mass scaling. These are local logical
diagnostics, not global neutron-star solutions.

The separately selected zero-Fermi-parameter stellar surface has its own
boundary-indexed readout and a domain that keeps positive physical scales,
positive radius, and subhorizon enclosed mass but does not assume the
interior Fermi denominator is nonzero. Equation (14) proves that vanishing
Fermi parameter is equivalent to vanishing maximum momentum; equations
(11)-(12), (15), and (18) then give zero maximum momentum, energy density,
pressure, particle density, and enclosed-mass derivative. The radial
Fermi-factor denominator vanishes exactly at that endpoint. An explicit
unit-scale witness satisfies all surface-source equations while falsifying
the regular-interior domain: this physically inhabited boundary is not a
regular interior point. The supplied numerical-integration contract carries
only the represented source inputs; its vacuum-surface conclusion is derived
independently from the established family.

Together with Chandrasekhar 1931, the paper realizes
`Framework/SelfGravitatingEquilibriumMassLimit.lean`. The shared component does not identify
the relativistic integration with an index-three polytrope and contains no
generic stability, collapse, horizon, or black-hole conclusion. Its explicit
interpretation bridge consumes the turning-point mass calculation, finite
mass result, and retained model scope before yielding absence of static
equilibria above the selected limit.

The paper also directly realizes `Paradigm/Idealization.lean` through a
translated de-idealization context. Its ideal property is the cold-neutron
static mass bound; its concrete property is finiteness of the separately
selected repulsive-force upper bound. The checked transfer therefore preserves
the kind of conclusion while explicitly allowing its mass parameter to change.
Both sides are scoped to the high-density extrapolation regime, and that
source/target regime equality is now explicit rather than implicit.

The shared context owns the selected core, cold neutron matter, static
spherical metric, equation of state, equilibrium construction, limiting mass,
and regime. The paper's shared model is exactly that context-owned
`selectedModel`; it cannot replace the roughly `0.7`-solar-mass static limit
with another candidate or silently change the model scope.

The journal pp. 377-381 adapter also projects to
`NonvacuousSelfGravitatingEquilibriumMassLimitAt`, requiring the actual cold
neutron setup, equation-of-state calculation, numerical equilibrium-family
mass calculation, finite static limit, retained high-density scope, and
explicit no-static-equilibrium-above-limit interpretation. It does not turn
the later nonstatic discussion into a collapse or horizon theorem.
The qualified terminal assessment also realizes
`RouteStructuralMassLimitExplanationAt`. The structural phenomenon is the
selected model's finite maximum equilibrium mass; it does not include the
paper's contraction expectation, a finite-time collapse result, or a horizon.
A source-granular theorem reconstructs relativistic equilibrium, the
cold-neutron family, turning-point mass curve, and qualified assessment
internally instead of accepting `EstablishedQualifiedStellarMatterConclusion`
as a premise.

The adapter now separately extracts `SelectedColdNeutronEquilibriumSetup`.
This source-native conjunction retains the physical neutron core, static
spherical isotropic perfect-fluid GR assumptions, zero cosmological constant,
and cold nonradiating, noninteracting neutron matter. The Einstein-equation
reduction, zero-pressure boundary, exterior matching, first-order system,
Fermi equation of state, numerical integration, turning point, finite limit,
high-density scope, and absence of static solutions above the limit remain
outputs. A checked bridge maps only the setup into
`SelectedEquilibriumLimitSetupAt` for grounding. The shared established result
is conversely output-led and reconstructs both implication-valued contracts.

`SourceMap.lean` records twenty-five semantic atoms in seven routes. The
relativistic-equilibrium and cold-neutron routes each expose a separate
formula-package output after reconstructing the corresponding established
result from checked premises; the cold-neutron route also derives the
source-indexed vacuum-surface output. Its scope
route separately records imported bounds, the translated repulsive-force
bound, open nonstatic dynamics, and the contraction expectation.
`Coverage.lean` interprets every atom and certifies every route through the
paper-local theorems.
The dependent route certificates establish inherited availability. Imported
GR reduction, neutron integration, mass-curve, stability, Tolman-comparison,
and high-density assessment contracts remain independent proposition-valued
hypotheses. The result steps apply those contracts to the selected local
setups and checked `ClaimsHold` predecessor maps: the cold-neutron result consumes the
established relativistic-equilibrium system; the mass-curve result consumes
the checked neutron family directly, without restating it as a setup atom;
stability and Tolman results consume the checked mass curve; the
stellar-scope result consumes the mass curve, stability classification, and
Tolman comparison; and the complete assessment reconstructs all six
predecessor results. Certificates are not mined directly for atom witnesses.
Local idealization, free-energy, analytic-comparison, and
high-density-scope premises remain local setup propositions instead of being
used as wrappers that silently replay earlier results.
One dependency-aware route helper now covers both the root equilibrium route
and its descendants. `all_routes_are_semantically_realizable` constructs the
full seven-route argument from the raw equilibrium, neutron-integration,
mass-curve, stability, Tolman, and stellar-scope inputs, so the exhaustive
theorem accepts no completed route certificate.
Exact route-graph, local-setup, independent-contract, inherited-result-step,
no-wrapper, and transitive-consumption guards make that dependency direction
mechanically stable.

## Printed-Formula Domain Audit

The cold-neutron countermodel retains positive physical scales, regular
interior radii, and a nonzero Fermi-derivative denominator at a nonzero Fermi
parameter while withholding the dimensionless unit choice. The hydrostatic
countermodel independently retains a regular positive-pressure interior while
withholding equations (5), (9), and (10). No constant named-output predicate
replaces these distinctions.

The remaining paper-local countermodels are also value-level. A static,
spherical, regular-interior readout can still fail the coupled hydrostatic
package. A nonnegative Fermi parameter and positive EOS scale satisfy the
printed cold-neutron density/pressure formulas while the sampled mass curve
has no post-maximum drop. A supported `0.71 M_sun` Table I configuration can
coexist with a supported `0.80 M_sun` configuration, so reporting and
inhabiting the selected mass does not establish the universal bound. A
genuine mass turning point can coexist with positive condensed-branch
free-energy curvature, and stable/unstable curvature signs can coexist with a
jump in the fixed-particle-number free-energy readout. A positive high-density
pressure correction changes the ideal `0.7`-solar-mass bound; a super-limit
core with `r > 2u` and a contraction-time bound beyond the observation
interval establishes neither a horizon nor finite-time collapse; and a
completed model curve can still disagree with the represented world's mass
limit and central density. No candidate enum or proposition-valued truth
table supplies these distinctions.

## Acceptance

- The official original paper is archived and checksum-audited.
- Every claim and substantive step has a journal-page anchor.
- Equations (5), (9), and (10) remain value-level propositions on an explicit
  regular-interior domain, and a finite report shows equation (9) alone does
  not imply equation (10).
- The equation-(5)/(9)/(10) and equation-(11)-(19) packages are separate
  source-map outputs. Coverage reconstructs each from its checked established
  result, and a finite name-only hydrostatic countermodel fails the printed
  package.
- All seven routes terminate in checked semantic certificates.
- Route exhaustiveness is constructed from raw paper-local inputs rather than
  assumed route certificates.
- Dependent routes recover predecessor outputs from exact checked premise maps
  rather than accepting fresh equilibrium, neutron-family, mass-curve,
  stability, Tolman, or stellar-scope result hypotheses.
- `result_steps_apply_exact_semantic_inputs` audits all eleven
  premise-consuming result steps; the two formula-retention route audits
  separately pin their exact established-result premises, and coverage
  rejects direct certificate extraction.
- Function-shaped GR reduction, neutron-integration, mass-curve, stability,
  Tolman-comparison, and stellar-scope assessment contracts remain independent
  source-map hypotheses; only the corresponding result steps apply them to
  selected setups and predecessor outputs.
- Cold-neutron, stability, Tolman, and stellar-scope setup atoms contain only
  the local assumptions introduced at those stages; predecessor results are
  consumed by the corresponding conclusion steps together with the imported
  calculation contracts.
- The stability result separately retains the expected low-density
  nonrelativistic match, imported first minimum, fixed-particle-number curve
  continuity, second equilibrium position, maximum-or-inflection
  classification, and exclusion of a second minimum.
- The mass-curve route has no setup wrapper: its calculation contract remains
  independent, and its result step consumes the certified cold-neutron family
  directly before yielding Table I and Figure 1.
- Exact route-graph, local-setup, independent-contract, inherited-result-step,
  no-wrapper, and certified-consumption guards preserve the equilibrium,
  mass-curve, stability/Tolman, scope, and complete chains.
- Numerical, approximate, imported, expected, and open statuses remain
  distinct.
- All remaining paper-local countermodels retain regular hydrostatics, the
  cold-Fermi EOS, mass-curve samples, free-energy curvature/continuity,
  high-density pressure correction, compactness/time, or model/world values
  and contain no enum-to-`Prop` truth table.
- The shared adapter is independently earned with Chandrasekhar 1931 while
  preserving both papers' different equilibrium constructions.
- The qualified mass-limit route directly realizes the typed structural
  explanation while retaining the high-density equation-of-state uncertainty
  and explicit no-horizon caveat.
- The source-granular structural adapter consumes the equilibrium,
  cold-neutron, mass-curve, stability, Tolman, and local-scope stages without a
  packaged final stellar-matter result premise.
- Shared grounding consumes the extracted source-native setup but no
  hydrostatic, equation-of-state, mass-curve, finite-limit, scope, or
  maximum-interpretation output.
- The translated de-idealization adapter distinguishes the ideal numerical
  limit from the corrected finite upper bound and uses both assessment facts
  in a checked downstream theorem.
- Mutating any of the seven selected components or eleven retained predicate
  families directly invalidates both the exact selected-semantics certificate
  and the direct nonvacuous result.
- Source, policy, build, formal-logic, and axiom audits pass.
