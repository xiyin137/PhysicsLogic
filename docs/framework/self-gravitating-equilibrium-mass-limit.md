# Self-Gravitating Equilibrium Mass Limits

## Independent Primary-Paper Realizations

- S. Chandrasekhar, *The Maximum Mass of Ideal White Dwarfs*, Astrophysical
  Journal 74 (1931), 81-82.
- J. R. Oppenheimer and G. M. Volkoff, *On Massive Neutron Cores*, Physical
  Review 55 (1939), 374-381.

Both papers select a cold degeneracy-supported self-gravitating body, a
gravity description, an equation of state, and an equilibrium construction.
They calculate a finite mass scale, separately interpret its equilibrium
meaning, and retain the qualifications of the model.

## Actual Spherical Mass Balance

`SphericalMassProfile` is a separately reviewed component in this module.
It stores actual enclosed-mass and gravitational-source-density functions,
not slopes or proof fields. `MassBalanceAt` means
`HasDerivAt M (4*pi*r^2*rho(r)) r`. Positive radius, positive source density,
and this derivative equation derive `NonvacuousMassGrowthAt`, including the
strictly positive actual mass derivative. The API recovers source density
from the derivative, rules out two different source densities for the same
mass function, and excludes constant enclosed mass at a nonvacuous point.

Chandrasekhar's main polytropic-mass conclusion constructs that result at
`R/2` for every positive central potential. Its density is the Newtonian
mass density reconstructed from the same potential and four-thirds EOS.
Oppenheimer--Volkoff's completed cold-neutron family constructs it at its
represented matter-interior point. Its mass is defined by the actual
radial metric, and its source is geometrized proper energy density; its
mass derivative is derived from Einstein equation (4). Neither paper
supplies the shared mass-growth conclusion as an input.

Only the common radial mass equation is shared. This does not identify
Newtonian and relativistic pressure laws, a coordinate-volume gravitational
mass source with a proper-volume rest-mass integral, or static equilibrium
with dynamical stability. A uniform-density sphere has positive central
density but zero central mass slope, so positive radius is essential.
A positive density attached to a constant mass function does not supply
mass balance.

The isolated `StellarHydrostatics` consumer constructs its own nonuniform
Newtonian sphere with `rho=2-r^2` on `0<r<1`, computes its mass and pressure,
and checks the actual hydrostatic equation and zero-pressure surface.
Four public-API uses test mass growth, density recovery, source uniqueness,
and exclusion of constant mass without importing paper modules or
production countermodel witnesses. It does not assert a degenerate EOS,
relativistic solution, maximum mass, or stability result.

## Exact Shared Semantics

The context owns the selected body, matter, gravity description, equation of
state, construction, mass limit, and regime. Its `selectedModel` combines
those seven fixed components with eleven retained predicate families.
`SelectedMassLimitSemanticsAt` is equality with this context-owned model, so a
candidate model cannot choose a different star or core, matter model, mass, or
regime and certify itself.

The model-native
`NonvacuousSelfGravitatingEquilibriumMassLimitAt` proposition removes only
that equality certificate and the implication-valued calculation wrappers. It
requires the actual physical setup, equation-of-state calculation,
equilibrium-mass calculation, finite-limit calculation, retained scope, and
maximum-equilibrium interpretation. It does not claim a generic stability,
collapse, horizon, or model-independent mass theorem.

The established endpoint is output-led: it is exactly
`SelectedMassLimitSemanticsAt` together with that direct nonvacuous
proposition. The equation-of-state calculation, equilibrium-mass calculation,
finite limit, retained scope, and maximum-equilibrium interpretation therefore
hold directly at one selected model. The implication-valued calculation and
interpretation contracts, and hence the complete applicability route, are
reconstructed from those outputs.

The complete applicable route now also realizes a structural explanation.
`SelfGravitatingEquilibriumMassLimitConstraint` and
`ModelScopedMaximumEquilibriumMassPhenomenon` are distinct proof-free types;
both retain the body, matter, gravity description, equation of state,
construction, mass, and regime. Constraint satisfaction additionally requires
the exact selected model and complete route. The explained phenomenon requires
the finite-limit calculation, retained model scope, and explicit
maximum-equilibrium interpretation. The generic theorem applies the
calculation and interpretation bridge directly and does not consume the
established or nonvacuous terminal endpoint.

The source-sensitive projection retains which paper-local derivation produced
that shared phenomenon. `SelfGravitatingMassLimitSourceConstraint` stores the
exact selected model, one typed derivation token, and the proposition
interpreting that token. The record itself is proof-free. Realization through
`toSourceStructuralExplanationContext` additionally requires both a proof
that the selected source relation obtains and the independently constructed
shared route. The resulting source explanation entails the same scoped
maximum-equilibrium-mass output without changing its physical content. Its
accessor recovers the source relation, while
`source_structural_mass_limit_explanation_entails_ordinary_explanation`
forgets only that provenance and retains the same model-scoped maximum-mass
route and phenomenon.

Chandrasekhar's token is
`relativisticElectronDegeneracyIndexThreePolytropeAndIdealLimit`. Its source
relation requires the relativistic equation-of-state setup and calculation,
the local polytropic-mass setup and calculation, and the separate ideal-limit
interpretation setup and bridge. Oppenheimer--Volkoff's distinct token is
`relativisticHydrostaticsColdNeutronNumericsTurningPointAndQualifiedLimit`.
Its relation requires the relativistic-equilibrium setup and calculation,
cold-neutron numerical integration, turning-point mass-curve calculation,
the independently certified stability and Tolman branches, and the qualified
stellar-matter scope assessment. The framework does not equate these tokens
or their interpretations.

Chandrasekhar's adapter exposes `SelectedIdealWhiteDwarfMassLimitSetup`: an
ideal white dwarf, fully ionized matter,
Newtonian polytropic gravity, relativistic Fermi-statistics selection, the
corresponding equation-of-state object, an imported index-three-polytropic
construction, positive electron/mass densities and molecular weight, positive
hydrogen-atom mass and pressure constants, a nonnegative ion/electron ratio,
and ideal extreme-degeneracy conditions. Calculating the
four-thirds equation, selecting `n = 3`, applying the relation, and calculating
the unique mass remain outputs rather than being hidden inside construction
selection. The retained-scope output explicitly carries the setup conditions
into the result.

The paper-local source equation retains `n = rho/(mu H (1+f))` exactly while
the separate reduction records only Chandrasekhar's qualitative statement
that `f` is usually negligible. Positive `f` strictly changes the electron
density, so the approximation cannot be rewritten as the exact equation
`f = 0`. The shared framework's source-shaped stellar validation readout also
uses a positive nonzero ratio and separately retains the qualitative
approximation. Independent controls erase the ratio, omit its contribution to
the mass density, or erase the approximation premise; all three invalidate the
physical Chandrasekhar realization. Its chosen `f = 1/10` is a normalized
logical witness, not a numerical ratio or error tolerance stated by the paper.
These composition details live in the source-shaped validation model and
paper adapter, not in the generic shared mass-limit route required by
Oppenheimer--Volkoff.

Oppenheimer--Volkoff's adapter exposes
`SelectedColdNeutronEquilibriumSetup`: a neutron core, cold neutron matter, a
static spherical relativistic metric, the cold-neutron equation of state, the
static isotropic perfect-fluid assumptions, and the ideal-gas regime. The
Einstein-equation reduction, zero-pressure boundary, exterior matching,
first-order system, numerical integration, and turning-point mass remain
outputs.

The cold-neutron adapter also derives its actual unit map. Physical energy
density is converted with `G/c^4`, geometric mass and momentum with
`G/c^2` and `G/c^3`, and the length unit normalizes the EOS. The selected
dimensionless functions are computed as `v(s)=u(a*s)/a` and `T(s)=t(a*s)`;
their derivative factors are checked. The original plus sign in equation
(19) is separately retained and is proved incompatible with the actual
rescaling of (17) at positive density. Numerical integration and stability
remain independent inputs. These conversions and Fermi-law details stay
paper-local; no new shared framework or consumer is claimed for this audit.

The Oppenheimer--Volkoff realization additionally retains a separately
selected zero-Fermi-parameter stellar surface. Its own boundary-indexed
readout supplies only the source equations that remain defined at the
endpoint. Those equations derive zero maximum momentum, energy density,
pressure, particle density, and enclosed-mass derivative. The radial
Fermi-factor denominator vanishes there, so the imported interior derivative
equation is not asserted at the boundary. A unit-scale witness proves the
physically inhabited boundary is not a regular interior point. These
cold-neutron details remain paper-local; the shared framework does not
incorrectly impose them on Chandrasekhar's distinct white-dwarf model.

## Gravitational Mass And Proper Rest Mass

Oppenheimer and Volkoff distinguish the distant gravitational mass `M` from
the rest mass `M_0` of a fixed number of neutrons. The selected source-valued
neutron-core readout now retains the actual physical accounting:

```text
N > 0
m_n > 0
M_0 = N m_n
M_binding = M_0 - M > 0
|(M_binding / M) - 1/10| < epsilon
0 < epsilon < 1/10
```

The positive approximation tolerance is explicit because journal p. 380
describes `M_0` only as "some ten percent greater." It does not assert the
exact equality `M_0 = (11/10) M`. One normalized witness realizes that exact
value, while another retains the same `M = 0.71 M_sun` with
`M_0 = 0.78 M_sun`, a positive `0.07 M_sun` binding deficit, and a
nonexact fractional excess. Both satisfy the same source-qualified
turning-point contract; neither representative rest-mass number is claimed
as an exact value printed by the paper.

Independent controls erase the particle number, individual neutron rest mass,
binding deficit, or approximation tolerance, and a further control identifies
proper and gravitational masses. Every mutation invalidates the actual
source-specific accounting. These additional quantities do not become
premises of the neutral mass-limit route or Chandrasekhar's independent
white-dwarf realization.

## Retained Distinctions

The shared route keeps setup, equation-of-state calculation, equilibrium-mass
calculation, finite-limit calculation, maximum-equilibrium interpretation, and
scope retention separate. It does not identify the two calculations or turn a
model-scoped static limit into a theorem about realistic matter, dynamical
collapse, horizons, or black holes.

Each paper-local setup has a checked bridge to
`SelectedEquilibriumLimitSetupAt`. Generic theory/model/world grounding
requires that complete selected setup and exact model semantics but consumes
none of the equation-of-state, equilibrium-mass, finite-limit, scope, or
maximum-interpretation outputs.

An established route now produces the output-led model-native result.
Chandrasekhar's journal p. 82 adapter retains the ideal-degeneracy
upper-limit reading; Oppenheimer--Volkoff's journal pp. 377-381 adapter retains
the numerical turning-point family, absence of static equilibria above the
selected limit, and high-density scope.
Both adapters directly realize `RouteStructuralMassLimitExplanationAt`.
Both additionally expose granular source-ordered theorems. Chandrasekhar
constructs the equation-of-state, polytropic-mass, and interpretation stages
internally rather than accepting the packaged ideal-white-dwarf result as a
premise. Oppenheimer--Volkoff reconstructs relativistic equilibrium, the
cold-neutron family, mass curve, and qualified scope while retaining the
independently certified stability and Tolman-comparison branches required by
the final assessment.

Countermodels show that setup does not perform the equation-of-state
calculation, a calculated equilibrium mass does not provide a finite limit, a
finite scale does not supply its maximum-equilibrium interpretation, and
technical completion and theory/model/world grounding are independent. Seven
index mutations and eleven predicate-family mutations directly fail the exact
selected-semantics certificate. A separate theorem checks that every one of
the seven selected physical values changes a predicate used by the route, so
their semantic role does not rest only on whole-model equality. The finite
sensitivity model also realizes the direct nonvacuous result, and every one of
those seven index mutations and eleven relation mutations directly destroys
that result. One false-setup model makes both implication-valued contracts
vacuously true while failing the endpoint. A separate setup-complete grounded
model makes every downstream output false, so grounding cannot manufacture a
mass limit. The structural audit adds two stronger converses: a finite scoped
mass scale without the interpretation is neither the selected phenomenon nor
its explanation, and a declared maximum-mass output with invalid equilibrium
setup obtains without explaining itself.
A further countermodel retains the completed mass-limit result, its full
applicable route, and the model-scoped maximum-mass phenomenon while making
the selected source relation false. It therefore has no source-sensitive
structural explanation: a shared static-limit output cannot manufacture its
analytic or numerical provenance.
