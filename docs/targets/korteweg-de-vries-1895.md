# Korteweg-de Vries 1895 Target

## Primary Source

D. J. Korteweg and G. de Vries, *On the Change of Form of Long Waves
advancing in a Rectangular Canal, and on a New Type of Long Stationary
Waves*, Philosophical Magazine, fifth series, **39** (1895), 422-443,
DOI `10.1080/14786449508620739`.

The exact original article, searchable OCR, and provenance are stored in:

- `references/paradigm/classical-mechanics/korteweg-de-vries-1895/`

## Formal Scope

`PhysicsLogic/Papers/KortewegDeVries1895.lean` must capture:

1. a frictionless, incompressible, irrotational liquid in a rectangular canal;
2. one-direction long waves after separation of the oppositely moving systems;
3. small surface elevation, slow horizontal variation, velocity-potential
   series, surface and bottom boundary conditions, and retained capillarity;
4. the successive-approximation derivation of the long-wave deformation
   equation and its declared approximation order, with journal equation (12)
   retained in its original `q_0`, `l`, `alpha`, and
   `sigma` normalization and equation (13) retaining
   `sigma = l^3/3 - T l/(rho g)`;
5. stationary moving-frame reduction and the undisturbed-at-infinity boundary
   condition;
6. positive and negative localized solitary-wave branches whose nonzero
   height distinguishes them from the undisturbed background;
7. the amplitude-width and amplitude-speed relations and the capillary
   threshold separating wave polarity, with journal equation (17) retaining
   the positive `h sech^2 (x sqrt (h/(4 sigma)))` profile and the
   corresponding selected width scale; the original p. 430 negative profile
   `-h sech^2 (x sqrt (h/(-4 sigma)))`, its independent positive width and
   strictly negative peak, and the critical depth
   `sqrt(3 T/(rho g))` separating two different depths of the same material;
8. removal of the infinite-background condition and the periodic cnoidal
   family;
9. the solitary infinite-wavelength limit, sinusoidal small-modulus limit, and
   Stokes long-wave limit;
10. the selected zero-horizontal-momentum propagation velocity, fluid
    velocity field, particle paths, and higher-order ambiguity among velocity
    definitions;
11. separate deformation calculations for solitary, cnoidal, sinusoidal, and
    more complicated profiles;
12. recovery of the stationary width and the distinction between front
    steepening and flattening;
13. the higher-order fluid-motion and surface-series construction;
14. the authors' stationary-wave conclusion with an explicit distinction
    between their rapid-convergence claim and a modern analytic convergence
    theorem.

Each implication-valued deformation, stationary, cnoidal, kinematic,
nonstationary, or higher-order calculation is a sourced physical contract,
not a conclusion earned merely by naming its antecedent result. The route
result is the later step that applies the supplied contract to the certified
predecessor output.

The deformation and positive-stationary routes now also carry a paper-local
`LongWaveFormulaReadout`. It supplies real-valued surface elevation,
positive-pulse elevation, canal depth, leading velocity coefficient, frame
shift, gravity, density, capillary tension, dispersive coefficient, amplitude,
and width. `EquationsTwelveAndThirteenDeformationFormulaAt` and
`EquationSeventeenPositiveSolitaryProfileFormulaAt` are emitted by the
corresponding implication-valued calculations and exposed as separate
source-map outputs. A finite countermodel shows that named deformation and
profile outputs do not themselves supply these printed formulas.

Separate proof-free `CapillarySolitaryBranchReadout` values retain the exact
equation-(13) coefficient, profile function, positive amplitude magnitude,
and width in each physical depth regime. Lean proves that positive dispersion
is equivalent to lying above `sqrt(3 T/(rho g))`, negative dispersion is
equivalent to lying below it, and the two branches cannot describe the same
depth. `CapillaryPolarityReadout` identifies the common fluid density,
gravity, and surface tension while keeping the two depths distinct. The
original p. 430 water values `T = 72`, `g = 981`, and `rho = 0.998` imply
`0.469 < sqrt(3 T/(rho g)) < 0.470` cm, recovering the quoted approximately
`0.47` cm without mistaking it for an exact value. The negative profile and
critical-depth ordering are independent source-map outputs of the checked
stationary route. The actual paper witness also realizes the strengthened
source-specific shared controls without widening the neutral framework.

## Shared Framework Boundary

Zabusky-Kruskal 1965 supplies the independent second realization needed to
extract `Framework/SolitaryTravelingWave.lean`.

The Korteweg-de Vries adapter maps only:

- a valid nonlinear dispersive equation for the selected wave system;
- the stationary moving frame, its reduced ordinary differential equation,
  and the localized-background condition;
- the positive solitary profile with explicit selected amplitude and width,
  including nonzero contrast with the undisturbed background;
- separate positive amplitude-width and amplitude-speed calculations using
  the selected frame, background, and propagation speed;
- the interpretation as a shape-preserving solitary traveling wave.

The adapter must construct a named shared model directly from the selected
paper-local context, prove that all eleven selected indices and eleven relation
families are retained exactly, and construct the direct established result
from the paper-local setup and outputs. A separate source route must apply the
successive-approximation calculation to the physical setup, pass its derived
equation to the stationary calculation, and construct shared applicability
without consuming that endpoint.
That route must also realize the typed structural explanation of the
nontrivial, amplitude-indexed shape-preserving pulse. The constraint retains
the selected full and reduced equations and stationary construction; the
distinct phenomenon retains the localized pulse, nonzero contrast, width,
speed, and shape preservation. This projection must consume the deformation-
equation and positive stationary-branch results rather than a terminal label.

The raw source route additionally realizes
`DirectSourceSolitaryWaveDerivationalReductionAt` with the typed
long-wave-successive-approximation and stationary-profile derivation. The
common positive pulse does not identify this hydrodynamic route with
Zabusky-Kruskal's later selected-KdV isolated-pulse calculation.

The same raw inputs now realize the ordinary structural explanation directly,
before an established shared pulse or derivational-reduction wrapper is
available. The typed
`.longWaveSuccessiveApproximationAndStationaryProfile` source then
reconstructs that raw route and realizes
`DirectSourceStructuralSolitaryTravelingWaveExplanationAt`. Forgetting the
source token recovers the ordinary explanation, while the shared pulse alone
does not certify this 1895 hydrodynamic provenance.

The theory/model/world interpretation is grounded in the selected positive
solitary-wave setup assembled on journal pp. 422-430: the physical long-wave
setup, the fact that the deformation equation describes the wave system and is
nonlinear dispersive, the stationary moving frame, and approach to the
undisturbed background. It does not presuppose the stationary reduction,
solitary profile, parameter relations, shape-preserving conclusion, or
completed shared route.

The negative capillary branch, cnoidal waves, limiting periodic families,
fluid-particle motion, nonstationary deformation, and higher-order existence
scope remain paper-local. The 1895 value-level readout also remains
paper-local: Zabusky-Kruskal uses a later normalized KdV equation and a
different isolated-pulse parameterization, so the shared
`SolitaryTravelingWave` component does not collapse the two formula
systems.

## Printed-Formula Domain Audit

The long-wave countermodel retains positive canal depth, gravity, and density
with nonnegative surface tension while withholding the deformation,
dispersion, and solitary-profile formulas. No constant named-output predicate
replaces these distinctions.

The paper-local scope countermodels are also value-level. Their reduced
readout retains positive canal depth, long wavelength, small surface
amplitude, a deformation residual, localized height/tail/stationarity,
cnoidal modulus/period/closure, third-order stationary support, a
higher-order remainder sequence, and distinct selected/arbitrary profile
residuals. Lean checks that long-wave setup does not perform the deformation
calculation, a localized profile does not construct the periodic family,
finite-order support does not prove convergence, and one stationary profile
does not make arbitrary long waves stationary.

Twelve additional source and shared-framework boundaries separately show
that a positive pulse is not a negative one, negative dispersion does not
determine the profile or width, a negative label cannot erase surface
tension or move a deep canal below its threshold, and zero dispersion
supports neither branch. At the shared source layer, an erased critical
depth, altered depression threshold, incorrect canal depth, Boolean profile
label without an actual profile function, and wrong depression width each
destroy the corresponding physical witness.

## Acceptance Criteria

- Every source-map atom has proposition-valued semantics.
- Every named route has a checked semantic realization.
- Coverage recovers the selected setup, deformation equation, stationary
  family, cnoidal family, kinematics, deformation analysis, and higher-order
  scope through checked `ClaimsHold` maps; route certificates establish
  predecessor availability but do not replay physics atoms.
- The all-routes theorem reconstructs the complete paper graph from raw
  fluid/series assumptions and paper-local calculation or convergence-scope
  inputs rather than assuming completed route certificates.
- Hydrodynamic and elliptic-function calculations remain explicit theorem
  parameters.
- Source-map calculation contracts are independent hypotheses; result steps
  apply them to selected setup or certified predecessor outputs.
- Journal equations (12), (13), and (17) are value-level `Real__ formulas
  with the original 1895 coefficients, and their route atoms are recovered
  from checked setup/calculation premises.
- The p. 430 negative `-h sech^2` formula and exact critical-depth ordering
  are separate checked source-route atoms; the same material supports the two
  polarities only at different depths, and the original water threshold is
  bounded strictly between `0.469` and `0.470` cm.
- Stationary and nonstationary calculations remain separate.
- Positive and negative solitary branches remain distinct.
- The positive shared branch exposes nonzero pulse-background contrast, so a
  constant undisturbed profile cannot satisfy the solitary-wave route.
- The higher-order route retains its controlled-approximation and open
  analytic-convergence scope.
- The shared adapter proves exact model retention, direct output-led
  solitary-wave realization, raw source-route applicability, source-sensitive
  derivational reduction, ordinary and source-sensitive structural
  explanation, setup-bounded grounding, and exhaustive transfer of every
  shared claim.
- `kdv_1895_model_inputs_establish_theory_model_grounding` establishes the
  interpretation boundary from `PositiveSolitaryWaveSetup`, without consuming
  the reduction, profile, parameter relations, or solitary-wave conclusion.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the hydrodynamic expansions or integrations;
- replacing the original notation with a modern normalized PDE development;
- proving global existence, stability, or inverse-scattering integrability;
- treating the 1895 solitary wave as the later interacting "soliton";
- identifying a finite-order formal construction with a modern convergence
  theorem.
