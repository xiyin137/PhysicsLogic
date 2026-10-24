# Choptuik 1993 Target

## Primary Source

Matthew W. Choptuik, *Universality and Scaling in Gravitational Collapse of a
Massless Scalar Field*, Physical Review Letters 70 (1993), 9-12.

The archived original article is:

- `references/paradigm/spacetime/choptuik-1993/choptuik-1993.pdf`

No author TeX source is known. The archived scan preserves the original
journal pagination.

## Formal Scope

`PhysicsLogic/Papers/Choptuik1993.lean` captures:

1. the spherical massless Einstein-scalar setup and its scale-free regime;
2. the adaptive numerical run and qualified numerical-reliability claim;
3. a one-parameter family with a numerically located threshold separating
   dispersal from black-hole formation;
4. the physical apparent-horizon criterion `2 M_BH = r_BH`, its correctly
   normalized mass `M_BH = r_BH / 2`, the distinct p. 10 printed value
   `2 r_BH` classified as a source discrepancy, the p. 11 equation-(12)
   approximate fit `c_f |p - p*|^gamma` with an explicit nonnegative
   residual tolerance, and the Table II fitted interval
   `0.366 <= gamma <= 0.380`;
5. the paper's mass-scaling law as a numerically supported conjecture rather
   than a mathematically established law;
6. an actual mass-curve limit derived from a positive numerical exponent and
   a separately assumed common relative-error bound on a positive neighborhood;
7. rescaled-profile evidence for discrete echoing;
8. profile and exponent comparisons across explicitly distinct initial-data
   families;
9. the difference between agreement for the selected families and universal
   agreement over every family in the near-critical regime;
10. the paper's conjectural rather than mathematically established status for
   echoing and universality;
11. a separate near-threshold physical-family realization yielding arbitrarily
    small positive masses in the selected family, and the original joint use
    of mass scaling and echoing in the qualified generic-onset interpretation;
12. exact realization and theory/model/world grounding of the narrow shared
    critical-collapse scaling route.

## Shared Framework

Choptuik 1993 and Evans-Coleman 1994 independently earn
`Framework/CriticalCollapseScaling`.

The route component contains a selected family, threshold, one
subcritical and one supercritical parameter and evolution, a fitted
black-hole mass, exponent, regime, exact threshold/outcome/mass calculations,
and an explicit vanishing-mass bridge. Both primary papers now realize this abstract
bridge through the shared `CriticalThresholdMassCurve` deduction; the paper-local
`VanishingMassBridge` supplies relative-error control and physical continuation,
not the final limit. Scalar fields, radiation fluids,
continuous or discrete self-similarity, numerical algorithms, naked
singularities, the general mass-scaling conjecture, and claims of universal
critical solutions remain paper-local.

`CriticalCollapseMassFamily` also shares the explicit physical realization
and the result `NonvacuousThresholdMassScalingAt`: actual zero limit,
arbitrarily small positive black-hole masses, and no positive mass floor.
Choptuik's qualified conclusion consumes that result. The coefficient is a
symbolic family value; the extraction imposes neither a universal exponent
nor Evans-Coleman's continuous self-similarity on the scalar-field system.

Choptuik's selected horizon radius, family coefficient, approximate-fit
tolerance, and Table II interval also remain paper-local. They are retained
by `SelectedMassScalingFormulaPackageAt` inside the mass calculation,
qualified scaling result, and complete paper conclusion rather than being
promoted into the shared framework from one paper.

Its established result is output-led: it retains exact selected semantics,
the actual threshold setup, and the six realized physical outputs. The
threshold-outcome calculation, mass-fit calculation, and limiting bridge are
reconstructed only for route-valued claims. Typed
countermodels preserve the distinctions between threshold outcomes, mass
scaling, and the physical limit; show that completed outputs do not recover a
missing setup; and separate technical completion from theory/model/world
grounding in both directions. It also projects to the direct
`NonvacuousCriticalCollapseScalingAt` proposition, so the paper-local route
retains an actual threshold setup and all completed outputs at one selected
model rather than only implication-valued calculations. A route-shaped finite
witness and direct mutation audits make all nine selected indices and twelve
relation families matter to that proposition. Theory/model/world grounding
requires the paper's threshold setup but none of the three calculations,
route applicability, or terminal result.

The source-sensitive projection uses the distinct
`adaptiveScalarThresholdSearchAndMassFit` token. Its realization requires the
paper's raw threshold setup, outcome calculation, mass calculation, and limit
bridge, so the shared explanation is earned without consuming the terminal
shared result. A false-derivation countermodel retains all shared outputs and
the complete technical route but has no source-sensitive explanation.

At the paper-route boundary, the numerical calculations, the separate
mass-scaling conjecture assessment, and the interpretation bridges are
premise-free source contracts. Result steps reconstruct their conclusions
from checked `ClaimsHold` premise maps rather than from ambient context or
pre-certified route outputs. In particular, the complete assessment names
the threshold setup, mass calculation, and universality setup it actually
uses, while the whole routed graph is rebuilt from ten raw paper-local
hypotheses.

## Continuum Extrapolation And Physical Realization

`ThresholdMassCurve` contains a real mass function of the positive parameter
gap, one family coefficient, and one exponent. Its `ControlledRelativeFit`
means that there are a radius `r > 0` and a common finite factor `K >= 0` such
that `|m(g) - C |g|^gamma| <= K |C |g|^gamma|` for all `0 < g < r`.
Positive `gamma` derives the actual limit `m(g) -> 0`. This sufficient
quantitative extrapolation is reconstructed, not a bound printed or certified
by the original finite least-squares study. It allows a bounded relative
correction and does not assert an exact analytic power law.

The selected curve evaluates the same family at `p* + g`; its coefficient
and exponent are those of the numerical readout. The selected observed mass
must agree with that curve. `positiveExponent` is the inequality on the
actual numerical exponent, and `vanishingMassAtThreshold` is the actual
one-sided `Tendsto`, not a freely assigned `Prop` field.

`NearThresholdBlackHoleFamily` independently requires physical parameters,
evolutions, positive black-hole masses, and `r_H = 2 M` horizons at every
sufficiently small gap. It supplies neither a limit nor arbitrarily small
mass as a finished conclusion. The curve limit and that realization derive
`ArbitrarilySmallBlackHoles`, which is retained by `QualifiedCriticalScaling`
and `PaperConclusions`. This is a selected-family conditional conclusion,
not an Einstein-scalar existence proof or a theorem of all-family genericity.

The original p. 11 paragraph explicitly uses equations (12) and (11) together
to suggest infinitesimal onset. The onset route now consumes both the
threshold-scaling and echoing certificates. By contrast, the finite formula
package depends only on the threshold setup and numerical mass calculation;
it does not acquire the continuum extrapolation as an artificial dependency.

The fidelity matrix has thirteen inhabited boundaries. Six new ones test:

- exact fits on a nonempty finite positive sample, even with continuity and
  positive supercritical masses, versus a zero threshold limit;
- a fixed positive absolute tolerance valid at every positive gap versus
  asymptotically vanishing error;
- zero exponent versus the positive exponent required by the deduction;
- a coefficient depending on the gap versus one common family coefficient;
- arbitrarily small fixed threshold-location error versus the limit at the
  exact physical threshold;
- a zero curve versus actual positive-mass objects.

The first witness works for any finite set `S` of positive gaps:
`m_S(g) = |g|^(37/100) + product_{s in S} ((g-s)/s)^2`.
It is continuous, positive for `g > 0`, fits each sampled mass exactly, and
approaches one at the threshold. The instantiated sample has two distinct
positive gaps. These are mass-readout countermodels, not solutions of the
Einstein-scalar equations or reconstructions of the historical simulation.

The independent client uses `m(g)=3 |g|^(2/5) (1+g/(2+|g|))`, with a common
relative factor one and radius two. Its eleven source theorems actually use
four public APIs to obtain the limit, exclude a positive floor, obtain small
positive masses, and normalize its own horizon readout. At `p*=7`, `p=8`,
its mass is four, horizon radius eight, fitted mass three, and residual one.
The client imports no production diagnostic witness. It is not a new
framework, a new simulation, or a validation of the source's fitted exponent.

The separate `PhysicsLogicConsumer.CriticalCollapse` module imports only the
shared framework. It constructs a different nonexact curve with coefficient
two, exponent one half, threshold five, and algebraic Schwarzschild
mass/horizon readouts. Twelve source theorems and five audited API uses test
the common deduction without importing either primary paper. Its exterior
data are not a construction of Einstein-matter Cauchy evolutions.

## Value-Level Numerical And Interpretation Countermodels

The original scan prints `M_BH = 2 r_BH` immediately after the horizon
condition `2m/r = 1`. `ApparentHorizonThresholdAt` records the physical
equation `2 M_BH = r_BH`; `PrintedHorizonMassFormulaAt` assigns `2 r_BH`
only to a separate `printedHorizonMassValue`, and
`PrintedHorizonMassDiscrepancyAt` states that this printed value is not the
physical black-hole mass. The certified `SourceFormulaAt` requires the
physical threshold and explicitly classified discrepancy, never the false
identification represented by `HorizonMassFormulaAt`. Lean proves the
physical mass equals `r_BH / 2`, and an inhabited positive-radius witness
satisfies the complete source formula while refuting the printed
normalization as a claim about physical mass.

`ReducedScalarCriticalEvidenceReadout` retains the measured echo period,
selected positive scale, profile residual and tolerance, selected and
comparison families, family-indexed fitted exponents and fit residuals,
apparent-horizon radius, black-hole mass, threshold-mass function, and
outgoing-visibility residual. Its `86 / 25` echo period is the paper's
approximately `3.44`; agreement at scale `1` does not make the profile
residual vanish at scale `2`.

The evidence readout uses horizon radius `2`, physical black-hole mass `1`,
and separate printed value `4`. The physical threshold and source's printed
expression are both retained without identifying their incompatible values;
the erroneous expression is never reused as a physical hypothesis.

The selected exponent `37 / 100` belongs to the source's Table II interval
`183 / 500 <= gamma <= 19 / 50`. The alternative family exponent `1 / 2`
is a Lean counterexample to inferring cross-family universality from one
fitted family, not a claim that Choptuik observed such an exponent. A zero
fit residual for the selected family likewise does not prove the mass law
for every family.

Vanishing threshold mass is the actual one-sided topological proposition
`Filter.Tendsto thresholdMassAtGap (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)`.
Its checked witness has a positive-gap mass tending to zero but a nonzero
outgoing-visibility residual, so it does not establish a naked singularity.
The readout stores numerical and functional physical data, not
proof-carrying fields or an enum-to-`Prop` evidence table.

## Logical Cautions

- numerical agreement is evidence, not a mathematical theorem of the field
  equations;
- one initial-data family does not establish cross-family universality;
- agreement among the selected families does not establish agreement for
  every near-critical initial-data family without a generalization bridge;
- a numerical power-law fit supports but does not mathematically establish the
  mass-scaling law;
- the source's approximate equality is a tolerance-bounded residual, not an
  exact scalar equality;
- the source's printed horizon-mass formula is not the preceding physical
  apparent-horizon threshold at positive radius;
- a fitted exponent near 0.37 is not an exact exponent calculation;
- a supercritical fit domain, physical horizon normalization, classified
  printed discrepancy, and Table II exponent interval still do not supply
  equation (12) for the selected mass;
- the vanishing-mass limit does not by itself prove a naked singularity;
- discrete echoing and universal behavior retain the author's conjectural
  qualifiers.
- Two numerically agreeing candidate families do not establish autonomous
  emergence when the macro-level universality predicate means mathematical
  establishment rather than evidential support.

## Acceptance Criteria

- every main route terminates in a checked Lean theorem;
- every source-map atom has exact paper-local semantics;
- every source-map route has a semantic realization theorem;
- threshold, fit, and profile calculations remain explicit hypotheses;
- the mass-scaling conjecture assessment is an explicit paper-local atom and
  source contract rather than a hidden Lean parameter;
- source-map routes retain their exact predecessor graph, and the exhaustive
  semantic theorem constructs that graph from raw hypotheses;
- `mass_scaling_fit_retains_conjectural_status` derives supported-but-not-proved
  mass scaling from the fit and its explicit assessment bridge;
- `threshold_fit_and_status_establish_qualified_critical_scaling` makes the
  paper-level scaling conclusion retain both the shared selected fit and its
  conjectural status;
- `MassScalingFormulaReadout` retains separate physical and printed mass
  values, the physical threshold `2 M_BH = r_BH`, the classified printed
  discrepancy, equation (12), and the Table II exponent interval;
- `MassScalingCalculation`, `QualifiedCriticalScaling`, and
  `PaperConclusions` retain the selected formula package rather than only a
  named fit predicate;
- checked positivity/range theorems and a finite countermodel retain the
  supercritical domain, horizon relation, and Table II interval while
  separating them from the equation-(12) mass fit;
- conjectural and interpretive claims cannot be reconstructed from weaker
  setup propositions;
- the reduction/emergence adapter proves selected cross-family agreement and
  retains the separate support and non-establishment propositions;
- the ontology-position adapter proves multiple candidate realization and
  conjectural support together with the negation of established autonomous
  emergence;
- the three calculation stages remain separately reconstructible from the shared
  established result;
- the paper-local threshold route derives the direct nonvacuous shared
  critical-collapse proposition;
- typed countermodels block output-to-setup reconstruction, grounding without
  setup, and both directions of technical-result/physical-grounding inference;
- the shared model retains all selected indices and relations exactly;
- all nine indices and twelve relation families are directly
  mutation-sensitive for the nonvacuous route;
- the grounded adapter transfers every shared claim to the selected theory
  and represented world;
- the adaptive scalar-field token is realized directly from the four raw
  shared-route premises and remains distinct from the Evans-Coleman token;
- all source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the Einstein-scalar equations or numerical convergence;
- deriving the fitted exponent analytically;
- proving universality, exact echoing, or cosmic-censorship violation;
- turning all critical phenomena into one generic phase-transition library.
