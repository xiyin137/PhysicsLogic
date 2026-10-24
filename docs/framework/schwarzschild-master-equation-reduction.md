# Schwarzschild Master-Equation Reduction

## Repeated primary-paper route

The shared component is earned independently by:

- Regge and Wheeler, *Stability of a Schwarzschild Singularity* (1957), odd
  parity;
- Zerilli, *Effective Potential for Even-Parity Regge-Wheeler Gravitational
  Perturbation Equations* (1970), even parity.

Both routes select a linear Schwarzschild perturbation in canonical gauge,
obtain paper-local coupled radial equations, calculate a master-variable
transformation and tortoise coordinate, and derive a homogeneous
Schrodinger-type equation with an effective potential.

Vishveshwara, *Stability of the Schwarzschild Metric* (1970), is a third
downstream consumer rather than independent extraction evidence. On
pp. 2874-2875 it explicitly defines the odd variable `Q`, the tortoise
coordinate, the Regge-Wheeler potential, and the homogeneous wave equation,
then performs a separate Kruskal boundary calculation. Its adapter is derived
from the pre-boundary odd setup, so the shared reduction cannot inherit the
later stability conclusion. The paper's even radial route is not adapted:
it cites a different second-order equation and does not present the same
Schrodinger-form master reduction.

## Exact shared model

`SchwarzschildMasterEquationModel` retains the system, background metric,
perturbation, parity, angular mode, gauge, coupled equations, master variable,
tortoise coordinate, effective potential, master equation, frequency, and
regime. The context owns exactly one value of every retained index and
constructs a unique `selectedModel`; `SelectedMasterEquationSemanticsAt` is
equality with that model. Thus a candidate cannot satisfy exact semantics by
reconstructing itself from its own indices.

## Logical route

The component keeps setup, coupled-equation calculation, master
transformation, effective-potential calculation, and scope assessment as
separate propositions. The established result exposes the calculated
transformation, coordinate, potential, and master equation while retaining
homogeneous linear scope and the fact that reduction alone supplies no
stability conclusion. It now also projects to
`NonvacuousSchwarzschildMasterEquationReductionAt`, which requires the actual
linear setup and all seven calculated or scoped outputs at one model. It
stores no implication-valued calculation or assessment contract; a checked
theorem reconstructs those route obligations from the direct outputs. The exhaustive shared
claim family therefore has eighteen cases, including this direct endpoint.

The exact result also projects to `Paradigm/ReductionAndEmergence.lean` through
three typed descriptions. `SchwarzschildPerturbationMicrodescription` retains
the background, perturbation, parity and angular sector, gauge, coupled radial
equations, and regime. `SchwarzschildMasterMacrodescription` retains the master
variable and tortoise coordinate. `SchwarzschildReducedWaveBehavior` retains
the effective potential, homogeneous master equation, and frequency. The
direct derivational result requires one actual selected realization, actual
coupled-equation and transformation outputs, actual master-equation
exhibition, homogeneous linear scope, and the explicit fact that stability is
not supplied.

`applicable_route_realizes_schwarzschild_master_derivational_reduction`
constructs this result directly by applying the coupled-equation,
master-transformation, effective-potential, and scope calculations. It does
not consume an established or nonvacuous master-equation endpoint.

`SchwarzschildMasterDerivationSourceDescription` supplies a second,
source-sensitive projection. It stores the exact model and one typed
paper-local derivation token without storing a proof or output. Source support
requires the token's derivation relation together with the coupled equations,
master transformation, tortoise coordinate, and effective potential. Macro
exhibition still requires only the homogeneous master equation and its linear
scope. Thus equal reduced equations do not imply equal derivations. The source
reduction exposes its derivation relation and conservatively entails the
ordinary master-equation reduction while preserving the explicit withheld-
stability assessment.

The same raw route now has a structural-explanation projection. A proof-free
`SchwarzschildMasterReductionConstraint` retains the selected background,
perturbation sector, gauge, coupled equations, master variable, coordinate,
potential, equation, frequency, and regime. The separately typed
`ScopedHomogeneousMasterEquationPhenomenon` retains only the situated
homogeneous master equation and its explicit no-stability scope. The ordinary
explanation requires the raw coupled-equation, transformation, potential, and
scope calculations to necessitate that phenomenon; it is not reconstructed
from a completed shared endpoint. The source-sensitive version adds
`SchwarzschildMasterExplanationSourceConstraint`, whose proposition-valued
relation requires a typed paper derivation before the same ordinary route can
be used. Forgetting source provenance entails the ordinary explanation, but
not conversely.

This is derivational reduction of a linear equation system, not emergence.
It establishes neither multiple realization nor autonomy, and it does not
promote the homogeneous master equation to a boundary-value stability result,
a sourced-radiation solution, or a nonlinear theorem.

Each paper retains an output-led compatibility adapter and a source-input
adapter. The Regge-Wheeler source adapter consumes established parity
decomposition, odd-master validity, and the odd calculation itself; it
projects the radial system, master variable, tortoise coordinate, potential,
equation, and homogeneous scope while leaving boundary behavior paper-local.
The Zerilli source adapter applies the corrected-equation, transformation,
master-equation, and application-scope calculations in order. It projects the
coupled system, transformed variable, tortoise coordinate, potential,
homogeneous equation, and no-stability output while leaving correction
details, transformation multiplicity, radiation expectation, and nonlinear
scope paper-local.

The source-sensitive Regge-Wheeler theorem discharges
`ReggeWheelerOddMasterDerivationObtains` at the
`tensorHarmonicCanonicalGaugeOddRadialMasterPotential` token. The Zerilli
theorem instead discharges `ZerilliEvenMasterDerivationObtains` at the
`correctedCoupledSystemNonuniqueTransformAndPotential` token. Both theorems
start from raw paper inputs and the applicable route; policy forbids ordinary,
established, and nonvacuous reduction shortcuts.

Those same source-ordered inputs now also earn ordinary and source-sensitive
structural explanations of the scoped homogeneous master equation. The
Regge-Wheeler adapter reconstructs the odd raw route from the typed harmonic,
canonical-gauge, radial-master, and potential derivation. The Zerilli adapter
reconstructs the corrected coupled-system, nonunique-transformation, and
potential route from its distinct typed source. Neither adapter consumes a
completed paper result, an established shared reduction, or an already-given
ordinary explanation.

## Semantic boundary

The odd and even routes are not identified. Their distinction is retained by
the selected parity, coupled equations, master variable, potential, master
equation, and regime, rather than by an additional enum. A finite theorem
changes those retained values and directly falsifies the corresponding
selection or calculation predicates, so they do semantic work beyond exact
structure equality.

The component does not contain the client papers' equations, transformations,
boundary conditions, radiation sources, stability argument, completeness
claim, or nonlinear extension. Theory use and world representation remain
independent grounding inputs. Countermodels separate coupled equations from a
master transformation and an effective potential from stability. The latter is
now route-native: a completed master reduction retains the calculated
potential, derived homogeneous equation, linear scope, and
`stabilityConclusionNotSuppliedAt` at one selected model while an
equation-, metric-, system-, and regime-indexed boundary-stability judgment
remains false. Mutation audits observe every selected index and relation
family: each of the thirteen index mutations and thirteen relation-family
mutations fails exact semantics.
Regge-Wheeler's adapter now grounds the same scope claim in its actual derived
odd master equation and the typed distinction between the master-reduction
and boundary-stability stages. Its paper-local finite countermodel realizes
the printed `ell = 2` master equation with nonzero `Q` while both boundary
branches remain unresolved, so the adapter no longer depends on name-only
countermodel propositions.
Zerilli's corresponding local countermodel realizes the printed even
potential and homogeneous equation for a nonzero `ell = 2` master variable
while both boundary branches remain unresolved. The three formula-retention
countermodels are also substantive. Regge-Wheeler keeps a positive-mass
exterior, the two Schwarzschild lapse factors, the tortoise derivative, and
the nonzero `Q = (1 - 2m/r) h_1/r` reconstruction while violating the
printed effective-wave-number relation. Zerilli keeps a positive exterior,
positive angular parameter, and a nonzero homogeneous even master mode while
assigning the wrong effective potential. Vishveshwara keeps a positive
exterior and growth rate, imaginary frequency, tortoise coordinate,
Regge-Wheeler potential, and both metric-amplitude reconstructions while its
growing-mode radial equation fails. These witnesses show that partial
master-equation data do not reconstruct the complete printed formula bundle;
none is a name-only proposition.
Zerilli's other local witnesses now preserve the earlier and later logical
boundaries as values: two vanishing corrected radial residuals do not force a
vanishing algebraic-identity residual; two vanishing coupled-system residuals
do not force a nonsingular transformation and vanishing master residual; and
a vanishing homogeneous residual cannot solve a selected nonzero radiation
source. Technical completion versus theory/world grounding delegates to the
shared master-equation countermodels in both directions.
The route-shaped finite audit now separately proves that each of those
twenty-six mutations falsifies the direct nonvacuous reduction endpoint
itself. A false-setup countermodel keeps every implication-valued calculation
and scope assessment true while the direct endpoint remains false.

Two additional countermodels protect the derivational reading. A valid linear
setup with coupled equations but no calculated master transformation fails
micro support. A completed transformation and effective-potential reduction
without the derived master equation fails macro exhibition. Neither can
satisfy the direct derivational endpoint. A completed route with an
everywhere-false paper-derivation relation still realizes the ordinary direct
reduction but cannot realize the source-sensitive endpoint.

The structural reading has its own two missing-direction tests. A model can
exhibit the scoped homogeneous master-equation phenomenon while lacking the
master transformation, so occurrence does not reconstruct explanation. A
completed raw route can realize the ordinary structural explanation while an
everywhere-false source relation blocks the source-sensitive explanation.

Regge-Wheeler and Zerilli each project their source-local odd/even reductions
to both direct endpoints and to both structural-explanation modes. The
source-input theorems do so before a completed paper-local master result or
shared endpoint is assumed; the older completed-result theorems remain
inspectable compatibility views. Vishveshwara projects only the pre-boundary
odd reduction it explicitly uses; its current master-equation adapter is
output-led and therefore does not earn the raw-route structural explanation.
Its typed adopted-source relation nevertheless retains the earlier tensor
modes, corrected radial equations, the literal printed odd equations, and the
need for a separate boundary argument. The downstream stability composition
marks that source as adopted and formally excludes an independent
master-equation derivation; it never upgrades the adapter to the framework's
raw-route structural explanation. Its later Kruskal boundary calculation
still belongs to the separate linear-mode-stability component. Nonvacuity or
explanation is therefore not inferred from the names `odd`, `even`, `Q`, or
`r*`.
