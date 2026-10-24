# Feynman 1954 Formalization Target

## Primary Source

R. P. Feynman, *Atomic Theory of the Two-Fluid Model of Liquid Helium*,
Physical Review **94** (1954), 262-277.

The original APS article and searchable extracted text are archived under
`references/paradigm/condensed-matter/feynman-two-fluid-1954/`.
The complete article has sixteen journal pages. PDF SHA-256:
`ee297cb26561ccbc9dacb4aaa7be6caf6172435855471c1bd51a65f3cb4a02de`.

The decisive source anchor is Eq. (18) and the paragraph immediately
following it: Feynman calls the value an upper limit for each momentum, then
separately says he expects it to be a good estimate in a stated range.
The later deepening anchors are Eqs. (25)-(26) on p. 268 and Eqs. (39)-(43)
on pp. 270-271: they connect the selected excitation spectrum to
independent-boson thermodynamics and then to the nonliteral two-fluid
current.
The phase-flow anchor is Eqs. (29)-(31) on pp. 269-270: Feynman derives
`v=m^(-1) grad(s)`, observes local irrotationality, and explicitly states
that a multiply connected ring nevertheless admits permanent circulation in
integer multiples of the circulation quantum.

## Target

Parse the paper's distinct logical routes:

1. select homogeneous liquid helium and construct the density-mode trial
   state at nonzero momentum;
2. calculate the nonzero structure-factor norm weight, kinetic numerator,
   and their trial-energy quotient, retaining Eq. (18)'s value
   `E(k) = hbar^2 k^2 / (2 m S(k))`, then retain the result as an upper
   bound, not an exact spectrum;
3. relate small-momentum behavior to phonons and the structure-factor peak to
   the qualified roton interpretation;
4. construct localized packets and the dilute multiple-excitation picture;
5. retain Eq. (25)'s k T V log-integral and Eq. (26)'s Bose occupation, then
   derive low-temperature thermodynamic contributions under the dilute Bose
   approximation;
6. retain the phase-gradient, locally irrotational, nonzero permanent-ring
   circulation argument and Eqs. (39)-(43): moving-excitation energy,
   constrained and
   position-indexed local Bose distributions, the normal-density integral, and
   j = rho_n u + rho_s v_s, then derive the nonliteral two-fluid description;
7. diagnose failure of the simple state to conserve local current and retain
   the resulting backflow obligation;
8. keep the helium-three impurity effective-mass estimate as an independent
   route;
9. retain the paper's lambda-region, fermionic-transfer, and vortex
   limitations.

## Logical Cautions

- The density-mode energy is variational and need not equal the exact lowest
  excitation energy.
- Positive `S(k)` makes the quotient meaningful but does not turn its
  upper-bound inequality into exact equality.
- The single-state ansatz does not establish single-mode saturation.
- The dilute excitation gas is a controlled low-temperature approximation.
- The momentum integrals in Eqs. (25) and (42) remain explicit imported
  analytic inputs; Lean retains the printed algebra around them without
  claiming to evaluate them.
- A named thermodynamic or two-fluid output does not supply the printed
  occupation, energy-shift, normal-density, or current formulas.
- The two fluids are collective motions, not two literal molecular species.
- Local irrotationality does not imply zero circulation in a multiply
  connected region; the ring winding and phase-flow relation must be
  retained separately from vortexful-flow dynamics.
- Failure of the simple current pattern motivates backflow but does not
  complete the improved calculation.
- The expectation that the density-mode state is accurate near the
  structure-factor maximum is retained alongside, not in place of, the
  later factor-of-two gap discrepancy.
- The appendix's roughly six-atomic-mass impurity estimate is retained
  together with Feynman's statement that it disagrees with the experimental
  estimate near eight or nine atomic masses.
- The selected argument does not describe vortexful superfluid states.

## Printed Formula and Current Response

The scanned original p. 271 prints an occupation-squared weight in Eq. (42),
without an exponential numerator. This literal formula is preserved.
Differentiating the Bose distribution in Eqs. (40)-(41) at zero relative
velocity instead gives `beta p_i p_j n(1+n)`. The formalization distinguishes
source retention from validation of the printed coefficient as this response;
it does not silently amend the source or claim an author-approved erratum.

`BoseCurrentResponseReadout` defines occupations and the number current from
one actual momentum measure, energy function, three momentum components,
positive inverse temperature, and positive helium atom mass. The source uses
number-density/current normalization, including `1/m`; no unqualified transfer
to Landau's mass-current convention is made. The general calculation requires
integrability, positive energy almost everywhere, differentiation through the
same momentum integral, and full tensor isotropy, including off-diagonal zeros.
These analytic inputs are theorem hypotheses, not an assumed final density.

Lean derives the current response and the exact difference
`rho_response - rho_printed = beta/(3m(2pi)^3) integral p^2 n`.
A positive occupied momentum moment makes this difference strictly positive.
The established two-fluid result and its source atom retain the conditional
boundary even though the paper calculation contract still supplies only the
literal formula package and the paper-local physical interpretation.

An inhabited six-direction spectrum with energy `log 2`, unit momentum and
unit mass has occupation one. Its printed coefficient is `2/(2pi)^3`, whereas
its actual current derivative is `4/(2pi)^3`. Coupled source readouts prove
both that the literal Eqs. (39)-(43) can hold without the claimed derivative
and that retaining the Bose response and current split does not reproduce
literal Eq. (42). A separately constructed client doubles the momentum and
mass and checks coefficients `4/(2pi)^3` and `8/(2pi)^3` through the public API.
These finite excitation gases test the logical distinction; they are not
continuum liquid-helium constructions. No shared Bose-response framework is
extracted from a single paper.

## Shared Extraction

Together with Girvin-MacDonald-Platzman 1986, the fixed-momentum density-mode
route earns `Framework/MomentumResolvedVariationalBound.lean`.

The shared route retains neutral norm-weight, numerator, quotient, and
variational-comparison semantics. Helium, the identification of the norm
weight with its structure factor, the kinetic formula, phonon-roton
interpretation, thermodynamics, two-fluid semantics, impurity physics, and
backflow obligation remain paper-local.

Together with the original Kosterlitz-Thouless planar-spin calculation, the
moving-fluid route now independently earns
`Framework/PhaseWindingCirculation.lean`. The shared setup retains the
selected phase increment, integer winding, positive circulation quantum,
circulation, and local vorticity. Integer phase winding and the phase-flow
relation quantize circulation, while Feynman's nonzero ring sector proves
that locally irrotational flow can still carry permanent circulation. This
does not promote the paper's explicitly unmodeled vortexful states or their
dynamics into the shared layer.

The phase-winding adapter now also retains `PermanentRingPhaseSourceAt`
as raw source content: valid moving-fluid scope, many-body phase-gradient
background flow, irrotationality, positive quantum, the phase and circulation
equations, zero local vorticity, and nonzero ring winding. The
source-sensitive winding explanation is obtained from those inputs; the
broader two-fluid result is only proved to supply them, so the shared
endpoint is not reused as its own provenance.

The paper-local route now retains value maps for wave number, structure
factor, trial energy, numerator, reduced Planck constant, and helium mass.
Its quotient proposition records both numerator-over-`S(k)` and
`E(k) = hbar^2 k^2 / (2 m S(k))` on the positive physical domain. The
separate variational comparison is the inequality
`E_lowest(k) <= E_trial(k)`, and a finite strict-bound report blocks promotion
to equality.

The later thermodynamic and moving-fluid routes now retain separate
paper-local packages. ThermodynamicFormulaReadout keeps the positive
temperature/volume domain, Eq. (25)'s log-integral, and Eq. (26)'s Bose
occupation. MovingFluidFormulaReadout keeps Eqs. (39)-(43), including the
identification of the background velocity with the selected superfluid
velocity, a selected position and the distinct local `v_s(r)` used by
Eq. (41), one constrained occupation shared by Eqs. (40)-(41), the
normal-density integral, and the two-velocity current split.
These formulas are threaded through the corresponding established stages but
are not promoted into the shared variational framework from one paper.

The adapter assigns all eleven selected values in the Feynman context and
uses that context's unique `selectedModel`, thereby retaining all seventeen
relation families used by the fixed-momentum route. A candidate cannot alter
an index or relation and remain exactly selected. A checked
`momentum_resolved_variational_model_retains_paper_semantics` theorem
certifies that exact paper-local meaning, and the applicability proof consumes
the certificate before the shared upper-bound theorem is invoked. Exact
energy equality and single-mode saturation remain stronger paper-local
predicates and are not part of the selected shared model.

`variational_spectrum_exhibits_nonvacuous_shared_momentum_bound` derives the
direct seventeen-relation shared route from the terminal paper-local
`EstablishedVariationalSpectrum`. That result contains the ansatz and all
seven direct outputs of the Eqs. (6)-(19) calculation, but not the
implication-valued calculation contract itself. It preserves the following
paragraph's “good estimate” as an expectation rather than promoting the
upper bound to exact equality.

`feynman_source_inputs_realize_structural_sector_bound_explanation` executes
the source variational calculation on the selected ansatz and projects the
resulting applicable route to the mature structural-explanation interface
without accepting `EstablishedVariationalSpectrum` or a shared endpoint. The
constraint contains the selected Feynman trial, structure-factor norm,
kinetic numerator, quotient, sector minimum, and comparison; the explained
phenomenon is only the upper-bound relation. The theorem does not turn
Feynman's separate expectation of accuracy into a result. The older
`variational_spectrum_realizes_structural_sector_bound_explanation` remains a
terminal-result compatibility projection.

The source-sensitive adapter assigns the typed route
`unprojectedDensityModeStructureFactorQuotient` and defines its realization as
the conjunction of `ExcitedStateAnsatz` and
`FeynmanVariationalCalculation`. The theorem
`unprojected_density_mode_structure_factor_quotient_realizes_source_structural_sector_bound_explanation`
uses those raw inputs and the directly constructed applicable route. It does
not infer provenance from the ordinary explanation or established bound.

All seven calculation-dependent paper stages are output-led. Their
calculation contracts remain theorem premises and source-map claims, while
their `Established...` propositions contain only certified predecessors or
setups and named direct physical results. The shared adapter, grounded local
adapter, and exhaustive transfer theorem accept only the terminal established
variational spectrum and recursively recover its ansatz and calculated
outputs.

`vacuous_feynman_calculations_do_not_establish_the_physics` constructs a
source-shaped false-setup chain. Every one of the seven implication-valued
calculations is true there, but the variational spectrum, two-fluid result,
impurity result, and complete scoped result are all false.

`complete_result_retains_expectation_and_impurity_discrepancy` checks that the
source's expected accuracy near the structure-factor maximum and its explicit
impurity-mass disagreement both survive complete-route assembly.

`variational_model_inputs_establish_shared_grounding` separately constructs
grounding from the exact model certificate, the direct paper-local
ground-state/nonzero-momentum/density-mode setup, explicit theory use and
world representation, and conditional claim transfer. It consumes no trial
construction, norm, quotient, or variational comparison. The final grounded
and exhaustive-transfer theorems require both those semantic inputs and the
remaining independent Feynman route.

## Acceptance

- Every main route ends in a substantive Lean theorem.
- Eq. (18)'s structure-factor quotient and the p. 266 upper-bound direction
  remain value-level propositions, with a strict-bound countermodel.
- Eqs. (25)-(26) and (39)-(43) remain value-level paper-local propositions
  with explicit imported integral functionals and name-only countermodels.
- ThermodynamicCalculation, EstablishedLowTemperatureThermodynamics,
  MovingFluidCalculation, and EstablishedTwoFluidDescription retain their
  selected formula packages.
- Every source atom and route has compile-checked semantic coverage.
- Each implication-valued calculation enters the source map as an
  independent contract, and every nonempty-premise result step reconstructs
  its exact physical antecedents from checked `ClaimsHold` data.
- `all_routes_are_semantically_realizable` builds all nine routes from ten
  raw paper-local inputs; the exhaustive theorem is a direct alias rather
  than a wrapper around preassembled route certificates.
- No established paper stage stores an implication-valued calculation
  contract, and shared consumers accept the terminal established spectrum
  rather than separate ansatz or calculation arguments.
- Approximation, interpretation, and open scope remain explicit.
- The shared adapter transfers only the momentum-sector upper-bound route.
- The source structural adapter executes the ansatz and variational
  calculation directly, consumes no terminal endpoint, and adds no exactness,
  saturation, or accuracy.
- The typed source adapter distinguishes the unprojected helium
  structure-factor derivation from projected and backflow-refined clients
  sharing the same neutral upper-bound conclusion.
- Grounding is built from an inhabited selected setup and explicit semantic
  bridges without a trial-state, quotient, or variational-comparison premise,
  and is combined with the remaining technical route only in the final
  grounded result.
- The shared model's eleven indices and seventeen route relations are
  retained exactly and covered by both exact-model and direct nonvacuity
  mutation audits.
- The staged countermodel retains momentum and structure factor, the sector
  energy comparison, phonon slope and the factor-of-two roton-gap discrepancy,
  dilute and lambda-temperature regimes, normal/superfluid density split,
  packet-current divergence, impurity norm and mass comparison, and open
  scope count. All seven calculations hold vacuously while every direct
  stage is explicitly false; no truth-value table remains.
- The thermodynamic and moving-fluid formula countermodels satisfy their
  positive physical domains before refuting equations (25)-(26) and
  (39)-(43), respectively.
- The actual moving Bose current, full tensor response, and positive difference
  from literal Eq. (42) are derived under explicit analytic inputs; both
  physical countermodel boundaries and independent API reuse remain checked.
- Source, policy, build, formal-logic, and axiom audits pass.
