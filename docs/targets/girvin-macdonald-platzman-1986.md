# Girvin-MacDonald-Platzman 1986 Formalization Target

## Primary Source

S. M. Girvin, A. H. MacDonald, and P. M. Platzman, *Magneto-roton theory of
collective excitations in the fractional quantum Hall effect*, Physical
Review B **33** (1986), 2481-2494.

The original APS article and searchable extracted text are archived under
`references/paradigm/condensed-matter/girvin-macdonald-platzman-1986/`.
The complete article has fourteen journal pages. PDF SHA-256:
`43af9b86ec3bd648c26913a16685a1dccf4574bc062320cc55cdbfc31c6e4a12`.

The decisive source anchors are the rigorous fixed-wave-vector upper-bound
statement following Eq. (2.13), the projected trial construction in Eq.
(3.5), and the projected quotient in Eq. (4.19). Exact saturation is an
additional condition, not part of that variational inference.

## Target

Parse the paper's distinct logical routes:

1. select the fractionally filled lowest-Landau-level liquid and diagnose why
   the unprojected density state targets the cyclotron sector;
2. construct the projected density mode and retain the projected-density
   algebra as an explicit calculation;
3. calculate the projected norm, oscillator strength, energy ratio, and
   fixed-momentum variational upper bound;
4. distinguish the necessary quartic structure-factor condition from its
   single-mode sufficient use, without claiming a general exact gap proof;
5. use Laughlin, plasma-sum-rule, Monte Carlo, and modified-HNC inputs to
   calculate the qualified magneto-roton dispersion;
6. retain automatic lowest-Landau-level current continuity and the qualified
   crystallization-precursor interpretation;
7. separate the exact large-wave-vector first moment from the approximate
   quasiparticle-exciton crossover;
8. keep finite-thickness corrections, unresolved disorder physics, and
   static-response predictions as separate downstream routes.

Every dependent route must recover its predecessor result and local
conditional calculation from the exact checked `ClaimsHold` premise map.
Route certificates establish only transitive availability; they may not be
mined for physical witnesses, and a predecessor conclusion may not be passed
again as an unrelated theorem parameter.

## Logical Cautions

- The projected single-mode energy is a rigorous upper bound, not generally
  an exact excitation energy.
- Quartic small-momentum structure factor is not by itself a general proof of
  an exact gap; a lower density-dark excitation can evade the visible
  response while becoming arbitrarily soft.
- The reported 98% is an oscillator-strength fraction, not an ordinary
  spectral-weight fraction and not exact single-mode saturation.
- Equation (4.18) subtracts the Gaussian cyclotron contribution; ordinary and
  projected structure factors are not interchangeable, and a filled Landau
  level has no positive intra-level density response.
- Numerical structure factors and finite-system comparisons have a stated
  accuracy regime.
- A roton minimum does not prove the location or order of crystallization.
- Large-wave-vector crossover and Wigner-glass preemption remain qualified.
- The paper defers an ac-conductivity calculation.

## Shared Extraction

Together with Feynman 1954, the projected density-mode route earns
`Framework/MomentumResolvedVariationalBound.lean`.

The shared route retains neutral norm-weight, numerator, quotient, and
variational-comparison semantics. Landau-level projection, the
identification of the numerator with projected oscillator strength, the
projected-density algebra, Hall-fluid semantics, magneto-roton structure,
gap qualification, response, disorder, and crystallization interpretation
remain paper-local.

The paper-local projected route now retains the literal p. 2485 formulas
that make that route substantive. `PrintedEquationFourThirteenProjectedDensityAlgebra`
quantifies over admissible momenta at magnetic length one and states the
closed commutator
`[rho_bar(k), rho_bar(q)] = (exp(k* q / 2) - exp(k q* / 2)) rho_bar(k+q)`
using explicit imported momentum, commutator, projected-density, and complex
scalar-action operations. `PrintedEquationFourNineteenProjectedEnergyRatio`
states the selected positive-structure-factor quotient
`Delta(k) = f_bar(k) / s_bar(k)`.

The source shadow now also evaluates actual complex two-by-two density
matrices at perpendicular momenta. The printed exponential coefficient is
exactly `2i`, the matrix commutator is nonzero, reversing its order flips the
result, and collinear momenta have zero coefficient. Equation (4.18) is
evaluated at `|q|^2 = 2 log 2`: the ordinary structure factor `3/4` loses a
Gaussian cyclotron contribution `1/2`, leaving the positive projected
structure factor `1/4`. A filled-level countermodel satisfies the same
subtraction formula while leaving zero projected response.

Equations (2.14)-(2.16) are represented by an actual three-state nonnegative
spectral measure. Its zeroth moment is `1/4`, its first oscillator-strength
moment is `1/2`, and the quotient is `2`. The lower state at energy `1` has
zero density weight; two visible states share the oscillator strength in the
ratio `98:2`. Lean proves the general weighted-average upper bound and the
sufficient saturation-to-exactness implication. Separate countermodels show
that 98% strength is not saturation, that equal visible-mode energies can
give an exact selected-mode value without saturation, and that spectral
weight is not oscillator strength when mode energies differ.

Most importantly, a momentum-indexed family has projected structure factor
`q^4/4`, projected oscillator strength `q^4/2`, and constant visible first
moment `2`, while its density-dark lowest excitation has energy `q`. For every
positive proposed gap, Lean constructs a positive momentum with a lower
excitation below that gap. This independently inhabits the original paper's
distinction between an SMA gap and an actual many-body gap. Infinite-
dimensional Landau projection and the full many-body spectral calculation
remain explicit physics inputs rather than claimed Lean derivations.

The adapter assigns all eleven selected values in the GMP context and uses
that context's unique `selectedModel`, retaining all seventeen relation
families used by the projected fixed-momentum route. A candidate cannot alter
an index or relation and remain exactly selected. A checked
`momentum_resolved_variational_model_retains_paper_semantics` theorem
certifies exact paper-local meaning, and the applicability proof consumes
that certificate before the shared upper-bound theorem is invoked. Exact
energy equality and single-mode saturation remain stronger paper-local
predicates and are not part of the selected shared model.

`projected_sma_exhibits_nonvacuous_shared_momentum_bound` derives the direct
seventeen-relation route from the terminal
`EstablishedProjectedVariationalBound`. The terminal result recursively
contains the Hall setup, direct unprojected-state diagnosis, projected trial
and algebra outputs, and the projected norm, double-commutator numerator,
quotient, sector minimum, and upper bound. It contains none of the three
implication-valued calculation contracts. Eqs. (3.5) and (4.19) therefore
support the inhabited variational route without supplying exact SMA
saturation.

`gmp_source_inputs_realize_structural_sector_bound_explanation` executes the
unprojected diagnosis, projected construction, and projected energy
calculation in source order, then projects the applicable route to the mature
structural-explanation interface without accepting the terminal projected
bound or a shared endpoint. Its
constraint retains the projected density-mode trial, projected structure
factor, double-commutator numerator, quotient, sector minimum, and comparison.
The explained phenomenon is the rigorous upper-bound relation, not an exact
magneto-roton eigenvalue or a generally accurate single-mode spectrum. The
older `projected_sma_realizes_structural_sector_bound_explanation` remains a
terminal-result compatibility projection.

The source-sensitive adapter assigns the distinct typed route
`lowestLandauLevelProjectedDensityModeOscillatorStrength`. Its realization
requires the fractional-Hall setup, the diagnosis that the unprojected state
targets the wrong low-energy sector, the lowest-Landau-level projection, and
the projected oscillator-strength/structure-factor calculation. The source
theorem therefore cannot be identified with Feynman's unprojected helium
route merely because both yield a momentum-sector upper bound.

All nine implication-valued calculation contracts remain independent source
inputs. The source map exposes separate established claims for the
unprojected diagnosis and projected trial construction before the projected
energy result. The six later gap, dispersion, interpretation,
large-wave-vector, experimental, and response stages likewise apply their
source contracts to exact predecessor claims and store named direct results
rather than calculation contracts.

`vacuous_gmp_calculations_do_not_establish_the_physics` constructs a
source-shaped false-setup chain in which all nine implication-valued
calculations hold but the projected variational bound, magneto-roton
dispersion, experimental and response results, and complete scoped result are
false.

Two reduced value models separately show that a named closed projected-density
algebra does not supply equation (4.13), and a named projected-energy ratio
does not supply equation (4.19). The independent fidelity certificate now
contains twenty inhabited physical boundaries, including actual noncommuting
matrices, cyclotron subtraction, positive spectral measures, nonzero trial
denominators, dark excitations, spectral fractions, and the quartic gapless
counterexample.

`variational_model_inputs_establish_shared_grounding` separately constructs
grounding from the exact model certificate, an inhabited setup selecting the
ground state, nonzero momentum, and projected density mode, explicit theory
use and world representation, and conditional claim transfer. It consumes no
projected-state construction, norm, quotient, or energy comparison. The final
grounded and exhaustive-transfer theorems require both those semantic inputs
and the remaining independent projected-SMA route.

## Acceptance

- Every main route ends in a substantive Lean theorem.
- Every source atom and route has compile-checked semantic coverage.
- No established stage stores a calculation contract, and the shared,
  grounded, and exhaustive-transfer adapters accept only the terminal
  established projected bound.
- Every nonempty-premise step reconstructs its conclusion from the exact
  checked premise map, while all nine implication-valued source contracts are
  introduced premise-free.
- Equations (4.13) and (4.19) are retained as value-level propositions and
  consumed by the projected-construction and variational-bound results; names
  for the algebra or quotient cannot replace either formula.
- Every route uses the computed transitive dependency list and exposes only
  its terminal established output.
- `all_routes_are_semantically_realizable` constructs the checked route-id
  list from raw paper inputs; `route_semantic_realization_is_exhaustive` is
  only its compatibility alias.
- Controlled numerics, interpretation, assumptions, and open obligations are
  represented separately.
- The shared adapter transfers only the fixed-momentum variational bound.
- The source structural adapter executes all three source calculations,
  consumes no terminal endpoint, and does not add exact spectral
  identification, saturation, or accuracy.
- Grounding is built from the selected projected-mode setup and explicit
  semantic bridges without a projected trial or variational-comparison
  premise, and is combined with the remaining technical route only in the
  final grounded result.
- The shared model's eleven indices and seventeen route relations are
  retained exactly and covered by both exact-model and direct nonvacuity
  mutation audits.
- The staged countermodel retains fractional filling, magnetic length and
  momentum, cyclotron versus intra-Landau energy, projected structure factor,
  oscillator strength and energy quotient, quartic small-momentum powers and
  gap, magneto-roton strength/error data, projected-current divergence,
  crystal/large-wave-vector scales, finite thickness, disorder residual, and
  response peak. All nine calculations hold vacuously while every direct
  stage is explicitly false; no truth-value table remains.
- The equation-(4.13) witness uses distinct nonzero complex momenta and the
  equation-(4.19) witness keeps a positive structure factor and nonnegative
  oscillator strength before refuting their displayed formulas.
- Source, policy, build, formal-logic, and axiom audits pass.
