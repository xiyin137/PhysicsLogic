# Momentum-Resolved Variational Bound

`PhysicsLogic/Framework/MomentumResolvedVariationalBound.lean` is earned
independently by Feynman 1954 and Girvin-MacDonald-Platzman 1986.

## Shared Route

For one selected system, regime, ground state, and nonzero momentum, the
route requires:

1. a valid description of the selected system in the regime;
2. a selected density mode in the momentum sector;
3. a paper-local construction of a nonzero, normalized, orthogonal,
   momentum-carrying trial state;
4. admissibility of that trial state in the selected momentum sector;
5. a paper-local calculation of a nonzero norm weight and a separate energy
   numerator;
6. a paper-local identification of the trial-state energy expectation with
   the numerator-over-norm quotient;
7. selection of the lowest excitation energy in that sector;
8. a variational comparison establishing that the trial energy is an upper
   bound on the selected lowest energy.

The proof-free shared model retains eleven selected indices: description,
system, ground state, momentum, density mode, trial state, norm weight,
energy numerator, trial energy, lowest sector energy, and regime. It also
retains all seventeen relation families used by the route. Exact selected
semantics is equality with the context's unique `selectedModel`, built from
those eleven context-owned values and all seventeen context-owned relation
families. A candidate model cannot choose its own indices and thereby certify
itself. The exact certificate is the first premise of route applicability.

The established result is output-led: it retains exact selected semantics and
`NonvacuousMomentumResolvedVariationalBoundAt`, not any implication-valued
calculation or applicability contract. The complete technical route is
reconstructed from those direct outputs. A separately grounded result
combines the established result with explicit theory and world bridges before
transferring the fourteen shared claims. Grounding is not a premise of
technical applicability.

Feynman's later Eq. (25)-(26) thermodynamic package and Eq. (39)-(43)
moving-fluid package intentionally remain outside this shared file. They are
retained by the Feynman paper adapter, while the reusable component stops at
the independently repeated fixed-momentum variational route.

The complete route also realizes
`DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt`. Its typed
constraint retains the selected description, system, ground state, momentum,
density mode, trial state, norm weight, energy numerator, trial energy,
lowest-sector energy, and regime. Satisfaction requires the exact selected
setup, trial construction, quotient calculation, sector-minimum selection,
and variational comparison. The distinct phenomenon is only the selected
momentum-sector upper-bound relation. It is not an exact eigenvalue, an
accurate dispersion, a measured collective mode, or single-mode saturation.

The source-sensitive companion
`DirectSourceStructuralMomentumSectorEnergyUpperBoundExplanationAt` retains
the same model, route, and phenomenon while extending the constraint with a
typed paper-local derivation and a separate proposition that the derivation
obtains. Its generic constructor requires both that source proposition and
the raw applicable route. It accepts neither an established shared bound nor
the ordinary explanation, and its accessor recovers the source proposition
from any source-sensitive explanation. The checked theorem
`source_structural_momentum_sector_energy_upper_bound_explanation_entails_ordinary_explanation`
forgets only that proposition and recovers the ordinary selected-sector
variational explanation from the same route.

`NonvacuousMomentumResolvedVariationalBoundAt` restates the inhabited route
directly on all seventeen relations. The generic established-bound theorem
derives this proposition by opening the setup and each calculation output; it
cannot obtain it from implication truth with a missing setup. A finite Bool
model realizes the established route with distinct ground/trial states and
distinct trial/lowest-sector energies. Direct activity theorems show that
changing any one of the eleven selected data or seventeen relation families
destroys that route-used semantics. The older exact-model audit remains a
separate equality check.

## Independent Realizations

Feynman constructs a density-modulated excited state of liquid helium and
calculates its energy through the static structure factor. His adapter builds
the named shared model through the Feynman context, proves exact retention of
the selected semantics, and consumes that certificate in the applicability
proof. In the original paper, Eq. (18) gives the quotient and the text
immediately identifies it as an upper limit at each momentum; the stronger
claim that it is a good estimate is explicitly presented as an expectation.
`feynman_source_inputs_realize_structural_sector_bound_explanation` applies
the source variational calculation to the selected ansatz, constructs the
shared applicable route from the resulting norm, numerator, quotient,
sector-minimum, and comparison outputs, and invokes the direct structural
theorem. It consumes no terminal paper or shared endpoint. The compatibility
adapter accepts only the output-led
`EstablishedVariationalSpectrum`, recursively extracts the selected ansatz,
norm, numerator, quotient, sector minimum, and upper bound, and never accepts
the implication-valued Feynman calculation as a separate premise.

The typed source relation
`feynmanMomentumResolvedVariationalDerivationObtains` identifies this route
as `unprojectedDensityModeStructureFactorQuotient`. The corresponding source
theorem uses the ansatz and calculation to construct the applicable route and
realizes the source-sensitive explanation without a terminal spectrum or
ordinary-explanation premise.

Girvin, MacDonald, and Platzman first project the density operator and
Hamiltonian to the lowest Landau level, then calculate the projected
oscillator-strength to structure-factor ratio and apply the fixed-momentum
variational principle. Their adapter separately constructs and certifies its
paper-local shared model before invoking the same route theorem. The original
paper calls the unprojected single-mode value a rigorous upper bound after Eq.
(2.13), and Eq. (4.19) is its projected lowest-Landau-level counterpart.
`gmp_source_inputs_realize_structural_sector_bound_explanation` executes the
unprojected diagnosis, projected construction, and projected-energy
calculation in that order, then invokes the direct structural theorem. It
consumes no terminal projected bound or shared endpoint. The compatibility
adapter consumes only `EstablishedProjectedVariationalBound`. That
terminal result contains direct certified outputs for rejection of the
unprojected low-energy state, projected trial construction, projected-density
algebra, norm, numerator, quotient, sector minimum, and upper bound; it stores
none of their calculation implications.

The GMP relation instead selects
`lowestLandauLevelProjectedDensityModeOscillatorStrength`. It requires the
Hall setup, unprojected-state diagnosis, projected construction, and
projected-energy calculation in that order. Its source theorem therefore
cannot be confused with Feynman's unprojected structure-factor route even
though both end in the same neutral upper-bound semantics.

Feynman-Cohen 1956 is an active dependent client. It improves Feynman's
helium trial state with return flow and correlation data, but it is not
independent evidence for extraction because its route explicitly refines the
earlier Feynman construction. It nevertheless supplies its own exact model
retention certificate and consumes it in the improved-spectrum adapter.
The original paper states after Eqs. (5)-(9) that the entire trial spectrum
lies above the true spectrum; return flow changes the trial state and its
calculation, not the direction of the variational comparison.

The paper-local client now reaches this adapter only after separate routes
establish the symmetrized and linearized backflow trial, controlled
correlation inputs, nonzero norm, energy numerator, quotient, selected sector
minimum, and upper bound. These established propositions contain no stored
calculation contracts. The adapter constructs the generic route from those
direct outputs; the paper's diffraction processing, correlation identities,
Kirkwood correction, numerical optimization, error budget, momentum scope,
thermodynamic assessment, and vortex interpretation remain local.

Feynman-Cohen carries the distinct dependent token
`symmetrizedLinearizedBackflowWithControlledCorrelationQuotient`. Its source
relation requires the established backflow trial and controlled correlation
inputs together with separate norm, numerator, and variational calculations.
The source theorem builds the generic route directly from those inputs. This
preserves provenance but does not promote Feynman-Cohen to independent
extraction evidence.

## Independent Grounding

`theory_model_inputs_establish_grounding` constructs grounding from exact
selected semantics, an inhabited ground-state/nonzero-momentum/mode setup,
explicit theory use, explicit world representation, and claim-by-claim
conditional transfer to theory and world. It has no trial-state construction,
norm, numerator, quotient, sector-minimum, or variational-comparison premise.
The setup itself contains exact selected semantics, so a different candidate
model cannot be grounded under the selected paper interpretation.

All three paper adapters expose a paper-local setup witness through
`paper_inputs_make_shared_ground_state_momentum_setup`, then use it in
`variational_model_inputs_establish_shared_grounding`. GMP's witness includes
selection of the projected density mode, rather than treating the
unprojected Hall-liquid setup as sufficient. Their end-to-end transfer
theorems separately require the remaining paper-local technical route and
then combine it with this grounding; none accepts an opaque preassembled
grounding or grounded-result proof.

The typed countermodel
`theory_model_grounding_does_not_supply_variational_route` has exact selected
semantics, an inhabited ground-state/momentum/mode setup, and complete
theory/world grounding while trial construction and every later variational
output are false. Semantic acceptance therefore cannot replace an omitted
trial-state or energy calculation. A separate false-setup countermodel makes
all implication-valued calculation contracts vacuously true while both the
nonvacuous and established output-led endpoints remain false.

`declared_upper_bound_without_quotient_does_not_structurally_explain_the_sector_bound`
keeps the selected setup, trial properties, norm, numerator, sector minimum,
and a declared final inequality while deleting the quotient identification.
The bound phenomenon therefore obtains in the projected vocabulary, but the
route-bounded constraint is unsatisfied and no structural explanation follows.

`completed_variational_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation`
keeps the complete applicable route, established upper bound, and ordinary
structural explanation while making the derivation relation false. Hence a
common endpoint and ordinary explanation do not reconstruct which of the
three paper-local routes was used.

The Feynman client adds a paper-local staged countermodel in which all seven
source-facing calculation contracts hold vacuously because their initial
setups or inherited results are absent. Neither the first variational result
nor the later two-fluid, impurity, and complete results follow. This checks
that the independent realization really reaches the shared component through
direct physical outputs.

The GMP client supplies the independent companion countermodel. Its false
Hall setup makes the unprojected diagnosis, projected construction, energy,
gap, numerical, interpretation, large-wave-vector, experimental, and response
calculations all vacuously true, while none of the corresponding established
physics follows.

These are source-shaped finite witnesses, not truth-value tables. Feynman's
model retains nonzero-momentum/structure-factor failure, the failed sector
energy comparison, phonon slope and factor-of-two roton discrepancy, dilute and
lambda-temperature regimes, density split, packet-current divergence, and
the impurity mass comparison. GMP's model retains fractional filling,
magnetic length, cyclotron versus intra-level target, projected quotient,
quartic structure-factor and oscillator-strength powers, roton strength and
accuracy, current continuity, crystal and large-wave-vector scales,
finite-thickness/disorder scope, and response. Formula witnesses separately
keep positive physical domains (and distinct complex momenta for the
projected algebra) while refuting the printed equations. None of these
paper-local meanings is inferred by the shared upper-bound route.

## Extraction Boundary

The component defines no helium, Hall liquid, Landau level, structure factor,
oscillator strength, phonon, roton, magneto-roton, backflow, or numerical
energy formula.

It proves only a momentum-sector upper bound. It does not establish that the
trial energy is an exact eigenvalue, that a single mode saturates the
response, that a spectral gap exists, or that a calculated dispersion is
quantitatively accurate.

The paper-local contexts contain predicates for exact equality and
single-mode saturation so those stronger claims can be stated and rejected
where relevant. They are deliberately absent from the shared selected model:
none of the three upper-bound routes uses them.

## Logical Cautions

- Selecting a ground state and density mode does not construct an admissible
  trial state.
- An admissible trial state does not calculate its norm or energy numerator.
- Calculated operands do not identify their quotient with an energy
  expectation.
- A variational upper bound is not an exact spectrum.
- A declared upper-bound relation does not explain itself; the selected trial,
  quotient, sector-minimum, and comparison route is required.
- A completed route and ordinary explanation do not identify the paper-local
  derivation that produced them.
- A completed technical route does not supply theory/model/world grounding.
- Setup-bounded theory/model/world grounding does not supply trial
  construction or the variational route.
- Declaring theory and world claims true does not reconstruct the omitted
  variational calculation.
- Mutation countermodels distinguish all eleven selected indices and all
  seventeen retained relation families both by exact selected-model equality
  and by direct failure of the inhabited variational route.
