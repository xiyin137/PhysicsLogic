# Kadanoff 1966 Target

## Primary source

Leo P. Kadanoff, *Scaling Laws for Ising Models Near Tc*, Physics Physique
Fizika 2 (1966), 263-272.

The archived original publisher PDF is:

`references/paradigm/statistical-mechanics/kadanoff-1966/kadanoff-1966.pdf`

## Formal scope

`PhysicsLogic/Papers/Kadanoff1966.lean` must capture:

1. Cells are microscopically large but smaller than the coherence length.
2. Each cell is represented by a two-valued collective magnetization under
   the assumptions of predominant within-cell alignment and nearest-neighbor
   closure without an additional required long-range cell interaction.
3. Reduced temperature, weak external field, cell site count, cell average
   spin, and the two-valued cell variable remain separately selected data.
4. Equations (4)-(9) calculate the cell-spin sum, effective magnetic field,
   and nearest-neighbor effective Ising description as selected real-valued
   formula outputs.
5. The paper's equations (10) and (11) supply explicit calculation outputs
   relating free energy and long-distance correlations before and after the
   cell transformation, including the displayed `L^(-s)` and distance
   rescaling factors.
6. Only after the established cell-variable construction may the supplied
   transformation produce the shared selected-sector scaling result.
7. Comparing singular free-energy terms retains the power-law singular
   branch in equation (12a), transformed-temperature law (13), direct
   relations (14a)-(14b), singular scaling equation (16), cell-average
   scaling equation (17), and the two Widom forms in equation (18) as
   real-valued formulas before deriving the named homogeneity output.
8. The logarithmic specific-heat branch retains the above-critical formula
   (12b), extra scale logarithm (19), and regular-cell compensation (20) as
   a one-sided value bundle; only when the below-critical logarithmic
   hypothesis is supplied does it retain formula (12c), amplitude equality
   (21), and the named two-sided conclusion. The positive-below-exponent
   modified-homogeneity continuation remains separate.
9. Correlation scaling retains scoped equations (27)-(29) and (31) as
   value-level correlation and zero-field coherence formulas. The printed
   field power (30) remains a separate proposition, with a conditional
   compatibility test against length covariance. The exponent calculation
   retains definitions (22)-(24), relations (25a)-(25c), field-scaling
   relation (26), and final relation (32) before deriving the named
   long-distance, coherence, and direct-exponent outputs.
10. Regularity of the effective coupling is less secure than the two basic
   cell assumptions. The value equality in equation (15), and hence equality
   of above- and below-critical exponents, must remain conditional on that
   premise.

## Shared infrastructure

The `StatisticalCellProjection` refinement computes the probability law of
actual two-valued cell configurations from a supplied normalized microscopic
law and measurable cell map. The cell-pair law, and its mean with explicit
integrability, follow through the shared actual-law API. These are kinematic
consequences, not a derivation of nearest-neighbor closure or equation (11)'s
replacement of microscopic spins by cell averages. The original pp. 264-265
keep the two-valued cell representation and model-form closure as distinct
assumptions.

Kadanoff 1966 and Forster-Nelson-Stephen 1977 independently realize
`Framework/CoarseGrainedScaling.lean`. The shared route isolates
controlled coarse-graining, rescaling, and prediction equivalence in a
declared observable sector. The established paper-local cell-variable
construction now precedes the explicit shared route-applicability proposition.
The shared transformation calculation consumes that construction rather than
only a bare cell setup. The output-led established sector result stores exact
selected semantics and the direct inhabited controlled-sector output; its
named projections reconstruct the complete route. Downstream homogeneity
deductions use the named shared sector-prediction projection. The theorem
`cell_model_setup_realizes_selected_scaling_setup` uses singular free energy
as a concrete member of this sector before the scaling calculation is used.
Together with the later calculation, the established result records both stored
transformation equalities, both control conditions, regime membership, and
reexpressed prediction equivalence in an inhabited sector.
`cell_source_inputs_realize_structural_scale_matching` realizes the
ordinary route explanation. The typed
`KadanoffScaleMatchingDerivationObtains` relation reconstructs the same
route through
`kadanoff_scale_matching_source_derivation_makes_shared_route_applicable`,
and
`cell_free_energy_and_correlation_reexpression_realizes_source_structural_scale_matching`
realizes the stronger source-sensitive explanation without consuming the
completed endpoint or ordinary explanation.
The same result directly realizes
`Paradigm/RenormalizationGroup.ReexpressedScaleMatchingContext`: equations
(10) and (11) compare the original free energy and long-distance correlation
with their cell-scale reexpressions, so the adapter retains separate maps for
the observable and its value. It does not identify unchanged Lean symbols
across scales.
The cell calculation is represented as a model distinct from the critical
cell-construction theory and selected critical Ising system. Explicit
paper-local predicates state theory use, physical representation, and
conditional interpretation of the selected controlled setup, both controlled
transformation steps, the cell scaling bridge, sector-wide free-energy and
correlation scaling, the direct nonvacuous result, and the established result.
`CellModelSetup` establishes setup-bounded grounding independently of the cell
transformation calculation. The physical predicates assert sound application of the cell
model to the selected critical system; they do not identify blocking or scale
restoration with literal microscopic dynamics.
Block spins, Ising variables, singular free energies, correlation lengths,
logarithmic specific-heat branches, and exponent calculations remain
paper-local. The equations-(19)-(21) branch is not folded into the shared
coarse-grained-scaling result: it consumes the established cell construction
and retains its one-sided and two-sided conditions separately. Its one-sided
bundle contains equation (12b), the transformed logarithmic term in equation
(19), and equation (20)'s regular cell contribution. Its two-sided bundle
contains equation (12c) and equation (21)'s numerical amplitude equality,
available only under the below-critical logarithmic premise.

The cell-construction route now also retains equations (4)-(11) as
value-level Lean propositions. The selected cell scale, spatial dimension,
parameter values, site count, cell-average spin, two-valued cell spin,
imported cell and neighbor sums, effective coupling, interaction free energy,
finite-cell free energy, full free-energy map, and correlation map appear in
the source formulas. The cell-spin sum, average-spin normalization, magnetic
exponent, neighbor exponent, summed cell free energy, effective field,
free-energy decomposition, and long-distance correlation replacement are
stored as one paper-local bundle; Lean does not prove the imported sums.
The free-energy homogeneity calculation separately retains the nonlogarithmic
equations-(12a)-(18) chain as a value-level bundle. It stores the singular
free-energy map, transformed reduced-temperature and field maps, separate
above/below amplitudes and exponents, the field-scaling exponent, and the two
Widom scaling functions. The bundle keeps the equation-(12a) power-law branch
apart from the logarithmic alternatives and exposes the displayed
`epsilon * L^(1/nu)`, `s * nu = 2 - alpha`, `L^(-s)`, `L^(-psi)`, and
homogeneous scaling-function factors. Equation (15) is not folded into this
bundle: the tentative regularity calculation projects its numerical
above/below correlation-length equality only after the author-qualified
regularity premise is supplied.
The correlation calculation retains the explicit `L^(-2*psi)` reexpression,
the two homogeneous correlation functions, zero-field temperature-dependent
coherence lengths, and the critical correlation power. Its main correlation
and coherence outputs now carry those formulas, and the exponent calculation
consumes the scoped outputs rather than bare predicate names. The exponent
bundle keeps equations (22)-(23) as imported
nonzero physical normalization values rather than uninterpreted relations or
unit-normalization equalities. Three fixed factors separately relate
magnetization to average spin, average spin to the free-energy field
derivative, and susceptibility to the average-spin field derivative; each
factor is independent of reduced temperature and field. Their nonzero values
preserve the corresponding physical zeros. Pointwise factors `2` and `3`
cannot masquerade as one fixed normalization, while a genuine fixed factor of
`2` does not imply literal equality. The bundle then retains the four
experimental power-law definitions, equations (25a)-(25c), equation (26),
and equation (32). These formulas remain paper-local rather than becoming
generic RG infrastructure.

`CorrelationRegimeWindow` gives the original and transformed parameters
separate bounds, together with positive lengths and the ratios `1/L`,
`L/xi`, and `L/r`. The declared tolerances are finite working-window
inputs, not numerical values supplied by the paper or a proof of controlled
error. Equation (27) has an inhabited comparison domain. Equations (28)-(29)
retain the appropriate near-critical conditions, and equation (31) uses a
long-distance domain without assigning a finite `xi(0,0)`.

The selected-point equation-(27) theorem combines the actual formulas (4),
(9), (11), (13), and (17). A separate coordinate-agreement proposition
identifies the effective temperature coordinate and the original and blocked
correlation readouts. Neither a shared real-valued codomain nor one valid
comparison point supplies a universal scaling law.

The original p. 269 really prints `xi(0,h) = |h|^(-(s-psi))`. The literal
collection of equations (27)-(31) preserves it, but the derived bundle omits
it. For a nonzero power-law amplitude, a positive field, and a block factor
larger than one, length covariance forces `(s-psi)*p = -1`. For positive
field weight this gives `p = -1/(s-psi)`, incompatible with the printed
power unless `s-psi = 1`. The covariance premise is separately supplied;
it is not inferred from coordinate renaming or equation (27) alone, and it
is not inserted as a requirement of the exponent route. No corrected
quotation or microscopic Ising realization is claimed.
The paper-local route graph now uses certificates only to establish inherited
availability. The scaling route reconstructs the established cell-variable
construction from its checked premise map, the free-energy route reconstructs
the established sector scaling, and the correlation/exponent route
reconstructs both sector scaling and singular free-energy homogeneity. These
are neither repeated as fresh theorem parameters nor mined directly from
predecessor certificates.
The checked `all_routes_are_semantically_realizable` theorem constructs the
declared route list from raw cell setup, calculation, transformation,
homogeneity, logarithmic-branch, correlation, exponent, regularity, and
tentative-calculation inputs. The route-id exhaustive theorem is only its
corollary, so it cannot silently accept completed certificates as primitive
physics.
The source map keeps `CellVariableConstructionSetup` as an independent
paper-local setup even though that proposition internally contains
`CellModelSetup`. Likewise, the seven implication-valued cell,
transformation, homogeneity, logarithmic, correlation, exponent, and
tentative-regularity calculations enter as independent source contracts.
Result steps are where those contracts are applied to selected setups and
certified predecessor outputs.

## Acceptance criteria

- Every route terminates in a substantive Lean theorem.
- Every source-map route has a semantic realization theorem.
- The cell transformation and exponent calculations are explicit theorem
  hypotheses.
- Composite cell setup and all seven implication-valued calculation contracts
  enter independently; result steps explicitly apply each contract to the
  setup and certified predecessor outputs it consumes.
- Dependent scaling, homogeneity, correlation, and exponent routes recover
  their established predecessor results from exact `ClaimsHold` premise maps
  instead of accepting independent copies or directly unpacking certificates.
- Raw paper-local inputs construct every declared route before the exhaustive
  route-id corollary is invoked; no completed route certificate is accepted as
  an input to exhaustiveness.
- `result_steps_apply_exact_semantic_inputs` audits all ten
  premise-consuming result rules.
- `cell_spin_construction_retains_effective_ising_data` retains the selected
  reduced temperature, weak field, cell site count, two-valued cell spin,
  effective field, effective Ising description, and equations (10)-(11).
- `established_cell_construction_retains_equations_four_through_eleven`
  projects the full value-level formula bundle from the established cell
  construction, including the explicit `L^s`, `L^(-s)`, and
  `|r-r'|/L` factors.
- `established_cell_construction_retains_free_energy_and_correlation_equations`
  exposes the two paper-local comparison equations without appealing to the
  shared framework.
- `scaling_comparisons_retain_equations_twelve_a_through_eighteen` projects
  the value-level power-law singular-free-energy bundle from the checked
  sector-scaling premise and homogeneity calculation.
- `doubtful_effective_coupling_regularity_retains_equation_fifteen` projects
  the numerical equation-(15) equality only from the separately supplied
  regularity premise and tentative calculation.
- `scaling_comparisons_retain_scoped_correlation_and_exponent_formulas`
  projects the correlation/coherence bundle (27)-(29), (31) and the
  magnetization/susceptibility/exponent bundle (22)-(26), (32) from the
  checked scaling, homogeneity, correlation, and exponent calculations.
- `selected_cell_equations_give_the_scoped_correlation_reexpression`
  derives the selected-point formula from the actual cell equations and an
  explicit coordinate agreement, retaining its transformed-parameter window.
- `field_covariance_rejects_the_printed_equation_thirty` checks the
  incompatible printed power only with a nonempty admissible covariance
  domain and positive nonunit field weight.
- The controlled cell model is not identified with an exact microscopic RG
  transformation.
- The established cell route terminates in a direct reexpressed-scale-matching
  theorem, with observable and value maps inherited from the paper-local cell
  construction.
- Ordinary route explanation and typed Kadanoff provenance remain separate:
  the source-sensitive explanation exposes its derivation and entails the
  ordinary explanation, not conversely.
- The cell route establishes nonvacuous controlled-sector content with
  singular free energy as an actual selected observable; it cannot be
  discharged through an empty sector or inactive transformation.
- The shared model retains all six selected data components and ten map or
  relation families exactly.
- The shared context owns the original Ising model, selected cell scale,
  critical regime, and free-energy/correlation sector. Its maps derive the
  blocked and comparison-scale descriptions, and the adapter uses the unique
  resulting `selectedModel`.
- `cell_scaling_model_inputs_establish_theory_model_grounding` assumes
  `CellModelSetup` but no cell-variable or transformation calculation,
  scaling bridge, route, direct nonvacuous output, or established result.
- The grounded shared theorem retains the complete cell route, and
  `grounded_cell_scaling_transfers_every_shared_claim` transfers all nine
  shared claims through explicit theory/model and model/world bridges.
- The more doubtful regularity extension retains its qualified status.
- The logarithmic specific-heat branch retains equation (20)'s regular
  compensation separately from the positive-below-exponent continuation and
  the two-sided logarithmic amplitude equality.
- `logarithmic_specific_heat_branch_retains_above_formula_bundle` projects
  the one-sided value formulas (12b), (19), and (20), while
  `two_sided_logarithmic_specific_heat_branch_retains_formula_bundle`
  projects (12c) and (21) only under the second logarithmic branch.
- A value-level countermodel keeps positive site count and a bare two-valued
  cell spin while falsifying the effective-field multiplication and retaining
  nonzero free-energy/correlation comparison residuals.
- A value-level countermodel keeps a two-valued cell spin while falsifying
  equation (4)'s spin-sum equality, so the binary label cannot replace the
  displayed formula.
- A value-level countermodel has nonzero pointwise proportionality factors
  `2` and `3` but no single temperature-and-field-independent normalization.
- A value-level countermodel retains one fixed nonzero normalization factor
  `2` while falsifying literal observable equality.
- A value-level countermodel satisfies both equation-(14) relations while
  falsifying equation (15), so the author-qualified regularity premise cannot
  be erased.
- A value-level countermodel keeps positive cell scale and exponent, the
  explicit equation-(20) `log(L^(1/nu))` term, and regular compensation while
  falsifying the two-sided amplitude equality.
- A value-level logarithmic countermodel satisfies the positive,
  non-unit-temperature equation-(12b) formula at `epsilon = exp(1)` while
  falsifying equation (21); its logarithm is nonzero, so one-sided numerical
  data cannot replace the second branch.
- A value-level exponent countermodel satisfies equation (32) while
  falsifying equation (25a), so the correlation relation cannot replace the
  separate thermodynamic exponent calculation.
- Three additional function-valued tests keep an original critical field while
  its transformed field exits the window, realize the printed power without
  covariance, and realize covariance without the printed power. Their
  `L=2`, `theta=1/2`, and `delta=1/4` values are diagnostic inputs, not
  critical-model error estimates or microscopic Ising constructions.
- Two connected-correlation tests distinguish finite connected length from a
  nonzero raw plateau, and vanishing absolute tail error from equal decay length.
- All fourteen paper-local countermodels retain physical domains and source-shaped
  formulas. No enum truth table, constant proposition, or assumed
  countermodel conclusion is used.
- All source, policy, build, formal-logic, and axiom audits pass.

## Connected Length and Successive Scales

`FiniteExponentialLength` explicitly selects a positive inverse logarithmic
decay rate on an eventually nonzero connected tail. The original paper calls
the coherence length a correlation range; this stronger convention is a
conditional formal refinement, not a quotation or an assumed microscopic
calculation. `connectedCorrelationValueAt` is computed as the raw spin
correlation minus the square of the average spin.

Exact raw-tail and mean-square scaling plus finite-length meaning at both
parameter points derive length covariance. Equation (27) supplies a tail only
above the critical temperature and within its declared window. The
`CriticalIsothermCorrelationInputsAt` hypothesis is separately required to
reach field covariance at zero reduced temperature. This route does not
change the literal printed field power or the dependencies of the exponent
route. An upper decay envelope or vanishing absolute error does not fix the
exponential length.

`correlationTransport` uses the actual distance map, weight, and transformed
temperature and field. Two steps use the shared observable-transport API
only after checking their intermediate window and common correlation family.
The residual-composition theorem assumes actual numerical residual bounds;
it does not claim that Kadanoff supplies those bounds.

## Approximate Connected-Tail Control

The optional exponential convention now has an explicit sufficient error
criterion: a multiplicative tail correction must be eventually nonzero and
satisfy `log|e(r)|/r -> 0`. Combined with a nonzero prefactor and positive
distance factor, this preserves the scaled finite exponential length.
Two-sided uniform magnitude bounds away from zero suffice. In particular,
`|C_source-C_target| <= delta*|C_target|` eventually, with `0<=delta<1`,
preserves the target length. Algebraic factors `r^p` are allowed as well.

The channel matters: ordered-state scalar profiles with mean `1/2` and
variance `delta/4` can have raw relative error at most `delta` while their
connected lengths are 1 and 2. The inhabited one-percent witness rejects
identification of those lengths. These are scalar correlation controls,
not normalized unit-spin functions or microscopic critical Ising measures.
Neither the source's quantitative error bounds nor a critical-isotherm
continuation is supplied by this mathematical sufficiency result.
