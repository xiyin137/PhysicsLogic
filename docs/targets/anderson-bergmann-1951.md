# Anderson-Bergmann 1951

## Primary Source

- J. L. Anderson and P. G. Bergmann, *Constraints in Covariant Field
  Theories*, Physical Review 83 (1951), 1018-1025.
- DOI: `10.1103/PhysRev.83.1018`.
- `references/paradigm/classical-mechanics/anderson-bergmann-1951/`
  contains the original APS full-text PDF, Crossref metadata, provenance,
  and checksums.

No author TeX exists for this article. The formalization follows the original
publisher PDF and its article-page and equation numbering.

## Target

Parse the paper's main logical architecture:

1. derive generalized Bianchi identities from arbitrary-function invariance
   of a variational field theory;
2. derive singularity of the Legendre matrix, primary constraints, and a
   Hamiltonian containing arbitrary primary-constraint terms;
3. construct canonical generators corresponding to invariant Lagrangian
   transformations, retaining their ambiguity away from the Lagrangian
   subspace by terms quadratic in primary constraints;
4. derive function-group closure of invariant generators and closure of
   their brackets with the Hamiltonian;
5. complete the primary family by requiring preservation under Hamiltonian
   evolution, proving inclusion of primaries, preservation of the completed
   family, finiteness, the descriptor-order bound, and function-group closure;
6. specialize the general result to gauge-invariant electromagnetism,
   retaining the canonical momentum relation, `pi^4 = 0` primary surface,
   `pi^s_,s = 0` secondary surface, gauge generator, and Hamiltonian-bracket
   chain before obtaining one primary and one secondary constraint;
7. specialize it to coordinate-invariant theories, obtaining four primary
   and four secondary constraints while retaining the pointwise degeneracy
   identity, indexed primary and secondary surfaces, generator's
   primary-proportional velocity dependence, quasi-inverse identity,
   velocity-bracket rule, and function-group closure pattern;
8. state the qualified initial-value conclusion and preserve the paper's
   singular-region obstruction to quantization.

## Canonical Action Refinement

The original pp. 1021-1022 distinguish a canonical generator from its action
on the primary Lagrangian surface. The refinement binds the actual primary
constraint functions, physical patch, generator family, and bracket to that
same surface. It derives the function-group calculation from an invariant
transformation-commutator input and the Poisson identity, with an explicit
descriptor extension.

Quadratic primary additions are proved to preserve both value and every
bracket action on the surface. This is a sufficient ambiguity result, not a
proof that all possible ambiguities are quadratic or that the generators
agree away from the surface. A separate physical contract retains a surface
point and a nonzero generator action. Later Hamiltonian compatibility,
descriptor counts, constraint completion, and quantization remain separate.

Three computed fidelity boundaries distinguish weak value from canonical
action, quadratic ambiguity from global equality, and equal surface actions
from unrestricted subsequent bracket substitution. The latter control uses
a generator that moves points off the selected surface, so it does not
contradict the original invariant-group argument. Polynomial canonical
examples do not stand in for a constructed continuum covariant field theory.

## Logical Cautions

- Compatibility of canonical equations with primary constraints is not
  consistency completion.
- Satisfaction of primary constraints on one hypersurface does not ensure
  their preservation.
- A canonical generator corresponding to an invariant transformation is
  defined away from the Lagrangian subspace only up to terms at least
  quadratic in primary constraints.
- Generator function-group closure does not itself perform the consistency
  completion.
- Finiteness of the general completed family does not fix the constraint
  count in a particular physical theory.
- A named electromagnetic algebra and the correct count do not recover the
  canonical formulas used to identify the two constraints.
- A named coordinate algebra, velocity-dependence label, and eight-constraint
  count do not recover the section-VII canonical package.
- The electromagnetic and coordinate constraint counts are separate
  paper-local calculations.
- Constraint consistency does not by itself identify constraint-generated
  motions as physical gauge redundancy.
- The initial-value conclusion is relative to a selected Hamiltonian.
- The initial-value conclusion does not itself supply the independent
  singular-region quantization assessment.
- Quantization remains deferred until singular regions, where secondary
  constraints may fail, are properly formulated.

The paper also independently realizes the shared
`ConstraintGaugeBoundaryReadout`. Its finite witness retains an independent
invariant generator, zero bracket residual, generator function-group closure,
and Hamiltonian-bracket closure, but has a nonzero final constraint value and
therefore no preserved completed family. This follows the logical separation
on pp. 1022-1023, especially equation (5.13): canonical generators form a
function group, whereas preservation requires the separate iteration of
Hamiltonian brackets until no new constraints arise. The checked theorem
`anderson_bergmann_realizes_shared_constraint_gauge_boundary` connects that
shared value readout to the paper-local evolution countermodel.

## Lean Semantics

`PhysicsLogic/Papers/AndersonBergmann1951.lean` defines a paper-local
`CovariantConstraintFramework`. Its fields contain physical data and
proposition-valued predicates only. Imported variational, Legendre,
canonical-generator, Poisson-bracket, completion, specialization, and
initial-value calculations are named `Prop` definitions and explicit theorem
parameters.

The electromagnetic specialization is no longer only a named count. It
retains journal equations (6.6)-(6.9) as value-level propositions: the finite
`Fin 4` momentum sum at each point of a nonempty field-point domain,
symmetry of the electromagnetic
metric, the selected `pi^4 = 0` primary constraint surface, the selected
`pi^s_,s = 0` secondary surface, the descriptor-dependent generator density,
and the three-value Hamiltonian-bracket chain. The formalization distinguishes
Lagrangian phase points from unrestricted canonical phase points; the checked
theorem `equation_six_six_puts_lagrangian_points_on_primary_surface` uses
equation (6.6) and metric symmetry to place Lagrangian points on the primary
surface, rather than asserting that every canonical point already satisfies
the constraint. The electromagnetic route retains the full formula package in
its established result, and a countermodel shows that the old algebra/count
labels alone cannot supply it.

The coordinate specialization now also retains the structural content of
journal equations (7.1)-(7.7). A finite paper-local field-component type
supports the pointwise sums in the Legendre degeneracy identity and
`g_mu = 0` primary surfaces. The route keeps four injectively selected
primary constraints, four injectively selected secondary constraints, and
separates the two families. Equation (7.3) is represented at the level the
paper uses logically: the primary term multiplies the descriptor's time
derivative, the remaining generator coefficient multiplies the descriptor
itself, the displayed minus-brace is separated from the later
`Lbar_mu` coefficient by `Lbar_mu = -brace_mu`, that brace contains an
explicit velocity contribution, and that
contribution is a finite
linear combination of primary-constraint values. The checked theorem
`coordinate_velocity_terms_vanish_on_primary_surface` therefore proves
that the velocity-dependent piece disappears when every selected primary
surface holds. Equation (7.4)'s long tensor evaluation remains an explicit
paper-local imported calculation, while its logical output
`L_mu = (g_mu, H)`, the selected secondary surfaces, equation (7.5)'s
quasi-inverse identity, equation (7.6)'s velocity-bracket rule for every
selected canonical functional, and equation
(7.7)'s primary/secondary closure pattern are retained as value-level
propositions. A countermodel prevents the old count/algebra/velocity labels
from supplying this package.

The paper realizes
`Framework/ConstraintConsistencyCompletion.lean` together with Dirac 1950.
The shared component extracts only the inference from a primary constraint
family and selected Hamiltonian dynamics, through contradiction-free
consistency completion, to inclusion and dynamic preservation of every
completed constraint. Its proof-free model retains the selected theory,
canonical evolution, one actual indexed primary constraint, the
primary-constraint predicate, completed-constraint predicate, and all six
route-used semantic relations. Anderson-Bergmann's finite descriptor bound, Hamiltonian
bracket closure, covariance-specific generator construction, application
counts, and quantization caveat remain paper-local.

The adapter separately proves complete shared-route applicability from the
constructed canonical Hamiltonian, a selected `g_i` belonging to the primary
family, absence of a
contradictory generated constraint, invariant-generator closure, and the
paper-local completion calculation. The final shared theorem consumes that
applicability result and stores exact selection plus the direct nonvacuous
result, including contradiction exclusion and the derived primary-inclusion
and preservation outputs. The Anderson-Bergmann completion calculation and
route remain reconstructible predecessor views. A named projection theorem
derives that this concrete `g_i` belongs to the completed family and is
preserved by canonical evolution.
`completed_covariant_constraints_exhibit_nonvacuous_shared_consistency`
also projects the direct model-native completion proposition, requiring the
selected dynamics, families, primary member, contradiction exclusion,
inclusion, and preservation without importing generator interpretation.

The raw completion route now has an ordinary and a source-sensitive
explanation theorem.
`covariant_source_inputs_realize_structural_constraint_consistency_completion`
uses the selected canonical setup and complete route without treating a
source token as ordinary physical explanation.
`covariant_source_inputs_realize_source_structural_constraint_consistency_completion`
adds the typed invariant-generator/Hamiltonian-bracket derivation anchored to
p. 1020 equation (4.8) and p. 1023 after equation (5.13). The stronger result
exposes that derivation and entails the ordinary explanation after provenance
is forgotten; neither result consumes the established completion endpoint.

The named grounding adapter consumes the exact canonical setup: constructed
Hamiltonian, an actual indexed primary member, and exclusion of a contradictory
generated constraint, plus explicit paper-local theory-use,
world-representation, and conditional claim-transfer predicates. It assumes no
invariant-generator or completion calculation, inclusion, preservation, route,
or result. A separate theorem combines this grounding with the completed
technical route.

The grounded paper adapter now exposes all ten shared claims at both theory
and represented-world level, including the selected dynamics and families,
selected-primary membership and its completion-and-preservation result,
and the direct nonvacuous completion proposition, while leaving descriptor
bounds, finite closure, and covariance-specific generator structure
paper-local.

The canonical-generator route also independently earns
`Framework/CanonicalGeneratorBracketClosure.lean` with Dirac 1950. The
paper-local function-group claim is a quantified definition over invariant
canonical generators and a Poisson-bracket result relation. The shared
context owns the selected theory, generator family, and bracket relation; its
unique model retains those data and all three context selection relations,
which are evaluated by the shared setup.
`canonical_generator_bracket_model_retains_paper_semantics` certifies this
exact context-owned six-component model before the calculation retains
generator existence and proves that every pair has an invariant-generator
bracket representative.
The established shared result retains exact selected semantics and the direct
inhabited closure output; the calculation route is reconstructed from those
facts rather than stored in the endpoint.
The framework also contains a concrete nonvacuous bracket witness and direct
activity theorems for all three selected data and all three selection
relations. The source-anchored theorem
`invariant_generators_exhibit_nonvacuous_shared_bracket_closure` projects the
direct inhabited model-native result from p. 1022 after equation (5.6).
`invariant_generators_realize_structural_bracket_closure_explanation`
executes the applicable pairwise route to obtain an ordinary structural
explanation. The constraint
requires the selected invariant canonical setup and complete pairwise
generator calculation; the explained phenomenon is only the inhabited
closed family. It does not import the later Hamiltonian-bracket calculation
or constraint-completion consequences.
The narrower `InvariantGeneratorFunctionGroupCalculation` retains the p. 1022
commutator of invariant transformations, canonical expansion modulo terms
quadratic in primary constraints, and equation (5.6), but excludes the later
Hamiltonian-bracket output. It makes
`invariant_transformation_commutator_inputs_make_shared_bracket_route_applicable`,
and
`invariant_transformation_commutator_inputs_realize_source_structural_bracket_closure_explanation`
executes that raw route while retaining an Anderson-Bergmann-specific source
token. A framework countermodel proves that the common closed-family endpoint
and its ordinary explanation do not recover this derivation provenance.

`invariant_generators_and_hamiltonian_brackets_realize_source_sensitive_composed_completion`
then composes both exact selected shared models while retaining three
independent paper-local derivations. The generator derivation is the
equation-(5.6) invariant function-group calculation; the consistency
derivation separately requires the Hamiltonian bracket and completed
preservation iteration; and the typed generator-first handoff retains the
selected descriptor extension, ambiguity by quadratic primary terms,
canonical Hamiltonian, selected primary, contradiction exclusion, explicit
Hamiltonian-bracket compatibility, and subsequent completion calculation.
The shared theorem
`source_sensitive_generator_first_composition_requires_hamiltonian_brackets`
recovers that compatibility obligation from the sourced composition. No
completion-first reclassification, gauge identification, or implication from
function-group closure alone is introduced.

The model-grounding theorem uses the invariant variational and generator
setups to establish the actual shared canonical setup, while assuming no
generator calculation or function-group output. This pairwise result is
anchored on p. 1022 after equation (5.6).
Closure with the Hamiltonian on p. 1023, constraint-completion
consequences, and the electromagnetic and coordinate applications are
deliberately excluded from this narrower component.

`SourceMap.lean` records seven routes, and `Coverage.lean` interprets every
source atom and proves a semantic certificate for every route. The source
graph now keeps implication-valued calculation contracts premise-free:
supplying a variational, generator, completion, application, or initial-value
calculation does not itself pretend that its antecedent has already been
proved. The canonical-generator setup is instead assembled from the checked
variational setup and identity/Hamiltonian result by
`identity_output_supplies_canonical_generator_setup`. The completion setup is
assembled from the checked identity result, checked generator result, and the
separately exposed `NoncontradictoryPreservationBranch` by
`identity_and_generator_outputs_supply_consistency_completion_setup`.
Electromagnetic formula retention/counting and coordinate formula
retention/counting remain independent local specializations; only the
initial-value conclusion consumes the
completed-family preservation output. The singular-region quantization caveat
is its own premise-free open assessment rather than a consequence of initial
data.

## Non-Goals

- proving the variational integrations by parts;
- constructing the singular Legendre map or quasi-inverse;
- calculating functional Poisson brackets;
- rebuilding electrodynamics or general relativity;
- identifying every constraint with gauge;
- resolving singular sources or quantizing the covariant theory;
- extracting a broad classical-mechanics framework.

## Acceptance

- The original APS PDF is archived and source-audited.
- All seven routes terminate in substantive checked Lean theorems.
- Primary constraints, completed constraints, and dynamic preservation remain
  distinct.
- Generator correspondence, generator closure, and consistency completion
  remain distinct.
- Electromagnetic and coordinate applications retain separate calculations.
- The electromagnetic application retains the value-level equations
  (6.6)-(6.9), including the two constraint surfaces, generator density, and
  Hamiltonian-bracket chain.
- The Lagrangian-subspace theorem derives the primary surface from the
  momentum formula and metric symmetry without treating it as an identity on
  unrestricted phase space.
- The field-point domain is explicit and nonempty, so the pointwise primary
  and secondary equations cannot be satisfied only because their domain is
  empty.
- The coordinate setup also keeps the finite field-component domain and
  canonical-functional domain nonempty, so the indexed sums and universal
  velocity-bracket rule are not vacuous.
- The coordinate application retains the section-VII canonical package,
  including pointwise primary/secondary surfaces, primary-proportional
  velocity dependence, quasi-inverse identity, velocity-bracket rule, and
  closure pattern.
- The coordinate route retains eight distinct selected constraints rather than
  only a bare count.
- The singular-region quantization caveat remains explicit.
- Every source claim and inference step has primary-source provenance.
- Every source-map route has a semantic realization theorem.
- Source calculation contracts remain premise-free, while generator setup,
  completion setup, and initial-value uniqueness consume their exact checked
  predecessor claims.
- The electromagnetic and coordinate application routes do not borrow the
  general completion result merely because they occur later in the article.
- The singular-region quantization caveat remains an independent open
  assessment rather than borrowing the initial-value conclusion.
- A concrete countermodel keeps the initial-value setup, preservation,
  calculation, and qualified result true while falsifying the independent
  quantization assessment.
- A concrete countermodel keeps the named electromagnetic setup, count, and
  algebra true while falsifying the canonical formula package.
- A concrete countermodel keeps the named coordinate setup, count,
  velocity-dependence label, and algebra true while falsifying the
  section-VII canonical package.
- The grounded bracket-closure adapter transfers every retained shared claim
  to the invariant covariant Hamiltonian theory and represented variational
  field system.
- Exact bracket-model retention precedes route applicability, and
  `invariant_generator_model_inputs_establish_theory_model_grounding` contains
  no generator-bracket calculation, route, or established closure premise.
- The p. 1022 pairwise function-group route projects to a direct nonvacuous
  shared result without importing the separate p. 1023 Hamiltonian route.
- The p. 1022 transformation-commutator and canonical-expansion calculation
  realizes an Anderson-Bergmann-specific source explanation through the raw
  route; closure alone cannot reconstruct that provenance.
- The shared directional bracket countermodels retain the equation-(5.6)
  distinction: a bracket representative agrees with its generator-set
  combination only when the closure residual vanishes, while a separate
  Hamiltonian-bracket residual and theory/model/world mismatches block the
  stronger inferences. A false canonical selection makes an
  implication-valued calculation vacuous. No proposition-pair truth table
  replaces these boundaries.
- Countermodels preserve the major non-implications.
- The eight checked witnesses retain field, descriptor, Bianchi-identity,
  Legendre-null, primary, and Hamiltonian counts; initial and final
  constraint values with explicit evolution and generator/bracket counts;
  the one-descriptor two-constraint bound; the electromagnetic one-primary,
  two-completed, three-bracket setup with inconsistent time momentum; the
  coordinate four-primary, eight-completed, velocity-dependent setup with
  inconsistent generator density; and the eight-constraint initial-value
  result with no singular-region formulation. No proposition pair or
  `Unit`-carrier truth table replaces these value-level distinctions.
- The exact shared model and eleven-component mutation audit cover every selected
  datum and route-used relation family.
- The covariant consistency route exhibits the direct nonvacuous shared
  completion proposition; a finite framework witness makes all five selected
  data and six relation families affect that proposition itself.
- Source, policy, build, formal-logic, and axiom audits pass.
