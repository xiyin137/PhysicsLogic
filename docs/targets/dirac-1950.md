# Dirac 1950

## Primary Source

- P. A. M. Dirac, *Generalized Hamiltonian Dynamics*, Canadian Journal of
  Mathematics 2 (1950), 129-148.
- DOI: `10.4153/CJM-1950-012-1`.
- `references/paradigm/classical-mechanics/dirac-1950/` contains the original
  Cambridge University Press PDF, publisher-deposited metadata, provenance,
  and checksums.

No author TeX exists for this article. The formalization follows the original
publisher PDF and its article-page and equation numbering.

## Target

Parse the paper's main logical architecture:

1. derive primary constraints from a singular Legendre map;
2. retain equations (5)-(11) as finite-indexed value formulas: the
   Hamiltonian definition, first variation, weak canonical equality, strong
   first-order-shell decomposition, and the two coordinate equations, then
   derive the canonical-plus-primary Hamiltonian decomposition and the
   generalized Hamilton equation;
3. specialize to first-degree homogeneous velocities and derive weak
   vanishing of the canonical Hamiltonian, a constraint-linear total
   Hamiltonian, and arbitrary reparameterization;
4. run the consistency algorithm, exclude the contradictory branch, classify
   constraints, fix second-class multipliers, and retain arbitrary
   first-class multipliers;
5. represent supplementary conditions as a separate route that can reduce
   both the first-class set and the freedom of motion;
6. construct the modified bracket from an even second-class family with an
   invertible bracket matrix, preserving Hamilton equations while making the
   selected constraints strong and reducing effective degrees of freedom;
7. preserve section 9's independent Hamiltonian-first route, deriving
   first-class closure, integrable motions, solution-orbit dimension, and
   qualified Lagrangian recovery;
8. derive the form-dependent count of first-class freedoms for instant,
   point, front, and general spacelike-surface formulations;
9. keep additional gauge freedom as an explicit premise for additional
   first-class constraints;
10. represent direct quantization, second-class elimination, ordering
    ambiguity, and generalized Schroedinger and Heisenberg evolution as a
    qualified final route.

## Canonical Action Refinement

The original pp. 130-131 distinguish equality on the constraint surface from
equality to first order in its surrounding shell. The canonical refinement
therefore retains both evaluated values and all bracket actions at each
surface point. Polynomial observables provide a computed canonical
realization whose formal partial derivatives are proved to equal actual
coordinate derivatives.

The p. 141 equation-(43) calculation is now derived from Poisson laws and the
explicit local constraint-completeness condition. Its source adapter binds
the physical patch, primary functions, pointwise satisfaction, weak
constraints, first-class generators, and actual bracket to the same paper
model. It also retains a selected surface point and nonzero observable
action. Integrability, orbit count, second-class reduction, and physical
gauge identification still require their independent source inputs.

The weak-substitution fidelity boundary now uses actual canonical functions.
Two additional boundaries separate first-order zero from global zero and
show why a singular zero-set description is insufficient for first-class
closure. These are diagnostic models, not claims that Dirac studied those
examples. The existing broad route can be constructed from the newly derived
closure and separate later orbit calculations.

## Logical Cautions

- Weak equality does not permit strong substitution inside Poisson brackets.
- Primary constraints alone do not guarantee consistency.
- The consistency algorithm can generate secondary constraints and must
  exclude the contradictory type-four branch.
- First- and second-class constraints have different multiplier behavior.
- Modified-bracket reduction requires an invertible second-class bracket
  matrix; the reduction does not follow from a second-class label alone.
- First-class motion in phase space does not by itself identify physical
  states. Actual representation existence and a representation-orbit bridge
  are required before invariance becomes a physical observable statement.
- Section 9 is an alternative Hamiltonian starting point, not a consequence
  of the earlier Lagrangian construction.
- The number of first-class freedoms depends on the selected relativistic
  form and does not uniquely determine that form.
- Poisson-to-commutator replacement leaves an operator-ordering ambiguity.
- Directly imposed quantum constraints require a consistent first-class
  algebra. Second-class constraints must first be removed through the
  modified-bracket route.

## Lean Semantics

`PhysicsLogic/Papers/Dirac1950.lean` defines a paper-local
`ConstrainedHamiltonianFramework`. Its fields contain physical data and
proposition-valued predicates only. Imported variational, rank, bracket,
integrability, counting, and quantization calculations are named `Prop`
definitions and explicit theorem parameters.

The p. 131-132 construction is additionally retained by
`HamiltonianConstructionFormulaReadout`. It keeps a nonempty finite
coordinate family, a nonempty primary-constraint family, separate weak
constraint-surface and first-order-shell witnesses, the equations-(5)-(11)
finite sums, and the printed signs in the two coordinate equations. The
derivative and variation maps remain imported mathematics. The selected
readout is bound to the selected singular system through
`HamiltonianConstructionSourceFormulaAt`; the generalized-Hamiltonian
calculation must return that source formula before it can establish its
named decomposition and Hamilton-equation outputs. A finite countermodel
keeps a generalized-Hamiltonian label while falsifying equation (5), so the
name cannot replace the source package.

The calculation propositions preserve their actual inherited inputs. The
homogeneous route consumes the earlier decomposition and Hamilton equation.
`ConsistencyClassificationCalculation` is staged: constraint linearity and
the non-type-IV setup produce classification; classification produces the
fixed second-class and arbitrary first-class multiplier results; those two
results produce consistent evolution. `HamiltonianStartingCalculation` is
likewise staged from first-class closure to integrable motions to the orbit
count. `QuantumEvolutionCalculation` keeps the ordering caveat in both
evolution branches, while only the Schroedinger multiplicity branch consumes
the classical orbit count. Supplementary reduction, modified brackets,
relativistic counting, and quantization keep their own declared predecessor
inputs instead of borrowing a larger precomputed output bundle.

The paper-local `firstClassRepresentationContext` imports
`Philosophy.SymmetryAndGauge`. The checked adapter derives physical
representation independence only from first-class invariance together with an
explicit representation-existence premise and common-orbit bridge. Dirac's
paper-local vocabulary does not select a phase point and represented physical
state from which to derive that premise. A countermodel proves that a first-
class relation alone can connect phase points representing different physical
states.

The paper now independently realizes the shared
`ConstraintGaugeBoundaryReadout`. The finite witness retains a completed,
preserved constraint, a zero first-class bracket residual, one independent
generator, and two distinct constraint-satisfying points on a one-dimensional
solution orbit, but has a nonzero physical-identification residual. This
matches pp. 141-142, equations (43)-(46): first-class closure and arbitrary
multipliers generate integrable solution spaces, while identifying points of
such a space as one physical state still requires the representation-orbit
bridge. The checked theorem
`dirac_realizes_shared_constraint_gauge_boundary` connects the shared value
readout to the existing paper-local representation countermodel.

The paper now also realizes
`Framework/ConstraintConsistencyCompletion.lean` together with the
independent Anderson-Bergmann 1951 benchmark. Dirac's paper-local completion
calculation maps weak constraint equations to a state-indexed preservation
claim under Hamiltonian evolution. The shared component extracts only primary
inclusion and preservation of the completed family. Its proof-free model
retains Dirac's selected system, Hamiltonian evolution, one actual indexed
primary constraint, the primary-constraint predicate, completed weak-equation
predicate, and all six semantic relation families used by the route.
First/second-class
classification, fixed and arbitrary multipliers, supplementary conditions,
modified brackets, relativistic form counts, and quantization remain local to
Dirac.

The adapter separately proves that Dirac's constraint-linear Hamiltonian, a
selected `phi_m` belonging to the primary family, noncontradictory consistency
setup, classification, and completion interpretation make the complete shared
route applicable.
Only then does the shared theorem derive established consistency. The result
stores exact selection and the direct nonvacuous result, including exclusion
of the inconsistent type-four branch and the derived primary-inclusion and
preservation outputs. Dirac's paper-local completion calculation and the
applicable route are reconstructible predecessor views. A named paper
theorem projects the concrete result that the selected `phi_m` is a completed
weak constraint and remains satisfied under Hamiltonian evolution.
`dirac_consistency_route_exhibits_nonvacuous_shared_constraint_completion`
also projects the direct model-native completion proposition, requiring the
selected dynamics, families, primary member, contradiction exclusion,
inclusion, and preservation without importing gauge classification.

The same raw route now has two explanation theorems with different logical
strength. `dirac_source_inputs_realize_structural_constraint_consistency_completion`
is ordinary: it uses the selected Hamiltonian setup and complete route, but
does not make a source token part of physical explanation.
`dirac_source_inputs_realize_source_structural_constraint_consistency_completion`
adds the typed iterative weak-constraint derivation anchored to pp. 133 and
135-136, equations (22)-(25). The source-sensitive result exposes that token
and entails the ordinary explanation when provenance is forgotten; neither
theorem consumes the established completion endpoint.

The named grounding adapter uses Dirac's exact selected setup: the
constraint-linear Hamiltonian, an actual indexed primary member, and exclusion
of the type-four branch, plus explicit paper-local theory use, world
representation, and conditional claim transfer. It assumes no classification
or completion calculation, applicability route, inclusion, preservation, or
established result. A later combination theorem joins this grounding to the
technical route.

The paper-local grounded theorem also exposes exhaustive transfer of all ten
shared consistency claims: exact semantics, selected dynamics and families,
selected-primary membership, setup, contradiction exclusion, completion
calculation, primary inclusion, preservation of the completed family, and the
selected-primary completion-and-preservation result, together with the direct
nonvacuous completion proposition.

Section 9 also independently earns
`Framework/CanonicalGeneratorBracketClosure.lean` with
Anderson-Bergmann 1951. The paper-local statement that first-class brackets
close is represented as a quantified definition: for any two first-class
constraints, the Poisson-bracket result relation supplies a result that is
again first class. The shared adapter retains the abstract Hamiltonian setup
and a context-owned proof-free model containing exactly the selected system,
first-class family, and paper-local bracket relation together with the
context's three selection relations, which are evaluated by the shared setup.
`dirac_bracket_model_retains_paper_semantics` certifies equality with that
exact six-component model before the setup and calculation derive
nonemptiness and pairwise closure. The established shared result retains the
exact semantics and direct inhabited closure output; its calculation route is
reconstructed rather than stored. The independent grounding theorem uses the
section-9 Hamiltonian starting setup to establish the actual shared canonical
setup, but assumes neither the bracket calculation nor its closure result.
The source-anchored theorem
`first_class_constraints_exhibit_nonvacuous_shared_bracket_closure` projects
the direct inhabited model-native result from journal p. 141 around equation
(43), without importing the p. 142 integrability argument.
`first_class_constraints_realize_structural_bracket_closure_explanation`
executes the applicable closure route to obtain an ordinary structural
explanation. The constraint
requires Dirac's selected canonical system, first-class family, bracket
relation, and complete closure calculation; the explained phenomenon is only
the resulting nonempty pairwise closure. It adds no gauge interpretation,
Hamiltonian closure, or integrability.
The narrower `FirstClassPoissonIdentityClosureCalculation` records only the
p. 141 weak-representative and Poisson-identity derivation of that pairwise
closure. It makes
`poisson_identity_first_class_inputs_make_shared_bracket_route_applicable`,
and
`poisson_identity_first_class_inputs_realize_source_structural_bracket_closure_explanation`
retains a Dirac-specific source token while executing that raw route. This
source-sensitive result stops before the p. 142 integrability and orbit
argument. A framework countermodel proves that complete closure and its
ordinary structural explanation do not recover this source derivation.

`completed_weak_constraints_and_poisson_identity_realize_source_sensitive_composed_closure`
then composes the two exact selected shared models without conflating their
source histories. It retains Dirac's iterative weak-constraint completion,
his independent first-class Poisson-identity calculation, and a third typed
completion-first handoff derivation selecting the completed first-class
representative. Its handoff relation contains the actual constraint-linear
Hamiltonian, selected primary member, consistency classification and
completion calculations, Hamiltonian starting setup, selected weak
representative, and first-class property. The Hamiltonian-bracket handoff
predicate is false: Anderson and Bergmann's later generator-first
compatibility premise is neither required nor obtained. An inhabited
countermodel keeps both child explanations and the completed ordinary
composition while deleting the third source derivation.

The grounded theorem transfers all eight shared claims. Dirac's subsequent
integrability, solution-orbit dimension, relativistic-form counting, and gauge
extension remain paper-local.
A concrete framework witness realizes a nonempty first-class-style family and
an admissible bracket representative, while direct activity theorems exercise
all three selected data and all three retained selection relations against the
direct nonvacuous result.

`SourceMap.lean` records eight routes:

- generalized Hamiltonian construction;
- homogeneous velocities;
- consistency classification;
- supplementary conditions;
- modified-bracket reduction;
- Hamiltonian-first reconstruction;
- relativistic forms;
- qualified quantization.

Every claim and every inference step has a primary-source anchor. The quantum
route explicitly records algebra consistency, commuting time variables,
normalized constraint-time brackets, second-class reduction, and the
operator-ordering caveat. The generalized-Hamiltonian route separately maps
the equations-(5)-(11) source package before its decomposition and general
Hamilton-equation outputs. Named source-map audits lock that source-formula
step, the exact predecessor graph, and the staged consistency,
Hamiltonian-first, and qualified-evolution premise lists.

`Coverage.lean` interprets every source atom and proves a semantic certificate
for every route. Every derived step reconstructs its conclusion from the
checked premise map through `atomOfPremise`; there is no ignored-premise
certificate or route-output shortcut. The exhaustive theorem constructs all
eight route certificates from raw paper-local setup and calculation inputs.

## Non-Goals

- constructing symplectic or Poisson geometry;
- proving the singular Legendre or rank calculations;
- proving the Jacobi identity for the modified bracket;
- constructing constraint surfaces or reduced phase spaces;
- deciding whether every first-class flow is gauge;
- resolving operator ordering;
- proving existence of a quantum representation;
- extracting a generic classical-mechanics framework before repeated
  independent paper use demonstrates one.

Each omitted mathematical or physical derivation has an exact proposition and
appears explicitly where downstream deductions use it.

## Acceptance

- The original publisher PDF is archived and source-audited.
- All eight routes terminate in substantive checked Lean theorems.
- Equations (5)-(11) are retained as a selected finite-indexed value-level
  source package with distinct weak-surface and first-order-shell scopes.
- A named generalized-Hamiltonian output cannot supply those equations
  without the explicit source package.
- Section 9 remains an independent alternative starting point.
- Every dependent route inherits predecessor outputs through the route graph.
- Every result step applies only its checked premise map, and exhaustive
  coverage starts from raw source inputs rather than assumed route
  certificates.
- Weak and strong constraint equations remain distinct.
- First- and second-class multiplier behavior remains distinct.
- Modified-bracket reduction retains invertibility and classification inputs.
- First-class flow is not identified with physical gauge equivalence without
  the representation-orbit bridge.
- Relativistic freedom counts remain form-dependent.
- Quantization retains consistency, second-class reduction, commuting-time,
  normalization, and ordering qualifications.
- Every source claim and step has semantic coverage.
- The grounded bracket-closure adapter transfers every retained shared claim
  to generalized Hamiltonian theory and the selected singular constrained
  system.
- Exact bracket-model retention is consumed before route applicability, and
  `dirac_bracket_model_inputs_establish_theory_model_grounding` contains no
  bracket calculation, route, or established closure premise.
- The p. 141 pairwise-closure route projects to a direct nonvacuous shared
  result without importing p. 142 integrability or a gauge interpretation.
- The p. 141 weak-representative and Poisson-identity calculation realizes a
  Dirac-specific source explanation through the raw applicable route; closure
  alone cannot reconstruct that provenance.
- The shared directional bracket countermodels retain the equation-(43)
  distinction: a bracket representative agrees with its constraint
  combination only when the closure residual vanishes, while a separate
  Hamiltonian-bracket residual and theory/model/world mismatches block the
  stronger inferences. A false canonical selection makes an
  implication-valued calculation vacuous. No proposition-pair truth table
  replaces these boundaries.
- Countermodels preserve the major non-implications.
- The seven checked witnesses retain one coordinate and one primary
  constraint on the selected weak surface with an inconsistent equation-(5)
  Hamiltonian value; weak value zero but bracket value one; one primary value
  zero initially and one finally; two first-class-related phase points with
  distinct physical representatives; determinant zero; the distinct `q p`
  and `p q` factor lists for one classical monomial; and the common
  four-freedom count of instant and point forms. No proposition pair or
  `Unit`-carrier truth table replaces these value-level distinctions.
- The constraint-consistency model retains all five selected data components
  and all six relation families; exact semantics and the eleven-component
  mutation audit cover every one.
- The Dirac consistency route exhibits the direct nonvacuous shared completion
  proposition; a finite framework witness makes all five data components and
  six relation families affect that proposition itself.
- Source, policy, build, formal-logic, and axiom audits pass.
