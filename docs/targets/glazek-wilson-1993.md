# Głazek-Wilson 1993

## Primary Source

- S. D. Głazek and K. G. Wilson, *Renormalization of Hamiltonians*,
  Physical Review D **48** (1993), 5863-5872,
  DOI `10.1103/PhysRevD.48.5863`.
- `references/paradigm/qft/glazek-wilson-1993/` contains the original APS
  version of record and extracted reading text.
- The archived PDF SHA-256 is
  `8e61a329a6c4c959bfdf162d20e6f2a41658043f592a3cac711603c6c4f4f901`.

No author TeX is available. Source anchors use the original journal
pagination.

## Target

Parse six source-ordered routes:

1. retain the printed three-level Hamiltonian with diagonal
   `(Lambda,m,m)`, cutoff-sized high/low couplings `g Lambda`, and nonzero
   degenerate-sector couplings `g m`, then distinguish its ultraviolet
   large-energy jumps from its low-energy small denominators;
2. construct a unitary similarity transformation whose selected
   far-off-diagonal elements vanish while the spectrum is preserved;
3. derive the perturbative `Q_n` recursion and select counterterms that make
   finite-index matrix elements cutoff independent through arbitrary finite
   order;
4. solve the logarithmically divergent test model, including its constant
   counterterms, the printed equations (4.2)-(4.3) for the running finite
   parameter and transformed matrix element, and their reference-cutoff
   specialization;
5. retain the explicit band-diagonal counterexample and the absence of a
   general nonperturbative convergence theorem;
6. combine the perturbative result with that limitation.

## Logical Cautions

- Band diagonalization is not itself a proof of nonperturbative cutoff
  independence.
- Unitarity preserves the spectrum but does not perform the off-diagonal
  elimination calculation.
- The recursive construction is perturbative and order-by-order.
- Constant counterterms suffice in the selected solvable model, not in every
  Hamiltonian theory.
- Convergence of the nonperturbative iteration must be checked case by case.

## Lean Semantics

`PhysicsLogic/Papers/GlazekWilson1993.lean` separates diagnosis, similarity,
counterterm, model, and scope propositions. Together with
Bogner-Furnstahl-Perry 2007 it realizes
`Framework/UnitarySimilarityDecoupling.lean` through the selected finite
similarity matrix itself, without a duplicate route tag.

The shared adapter retains only the selected unitary transformation,
off-diagonal suppression, band interpretation, spectrum preservation, and
qualified perturbative scope. The `Q_n` recursion, denominator estimates,
counterterm induction, test model, and nonperturbative counterexample remain
paper-local.

The opening diagnosis now retains every entry of the original journal
pp. 5863-5864 three-level Hamiltonian. Its scalar readout requires
`0 < m < Lambda`, a nonzero coupling, high-state energy `Lambda`, two
degenerate low-state energies `m`, all four high/low entries `g Lambda`, and
both low/low entries `g m`. An explicit representation relation binds that
matrix to the selected bare, free, and interaction Hamiltonians and finite
cutoff. The diagnosed result exposes the source matrix through its own
certified source-map claim and independently proves that the high/low energy
gap is positive while the low/low gap vanishes. Inhabited countermodels
separately retain degenerate mixing without ultraviolet jumps, cutoff-sized
jumps without low-energy mixing, and nonzero named obstacles with the wrong
cutoff scaling. All three are independently required by the fidelity
certificate.

The solvable-model branch now retains journal p. 5870 equations (4.2) and
(4.3) as a paper-local real-valued readout. `FormulaDomainAt` keeps both
cutoffs positive and the printed denominator nonzero;
`EquationFourTwoAt` stores the logarithmic quotient for
`u(Lambda)`, and `EquationFourThreeAt` stores the transformed
interaction matrix element for every nonnegative pair of model labels
`z,z'`. `RunningCountertermFormulaPackageAt` binds
those scalar values to the selected cutoff, fitted observable, interaction,
counterterm, and transformed interaction before the equations enter the
established model; that interaction is separately related to the transformed
Hamiltonian. The checked reference-cutoff theorem recovers
`u(Lambda_0) = f` and `<z|V'|z'> = -g-f` throughout that label
domain; a countermodel shows
that a named running counterterm alone does not supply either formula.

The journal pp. 5864-5866 adapter also projects to the model-native
`NonvacuousUnitarySimilarityDecouplingAt` result, so the shared conclusion
requires an actual selected transformation setup, suppression, band
interpretation, preserved spectrum, and qualified scope rather than only
implication-valued route contracts.
The established shared endpoint is exact selected semantics plus that direct
result; its calculation contracts and complete route are reconstructed views.

The same source-ordered route directly realizes
`RouteStructuralUnitaryBandDecouplingExplanationAt`. The satisfied constraint
is the selected finite unitary similarity setup and its suppression,
band-interpretation, spectrum-preservation, and scope calculations; the
distinct phenomenon is qualified band decoupling with that selected spectrum
preserved. The adapter consumes the complete route itself, not the established
or nonvacuous shared endpoint, and makes no claim of convergence,
nonperturbative control, or preservation of arbitrary content.

The same journal-page route now realizes
`DirectSelectedContentPhysicalEquivalenceAt`: the finite unitary similarity
gives the selected mathematical isomorphism, while the independently
calculated same-spectrum result and perturbative scope supply physical
equivalence for that spectrum. This is not a universal equivalence claim for
arbitrary unitary descriptions or unselected content.

Grounding separately consumes `SimilarityConstructionLocalSetup`, including
the selected finite unitary construction and perturbative scope, but no
elimination, band, or spectrum-preservation output.
The dependent paper routes now retain the source order operationally.
Each downstream setup atom denotes only its paper-local setup, and each
implication-valued calculation or assessment contract is introduced as a
premise-free raw hypothesis. Similarity construction, counterterm recursion,
the solvable-model check, and the nonperturbative scope result each recover
their exact predecessor output, local setup, and contract from checked
`ClaimsHold` premises before assembling the predecessor-bearing setup used
by the paper theorem. The complete synthesis likewise reconstructs all five
established outputs from its checked premises. Local Hamiltonian,
finite-order, test-model, and scope assumptions remain local to the route
that introduces them.

## Printed-Formula Domain Audit

The running-counterterm countermodel retains positive cutoffs and the nonzero
logarithmic denominator while withholding equations (4.2)-(4.3). No constant
named-output predicate replaces this distinction.

## Acceptance

- All six routes end in substantive Lean theorems.
- Every claim and inference has an original-page anchor.
- The diagnosis route exports the printed three-level Hamiltonian as an
  independently certified source claim rather than inferring it from named
  ultraviolet and degeneracy predicates.
- The original matrix and its two independently nonzero obstacle sectors are
  inhabited, while the three directional source-matrix countermodels are
  included in the independent fidelity boundary matrix.
- Local setup and implication-valued contract steps are premise-free, while
  every result step consumes exactly its selected predecessor, local setup,
  and contract premises.
- Semantic coverage reconstructs diagnosis, similarity, recursion, model,
  scope, and synthesis results from checked raw inputs and `ClaimsHold`
  rather than mining predecessor certificates or assuming completed routes.
- The model route retains equations (4.2)-(4.3) through a dedicated
  source-map claim and coverage step, with value-level representation
  relations tying every scalar readout to selected paper objects and keeping
  the transformed interaction distinct from the full transformed Hamiltonian.
- The reference-cutoff specialization and the name-only countermodel compile
  as substantive Lean theorems.
- The nonperturbative limitation propagates to the complete result.
- The shared exact-model adapter, qualified pre-output setup adapter, direct
  nonvacuous adapter, route-bounded structural-explanation adapter, and
  setup-bounded grounding compile.
- Source, policy, build, formal-logic, and axiom audits pass.
