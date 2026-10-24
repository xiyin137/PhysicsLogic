# Kutasov-Schwimmer 1995 Formalization Target

## Primary Source

David Kutasov and Adam Schwimmer, *On Duality in Supersymmetric Yang-Mills
Theory*, *Physics Letters B* 354 (1995) 315-321,
DOI `10.1016/0370-2693(95)00676-C`, arXiv `hep-th/9505004v1`.

The original arXiv v1 author TeX, TeX archive, PDF, and layout-preserving text
are archived under:

- `references/paradigm/qft/kutasov-schwimmer-1995/`

The author TeX fixes the semantic route order and equation labels; the PDF
fixes pagination. Later adjoint-SQCD developments are outside this target.

## Formal Scope

`PhysicsLogic/Papers/KutasovSchwimmer1995.lean` captures:

1. the asymptotically free adjoint-SQCD setup and the conditional consequences
   of the selected adjoint superpotential;
2. the polynomial-deformation reduction to SQCD factors and the imported
   stable-vacuum criterion, including coincident roots;
3. the conjectural magnetic rank, matter content, superpotential, charges,
   meson and dressed-baryon dictionaries;
4. the six continuous-anomaly calculations and operator checks as evidence,
   not a proof of duality;
5. the one-flavor electric mass, magnetic linear deformation, F-term tower,
   nilpotent adjoint vacuum, condensate, k-color Higgsing, reduced rank, and
   dressed-mass extension;
6. the lower-polynomial vacuum flow, including the special unbroken electric
   vacuum, two-factor magnetic breaking, imported quantum-moduli constraint,
   baryon condensate, and recovery of ordinary SQCD duality;
7. the self-dual-rank discussion with exact marginality and coupling-space
   duality action retained as expectations;
8. the unresolved relevance thresholds, decoupled free operators, expected
   magnetic recoupling, and open role of the free fields;
9. a complete scoped synthesis that preserves every conjectural, imported,
   expected, deformation, and open-obligation dependency.

## Shared Extraction

Together with Seiberg 1994, this paper earns:

- `PhysicsLogic/Framework/MagneticMassDeformationConsistency.lean`

The component contains only the repeated route from a nonzero one-flavor
electric mass through the corresponding magnetic deformation, calculated
F-term response, nonzero condensate, Higgsing, reduced parameters, and rank
agreement with the reduced magnetic dictionary. The selected condensate and
explicit rank drop keep Seiberg's fundamental one-color Higgsing distinct from
Kutasov-Schwimmer's nilpotent-adjoint-chain k-color Higgsing.

Gauge groups, representations, superpotentials, F-term mechanisms, anomaly
formulas, operator maps, polynomial vacua, and the duality proposals remain
paper-local. The shared conclusion is consistency evidence and explicitly not
a proof of either duality.

## Logical Cautions

- The magnetic description is proposed, not derived.
- Imported SQCD stability and quantum-moduli results remain explicit inputs.
- Anomaly matching and deformation consistency support the proposal but do
  not establish it.
- The unperturbed interacting fixed point is selected while its detailed
  understanding remains open.
- Exact marginality, recoupling, and a coupling-space duality action are
  expectations, not established calculations.
- Technical completion and theory/model/world grounding do not imply one
  another.

## Acceptance Criteria

- All seven paper-local routes and the complete synthesis terminate in
  substantive Lean theorems.
- Every source atom has proposition-valued semantics and every route has a
  compile-checked semantic realization theorem.
- The source map has 28 semantic claims and 28 steps: 14 premise-free local
  contracts and 14 exact semantic joins.
- Stability, dictionary, anomaly, mass, polynomial-vacuum, and self-dual
  setups are reconstructed from checked predecessor outputs plus explicit
  local setup contracts; a completed setup is not silently passed around as
  an unexplained source hypothesis.
- Route certificates establish availability only. Every dependent coverage
  step reopens its declared `ClaimsHold` map before invoking a paper-local
  theorem.
- Source dependencies preserve the paper's logical order and epistemic
  qualifiers.
- The shared context owns all ten selected indices, including the selected
  condensate, `k`-color rank drop, and reduced rank, and its applicability
  consumes the exact context-owned `selectedModel` certificate.
- The output-led established result retains exact selection and the direct
  setup, five calculations, five outputs, evidence, and nonproof boundary;
  the complete route is reconstructed by a shared theorem.
- Both paper adapters independently ground the exact shared model and transfer
  all twenty shared claims to a selected theory and represented world.
- Countermodels separate every calculation stage, setup, evidential scope,
  grounding, and duality proof; a 21-component mutation audit directly
  rejects every changed index and relation under exact selected semantics,
  while a direct theorem makes the condensate and rank data calculation-active
  and a wrong-context model blocks establishment and grounding.
- The six directional paper-local countermodels are value-bearing. The
  reduced witness uses `(k,N_c,N_f)=(2,3,4)`, magnetic rank five,
  meson/trace counts `(2,1)`, baryon occupations `(1,2)->(2,3)`, and the six
  normalized anomaly coefficients `(3,-3/2,3,-20/3,127/27,-12)`. The
  one-flavor mass retains F-term values `(0,-1)`, condensate `-1`, two-color
  Higgsing, and reduced rank three. The polynomial witness retains four
  stable vacua out of six raw magnetic candidates and
  `det M-B*Btilde=1`; the self-dual `(2,4,4)` witness retains expected
  marginality but no established fixed point. Completed consistency routes
  do not prove duality or supply theory/model/world grounding. No
  proposition-pair truth table replaces these adjoint-SQCD distinctions.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the adjoint-SQCD duality proposal or fixed-point existence;
- deriving anomaly, F-term, chiral-ring, Higgsing, or quantum-moduli
  calculations locally;
- replacing either paper's physical vocabulary with a generic duality model;
- treating consistency under a deformation as proof of exact equivalence.
