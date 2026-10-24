# Witten Holography 1998

## Source

- Edward Witten, *Anti-de Sitter Space and Holography*.
- arXiv:hep-th/9802150v1, submitted February 18, 1998.
- Original TeX: `https://arxiv.org/e-print/hep-th/9802150v1`.
- Stable v1 PDF: `https://arxiv.org/pdf/hep-th/9802150v1`.

## Local Archive

- `references/witten-holography-1998/witten-holography-1998-v1.tar.gz`:
  original v1 source bundle, SHA-256
  `3f50cfd2d252c78b9c0c0b63a8591d5977287804c95b3275163df8f4dfbd87ad`.
- `references/witten-holography-1998/source-v1/ads.tex`:
  unpacked author TeX.
- `references/witten-holography-1998/witten-holography-1998-v1.pdf`:
  40-page v1 PDF, SHA-256
  `64fc3092bef0dfdd01fd75c32173966464b21104ea2e7a49381a611e270b8f7d`.

## Why This Benchmark

This paper tests a logical form not fully represented by Maldacena's original
decoupling argument: a precise observable dictionary for a proposed duality.
The formalization must distinguish:

- the CFT/AdS generating-functional proposal;
- the controlled classical-supergravity approximation;
- imported wave-equation and on-shell-action calculations;
- exact algebraic consequences such as the mass-dimension relation;
- quantitative protected-spectrum evidence;
- conditional extensions to thermal saddles and Hilbert spaces.

## Scope

### Boundary Source Dictionary

1. represent `AdS_(d+1)` as having a `d`-dimensional conformal boundary;
2. give each source an object-indexed boundary profile and each bulk solution
   a boundary restriction;
3. define extension of the source by pointwise equality of those two
   profiles, rather than by an opaque boundary-value predicate;
4. represent the source/operator interaction by a coupling expression
   identified as the boundary integral `∫ phi_0 O`;
5. define the CFT generating functional as the expectation value of the
   exponential of that coupling;
6. retain
   `<exp integral phi_0 O>_CFT = Z_S(phi_0)`
   as Witten's proposal;
7. keep source admissibility, the selected bulk extension, its field equation,
   and its operator coupling explicit.

### Classical Correlator Prescription

1. state the large-`N`, large-radius supergravity regime separately;
2. import the classical saddle evaluation
   `Z_S(phi_0)=exp(-I_S(phi))`;
3. keep the global saddle-evaluation rule as an explicit source contract
   before applying it to the selected admissible source, extension, regime,
   and bulk equations;
4. represent source variations, CFT correlator values, derivatives of the
   CFT generating functional, and derivatives of the on-shell action as
   object-indexed data;
5. define the source's generating role by the equation equating each CFT
   correlator with the corresponding generating-functional derivative;
6. state equality of CFT and on-shell-action derivatives as the explicit
   correlator-extraction calculation;
7. first certify the exact selected model, inhabited variation sector,
   admissible source, and boundary-value extension without using the proposal,
   saddle evaluation, or correlator extraction;
8. prove the shared source-and-bulk-specific correlator route is applicable;
9. derive an output-led full dictionary in which every represented source
   variation has CFT correlator equal to the matching derivative of the
   classical bulk action; the implication-valued route remains reconstructible
   but is not stored as the final physical result.

### Scalar Mass-Dimension Dictionary

1. import the asymptotic equation
   `lambda(lambda+d)=m^2`;
2. select the larger root by `lambda>=-d/2`;
3. use the source Weyl weight to derive `Delta=d+lambda`;
4. prove in Lean
   `Delta=(d+sqrt(d^2+4m^2))/2`;
5. prove `Delta(Delta-d)=m^2` and `Delta>=d/2`;
6. retain the on-shell two-point calculation with power
   `|x-y|^(-2 Delta)`;
7. connect the source, bulk scalar and boundary operator in one proposition.

### Protected Kaluza-Klein Evidence

Represent all three scalar families compared in section 2.6:

| family | range | protected `Delta` | KK `m^2` |
| --- | --- | --- | --- |
| symmetric chiral traces | `k>=2` | `k` | `k(k-4)` |
| `W_alpha W^alpha Phi^t` family | `k>=1` | `k+2` | `(k+2)(k-2)` |
| prepotential family | `k>=0` | `k+4` | `k(k+4)` |

Lean checks for every family:

- the exact scalar mass-dimension equation in `d=4`;
- the `m^2>=-4` stability bound;
- the lower larger-root bound `Delta>=2`;
- the final operator/mode match conditional on protected quantum-number and
  representation identification.

### Thermal Extension

1. represent thermal `AdS` and Euclidean `AdS`-Schwarzschild as distinct
   saddles;
2. retain the rule that a saddle contributes only when the boundary spin
   structure extends over it;
3. encode that both spin structures extend over thermal `AdS`;
4. encode that only the antiperiodic structure extends over the black hole;
5. retain Witten's printed `beta = 12 pi r_+/(1+3r_+^2)` and
   `I(X_2)-I(X_1) = pi r_+^2(1-r_+^2)/(1+3r_+^2)` formulas on
   selected small- and large-radius branches, then derive the Hawking-Page
   action crossing from their checked signs and explicit inverse-temperature
   ordering;
6. derive the explicit ordinary-trace two-saddle dominance switch: both
   saddles contribute and their renormalized-action ordering reverses;
7. prove that this black-hole saddle is excluded from the graded trace.

The theorem does not assert that the graded trace can have no transition by
some unrelated mechanism.

### Hamiltonian Extension

1. import the CFT state-operator correspondence;
2. retain an explicit bridge from the generating-functional proposal to the
   CFT/AdS Hilbert-space identification;
3. identify boundary dilatations with bulk time translations;
4. import the scalar lowest-energy calculation;
5. derive equality of operator dimension and `AdS` energy;
6. recover the same scalar mass-dimension formula as the Euclidean route.

## Logical Cautions

- Equality of CFT and bulk generating functionals is the central proposal,
  not a theorem manufactured from source metadata.
- Calling the two generating-functional descriptions empirically equivalent
  requires one explicitly admissible source. Equation (2.11) then supplies a
  common predicted functional value, while the proposal gives agreement for
  every admissible source; an empty admissible-source class is insufficient.
- “Boundary value” means pointwise equality between the source profile and
  the boundary restriction of the chosen bulk solution.
- The source/operator coupling is represented by its own expression and an
  explicit proposition identifying it with `∫ phi_0 O`; evaluating that
  integral is deliberately not reconstructed.
- The classical-action calculation is conditional on the supergravity
  regime and does not stand for the exact string partition function.
- The source/operator coupling is not inferred merely from matching
  dimensions.
- The wave equation and on-shell integrals are imported calculations; their
  exact logical outputs are used by checked Lean deductions.
- “Computed from the bulk action” is a variation-indexed equality of
  correlator and on-shell-action derivative values, not a bare proposition
  attached to a source and saddle.
- Protected KK matching is quantitative evidence for the correspondence,
  not a proof of the full duality.
- Negative `m^2` is not identified with instability; the represented scalar
  families obey the `AdS_5` stability bound.
- The represented Hawking-Page result is the exact two-saddle
  renormalized-action dominance switch. It does not by itself prove
  nonanalyticity of the free energy from first principles.
- A named Hawking-Page crossing is not the section-3.2 calculation: the
  selected readouts retain both printed `beta(r_+)` and
  action-difference formulas, their links to the two renormalized actions,
  the small/large branch inequalities, and the inverse-temperature ordering.
- The Hamiltonian dictionary requires an additional Hilbert-space
  identification beyond the Euclidean generating-functional proposal.
- A completed classical correlator or mass-dimension calculation does not by
  itself identify the boundary CFT or represented physical sector. Separate
  theory/model/world relations retain the conformal boundary, selected
  source, classical saddle, and massive-scalar interpretation.
- Boundary-dictionary grounding retains the conformal boundary,
  classical-supergravity regime, admissible source, boundary-value extension,
  and bulk equation without assuming the proposal, saddle evaluation, source
  generation, derivative extraction, or correlator conclusion.
- Massive-scalar grounding retains the conformal boundary, source identity,
  source/operator coupling, and bulk/operator duality without assuming the
  asymptotic, source-weight, two-point, or mass-dimension calculation.
- The selected massive-scalar model retains the complete mass and dimension
  maps together with scalar-status and duality predicates, not merely their
  values at one field/operator pair. Exact retention is checked separately
  from whether the selected setup and calculations hold.
- Generic theory/model grounding requires that selected scalar/operator setup
  to be inhabited, while leaving the asymptotic, source-weight, two-point, and
  mass-dimension calculations outside grounding.
- Witten's scalar theorem is not narrowed to one global pair. For each
  source-selected massive field and dual operator, the adapter constructs a
  context owning exactly that pair and uses its unique selected model through
  the scalar route, grounding, and composed correlator route. Replacing either
  object therefore fails exact retention for that theorem instance.
- The source-anchored scalar adapter from author TeX lines 1114-1212 builds the
  output-led established result directly from selected setup and dictionary
  outputs. Its `NonvacuousBulkBoundaryScalarAt` component requires one selected
  massive scalar/operator pair must directly satisfy scalar status, dual
  pairing, the mass-dimension equation, and the larger-root branch; a vacuous
  implication-valued wave bridge is not an inhabited dictionary.
- The larger-root branch is Witten's branch for the regular interior solution
  in this argument; the shared component does not claim to classify every
  scalar quantization introduced in later work.
- The mass-dimension output uses the regular asymptotic root and source Weyl
  weight. The subsequent two-point calculation verifies the dimension and is
  required by the composed scalar-correlator route, not by this shared scalar
  result.
- The massive scalar also realizes the shared scalar-correlator composition:
  a setup-only adapter first combines both selected child setups with exact
  source/solution/field/operator links without using either child result or a
  calculation. The technical route then consumes the established
  generating-functional and scalar-dictionary results, while the
  Green-function calculation identifies the represented CFT correlator family
  and supplies the `-2 Delta` two-point power law. The established composition
  stores the selected setup and direct outputs rather than that route;
  grounding requires the setup adapter but no child result or calculation.
- The complete route also realizes the typed structural explanation through
  `witten_scalar_correlator_route_realizes_structural_two_point_explanation`.
  Author-TeX lines 626-705 and 1100-1212 anchor the source/partition-function
  dictionary, massive asymptotics, on-shell evaluation, two-point power, and
  mass-dimension relation. The explained phenomenon is only the selected
  dimension-indexed boundary two-point behavior; causal mechanism,
  derivational reduction, and full AdS/CFT duality remain outside it.

## Non-Goals

- deriving the CFT/AdS correspondence from string theory;
- constructing the conformal compactification geometrically in Lean;
- solving the bulk PDEs or evaluating their Green functions;
- formalizing functional differentiation or path-integral measures;
- proving the Breitenlohner-Freedman theorem;
- deriving the full Type IIB Kaluza-Klein spectrum;
- formalizing all five scalar KK families;
- computing conformal or chiral anomalies;
- proving existence or uniqueness of Einstein fillings;
- deriving the Hawking-Page action;
- proving the state-operator correspondence.

## Printed-Formula Domain Audit

The Hawking-Page countermodel retains a positive horizon radius while
withholding the printed inverse-temperature and action-difference formulas.
No constant named-output predicate replaces this distinction.

## Acceptance Criteria

- every main route terminates in a substantive Lean theorem;
- the source map has 33 claims and 33 steps: 24 premise-free source contracts
  and 9 exact semantic joins. Dependent coverage reopens the declared
  ClaimsHold map and never extracts physics conclusions from route
  certificates;
- the boundary-dictionary route keeps conformal boundary, boundary-source,
  and generating-functional proposal as independent source contracts rather
  than pretending the conjecture is derived from the source definition;
- the classical-correlator route requires a certified boundary dictionary and
  inherits only that route's declared outputs through the shared dependency
  executor;
- the proposal, approximation, imported calculations, and evidence retain
  distinct epistemic classifications;
- the source, bulk field, boundary operator, and saddle are object-indexed;
- the source profile, bulk boundary restriction, boundary-integral coupling,
  and exponentiated CFT expectation are explicit semantic data;
- the empirical-equivalence theorem takes an admissible source and exposes
  its common CFT/bulk functional value as a nonvacuity witness;
- the classical route contains explicit variation-indexed CFT and bulk
  derivative values and proves their equality to the represented correlator;
- the classical-correlator and massive-scalar routes establish explicit
  theory/model/world grounding through the shared framework;
- the boundary source/bulk calculation model retains the selected objects,
  both functionals, both derivative maps, the correlator map, and both setup
  relations; Witten's adapter proves exact retention before grounding it from
  pre-calculation inputs;
- `boundary_generating_functional_model_retains_source_and_bulk` exposes each
  selected source and classical bulk extension directly;
- the classical boundary-dictionary route projects to
  `NonvacuousFullBoundaryDictionaryAt`, anchored in author-TeX lines 612-705
  and 772-825; it requires an inhabited source-variation sector; the shared
  finite witness and vacuity countermodel prevent an
  implication-valued derivative bridge without an admissible boundary-value
  extension from counting as a boundary dictionary;
- only the later grounded-dictionary theorem consumes the proposal, saddle,
  generation, and differentiation premises;
- each field/operator theorem instance constructs a pair-indexed scalar
  context, and its named massive-scalar model is proved exactly equal to that
  context's selected model before route applicability or grounding; grounding uses only that
  retention certificate and pre-calculation paper bridges, and only the later
  grounded-spectrum theorem consumes the scalar calculations;
- `massive_scalar_bulk_boundary_model_retains_field_and_operator` exposes each
  selected massive field and boundary operator directly;
- the output-led massive-scalar result contains
  `NonvacuousBulkBoundaryScalarAt`, anchored in author-TeX lines 1114-1212;
  the shared false-setup countermodel and two-index/five-family direct
  activity audit prevent vacuous or semantically inert data from counting as
  the scalar dictionary;
- a named composed model retains both complete child models and all four
  compatibility/scaling relations; its route consumes both established child
  results, and its grounding consumes neither child calculation nor the
  composed conclusion;
- the grounded boundary-dictionary certificate transfers every retained
  selection, source, functional, differentiation, and correlator claim to the
  selected boundary CFT/classical-bulk theory role and represented boundary
  sector;
- every route with a declared predecessor uses certificates only for
  dependency availability and reconstructs inherited semantics from exact
  declared premise maps;
- all three protected scalar families are checked algebraically;
- the thermal route visibly uses spin-structure extension and derives its
  dominance switch without a conclusion-supplying transition assumption; its
  action crossing is itself derived from the selected section-3.2
  `beta(r_+)` and action-difference source formulas;
- the Hamiltonian Hilbert-space identification is obtained through an
  explicit bridge from the inherited generating-functional proposal, rather
  than accepted as an independent premise;
- countermodels separate functional equality from existence of a bulk
  solution, numerical mass-dimension agreement from field/operator duality,
  a named action crossing from its printed source formulas, action crossing
  from saddle contribution, and state/operator plus spectrum data from
  Hilbert-space identification;
- the source-selected massive-scalar adapter exposes a named certificate
  transferring every retained scalar route claim to the boundary theory and
  represented massive-scalar sector;
- the protected-spectrum and thermal routes are independent roots under their
  encoded proposition-valued semantics; the Hamiltonian route remains
  conditional on the generating-functional proposal through its explicit
  bridge;
- every source-map atom and route output has compile-checked semantics;
- no `sorry`, `admit`, custom `axiom`, or proof-carrying claim wrapper occurs.
