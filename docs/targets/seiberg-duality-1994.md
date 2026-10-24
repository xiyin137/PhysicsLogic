# Seiberg Duality 1994

## Source

- Nathan Seiberg, *Electric-Magnetic Duality in Supersymmetric Non-Abelian
  Gauge Theories*.
- arXiv:hep-th/9411149v1, submitted November 20, 1994.
- Original author TeX: `https://arxiv.org/e-print/hep-th/9411149v1`.
- Stable v1 PDF: `https://arxiv.org/pdf/hep-th/9411149v1`.

## Local Archive

- `references/seiberg-duality-1994/seiberg-duality-1994-v1.pdf`:
  original 22-page v1 PDF, SHA-256
  `2748acc0d623fbb82643159a381b017e0d7c8670750327ca62ead39088ba4d3e`.
- `references/seiberg-duality-1994/seiberg-duality-1994-v1.tar.gz`:
  original v1 author source, SHA-256
  `8c42f49f4910028e65aa4c1b0e7b7f5ddfb6fa776d1577904f0891f30f1c7004`.
- `references/seiberg-duality-1994/source-v1/seiberg-duality-1994-v1.tex`:
  unpacked author TeX, SHA-256
  `751a97e294f00ff8a3180a78dcef7a320513b1af1ec86cce779997378adc84c9`.

## Why This Benchmark

This paper tests whether PhysicsLogic can formalize a conjectural physical
duality without promoting consistency evidence into a proof. It also tests
whether two descriptions, their operator dictionary, calculations, regime
conditions, deformations, and theory/world interpretation can be joined
without conflating them.

## Logical Routes

### Proposed Magnetic Dictionary

- state electric `SU(N_c)` SQCD and the magnetic `SU(N_f-N_c)` description;
- preserve the declared flavor regime and validity of both descriptions;
- represent the meson, baryon, and antibaryon dictionary as propositions;
- calculate meson and baryon charges;
- calculate non-Abelian representations and index contractions;
- verify that `W = M q q-tilde` is neutral and has R charge two;
- conclude only an established proposed dictionary, not duality.

### Anomaly Matching

- calculate the six displayed continuous anomalies independently in the
  electric and proposed magnetic variables;
- prove equality of all six coefficients;
- retain dependence on the conjectural magnetic field content;
- treat matching as evidence, not a deduction of exact duality.

### Conditional Conformal Window

- retain fixed-point existence outside the controlled corner as an explicit
  author expectation;
- retain positive flavor count as a separate setup premise rather than hiding
  it in the conformal-window route bundle;
- import the superconformal meson-dimension relation and scalar unitarity
  bound;
- derive `3 N_c <= 2 N_f` conditionally;
- do not infer fixed-point existence from unitarity compatibility.

### Dual of the Dual

- apply the magnetic rank map twice;
- keep the second-dual parameter match and rank range as a local setup before
  adjoining the established dictionary;
- write the second-dual meson superpotential;
- use its F-term equations to integrate out the two mesons;
- recover the electric rank and operator description;
- require that this test use the same SQCD parameters as the main dictionary.

### One-Flavor Mass Deformation

- introduce one nonzero electric flavor mass and its magnetic deformation;
- keep the parameter match, flavor range, nonzero mass, and selected magnetic
  linear deformation as a local setup before adjoining the established
  dictionary;
- retain the magnetic F-term calculation explicitly;
- derive a nonzero last-flavor magnetic condensate;
- import the one-color Higgsing statement;
- retain the heavy-meson and low-energy field calculations;
- prove compatibility with the reduced dual rank and flavor count;
- retain the separate `N_f = N_c + 2` broken-`SU(2)` instanton calculation,
  its determinant coefficient, scale matching, and the recovered confining
  superpotential.

Together with Kutasov-Schwimmer 1995, this route now realizes the narrow
shared `Framework/MagneticMassDeformationConsistency` component. Seiberg's
adapter selects the fundamental quark-antiquark condensate, one-color rank
drop, Higgsed rank, and exact SQCD parameter reduction directly. The
superpotential, F-term equations, exceptional instanton case, and duality
proposal remain paper-local.

### Qualified Assessment

- require the duality proposal separately from all consistency checks;
- combine the dictionary, anomaly, unitarity, involution, and mass-flow
  routes only after their independent certification;
- require parameter coherence across all routes;
- retain both fixed-point and duality nonproof claims;
- require explicit theory/model/world grounding;
- conclude a grounded qualified assessment, not a proof of duality.

## Non-Goals

- proving existence of the interacting infrared fixed point;
- proving the electric-magnetic duality conjecture;
- deriving superconformal representation theory or the scalar unitarity bound;
- proving the Higgsing and low-energy effective-field calculations;
- proving the exceptional instanton calculation or its zero-mode analysis;
- generalizing a shared duality framework; only the repeated mass-deformation
  consistency route is shared.

## Acceptance Criteria

- all six logical routes terminate in substantive Lean theorems;
- every source-map atom has a paper-local semantic interpretation;
- the source map has 38 claims and 38 steps: 26 premise-free source contracts
  and 12 exact semantic joins. Dependent coverage reopens the declared
  ClaimsHold map and never extracts physics conclusions from route
  certificates;
- every route has a semantic realization certificate;
- the final assessment cannot combine checks from different parameter sets;
- anomaly matching, involutivity, and mass deformation cannot imply duality by
  themselves;
- the seven directional paper-local countermodels are value-bearing:
  `(N_c,N_f)=(3,6)` retains magnetic and second-dual rank three, the proposed
  charges and six anomaly coefficients `(3,-3/2,3,-10,7/2,-18)`, `D(M)=3/2`,
  the second-dual F-terms, and a one-flavor condensate `-1` with reduced
  magnetic rank two. The separate `(3,5)` boundary retains complete
  magnetic-`SU(2)` breaking, the instanton determinant coefficient,
  `Lambda_L^(2N_c-1)=m Lambda^(2N_c-2)`, and the matched confining
  coefficient; it is not incorrectly left as an open case. No
  proposition-pair truth table replaces these magnetic-SQCD distinctions;
- fixed-point existence and exact duality remain explicit unproved inputs;
- theory/model/world grounding remains separate from technical completion;
- the shared context owns both descriptions, both parameter sets, the mass,
  condensate, three rank values, and regime; its exact
  `selectedModel` transfers every shared claim only after independent
  grounding;
- the shared route separately exposes the F-term, condensate, one-color
  Higgsing, reduced-parameter, and reduced-rank calculations rather than
  accepting one bundled calculation premise;
- the output-led shared result is exact context selection plus the direct
  setup, calculations, outputs, consistency evidence, and nonproof boundary,
  with the complete route reconstructed by theorem;
- direct mutation of any selected index or relation family fails exact
  selected semantics, and changing only the condensate or rank data directly
  breaks the corresponding calculation, while complete outputs under a
  differently selected description cannot establish or ground themselves;
- no `sorry`, `admit`, custom `axiom`, or proof-carrying claim wrapper occurs.
