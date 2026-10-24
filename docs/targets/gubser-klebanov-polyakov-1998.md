# Gubser-Klebanov-Polyakov 1998

## Primary Source

- S. S. Gubser, I. R. Klebanov, and A. M. Polyakov, *Gauge Theory
  Correlators from Non-Critical String Theory*, arXiv:hep-th/9802109v1
  (1998).
- `references/paradigm/string-theory/gubser-klebanov-polyakov-1998/`
  contains the original v1 PDF, author TeX payload, extracted TeX, metadata,
  provenance, and checksums.

## Target

Parse the paper's eight main logical routes:

1. the D3 near-horizon setup, boundary sources, proposed equality of the CFT
   generating functional and minimum supergravity action, and correlator
   extraction by source differentiation;
2. the derivation of boundary conformal symmetry from bulk diffeomorphisms
   preserving the asymptotic boundary conditions;
3. the minimally coupled massless-scalar flux calculation and its
   dimension-four two-point scaling;
4. the graviton/stress-tensor identification and central charge
   `c = N^2 / 4`;
5. the independent imported absorption comparison;
6. higher partial waves and preservation of the dimensions `4 + l`;
7. massive string states, the exact radial-index dimension relation, and its
   moderate-level strong-coupling asymptotic;
8. the unresolved leg factors, unknown explicit gauge operators, deferred
   higher-point calculations, and author expectations for protected
   massless operators and supercurrent-multiplet extensions.

## Logical Cautions

- `W = K = S` is a proposed leading-large-`N`, strong-coupling dictionary,
  not an unconditional theorem of either theory.
- Equality of functional values does not itself justify equality of their
  derivatives. The differentiation calculation is an explicit hypothesis.
- A common boundary profile does not select a physical bulk solution without
  the bulk equation, regularity, horizon, and action-minimization conditions.
- The quadratic action computes the represented two-point function; it does
  not silently supply three-point or higher-point data.
- The massive-string asymptotic is restricted to moderate excitation level.
  It does not extend to arbitrary highly excited strings.
- Selected protected massless operators do not establish universal
  protection. The broader statement remains an author expectation.
- Agreement with the absorption calculation is independent evidence and is
  not used as the derivation of the stress-tensor normalization.

## Lean Semantics

`PhysicsLogic/Papers/GubserKlebanovPolyakov1998.lean` defines paper-local
sources, boundary profiles, point-indexed operator insertions, integrated
source couplings, bulk fields and solutions, regimes, functional derivatives,
operator dimensions, partial waves, and massive-string levels.

The boundary generating functional is defined from the expectation of the
exponentiated integrated source/operator coupling. Analytic solutions of bulk
equations, flux evaluations, Fourier transforms, normalization calculations,
absorption comparisons, and strong-coupling accuracy remain named
proposition-valued calculation hypotheses whose exact outputs are consumed by
checked theorems. The displayed massive-string full-geometry and throat
equations, level-mass relation, normalized Bessel profile, nonanalytic
two-point coefficient, D3-radius relation, and exact `2 + nu` dimension are
retained as literal value-level propositions rather than being hidden behind
the wave-calculation name. The scoped leading value remains a separate
literal approximation proposition with an explicit accuracy premise.

The controlled-correlator theorem ranges over the full represented variation
sector and takes one selected variation as its nonvacuity witness. The exact
gauge-theory correlator at that variation is an actual target prediction;
functional differentiation supplies matching supergravity predictions for
every variation. Thus leading-large-`N` reliability and an empty variation
type cannot certify a controlled approximation by themselves.

The same data also instantiate the shared prediction-grounded classical
recovery contract. Distinct gauge-theory and classical-supergravity
descriptions, the inhabited variation sector, and controlled correlator
agreement remain insufficient until the leading-large-`N` reliability and
boundary-action calculation are supplied as a separate classical-behavior
interpretation. This does not turn the proposal into full quantum duality.

GKP and the active Witten 1998 formalization
realize `Framework/BoundaryGeneratingFunctional.lean`. The shared component
contains only the repeated inference from an admissible boundary source,
functional equality, source generation, and a differentiation bridge to
bulk-computed correlators. A setup-only GKP adapter first selects an inhabited
variation sector and admissible bulk extension without using the proposal or
differentiation calculation. The later adapter proves the complete shared
route-applicability proposition before the framework derives the output-led
full dictionary. Its direct equalities reconstruct the route and its
differentiation bridge without storing the implication-valued calculation as
the physical endpoint.
AdS geometry, CFT content, full duality, spectra, and saddle calculations
remain paper-local.

The shared functional calculation is separately grounded in a containing
theory and represented boundary system. Its proof-free data retain the
selected source and bulk solution, both functional maps, both derivative
maps, the represented correlator map, and the admissibility and extension
relations. GKP constructs this exact selected model and proves its semantic
retention. Grounding then requires the D3 near-horizon setup,
leading-large-`N` strong-coupling supergravity scope, an inhabited variation
sector, and the admissible action-minimizing bulk extension. The proposal, source-generation rule, and
differentiation calculation remain exclusive to the technical route. The
grounded theorem combines both pieces and transfers the complete dictionary
rather than only its final correlator equality.

GKP's massless-scalar adapter likewise proves a named shared
scalar-spectrum applicability theorem before deriving the established
mass-dimension dictionary. The established scalar result directly retains
exact selection and the inhabited massless scalar/operator outputs; its
flux-calculation bridge and complete route are reconstructed from them. The generating-functional result
remains a separate shared route. Its named seven-component proof-free model
retains the selected field/operator, boundary dimension, both complete
numerical maps, and the scalar and pairing predicates. A checked exact-model
certificate is consumed before route applicability and grounding. The GKP
context itself fixes the paper's massless scalar field and its paired operator,
and its named model is the unique model at that pair; changing either object
fails exact selection. The
paper-local grounding bridges additionally require the D3 setup, minimal
massless-scalar pairing, and strong-coupling scope, but not the flux
calculation. The flux calculation remains an explicit technical-route input
used when grounding is combined with the established spectrum result.

The source-anchored scalar adapter from author TeX lines 612-732 constructs the
established result directly from the selected setup and flux outputs. Its
`NonvacuousBulkBoundaryScalarAt` component exhibits one actual selected massless
scalar/operator pair satisfying scalar status, pairing, the zero-mass
dimension equation, and the physical branch together, rather than allowing
the implication-valued wave bridge to pass under a false setup.

The massless-scalar route now also realizes
`Framework/ScalarCorrelatorComposition.lean`. This is a genuine composition:
its setup-only adapter first proves that the selected child setups and their
source, solution, field, and operator agree, without consuming either child
result or a calculation. The technical route then consumes the established
boundary-functional result, established scalar dictionary, and quadratic
boundary-flux calculation to identify the represented connected-correlator
family and establish decay power `8 = 2 * 4`. The output-led result retains
the selected composite setup and direct nonvacuous outputs rather than the
calculation route. Grounding consumes that setup adapter but not the
functional proposal, either child result, differentiation calculation,
scalar flux calculation, or completed child route.

The same complete route now realizes a typed structural explanation.
`gkp_scalar_correlator_route_realizes_structural_two_point_explanation`
retains the selected functional and scalar dictionaries plus their exact
compatibility links as the constraint, while the explained phenomenon is only
the selected dimension-indexed boundary two-point behavior. Author-TeX lines
484-525 and 680-732 anchor the functional identification, differentiation,
flux evaluation, and position-space power. The theorem does not classify the
calculation as a causal mechanism or reduction and does not establish full
AdS/CFT duality.

`SourceMap.lean` records eight source-anchored routes.
`Coverage.lean` interprets every atom and proves a semantic certificate for
every route. The coverage context now fixes the boundary dictionary to the
paper's selected massless-scalar source and regular bulk extension, rather
than allowing an unrelated selected source to certify the scalar routes.
That dictionary also retains the checked D3 near-horizon setup, so the
geometric premise is not merely a source-order label.
Proposal, differentiation, flux, normalization, asymptotic, evidence, and
scope claims are premise-free source contracts. Every result step extracts
its exact declared premise bundle from `ClaimsHold` before applying the
paper-local theorem.

The route graph now follows logical consumption rather than section order.
The massless, higher-partial-wave, and massive-string conclusions each retain
the checked selected boundary dictionary. The massless output also retains
the nonanalytic momentum power used by the stress-tensor normalization, so
the stress route consumes the certified massless result instead of receiving
a fresh flux-calculation hypothesis. Its central-charge output retains the
selected boundary-conformal-symmetry input. The massive-string route depends
on the boundary dictionary but not on the preceding higher-partial-wave
dimension result: the paper borrows the wave-equation method, not that
result. Its wave-calculation claim now projects a separate
`massiveStringSourceFormula` claim before the selected dimension prediction
consumes both the calculation and the literal formula bundle. The absorption
comparison and program-scope assessments are independent evidence and
author-status routes, not descendants of technical conclusions.

## Non-Goals

- proving the bulk wave equations, Bessel asymptotics, Fourier transforms, or
  absorption calculations in Lean;
- proving the AdS/CFT proposal;
- defining a generic conformal field theory or string theory;
- extending the moderate-level massive-string prediction to arbitrary level;
- promoting author expectations or deferred calculations to established
  results;
- merging Maldacena's full observable dictionary with the narrower
  source-indexed correlator prescription.

## Acceptance

- The original v1 PDF and author TeX are archived and checksum-audited.
- The source coupling and generating functional have explicit indexed
  constructions rather than opaque relation fields.
- Every major route terminates in substantive Lean theorems.
- The stress-tensor normalization route ends at `c = N^2 / 4` without
  importing absorption evidence. A separate premise-free absorption-check
  route retains imported-evidence status, and a
  proposition-valued countermodel shows that normalization can hold without
  absorption agreement.
- Proposal, controlled approximation, imported evidence, deferred
  calculation, expectation, and open obligation retain distinct statuses.
- Controlled approximation contains a selected functional variation and an
  exact target correlator prediction; it is not true merely because a chosen
  variation sector is empty.
- Prediction-grounded classical recovery additionally requires a distinct
  classical-supergravity description and a separate classical-behavior
  interpretation; controlled approximation alone is not relabelled
  classical.
- Every claim and step has a primary-source anchor and semantic realization.
- The massive-string route retains author-TeX lines 883-951 as a
  proposition-valued formula bundle containing the full-geometry and throat
  radial equations, level mass, normalized Bessel profile, nonanalytic
  two-point coefficient, radius/coupling relation, exact radial-index
  dimension, and momentum power. The separate author-TeX lines 952-965
  approximation retains the scoped leading value. A finite countermodel
  shows that named `2 + nu` and `2 nu` outputs do not supply that source
  bundle. The checked
  `level_mass_and_d3_radius_recover_dimensionless_mass` theorem uses the
  positive D3 setup to derive the displayed dimensionless mass relation from
  the level-mass and radius/coupling formulas.
- The route graph has exact predecessor and transitive-dependency audits:
  massless, partial-wave, and massive results consume the boundary
  dictionary; stress consumes conformal symmetry and the massless result;
  absorption and program scope remain independent siblings.
- Premise-bearing coverage steps reconstruct their conclusions only from
  checked premise maps; no conclusion-only step helper can certify a
  dependent route.
- The narrow shared framework has two independently compiled paper clients.
- Both shared routes establish explicit theory/model/world grounding before
  their conclusions transfer.
- The composed scalar-correlator route consumes both established child
  results, exact source/field/operator links, and the separate quadratic
  two-point calculation before transferring all composed claims.
- The complete composed route independently realizes the structural
  explanation of its selected dimension-indexed two-point behavior without
  consuming the established-composition or grounded result.
- The grounded boundary-dictionary certificate transfers every retained
  source, functional, differentiation, and correlator claim to the selected
  strong-coupling theory and represented boundary sector.
- The boundary source/bulk model is grounded without using the functional
  proposal, source-generation rule, differentiation calculation, or
  established correlator dictionary.
- `boundary_generating_functional_model_retains_source_and_bulk` exposes the
  selected source and action-minimizing bulk extension directly.
- The boundary-dictionary route projects to
  `NonvacuousFullBoundaryDictionaryAt`, anchored in author-TeX lines
  484-520. It requires an inhabited variation sector. The shared finite
  witness and vacuity countermodel prevent an
  implication-valued differentiation bridge without an admissible extended
  source from counting as a boundary dictionary.
- A separate grounded scalar certificate transfers every retained scalar,
  pairing, wave-calculation, physical-branch, and mass-dimension claim.
- The named scalar model is proved exactly equal to the paper-induced model;
  grounding consumes that certificate, the inhabited scalar/pair setup, and
  the pre-calculation paper bridges
  without using the flux calculation or established mass-dimension result.
- `massless_scalar_bulk_boundary_model_retains_field_and_operator` exposes the
  massless bulk field and paired boundary operator directly.
- The output-led scalar-spectrum result contains
  `NonvacuousBulkBoundaryScalarAt`, anchored in author-TeX lines 612-732. A
  false-setup wave-bridge countermodel and the shared finite witness prevent
  vacuous implication or any two-index/five-family direct mutation from
  counting as an inhabited scalar dictionary.
- Completed numerical or correlator calculations are not treated as their own
  physical interpretations.
- All source, policy, build, formal-logic, archived-client, and axiom audits
  pass.
