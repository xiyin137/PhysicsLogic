# Effective-Range Bound-State Extraction

`PhysicsLogic/Framework/EffectiveRangeBoundStateExtraction.lean` is the narrow
shared technical component earned independently by Bethe 1949 and
Blatt-Jackson 1949.

## Radial and Approximation Semantics

`NeutralBoundState.RadialMode` computes the asymptotic radial function
`A exp(-gamma*r) + B exp(gamma*r)`. For positive gamma, its actual limit
at infinity vanishes exactly when B=0. A nonvacuous mode also requires
A nonzero. The norm-square integral is proved finite and positive, with
value `|A|^2/(2*gamma)` on the positive half-line and
`|A|^2 exp(-2*gamma*R)/(2*gamma)` beyond a matching radius R.
The half-line integral extrapolates a comparison mode to the origin; it
is not the normalization of the full interior-plus-exterior wave.

Bethe's paper-local route differentiates the actual normalized comparison
`exp(-gamma*r)` and uses the bound-energy Wronskian/overlap identity to derive
equation (19). The comparison has value one at the origin, whereas the
physical regular reduced radial wave has value zero there. Blatt and
Jackson's different route identifies the growing coefficient of the actual
nonzero, regular, decaying wave with `-S(-i*gamma)` and derives its absence.
The guarded cotangent identity then gives `cot(delta)=-i`. Neither exact
step requires the later effective-range approximation or iteration.

The computed binding residual is `delta=gamma-alpha-r0*gamma^2/2`.
Consequently the inferred range `2*(gamma-alpha)/gamma^2` differs from r0
by `2*delta/gamma^2`. Bethe's exact comparison further identifies this
residual with `gamma^2*(rho-r0)/2`. Explicit residual control therefore
gives an explicit range-error bound, rather than declaring a truncated
equation exact. Blatt-Jackson's iteration (5.5) remains a separately
retained source calculation; the first-order relation does not prove it.

The independent nuclear consumer constructs a finite square-well example
with a regular interior, matching value and derivative, a decaying exterior,
and an S zero computed from the interior logarithmic derivative. It checks
the radial equations on each piece and the exterior integral, without
claiming a complete self-adjoint spectral analysis. A separate analytic
phase-function example is unitary on real momenta and has the selected
continued zero, yet retains a nonzero shape remainder and range error;
existence of a corresponding potential is not assumed to follow.

## Staged Extraction

The source order matters. The extraction depends on an established order-`k^2`
`EstablishedTwoParameterEffectiveRangeLawAt`, not on the later completed
higher-order effective-range reduction. Bethe performs the deuteron extraction
on pp. 40-41 before the shape analysis on pp. 42-43; Blatt and Jackson perform
it on pp. 26-29 before Section VII's higher-order analysis. The child route
then requires:

1. a selected bound state in the same channel and regime;
2. an explicit uncoupled S-wave approximation, represented in both clients by
   their deferred tensor-force scope;
3. a paper-local calculation of the bound-state relation and a separate
   assertion that the relation is controlled;
4. measured binding and low-energy scattering inputs;
5. a paper-local calculation returning both the extracted parameter and its
   qualified reported-estimate status.

`Experiment` is an opaque paper-local evidence package. It may aggregate
several measurements rather than denote one apparatus or run. This is needed
for Blatt-Jackson's use of epithermal cross-section, coherent-amplitude, and
binding measurements in one extraction.

The established child result retains exact child selection, the direct
two-parameter parent endpoint, bound state, uncoupled-channel scope,
calculated and controlled relation, both empirical inputs, extracted
parameter, and estimate qualification. It does not infer that the detailed
interaction shape is unresolved merely from the absence of shape information.
The later full parent endpoint supplies a separate unresolved-shape conclusion.

Model and represented-world membership require the exact selected child setup:
exact child selection, the established two-parameter parent law, bound state,
uncoupled S-wave scope, and empirical inputs. The generic grounding constructor
uses only that setup, explicit theory/world bridges, and conditional claim
transfers. It assumes no relation calculation, relation-control output,
parameter extraction, estimate qualification, technical route, or established
child result.

The paper adapters replay the staged route rather than project cached
endpoints. Bethe's source-local `TripletExtractionCalculation` is split into a
bound-state-relation contract and a parameter-extraction contract. The adapter
reconstructs Bethe's local order-`k^2` law from the shared partial parent,
replays equation (19), and uses the relation, control, and measured data to
replay the qualified equation-(27) estimate. Blatt-Jackson's established bound
relation retains its analytic-continuation calculation; its adapter similarly
reconstructs the local order-`k^2` law and rebuilds the measured-input
extraction.

The proof-free child model retains the exact parent model, bound-state energy,
evidence package, extracted parameter, and eight extraction-specific relation
families. The context constructs one unique `selectedModel`; changing the
opaque parent, any of the three child selections, or any child relation fails
the original context's exact semantics. The established extraction realizes
all twelve shared claims.

Direct activity is audited separately from context equality. The partial
parent endpoint has five selected indices and eight active relation families.
The child adds three indices and eight relation families. A finite witness is
destroyed by every one of these thirteen parent and eleven child mutations, so
all twenty-four composed components are directly active.

## Evidence support

The completed extraction projects to
`Philosophy.Evidence.ModelEvidenceContext` without being reclassified as an
experimental detection or a prediction. Its model type is the typed
`QualifiedEffectiveRangeParameterEstimate`, containing the selected channel
and extracted parameter; it is not the full nuclear theory or potential.

The selected aggregate evidence package is accessible only in the selected
regime. It obtains only when both the binding datum and low-energy scattering
datum are measured. Supporting the selected estimate additionally requires
the nonvacuous parent two-parameter law, selected bound state, uncoupled S-wave
scope, calculated and controlled bound-state relation, parameter extraction,
and estimate qualification. Thus
`QualifiedParameterEvidenceSupportAt` retains the entire source-relevant
inference rather than equating support with a reported number.

Bethe realizes this endpoint through the controlled equation-(19) relation
and equation-(27) extraction. Blatt and Jackson independently realize it
through analytic continuation to the deuteron pole and their Section VI data
reduction. Their derivations and data decompositions remain paper-local. The
no-data countermodel leaves extraction and qualification true while making
both measured-input predicates false, and therefore refutes evidence support.
The projection asserts no exact parameter value, prediction, potential-shape
selection, empirical support for a whole theory, or theory truth.

## Structural and source-sensitive explanation

The shared route projects to
`RouteStructuralEffectiveRangeBoundStateExtractionExplanationAt`. Its exact
constraint is the selected child model, and its explained phenomenon is the
typed channel-parameter estimate. Constraint satisfaction requires the raw
parent law, selected deuteron and uncoupled scope, relation calculation and
control, measured inputs, and extraction/qualification calculation. The
necessitation theorem executes those contracts rather than accepting an
established result.

`SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt` adds a
typed derivation token and a proposition-valued interpretation of that token.
Bethe's token requires his comparison identity, controlled zero-energy
interior replacement, specialization to the deuteron ground state, and data
extraction. Blatt and Jackson's token requires their stationary-functional
reduction, continuation of scattering asymptotics to `k = -iγ`, the condition
`S(-iγ) = 0`, and the Section VI extraction. Both source explanations entail
the same nonvacuous qualified estimate and its model-evidence support; they do
not identify the derivations.

The checked accessor
`source_structural_effective_range_bound_state_extraction_explanation_exposes_derivation`
recovers the selected paper-local derivation. The theorem
`source_structural_effective_range_bound_state_extraction_explanation_entails_ordinary_explanation`
forgets only that provenance, retaining the same qualified extraction route
and typed channel-parameter phenomenon.

The finite converse theorem
`complete_extraction_explanation_and_evidence_without_source_derivation_have_no_source_structural_explanation`
retains a completed route, established extraction, ordinary structural
explanation, qualified-parameter evidence support, and the selected phenomenon
while making the source realization predicate false. Shared output therefore
does not reconstruct either historical derivation.

## Source-sensitive composition with effective-range reduction

`SourceSensitiveEffectiveRangeBoundStateExtractionAt` strengthens the
existing parent-child composition without changing its physical endpoint. It
retains the exact selected extraction model, direct nonvacuous extraction,
an independently sourced parent effective-range explanation, an independently
sourced bound-state extraction explanation, and a third proposition-valued
paper-local handoff. Checked projections recover each of the three distinct
derivations. Another projection retains the controlled relation, measured
binding datum at the selected bound-state energy, separately indexed
low-energy scattering datum, extracted parameter, and qualification.

The original-paper adapters require both source proofs explicitly. Bethe's
reduction source includes higher-order, curvature, and shape assumptions that
do not follow from his triplet extraction. His joining witness preserves the
printed radial comparison formulas, deuteron ground-state specialization,
binding/free-proton/parahydrogen evidence, controlled relation, and qualified
triplet estimate. Blatt and Jackson's reduction source likewise retains
higher-order shape-control assumptions absent from their extraction source.
Their separate witness preserves the stationary Schwinger functional,
controlled zero-energy trial, analytic continuation, `S(-i gamma) = 0`, the
printed equations (5.2)-(5.5), binding/epithermal/coherent measurements, and
the controlled and qualified triplet result.

The inhabited theorem
`completed_nuclear_extraction_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition`
keeps distinct scattering and bound-state energies, different Bethe and
Blatt-Jackson evidence packages, completed extraction, and both child source
explanations while falsifying only the independent handoff source. Therefore
neither the shared endpoint nor the two completed child histories manufactures
the paper-specific deuteron argument. The result establishes no exact
all-orders relation, unique nuclear potential, singlet effective range, or
completed tensor-force treatment.

Countermodels show that a completed full reduction does not itself select a
bound state, a bound state does not supply the uncoupled S-wave approximation,
a selected bound state does not perform the relation calculation, a controlled
relation does not supply empirical inputs, and extraction alone does not
qualify a reported estimate. A false parent setup cannot ground the child. A
separate model has the full pre-output parent/bound-state/data setup and
grounding while the relation calculation and technical extraction route are
false.

The original sources fix the remaining boundary. Bethe's equations (19)-(27)
and Blatt-Jackson's equations (5.2)-(5.5), (6.5)-(6.9) support a controlled
approximate relation and a qualified empirical triplet-range estimate. Blatt
and Jackson explicitly reject solving equation (5.3) exactly because the
equation itself is approximate. The exact decay-to-S-zero inference does not
promote the effective-range relation to an exact all-orders binding equation,
determine the singlet range, close tensor-force scope, or select a potential shape.

The source-local converse witnesses now retain the corresponding values.
Bethe keeps a positive binding wave number and negative bound energy while
falsifying the equation-(19) scattering-length/range equality.
Blatt-Jackson keeps the positive binding momentum and the continued momentum
`-i gamma` while falsifying the printed `S(-i gamma) = 0`, cotangent, and
effective-range pole package. Its separate triplet/singlet witness satisfies
the approximate equation-(5.3) triplet relation but leaves the singlet-range
uncertainty above its accepted tolerance. These are physical countermodels,
not bound-state-label or proposition truth tables.
