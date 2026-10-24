# Englert-Brout 1964

## Primary Source

- F. Englert and R. Brout, *Broken Symmetry and the Mass of Gauge Vector
  Mesons*, Physical Review Letters **13** (1964), 321-323,
  DOI `10.1103/PhysRevLett.13.321`.
- `references/paradigm/qft/englert-brout-1964/` contains the APS version of
  record, extracted reading text, provenance, and checksums.

No author TeX exists. Source anchors use the original journal pagination.

The shared-route anchors are the lowest-order broken-vacuum polarization and
mass statements in Eqs. (2)-(3) on p. 322, the compact-group polarization and
Eq. (6) on p. 322 selecting generators that rotate the vacuum, and the
authors' explicit statement that no arbitrary-order proof had been
constructed.

## Target

Parse seven source-ordered routes:

1. assume an unspecified mechanism selecting a degenerate vacuum with a
   nonzero order parameter;
2. calculate the Abelian broken-vacuum polarization at lowest order and
   obtain a transverse massive gauge field;
3. extend the calculation to a compact group and distinguish generators that
   rotate the vacuum from those that preserve it;
4. use the chiral Ward identity to obtain a pseudovector mass while the
   spurious vector mass cancels;
5. interpret the zero-momentum effect through rotated-vacuum intermediate
   states;
6. retain the missing arbitrary-order proof, the authors' surmise, and their
   hoped-for strong-interaction application;
7. combine the routes without upgrading the perturbative calculation or
   expectation.

## Logical Cautions

- The symmetry-breaking mechanism is assumed, not derived.
- The gauge-field mass is calculated only at lowest order.
- Transversality and a zero-momentum pole are separate inputs to the mass
  conclusion.
- Only fields associated with generators that move the vacuum acquire mass.
- The all-orders claim is surmised, not proved.

## Lean Semantics

`PhysicsLogic/Papers/EnglertBrout1964.lean` keeps the broken-vacuum,
polarization, compact-group, chiral, interpretive, and scope routes separate.
Together with Higgs 1964 it realizes
`Framework/GaugeFieldMassGeneration.lean`. Its lowest-order predicate,
gauge-field pole-shift calculation, and all-orders scope qualification remain
explicit in the adapter rather than being replaced by a route label. The
Ward identity, fermion model, and rotated-vacuum interpretation remain
paper-local. The p. 322 Abelian tensor, `mu^2 = e^2 <phi_1>^2`, compact
tensor, and `mu_a^2 = -<phi|T_a T_a|phi>` are now literal
proposition-valued formulae over four-component momentum, metric, complex
polarization, coupling, vacuum-order, mass-square, and generator-expectation
readouts. They are retained by the established Abelian and compact route
results; the loop evaluation and tensor conventions remain explicit imported
physical and mathematical inputs. The one-parameter
`abelianGeneratedMass` is now separate from the selected compact-group
`generatedMass`; the adapter no longer treats the Abelian formula as the
mass of an arbitrary compact broken direction.

The adapter assigns all eleven selected physical values in its paper-local
context and uses that context's unique `selectedModel`. All eleven index
mutations and all fourteen route-relation
mutations fail the original context's exact selected semantics; a candidate
cannot certify itself by choosing alternate physical data. The shared
`NonvacuousGaugeFieldMassGenerationAt` endpoint now drops that exact
equality certificate and retains the setup, mass and invariance outputs,
broken-direction response, residual masslessness, longitudinal response, and
qualified scope directly on one model. Distinct generator and gauge-field
roles are premises of that setup. It stores no implication-valued calculation
or bridge contract; those contracts are reconstructed from the outputs. A
false-setup countermodel blocks vacuous
implication-only success, while typed finite mutations show that each of the
eleven selected values and fourteen relation families destroys the direct
endpoint. The compact-group setup also states explicitly that the rotating
and stabilizing generators, and their massive and massless gauge fields, are
distinct. The shared established result is exactly selected semantics plus
the model-native nonvacuous result.
The shared setup is also consumed by
`shared_gauge_mass_setup_recovers_compact_group_setup`, which reconstructs
the compact-group premises before replaying the paper-local mass-matrix
calculation. Its `CompactGroupMassiveDirectionBridge` then consumes that
compact mass result to establish the massive rotating direction.
Its grounding adapter accepts the selected shared setup independently of the
mass result; it neither consumes nor manufactures a technical conclusion.

The complete compact-group route now also realizes
`DirectMechanisticGaugeFieldMassGenerationExplanationAt`. The typed mechanism
uses the rotating-direction gauge field as component, the orthogonal-mode
longitudinal response as activity, the nonzero degenerate vacuum with distinct
rotating/stabilizing directions as organization, and the massive/massless
selection pattern as phenomenon; the compact mass calculation supplies
prediction. This does not formalize an
explanation of how the vacuum became degenerate: the paper explicitly assumes
that unspecified mechanism. It also retains the lowest-order and absent-all-
orders qualifications.

`SourceMap.lean` records twenty-five atoms in seven routes. `Coverage.lean`
interprets every atom and certifies every route.
Fresh Abelian, compact-group, chiral, and rotated-vacuum model choices are
separate premise-free source claims. Their assembly steps recover those local
claims together with the exact inherited broken-vacuum or compact-selection
output from checked `ClaimsHold` maps. The compact-group formula inherits the
selected broken bosonic vacuum directly, not the preceding one-parameter
Abelian mass result. The chiral fermion model is a separate self-consistent
broken-symmetry example and does not inherit the phenomenological boson
vacuum. Scope reconstructs
its four-result setup from the same kind of premise map, while the complete
synthesis recovers all six established outputs instead of accepting
independent copies.
The broken-vacuum assessment, Abelian and compact polarization calculations,
chiral Ward calculation, rotated-vacuum interpretation bridge, and scope
assessment remain independent implication-shaped contracts. Their result
steps apply them to the predecessor-bearing setups rather than treating the
contracts themselves as inherited outputs.

## Printed-Formula Domain Audit

The gauge-mass countermodel retains nonzero coupling and vacuum order and the
nonpositive compact-generator expectation while withholding both displayed
mass formulas. No constant named-output predicate replaces this distinction.

## Perturbative And Generator-Direction Audit

The perturbative-scope countermodel retains the same nonzero coupling, broken
vacuum, and momentum at every order. At order zero its reduced
equation-(2) polarization is the transverse matrix `diag(0, 1)` at momentum
`(1, 0)`, and its equation-(3) pole has positive mass square `1`. At order
one the same vacuum and momentum have a transverse zero polarization and zero
pole mass square. Thus the displayed lowest-order calculation does not by
itself establish a positive massive pole at every perturbative order. This is
a logical countermodel, not a claim that Englert and Brout observed a vanishing
higher-order mass or that the physical mechanism actually fails.

The compact-direction witness separately gives the rotating and stabilizing
generators vacuum-square expectations `-1` and `0`. Their equation-(6) mass
squares are respectively `1` and `0`. A massive rotating direction therefore
does not turn a vacuum-stabilizing gauge field into a massive one. Neither
perturbative scope nor generator selectivity is represented by a status or
generator-role truth table.

## Acceptance

- The original APS paper and extracted text are checksum-audited.
- Every claim and substantive inference has a journal-page anchor.
- All seven routes terminate in checked semantic certificates.
- The route graph is checked exactly, with the Abelian and compact branches
  consuming the phenomenological broken vacuum, the chiral branch independent,
  interpretation consuming compact selection, and scope consuming its four
  technical and interpretive branches.
- Implication-shaped assessments, calculations, and interpretation bridges are
  independent hypotheses; result steps alone apply them to exact selected
  setups.
- Local Abelian, compact-group, chiral, and interpretation setups are explicit
  source-map hypotheses; assembly steps consume them with their exact
  predecessor outputs.
- Premise-bearing steps use checked premise maps, and a single route
  certifier consumes exact transitive dependency bundles for both independent
  and dependent routes.
- Dependent routes recover inherited broken-vacuum, compact-selection,
  chiral, interpretation, and scope results from checked premise maps instead
  of accepting side-channel copies.
- Approximate, interpretive, open, and expected status is preserved.
- Eqs. (2)-(3), the compact polarization, and Eq. (6) are retained as
  value-level propositions from their exact Abelian and compact established
  results; a reduced countermodel blocks a named mass calculation from
  supplying the printed mass formulae.
- The remaining paper-local countermodels retain the source physics rather
  than truth-value tokens: a nonzero broken vacuum with a zero transverse
  tensor falsifies the reduced equation-(2) polarization and equation-(3)
  pole shift; a correct Abelian mass can still falsify the compact
  generator-square relation; explicit rotating and stabilizing
  generator-square expectations give the correct massive and massless
  equation-(6) directions; a nonzero broken Ward term and longitudinal
  residue produce a nonzero pseudovector mass while the explicit subtraction
  cancels the spurious vector contribution; and the exact lowest-order
  transverse polarization and positive mass pole coexist with a transverse
  higher-order zero-pole witness. No perturbative-status or generator-role
  truth table supplies these distinctions.
  The two grounding non-implications reuse the shared framework's completed-
  route and grounded-without-route countermodels.
- The shared adapter proves context-owned exact model retention and
  independent grounding, and its compact-group route proves the shared
  nonvacuity certificate.
- The direct nonvacuous endpoint is independent of exact model equality; a
  false-setup countermodel and exhaustive eleven-index/fourteen-relation
  mutation audits protect that distinction.
- Source, policy, build, formal-logic, and axiom audits pass.
