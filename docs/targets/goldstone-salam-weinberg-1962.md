# Goldstone, Salam, and Weinberg 1962 Broken Symmetries

## Primary Source

- Jeffrey Goldstone, Abdus Salam, and Steven Weinberg, *Broken Symmetries*,
  Physical Review 127 (1962), 965-970.
- DOI: `10.1103/PhysRev.127.965`.
- `references/paradigm/symmetry/goldstone-salam-weinberg-1962/` contains the
  publisher-hosted original article and provenance record.

## Target

Parse eight source-mapped routes in the paper:

1. the continuous exact symmetry and selected noninvariant vacuum;
2. the perturbative scalar-field argument to a singular zero-momentum inverse
   propagator, followed by the authors' explicit pole interpretation;
3. the conserved-current and spectral-representation proof of zero-mass
   physical states;
4. the charge-and-Lorentz argument excluding a fully massive spectrum and the
   interpretation of low-momentum massless states as representing the vacuum
   family;
5. the explicit operator-product and charge-integral control limitations on
   the two general proofs;
6. Nambu's approximate composite-order-parameter pole and its unresolved
   all-diagram extension;
7. the three p. 970 symmetry-loss mechanisms, their distinct predicted poles,
   their conditional section-III status, and the note-added perturbative
   extension to composite scalar functions;
8. the unresolved physical alternatives and their stated phenomenological
   qualifications.

## Logical Cautions

- Lagrangian invariance and vacuum invariance are separate propositions.
- A nonzero vacuum expectation value matters only when it transforms
  nontrivially under the continuous symmetry.
- The perturbative graph calculation establishes a singular inverse
  propagator; the pole interpretation is retained as an author expectation.
- The vacuum-expectation field, generated Goldstone-direction field,
  conserved-current probe field, fermion composite, and two-boson operator are
  separate selected objects. Coincidence between them is not silently assumed.
- The general current proof requires current conservation, the nonzero
  current-field commutator, Lorentz covariance, and the spectral argument.
- The charge-and-Lorentz proof separately requires a bridge from the broken
  vacuum and nonzero charge action to a charge that does not annihilate the
  vacuum, and a second bridge from a fully massive Lorentz-covariant spectrum
  to a charge that does annihilate it.
- The paper describes its operator and charge arguments as formally
  nonrigorous because of products of quantum fields and convergence of the
  integrated charge.
- Nambu's composite bound-state pole is reported from an approximate
  calculation; its all-diagram persistence is not claimed as established.
- The p. 970 mechanism discussion keeps three conjectures distinct: a
  two-vector vacuum expectation predicts a perpendicular zero-mass pole, a
  nonzero fermion mass predicts a composite-propagator pole, and a
  noninvariant boson mass predicts a two-boson pole.
- Those three conjectures may be treated as proved only conditionally, if the
  paper's formally nonrigorous section-III argument is accepted.
- The note added in proof extends the perturbative proof to a scalar function
  of elementary fields by bound-field rewriting. It is not the same claim as
  Nambu's earlier approximate bound-state calculation.
- The paper does not select one of its three proposed resolutions of the
  unwanted massless-particle problem.
- Its outlook also retains failed particle-interpretation revisions, the
  quantum-number loophole in the Eotvos objection, expected exotic decays from
  strong couplings, and the absence of a corresponding massless requirement
  for discrete vacuum symmetry breaking.

## Lean Semantics

`PhysicsLogic/Papers/GoldstoneSalamWeinberg1962.lean` defines paper-local
symmetries, vacuum states, phases, fields, currents, particles, and spectra.
Proper-graph identities, spectral calculations, and charge arguments are
named proposition-valued hypotheses with exact outputs.
Implication-shaped calculation and interpretation contracts are independent
inputs and are applied only by result steps. The perturbative result retains a
particle created by the selected Goldstone-direction field; the spectral
result retains a particle in the selected current-field channel. Thus neither
conclusion can be discharged by an unrelated massless particle.
The charge route now retains equation (39) as its own nonannihilating-charge
result before applying the separate equations (47)-(49) calculation that a
fully massive spectrum would make the charge annihilate the vacuum. The
gapless conclusion is checked only from that contradiction.

The paper realizes
`Framework/BrokenSymmetrySpectrum.lean` for its physical spectrum. The shared
component adds only an explicit spectrum scope to the mature spontaneous
breaking foundation. It does not contain the field-theory calculation or any
gauge-field mass mechanism. The paper proves a named complete shared route
from its selected broken vacuum and conserved-current spectral bridge before
deriving the established result. That result is output-led: it directly
retains the selected broken phase and the zero-mass particle in the physical
spectrum. The complete Goldstone route and paper-local bridge are reconstructed
from that direct output when requested. The stronger adapter constructs a proof-free
calculation model containing the selected symmetry, phase, and spectrum plus
the paper's exact symmetry, phase-state, action, gaplessness, and
spectrum-membership relations.
The selected broken-vacuum setup also realizes the neutral moved-state
formulation in `Philosophy/Symmetry.lean`: continuous exact law symmetry,
phase membership of both symmetry-related vacua, and a witnessed distinct
transformed vacuum. It does not
classify that transformation as physical or infer the no-self-image
formulation without the corresponding explicit premises.
`broken_symmetry_spectrum_model_retains_paper_selected_data` certifies that
the named model is exactly context-induced at the selected symmetry, phase,
and physical spectrum, retaining all six shared relation families. The
context does not preselect a particle; the zero-mass particle remains the
existential output of the conserved-current spectral route, with its
current-field spectral coupling retained. The
selected current is the theory using that calculation, and the physical
spectrum is the represented world. Its grounding theorem uses those exact
semantic identifications together with the selected broken-vacuum setup.
Current conservation,
charge generation, the nonzero current-field commutator, spectral positivity,
and Lorentz covariance remain premises of the independent technical route,
not premises of model grounding.
`general_proof_realizes_every_shared_goldstone_spectrum_claim` certifies all
six claims from the established current route, and
`grounded_general_current_spectrum_transfers_every_shared_claim` transfers
that complete vocabulary to the selected current and physical spectrum.
`general_proof_exhibits_nonvacuous_broken_phase_and_gapless_particle` also
projects the route's actual moved-vacuum witness and its calculated zero-mass
state in the physical spectrum; it is not satisfied by an empty phase or a
vacuous spectral implication.
`general_current_inputs_realize_structural_goldstone_spectrum_explanation`
additionally projects the same p. 968 current-spectral route to a typed
structural explanation, without importing the perturbative graph proof,
charge construction, convergence caveats, or later mechanism proposals.
`general_current_inputs_realize_source_structural_goldstone_spectrum_explanation`
retains the conserved-current spectral derivation as stricter provenance.

The p. 969-970 mechanism discussion remains paper-local. Its proposition-valued
semantics distinguish the perpendicular-field, fermion-composite, and
two-boson pole expectations; retain section III as a condition for promotion;
and separately retain the note-added composite-scalar perturbative extension.
Two finite countermodels prevent the one-particle perpendicular-pole and
two-boson-pole branches from silently collapsing into one another.

The charge route also applies a separately supplied interpretation to its
certified gapless conclusion, retaining the paper's claim that low-momentum
massless states give meaning to the degenerate vacuum family. A separate
formal-control route records both unresolved mathematical-control obligations.
The outlook retains its four stated qualifications rather than only a bare
three-way disjunction.

`SourceMap.lean` records eight routes and thirty-two semantic atoms.
Calculation and interpretation contracts have empty premise lists; only their
applications depend on setups or prior results. The shifted-scalar and
tadpole data are now a premise-free local claim, while a separate assembly
step combines them with the selected broken vacuum. `Coverage.lean` uses
dependency certificates only to establish transitive availability, then
reconstructs every selected setup, calculation, bridge, and interpretation
from checked `ClaimsHold` maps before proving each route certificate. All
routes now pass through one dependency-aware certification boundary; the five
root routes explicitly certify empty dependency lists rather than using a
separate legacy shortcut.

## Non-Goals

- proving the proper-graph or Lehmann spectral calculations;
- defining a generic quantum field theory, current algebra, or propagator;
- treating the perturbative pole interpretation as a mathematical theorem;
- promoting the composite Nambu discussion to an exact result;
- importing a later Higgs-mechanism formulation into the 1962 paper.

## Value-Level Countermodel Audit

The five checked witnesses retain the paper's actual field-theory
distinctions. The charge witness has one continuous generator that leaves the
Lagrangian invariant, two distinct in-phase vacua, broken-direction and local
current-field-commutator values one, integrated charge action zero, and no
controlled current product or convergent charge integral. The perturbative
witness has one field component, a nonzero broken direction, and a genuine
zero-momentum inverse-propagator null vector, but first-derivative contraction
one instead of equation (16)'s zero. The current-spectral witness has one
spinless zero-mass state in the physical spectrum and coupled to the current,
the commutator and coefficient chain equal to one, but positive mass-squared
one with spectral weight one and massless-delta weight zero, violating
equation (43)'s zero-mass support.

The perpendicular-pole witness has vacuum-expectation vector `(1, 0)`,
perpendicular field `(0, 1)`, and one-particle residue one, while boson-mass
anisotropy and two-boson residue vanish. The converse witness has boson-mass
anisotropy and two-boson residue one, with zero vacuum-expectation,
perpendicular-field, and one-particle residues. No proposition pair,
pole-lane status enum, or `Unit`-carrier truth table replaces these value-level
distinctions.

## Acceptance

- The original article is archived and checksum-audited.
- The broken vacuum is realized through the shared foundation rather than
  defined by the desired massless conclusion.
- The broken-vacuum setup realizes continuous exact symmetry with a moved
  phase state, with both the original and transformed vacuum retained in the
  declared vacuum family, without silently classifying the transformation or
  assuming a total or functional action relation.
- Broken-vacuum, perturbative, general-current, charge, formal-control,
  approximate-composite,
  qualified-mechanism, and outlook routes remain distinct.
- The perturbative order parameter and Goldstone-direction field are distinct,
  and the pole witness is tied to the latter by a checked field-particle
  relation.
- The general current calculation returns a concrete spectral witness tied to
  the selected current and probe field before it is projected to the shared
  existential spectrum result.
- The qualified-mechanism route keeps its three pole predictions separate,
  retains their conditional section-III promotion, and keeps the note-added
  composite-scalar extension distinct from Nambu's approximate pole.
- Finite countermodels show that a perpendicular one-particle pole does not
  supply a two-boson pole and that a two-boson pole does not supply the
  perpendicular one-particle pole.
- The charge route exposes broken-vacuum charge assumptions, the
  nonannihilating-charge calculation, the massive-spectrum annihilation
  calculation, and their contradiction as separate source-mapped claims.
- The charge route retains the low-momentum vacuum-family interpretation as an
  interpretive contract applied to the certified gapless conclusion.
- A separate source-mapped proposition records that operator products and
  charge-integral convergence remain mathematically uncontrolled.
- The outlook route retains the failed revision attempt, conditional Eotvos
  loophole, expected strong-coupling decay pressure, and discrete-symmetry
  exception.
- Calculation, criterion, conjecture, and interpretation contracts are source
  inputs with no fabricated setup premises; their result steps name the exact
  setup and contract claims they apply.
- The perturbative local scalar setup is an explicit source-map hypothesis;
  its assembly step consumes it together with the checked broken-vacuum
  output.
- Dependent coverage proofs recover inherited broken-vacuum and intermediate
  outputs from checked premise maps rather than mining predecessor
  certificates or accepting duplicate ambient premises.
- A finite countermodel keeps a broken vacuum and nonzero commutator while
  allowing charge annihilation, so the bridge from broken symmetry to
  nonannihilation cannot be silently inferred.
- The shared spectrum bridge is used substantively in a checked theorem.
- The named shared route is retained by the established spectral result.
- The established route exhibits two distinct symmetry-related vacua in the
  selected phase and a concrete gapless state in the physical spectrum.
- The calculation, selected current, and represented physical spectrum are
  connected by a checked theory/model/world grounding theorem.
- The established and grounded routes have exhaustive certificates for every
  shared spectrum claim.
- Every claim and step has a primary-source page anchor and semantic
  realization.
- Source, policy, build, formal-logic, and axiom audits pass.
