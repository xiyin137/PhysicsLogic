# Finite-Order Effective Interactions and Full Dynamics

`PhysicsLogic/Framework/EffectiveInteractionDynamics.lean` extracts the narrow
logical organization independently used by Ordonez-Ray-van Kolck 1995 and
Epelbaum-Gloeckle-Meissner 1998 and 1999.

## Shared Route

A selected low-energy interaction is organized by sound power counting that
is complete through a declared order. The interaction is constructed
perturbatively through that order, but the full dynamics is not perturbative.
A separate paper-local calculation both requires iteration and establishes
that iteration of the selected interaction generates one explicitly selected,
typed dynamical object.

The proof-free `EffectiveInteractionModel` retains four indices:

1. the selected interaction;
2. the selected dynamical object;
3. the selected order;
4. the selected regime.

It also retains exactly seven semantic families used by the route:

1. power-counting soundness;
2. power-counting completeness through order;
3. the order-to-interaction map;
4. perturbative interaction construction;
5. perturbativity of the selected dynamics;
6. the requirement to iterate the selected interaction for those dynamics;
7. generation of those dynamics by iteration of that interaction.

`SelectedEffectiveInteractionSemanticsAt` states that the model is exactly the
one built from the paper-local context at its selected regime and order.
The exact model also retains the context-selected dynamics. Consequently,
changing only the alleged generated dynamics cannot preserve the route.
`established_organization_exposes_selected_dynamics` recovers that exact
dynamics selection from every established result.
`MixedInteractionDynamicsRouteAt` consumes this certificate together with the
finite-order, nonperturbative, and iteration-completion inputs.

The twelve technical claims distinguish semantic retention, every route
input, the finite-order and iteration subresults, applicability, the mixed
organization, and the established result. An established result realizes all
twelve propositions.

## Paper Realizations

Ordonez-Ray-van Kolck use a third-order irreducible chiral potential whose
iteration generates the full NN scattering amplitude. Epelbaum-Gloeckle-
Meissner Part I uses a second-order Hermitian energy-independent potential for
the selected low-energy few-nucleon dynamics. Part II imports and regulates
the NNLO potential and obtains its selected two-nucleon scattering and
bound-state dynamics through the Lippmann-Schwinger equations. These three
dynamical-object types remain paper-local.

Each adapter constructs `sharedEffectiveInteractionModel`, proves
`effective_interaction_model_retains_paper_semantics`, and consumes that
certificate in its applicability theorem.

## Derivational Reduction and Provenance

The framework now projects the mixed route into a narrow derivational
reduction. `FiniteEffectiveInteractionSourceDescription` retains the selected
interaction, order, and regime. `IteratedFullDynamicsDescription` retains the
selected dynamics and regime, while `IteratedFullDynamicsBehavior` retains
the interaction/dynamics pair related by iteration. Realization requires the
actual finite-order interaction, nonperturbative full dynamics, and a required
iteration; source support and macro exhibition require actual generation of
the selected dynamics by that iteration. This is a selected calculation-level
reduction, not reduction of a complete nuclear theory.

The source-sensitive version replaces the ordinary source description by
`EffectiveInteractionDerivationSourceDescription`, containing the exact model
and one typed paper-local derivation token. The source relation remains a
separate proposition. Ordonez-Ray-van Kolck require their chiral counting and
irreducible/reducible potential organization. EGM Part I require the
low-energy chiral setup, realized counting, Okubo unitary decoupling,
pion-sector recursion, the two-nucleon potential result, and the formal
finite-potential/iteration outputs, while explicitly excluding the still-open
consistent regulator and numerical program. EGM Part II independently
require the imported-potential setup,
finite-order renormalization calculation, both regulator premises, regulator
calculation, and Lippmann-Schwinger calculation. Calibration, predictions,
deuteron assessment, and the Delta extension remain downstream.

Each raw paper route realizes both the ordinary and source-sensitive
reduction without consuming `EstablishedMixedInteractionDynamicsAt` or
`NonvacuousEffectiveInteractionDynamicsAt`. Forgetting the derivation token
recovers the ordinary reduction, and the source reduction now explicitly
exposes the retained derivation relation.

## Structural Explanation

The framework now separately projects the complete mixed route into
`DirectStructuralEffectiveInteractionDynamicsExplanationAt`. Its proof-free
`FiniteInteractionIterationConstraint` selects the exact model but carries
no power-counting proof, iteration result, route, or established endpoint.
The distinct `MixedEffectiveInteractionDynamicsPhenomenon` retains the
selected interaction, generated dynamics, order, and regime; it obtains only
when the finite-order interaction is perturbatively constructed while the
full dynamics is nonperturbative and generated by iteration. Thus the raw
route explains the mixed organization without treating the output-led
endpoint or the existing derivational-reduction wrapper as an input.

The source-sensitive projection adds an
`EffectiveInteractionDynamicsDerivationConstraint` with a typed paper token
and independent proposition-valued source relation. Ordonez-Ray-van Kolck,
EGM Part I, and EGM Part II each reconstruct the raw route from their own
inputs and then realize a distinct source explanation. The source theorem
exposes that relation, forgets to the ordinary explanation, and entails the
established organization only afterward. A finite countermodel keeps the
complete route, established organization, and ordinary explanation while
making the source relation false, so common mixed dynamics cannot invent
historical derivation.

The shared model retains only the derived power-counting obligations used by
this route. Term-level contribution assignments, ordering, suppression,
retention, resummation, and perturbative treatment remain paper-local.

## Grounding

The mathematical model, the theory using it, and the represented physical
dynamics remain distinct. Each paper supplies explicit relations identifying
its theory and physical system with the exact retained model.

`theory_model_inputs_establish_grounding` consumes only the exact
`SelectedEffectiveInteractionSemanticsAt` certificate, paper-local theory
use, paper-local world representation, and conditional transfer of the two
dynamics claims. It consumes no power-counting result, perturbative
construction, nonperturbativity premise, iteration requirement, iteration
calculation, applicable route, or established dynamics result. Model
entailment itself includes exact selected semantics, so a differently
interpreted interaction or dynamics object cannot pass through the transfer
bridge merely by having the same two conclusions. The grounding situation is
the pair `(selected dynamics, selected regime)`, not the regime alone.

Only two conclusions transfer through the shared interpretation:

1. full dynamics require nonperturbative treatment;
2. full dynamics are generated by iteration of the selected interaction.

Perturbative construction through finite order remains a property of the
model and its representational setup. It is not asserted as a property of
nature.

## Countermodels

Countermodels separate finite-order construction, iteration requirement,
iteration calculation, nonperturbativity, technical establishment, and
theory/model/world grounding. One positive countermodel grounds the exact
selected model while finite-order construction and the complete technical
route are false. Declaring both transferable claims true at the theory and
world levels likewise does not reconstruct the technical route.

The three nuclear paper boundaries now use value-level scope witnesses as
well. Ordonez-Ray-van Kolck retain a natural-coefficient bound, a separate
ordering residual, the reducible iteration parameter and amplitude residual,
two cutoff predictions with a nonzero tolerated difference, and distinct
leading and omitted potential contributions. EGM Part I retain the finite
potential order, on-shell recoil and off-shell iteration contributions,
leading and higher three-body terms, two projected sectors, and separate
decoupling and effective-Hamiltonian residuals. EGM Part II retain fitted and
excluded-target residuals, two cutoff predictions, a deep-state scale beyond
the EFT breakdown scale with zero low-energy shift, and improving but
nonzero finite-order error. These finite witnesses make the invalid
converses substantive after domain names are erased: finite-order
construction does not license perturbative full dynamics, projection does
not perform decoupling, qualitative cutoff stability is not regulator
independence, and a successful finite-order prediction is not exact theory.

A direct mutation theorem changes each of the four selected indices and
refutes the nonvacuous route. A separate eleven-component mutation audit
changes each selected index and each retained
semantic family in turn. Every mutation is detected by the exact semantic
retention certificate.

A provenance countermodel retains the complete mixed route, established
organization, and ordinary derivational reduction while interpreting the
paper-local derivation relation as false. The source-sensitive reduction then
fails. Thus a completed finite-interaction/iteration result cannot certify
which original derivation produced it.

## Exclusions

The component defines no nucleon, pion, diagram, projector, regulator,
potential formula, integral equation, scattering observable, or
regulator-independent prediction. KSW 1998 remains outside this framework
because it resums a leading interaction directly in the amplitude rather than
constructing a finite-order potential for subsequent iteration.
