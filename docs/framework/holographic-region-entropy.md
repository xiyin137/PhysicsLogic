# Holographic Region Entropy

## Reuse Basis

The component is independently realized by the original Ryu-Takayanagi 2006
proposal and the original Lewkowycz-Maldacena 2013 replica-gravity argument.
It extracts only their repeated region-to-surface entropy inference. It does
not define AdS/CFT, density matrices, replica geometries, Einstein gravity,
minimal surfaces, area, entropy, or Newton's constant.

RT supplies the surface-selection and area-entropy bridges through its static
proposal and then tests that proposal in paper-local examples. LM derives
surface selection from explicit replica and Einstein-equation assumptions,
derives generalized gravitational entropy from a separate cone calculation,
and reaches boundary entanglement entropy only through its AdS/CFT subregion
bridge. These epistemic and technical differences are not shared.

## Exact Model

`HolographicEntropyModel` is proof-free. It retains eight selected indices:

- boundary and bulk descriptions;
- boundary region and its boundary;
- bulk surface and regime;
- calculated area and normalized entropy values.

It also retains all fifteen route-used semantic families:

- regime validity;
- observable availability, prediction, translation, and physical duality;
- boundary-entropy and bulk-area observable maps;
- region boundary, surface anchoring, codimension, and region-indexed surface
  selection;
- minimality or extremality;
- surface-area, region-entropy, and area-normalization maps.

`HolographicRegionEntropyContext` owns all eight indices, and its
`selectedModel` is constructed only from those context-owned values and the
fifteen retained semantic families.
`SelectedHolographicRegionEntropySemanticsAt` requires exact equality with
that unique model. A candidate model cannot select its own region, surface,
regime, or calculated values merely by being passed to a constructor. Both
paper adapters prove this certificate by reflexivity and consume it before
route applicability. Each adapter now separately combines that certificate
with its paper-local region/surface data to establish
`SelectedHolographicRegionSetupAt`.

`NonvacuousHolographicRegionEntropyAt` is the separate model-native endpoint.
It does not use the context equality certificate or accept the two
implication-valued bridges as evidence by themselves. Instead, the valid
boundary and bulk descriptions, physical duality, region/boundary/surface
setup, observable dictionary and predictions, selected minimality, area and
normalization calculations, area-entropy identity, and final selected entropy
value all hold directly on one proof-free model.

`DirectSelectedMappedEntropyPredictionAgreementAt` projects those direct
outputs to the neutral `DualityContext`. The singleton sector containing the
selected boundary entropy observable is inhabited, the dictionary maps it to
an available bulk observable, and both descriptions predict the selected
entropy value. This is a value-level statement for the calculation actually
performed. It is not `DualityPreservesPredictionsAt`, which would require an
equivalence of the complete prediction relation for every value in the
selected sector.

Ryu-Takayanagi's paper ranges over many regions and examples, so its adapter
constructs a separate exact context for each calculation. The context owns
that calculation's region, boundary, surface, regime, area value, and entropy
value. Lewkowycz-Maldacena instead maps the selected replica region, fixed
surface, regime, and values already carried by its paper-local framework into
one exact shared context.

## Logical Route

The model-level setup requires both descriptions to be valid, physical
duality, the exact region/boundary and anchored codimension-two selection,
both observable memberships, translation of the boundary observable to the
bulk observable, and each description's native prediction.

A surface-selection bridge produces minimality or extremality. A distinct
area-entropy bridge identifies region entropy with normalized selected-surface
area. Explicit area and normalization calculations then produce the selected
entropy value. The established result is output-led: it is exact selected
setup together with the direct nonvacuous endpoint. It stores no
implication-valued bridge or applicability proposition. Checked eliminators
reconstruct the complete route from the direct minimality, area,
normalization, and entropy facts. Both RT and LM realize this endpoint from
their own completed paper-local routes.

## Structural Explanation Boundary

`HolographicEntropyDeterminationConstraint` retains the exact selected
boundary and bulk descriptions, region, boundary, surface, area and entropy
values, native observables, and regime. Satisfaction additionally requires
the complete calculation route: physical duality, observable dictionary,
anchored codimension-two surface setup, surface-selection and area-entropy
bridges, selected area, and normalization. The constraint contains no final
region-entropy equality and no selected-value prediction agreement.

The distinct `HolographicEntropyPredictionAgreementPhenomenon` obtains only
when the selected region entropy equals the selected value and both native
boundary and bulk observables predict that value. The necessity theorem
applies surface selection, area-entropy identification, area calculation, and
normalization in source order. It does not consume
`EstablishedHolographicRegionEntropyAt` or the model-native terminal endpoint.

RT realizes the explanation from its original static proposal, selected
region/surface setup, area calculation, and normalization. LM starts earlier
than its existing output-led adapter: replica fixed-surface and continuation
premises, the near-defect Einstein calculation, cone calculation, AdS/CFT
subregion bridge, area calculation, and normalization. Its explanation
adapter does not accept `MinimalSurfaceCondition`,
`GeneralizedGravityAreaEntropy`, or an established shared result as a premise.

The route now also has a source-sensitive structural explanation.
`HolographicEntropyExplanationSourceConstraint` pairs the ordinary
determination constraint with one typed paper-local derivation relation.
RT's `staticMinimalAreaProposalAndSelectedAreaCalculation` token requires
the static proposal, selected setup, area calculation, and normalization. LM's
`replicaFixedSurfaceEinsteinConeAndSubregionBridge` token requires the raw
replica fixed-surface, continuation, near-defect Einstein, cone, AdS/CFT,
area, and normalization inputs. Every source-sensitive explanation exposes
its derivation and forgets to the ordinary explanation, while a completed
ordinary explanation with a false source relation has no source-sensitive
explanation.

The existing unselected-region model supplies the converse audit. Every
terminal entropy relation and selected-value prediction holds on that model,
but it is not the context-selected region. Therefore neither the complete
calculation route nor structural explanation is available. The explanation
also remains value-local: it does not imply preservation of the complete
prediction relation, global AdS/CFT equivalence, or a universal entropy rule.

## Grounding

`theory_model_inputs_establish_grounding` consumes exact selected setup,
theory use, world representation, and conditional transfer of model claims.
The setup includes regime validity, physical duality, the anchored
codimension-two region/surface data, and the observable dictionary and native
predictions. Grounding cannot consume either bridge, either value
calculation, route applicability, minimality, or the established entropy
result. RT and LM expose separate setup adapters and model-input grounding
theorems, then combine grounding with the completed technical route only in
their final grounded result.

## Separation Tests

Countermodels establish that:

- anchoring and codimension do not select a minimal surface;
- minimality does not supply the entropy dictionary;
- physical duality does not supply an observable translation;
- one common mapped entropy prediction does not establish preservation of the
  complete prediction relation;
- equal area and entropy values do not identify a region boundary;
- implication-valued bridges can hold vacuously without setup;
- those same vacuous bridges do not establish the direct nonvacuous endpoint;
- a completed entropy calculation need not be theory/world grounded;
- setup-complete grounding and even universally declared theory/world claims
  do not reconstruct the technical route;
- all direct entropy outputs at an unselected region do not establish the
  selected setup and therefore cannot be grounded; and
- those same terminal outputs at an unselected region do not reconstruct the
  calculation route or structural explanation.

The finite audit model now realizes the complete route rather than using an
empty setup. It has distinct boundary and bulk descriptions, distinct native
entropy observables connected by the selected dictionary, an anchored
codimension-two minimal surface, and successful area and normalization
calculations. Direct activity theorems now show that changing any of the
eight selected indices or fifteen semantic families falsifies the direct
nonvacuous endpoint itself. The older route-used-fact audit and the
twenty-three-field exact-retention theorem remain independent checks.
