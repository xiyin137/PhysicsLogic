# Unitary Similarity Decoupling

## Independent Need

Głazek-Wilson 1993 and Bogner-Furnstahl-Perry 2007 use the same narrow
physical inference in different settings:

1. select initial and transformed Hamiltonians;
2. select a unitary similarity transformation;
3. select an off-diagonal sector and calculate its suppression;
4. separately interpret that suppression as band diagonalization;
5. select physical content and calculate its preservation;
6. retain the paper's stated scope.

Głazek-Wilson apply a finite transformation to a cutoff Hamiltonian and retain
the spectrum. Bogner-Furnstahl-Perry integrate a continuous unitary flow and
retain selected two-body observables. The shared model keeps each paper's
actual transformation object; construction applicability and scope are
indexed by that object rather than by a duplicate route-mode enum.

## Semantic Boundary

`PhysicsLogic/Framework/UnitarySimilarityDecoupling.lean` retains seven
selected indices and thirteen proposition-valued relation families. Exact
model equality plus the realized transformation setup and qualified scope are
required before theory/world grounding. Suppression and preservation outputs
are not grounding premises.

The model-native `NonvacuousUnitarySimilarityDecouplingAt` proposition states
the realized stopping point without that equality certificate: actual
Hamiltonian and transformation setup, selected-sector suppression calculation
and output, band-diagonal interpretation, selected-content preservation
calculation and output, and qualified scope. It does not promote either
paper's result to universal renormalizability, convergence, or many-body
preservation.

The same selected data now determine two distinct proof-free objects:
`UnitaryDecouplingStructuralConstraint` and
`QualifiedBandDecouplingPhenomenon`. The constraint names the Hamiltonian
pair, transformation, selected off-diagonal sector, selected invariant
content, and regime without containing any setup or output proposition. The
phenomenon retains the same indices but obtains only when suppression, band
diagonalization, selected-content preservation, and scope qualification hold.
Keeping the types distinct prevents a Hamiltonian merely described as band
diagonal from serving as its own explanation.

`UnitaryDecouplingSourceConstraint` strengthens this separation by retaining
a typed paper-local derivation and a proposition saying that derivation
obtains. It contains no suppression, band, preservation, or scope result.
Consequently, agreement at the shared endpoint is not itself evidence that a
paper followed the physical reasoning represented by the framework.

The model also projects the selected initial and transformed Hamiltonians to
`Philosophy/Representation.InterpretationContext`. In this projection,
`mathematicallyIsomorphic` requires the actual transformation and its
unitarity, whereas `physicallyEquivalent` separately requires a calculated
selected-content preservation result and qualified scope. The bridge is
pointwise at the selected pair and regime; it is not the global claim that
every mathematical isomorphism preserves every physical interpretation.

The component does not contain:

- a universal Hamiltonian or Hilbert-space type;
- a generator or differential flow equation;
- a diagonal-proximum prescription;
- a counterterm recursion;
- momentum-space potentials or partial waves;
- phase shifts, bound-state energies, or convergence estimates;
- a theorem that band diagonalization implies perturbativeness,
  renormalizability, or many-body decoupling.

## Checked Inference

The main theorem combines explicit setup, suppression calculation, band
interpretation, content-preservation calculation, and scope propositions. Its
output-led result stores exact selected semantics plus the direct nonvacuous
setup, calculated suppression, band-diagonal Hamiltonian, preserved content,
and qualified scope. The implication-valued calculations, interpretations,
and complete route are reconstructed from those realized facts rather than
stored in the terminal result.

An established route separately projects to the model-native nonvacuous
result. Głazek-Wilson and Bogner-Furnstahl-Perry each expose a paper-local
adapter for that direct result while preserving their different transformation
objects and scope qualifications.

Independently of that established endpoint, the complete applicable route
now realizes
`RouteStructuralUnitaryBandDecouplingExplanationAt`. Satisfaction is the
exact selected model, exact proof-free constraint, selected regime, and
complete route. That route directly calculates the four phenomenon outputs
and hence necessitates the distinct selected phenomenon. Neither the shared
proof nor either paper adapter consumes
`EstablishedUnitarySimilarityDecouplingAt` or
`NonvacuousUnitarySimilarityDecouplingAt` as a shortcut.

The source-sensitive theorem additionally requires a realized typed
derivation. Głazek-Wilson instantiate it with the divergence diagnosis and
finite-similarity construction from journal pp. 5864-5866. Bogner-Furnstahl-
Perry instantiate it with the hard-interaction diagnosis, continuous unitary
flow, momentum suppression, and selected two-body preservation from author-TeX
lines 158-295. Each adapter constructs the applicable shared route directly
from those raw inputs; neither accepts a completed similarity, suppression, or
preservation bundle. Checked eliminators recover the selected derivation
witness and project every source-sensitive explanation to the ordinary
qualified band-decoupling explanation while retaining the same selected route
and bounded phenomenon.

The same route now proves
`DirectSelectedContentPhysicalEquivalenceAt`: an actual selected unitary pair,
the pointwise interpretation bridge, and the resulting scoped physical
equivalence. Głazek-Wilson instantiates the selected content with spectrum
preservation in its qualified perturbative construction. Bogner-Furnstahl-
Perry instantiates it with selected two-body observables. Neither adapter
infers preservation of omitted induced many-body operators.

Theory/model/world grounding requires the exact qualified transformation setup
but remains independent of suppression, band interpretation, content
preservation, and the technical route. A separate theorem combines them, and
exhaustive claim transfer is proved only for that grounded result.

## Countermodels

Checked countermodels establish that:

- a complete qualified unitary-transformation setup can retain actual
  unitarity while both the suppression output and the complete route fail;
- a complete selected suppression calculation and output can hold while the
  band-diagonal interpretation, complete route, and established result fail;
- a selected band-diagonal Hamiltonian can hold after the suppression and
  interpretation stages while the content-preservation calculation, preserved
  content, complete route, and established result fail;
- a selected unitary isomorphism without a preservation calculation or output
  is not selected-content physical equivalence;
- selected-content preservation without unitarity is not the direct
  mathematical-and-physical equivalence result;
- technical completion does not supply physical grounding;
- physical grounding and accepted theory/world claims do not reconstruct the
  technical route.
- all four terminal decoupling outputs can obtain while an invalid unitary
  setup blocks both route applicability and structural explanation;
- an established output bundle, its reconstructed complete route, and the
  full selected phenomenon can all obtain while a false paper-local
  derivation relation blocks source-sensitive structural explanation;
- a complete structural explanation for one selected off-diagonal sector and
  one selected content does not suppress an omitted sector or preserve
  omitted content.

The first three separation results are finite
`UnitarySimilarityDecouplingContext` models, not bare `True`/`False`
propositions. Each keeps the physically earlier route stages realized and
turns off only the later relation whose inference is being rejected.

The completed finite model exhibits the direct nonvacuous result. Exact
selection with a false setup cannot ground, while a grounded qualified setup
can retain every suppression and preservation output as false. Mutation audits make every
selected index and route-used relation semantically observable; the
truth-sensitive finite model also proves that mutating any one of those seven
indices or thirteen relations destroys the direct result. A separate direct
countermodel holds all other selected physical data fixed and shows that
changing the transformation invalidates both construction applicability and
qualified scope.
