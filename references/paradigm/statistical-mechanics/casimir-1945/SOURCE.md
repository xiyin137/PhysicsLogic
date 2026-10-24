# Casimir 1945 Primary Source

## Heat-Operator Route Review, 2026-09-04

Re-inspected original pp. 347-348 visually. The second derivation on p. 348
integrates the reciprocal kernel against arbitrary test functions. Coordinate
test functions isolate the column divergences of the antisymmetric part.
The Lean helper now proves that deduction using actual derivatives, with the
integrated kernel relation and coefficient regularity explicit as inputs.
The main route uses this proof for the original tensor's antisymmetric part.
An independently chosen correction obeying equation (18) supplies actual
bulk-current equivalence. These two tensors must not be conflated: ambiguity
also occurs when the original tensor is symmetric and its antisymmetric part
is zero. A concrete positive-temperature example checks this case.

The original tensor and the convention-selected tensor are now separate data
(not required to be unequal when the original tensor is already symmetric).
The selection input identifies the latter with the symmetric part of the former;
Lean derives symmetry only for the selected representative. Nonuniqueness of
the current is derived from a witnessed difference on the same body, not from
an opaque nonuniqueness calculation. The physical-equivalence bridge remains
explicit and does not establish agreement of separately fixed boundary currents.
The Fourier/distributional derivation and vacuum/shape selection are not proved.
Counterexamples distinguish one-temperature agreement from arbitrary-test
reciprocity, and arbitrary-test reciprocity from symmetry of the original tensor.

H. B. G. Casimir,
*On Onsager's Principle of Microscopic Reversibility*,
Reviews of Modern Physics 17 (1945), 343-350.

## Archived Files

- `casimir-1945.pdf`: the complete original eight-page APS article.
- `crossref-metadata.json`: publisher-deposited Crossref metadata.
- `openalex-metadata.json`: bibliographic and access metadata.

## Download Locations

- DOI: `https://doi.org/10.1103/RevModPhys.17.343`
- APS full text:
  `https://harvest.aps.org/v2/journals/articles/10.1103/RevModPhys.17.343/fulltext`
- Crossref metadata:
  `https://api.crossref.org/works/10.1103/RevModPhys.17.343`
- OpenAlex metadata:
  `https://api.openalex.org/works/https://doi.org/10.1103/RevModPhys.17.343`

## Checksums

```text
e190603ce68d445a72b9ad8ecf62978ac89889e5fa4eafe381ef7091fba2c4c4  casimir-1945.pdf
ed840f66d39884f590cf22b395b0107b77604734881aa93c3bf7e0e1893288e7  crossref-metadata.json
4796fd719cf21490c50d93d7c48219bf2b2bfee9f7062c9e5d866fbad74c44c5  openalex-metadata.json
```

No author TeX source exists for this 1945 article. The APS publisher PDF is
the primary source and fixes journal pagination 343-350.

## Symmetry-Role Review

The 2026-08-31 review visually rechecked pp. 344-345. Equation (8')
reverses the magnetic field; equations (12) and (18) retain the distinction
between even and odd observables. Equation (15) separately introduces the
intermediate-time regression hypothesis. These are not a variational
conservation argument.

The shared microscopic-reversal adapter now records physical field
reversal, admissibility, and the coefficient readout without filling an
absent vacuum selection, descriptive classification, variational symmetry,
or conservation predicate. Its regression and coefficient-calculation
inputs are unchanged. The original PDF is unchanged.

## Actual Heat-Current Review

The 2026-09-04 review visually checked section 4, pp. 346-348. Equation
(18) on p. 347 requires both antisymmetry of the added tensor and vanishing
column divergences. The product rule for `div(p grad T)` retains a
coefficient-derivative term and a Hessian term; antisymmetry cancels only the
latter when mixed partials agree. Page 348 separately states the vacuum and
sample-shape convention used to select a symmetric representative.

`PhysicsLogic/Papers/Casimir1945/HeatCurrent.lean` now formalizes the local
tensor calculation using actual coordinate derivatives. Its positive-temperature
cube witnesses replace the former scalar divergence witness in the fidelity
matrix. A regular spatially varying antisymmetric tensor demonstrates why the
column condition cannot be dropped. The independent downstream client retains
a nonzero bulk operator while changing a local normal-current component.

These are local bulk statements. A fixed boundary exchange, distributional
vacuum extension, or shape-independent material convention is additional
structure, not a consequence of equality of interior divergences. The
Fourier/correlation argument leading to the condition and the final convention
selection retain their separately stated paper-local inputs.

## Complete Independent Heat-Route Test

Re-inspected the printed current on p. 346 and the temperature-evolution and
selection discussion on p. 348. The new independent client uses a positive
isotropic symmetric conductivity part, an arbitrary constant skew part, a
positive polynomial temperature on [0,2]^3, and heat capacity 2. It computes
the energy-density rate and actual divergence and constructs all main-route
premises, including its explicitly chosen symmetric representative.

The client's sample fields vanish outside each shape and agree on common
material interiors. These bare pointwise properties also hold for a skew
representative that fails the selection calculation. Its nonzero normal skew
jump persists arbitrarily close to the interface. The diagnostic does not
impose the whole-space distributional operator condition and does not refute
Casimir's argument; it shows why local bulk reciprocity plus bare zero extension
cannot silently replace the separately stated selection input. Numerical data
are independently constructed tests, not a fitted crystal or source calculation.
