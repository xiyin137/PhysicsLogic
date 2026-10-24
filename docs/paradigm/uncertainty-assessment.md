# Scoped Uncertainty Assessment

This note records the primary-source pressure behind
`Paradigm/UncertaintyAssessment.lean`. The Lean module, not this note, is the
formalization.

## Logical problem

A reported uncertainty may combine calculations and checks over a selected
family of sources without assessing every relevant source. Stability under
those checks does not close an explicitly unquantified source, and neither a
numerical interval nor a confidence label by itself supplies a statistical
coverage interpretation.

The shared context therefore keeps seven relations distinct:

- establishment of the result;
- assignment of an uncertainty to that result;
- relevance of a source in a selected assessment and regime;
- assessment of that source;
- stability of the result under the assessment;
- an explicitly unquantified source; and
- a separately licensed statistical coverage interpretation.

`ScopedUncertaintyAssessmentAt` requires a nonempty selected source family,
assessment of every selected source, and stability. `OpenScoped...` adds a
witnessed relevant unquantified source. `Exhaustive...` instead requires every
relevant source to be assessed and no relevant source to remain unquantified.
`StatisticallyLicensed...` requires an additional coverage relation.

## Valid and invalid inferences

The valid shared deductions are deliberately modest:

- selected assessment plus an explicit coverage premise assesses every
  relevant source;
- an established result, assigned uncertainty, selected assessment, and
  stability establish a scoped assessment;
- an open scoped assessment retains both result stability and its open source;
- an open scoped assessment is not exhaustive; and
- a scoped assessment becomes statistically licensed only when a separate
  coverage relation is supplied.

Finite models block four tempting collapses: assigning an uncertainty does
not assess a relevant source; assessing selected sources does not assess all
relevant sources; a stable scoped result may retain an unquantified source;
and statistical coverage neither follows from scope nor closes an open
physical source.

## Primary-source realizations

- Rabi et al. 1939 distinguish absolute calibration from relative precision.
  The relative result uses frequency stability, field reproducibility, the
  recorded minimum, and a symmetric-broadening assumption, while detailed
  line-shape interactions remain deferred.
- Fixsen et al. 1996 combine propagated covariance, variation across alternate
  analyses, and agreement among three temperature methods. Their adopted
  temperature uncertainty is systematics dominated, is not a true statistical
  uncertainty, and retains additional systematic errors.
- Riess et al. 1998 establish a strong model-relative acceleration preference
  that is stable under named checks while evolution and unexcluded alternatives
  remain open.
- Perlmutter et al. 1999 explicitly separate calculated identified
  uncertainties from uncalculated grey-dust and evolution alternatives while
  retaining the preferred fit.

The two supernova papers share the technical standard-candle route, so their
uncertainty adapter lives in
`Framework/StandardCandleAccelerationInference.lean`. Rabi and Fixsen retain
paper-local source vocabularies and realize the neutral paradigm directly.

## Archived originals

- `references/paradigm/atomic-molecular-optical/rabi-1939/rabi-1939-original.pdf`
- `references/paradigm/cosmology/fixsen-et-al-1996/astro-ph_9605054v1.pdf`
- `references/paradigm/cosmology/fixsen-et-al-1996/source-v1/fir96.tex`
- `references/paradigm/cosmology/riess-et-al-1998/astro-ph_9805201v1.pdf`
- `references/paradigm/cosmology/riess-et-al-1998/source-v1/ariess.tex`
- `references/paradigm/cosmology/perlmutter-et-al-1999/astro-ph_9812133v1.pdf`
- `references/paradigm/cosmology/perlmutter-et-al-1999/source-v1/40sneemulate.tex`

The abstraction does not define numerical propagation, probability models,
confidence constructions, calibration physics, or the ontology of any error
source. Those meanings remain explicit in the paper or technical layer.
